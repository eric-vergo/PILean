/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Video.QtRleRead
import PILean.Video.Mov

/-!
# The QuickTime reader

`Video.readMov` reads the video track of a QuickTime movie file (`.mov`) and decodes each frame.
`Video.readMovInfo` reads only the tables: the codec, the size, the time scale, and the
duration, size, offset and key-frame mark of each sample. The reader decodes the Animation codec
at 24 and 32 bits, PNG samples, and samples with no compression at 24 and 32 bits.

## Main definitions

* `Video.MovInfo`: what the tables of a file say.
* `Video.readMovInfo`: the tables of a file, checked against the file.
* `Video.readMov`: the frames and their exact delays, as a `FrameSeq`.
* `Video.readMovFrames`: the same frames, given to a function one at a time.
* `Video.defaultLimits`: the limits that the readers apply by default.
* `Video.Atom`, `Video.atomsIn`: the atoms in a range of bytes.

## Implementation notes

* The reader is written from the format. It shares no code with the writer, only the type
  `Video.Codec`. It finds each atom by its type, so the atoms can have any order that the format
  permits: `mdat` before `moov`, the atoms of a container in any order, unknown atoms between
  them. It reads atoms with a 64-bit size, a media header of version 0 or 1, `stco` or `co64`,
  chunks of many samples (`stsc`), and a sample-size table that states one size for all samples.
  It reads the first track whose handler is a video handler.
* The input is untrusted. Each atom must lie inside the atom that contains it. A container has at
  most 4096 atoms. Each count of a table is checked against the size of its atom before the table
  is read. The tables must agree on the number of samples. Each sample must lie inside an `mdat`
  atom. These limits apply before anything is allocated:
  * A frame is at most `Limits.maxPixels` pixels.
  * The number of frames is at most `Limits.maxFrames`.
  * One decoded frame is at most `Limits.maxBytes` bytes, and for `readMov`, which keeps all
    frames, the decoded frames together are.
* The size of the input bounds each loop. A failure is an `AnimError`, never a panic.
* The reader refuses what would change the frames or their times and that it does not have: a
  codec other than `rle `, `png ` and `raw `, more than one sample description, composition offsets
  (`ctts`), and an edit list that does not play the whole media one time at the usual speed
  (`checkEdits`; edit lists of version 0 and 1 are read).
* A PNG sample is decoded by `Png.decode`, so the caps and checks of the PNG reader apply to it.
  A sample of the Animation codec is applied to the frame before it (`Video.QtRle.decodeFrame`).
  The frame before the first sample is transparent black at 32 bits and opaque black at 24 bits.
  A sample with no compression must have exactly the bytes of one frame.
* The delays of the result are the durations of the samples over the time scale of the media, in
  lowest terms. The loop count of the result is 1: the format has none.

## References

* QuickTime File Format (Apple): the atoms of a movie, the sample table and the video sample
  description.
* ISO/IEC 14496-12 (ISO base media file format): the 64-bit size of an atom, version 1 of the
  media header, `co64`.

The reader is written from the specifications.
-/

namespace PILean.Video

open PILean.Anim Bytes

/-- An atom in a file: the number of its four type characters, and the range of its body. -/
structure Atom where
  /-- The type: four characters as one number, the first in the high byte. -/
  kind : Nat
  /-- The offset of the first byte of the body. -/
  start : Nat
  /-- The offset after the last byte of the body. -/
  stop : Nat
deriving Repr, Inhabited

/-- The number of a type of four characters. -/
def typeCode (s : String) : Nat := Png.getBe32 s.toUTF8 0

/-- The default limits of the video reader: frames of at most 2 ^ 24 pixels, at most
`maxFrames` frames, and at most 2 GiB of decoded frames, which is 259 frames of 1920 × 1080
pixels. -/
def defaultLimits : Limits :=
  { maxPixels := 1 <<< 24, maxFrames := maxFrames, maxBytes := 1 <<< 31 }

/-- The largest number of atoms that the reader accepts in one container. -/
def maxAtoms : Nat := 4096

/-- The atoms that fill the bytes from `lo` to `hi`. A size of 1 is followed by a 64-bit size. A
size of 0 means that the atom goes to the end of the file: it is accepted only when `top`. The
result is an error if an atom does not fit, or if there are more than `maxAtoms` atoms. -/
def atomsIn (b : ByteArray) (lo hi : Nat) (top : Bool := false) :
    Except AnimError (Array Atom) := do
  let mut out : Array Atom := #[]
  let mut pos := lo
  for _ in [0:(hi - lo) / 8 + 1] do
    if pos ≥ hi then break
    if pos + 8 > hi then throw .truncated
    if out.size ≥ maxAtoms then throw (.tooLarge "more than 4096 atoms in one container")
    let size32 := Png.getBe32 b pos
    let kind := Png.getBe32 b (pos + 4)
    let mut head := 8
    let mut size := size32
    if size32 == 1 then
      if pos + 16 > hi then throw .truncated
      head := 16
      size := getBe64 b (pos + 8)
    else if size32 == 0 then
      if !top then throw (.malformed "an atom of size 0 inside another atom")
      size := hi - pos
    if size < head then throw (.malformed "an atom is smaller than its header")
    if pos + size > hi then throw .truncated
    out := out.push { kind, start := pos + head, stop := pos + size }
    pos := pos + size
  return out

/-- The one atom of a type among atoms. The result is an error if there is none, or more than
one. -/
def theAtom (atoms : Array Atom) (kind : String) : Except AnimError Atom :=
  match atoms.filter (·.kind == typeCode kind) with
  | #[a] => pure a
  | #[] => throw (.malformed s!"no {kind} atom")
  | _ => throw (.malformed s!"more than one {kind} atom")

/-- The atom of a type among atoms, or none. The result is an error if there is more than one. -/
def optionalAtom (atoms : Array Atom) (kind : String) : Except AnimError (Option Atom) :=
  match atoms.filter (·.kind == typeCode kind) with
  | #[a] => pure (some a)
  | #[] => pure none
  | _ => throw (.malformed s!"more than one {kind} atom")

/-- The start of the entries of a table atom, and their number: the body is a version, flags, a
count, and `count` entries of `width` bytes after `extra` more bytes. The result is an error if
the entries do not fit in the atom. -/
def tableOf (b : ByteArray) (a : Atom) (name : String) (width : Nat) (extra : Nat := 0) :
    Except AnimError (Nat × Nat) := do
  if a.start + 8 + extra > a.stop then throw (.malformed s!"the {name} atom is too small")
  let n := Png.getBe32 b (a.start + 4 + extra)
  if a.start + 8 + extra + n * width > a.stop then
    throw (.malformed s!"the table of {name} does not fit in its atom")
  return (a.start + 8 + extra, n)

/-- What the tables of a QuickTime file say about its video track. -/
structure MovInfo where
  /-- The codec of the samples. -/
  codec : Codec
  /-- The width of a frame in pixels. -/
  width : Nat
  /-- The height of a frame in pixels. -/
  height : Nat
  /-- The pixel depth of the sample description: 24, or 32 with alpha. -/
  depth : Nat
  /-- The time scale of the media: ticks in a second. -/
  timeScale : Nat
  /-- The duration of each sample in ticks of `timeScale`. -/
  durations : Array Nat
  /-- The size of each sample in bytes. -/
  sizes : Array Nat
  /-- The offset of each sample in the file. -/
  offsets : Array Nat
  /-- True for each sample that is a key frame. -/
  keys : Array Bool
  /-- The time scale of the movie header. -/
  movieTimeScale : Nat
  /-- The duration that the movie header states, in ticks of `movieTimeScale`. -/
  movieDuration : Nat
  /-- The number of tracks in the file. -/
  tracks : Nat
deriving Repr, Inhabited

/-- The subtype of the handler of a track's media (`vide` for video), as a number. -/
def handlerOf (b : ByteArray) (trak : Atom) : Except AnimError Nat := do
  let mdia ← theAtom (← atomsIn b trak.start trak.stop) "mdia"
  let hdlr ← theAtom (← atomsIn b mdia.start mdia.stop) "hdlr"
  if hdlr.start + 12 > hdlr.stop then throw (.malformed "the hdlr atom is too small")
  return Png.getBe32 b (hdlr.start + 8)

/-- Checks the edit list of a track, if there is one with an edit: it must be one edit that plays
the media from its start at the usual speed for the whole duration of the media. `total` is that
duration in ticks of `mediaScale`. The duration of the edit is in ticks of `movieScale`; it
must be the duration of the media to less than one tick of the movie. Version 0 has 32-bit
durations and media times, version 1 has 64-bit ones. -/
def checkEdits (b : ByteArray) (trakAtoms : Array Atom) (movieScale mediaScale total : Nat) :
    Except AnimError Unit := do
  let some edts ← optionalAtom trakAtoms "edts" | return
  let some elst ← optionalAtom (← atomsIn b edts.start edts.stop) "elst" | return
  let version := (Png.byteAt b elst.start).toNat
  if version > 1 then throw (.unsupported s!"an edit list of version {version}")
  let (at_, n) ← tableOf b elst "elst" (if version == 1 then 20 else 12)
  if n == 0 then return
  let (shown, start, rate) :=
    if version == 1 then (getBe64 b at_, getBe64 b (at_ + 8), Png.getBe32 b (at_ + 16))
    else (Png.getBe32 b at_, Png.getBe32 b (at_ + 4), Png.getBe32 b (at_ + 8))
  let (x, y) := (shown * mediaScale, total * movieScale)
  if n != 1 || start != 0 || rate != 0x10000 || max x y - min x y ≥ mediaScale then
    throw (.unsupported "an edit list that does not play the whole media at the usual speed")

/-- The duration of each sample from the time-to-sample table: `count` samples in all. -/
def readDurations (b : ByteArray) (stts : Atom) (count : Nat) :
    Except AnimError (Array Nat) := do
  let (at_, n) ← tableOf b stts "stts" 8
  let mut out : Array Nat := Array.emptyWithCapacity count
  for i in [0:n] do
    let run := Png.getBe32 b (at_ + 8 * i)
    let ticks := Png.getBe32 b (at_ + 8 * i + 4)
    if out.size + run > count then
      throw (.malformed "the durations are for more samples than the sizes")
    out := out ++ Array.replicate run ticks
  if out.size != count then throw (.malformed "the durations are for fewer samples than the sizes")
  return out

/-- The offset of each sample in the file, from the offsets of the chunks, the sample-to-chunk
table and the sizes of the samples. Each chunk must have its samples, and no sample is left. -/
def readOffsets (b : ByteArray) (stsc : Atom) (chunks sizes : Array Nat) :
    Except AnimError (Array Nat) := do
  let (at_, n) ← tableOf b stsc "stsc" 12
  let mut out : Array Nat := Array.emptyWithCapacity sizes.size
  let mut entry := 0
  let mut per := 0
  for h : c in [0:chunks.size] do
    for _ in [0:n] do
      if entry ≥ n || Png.getBe32 b (at_ + 12 * entry) != c + 1 then break
      per := Png.getBe32 b (at_ + 12 * entry + 4)
      if Png.getBe32 b (at_ + 12 * entry + 8) != 1 then
        throw (.unsupported "more than one sample description")
      entry := entry + 1
    if per == 0 then throw (.malformed "a chunk has no samples")
    if out.size + per > sizes.size then
      throw (.malformed "the chunks hold more samples than the sizes")
    let mut pos := chunks[c]
    for _ in [0:per] do
      pos := pos + sizes.getD out.size 0
      out := out.push (pos - sizes.getD out.size 0)
  if entry != n then throw (.malformed "the sample-to-chunk table names a chunk out of order")
  if out.size != sizes.size then throw (.malformed "the chunks hold fewer samples than the sizes")
  return out

/-- The tables of the video track of a QuickTime file, checked against the file and the limits:
see the module docstring. The limit on bytes applies to one decoded frame here. The result is an
`AnimError` if the file is malformed, truncated, larger than `lim` permits, or has a feature
that the reader does not have. -/
def readMovInfo (bytes : ByteArray) (lim : Limits := defaultLimits) :
    Except AnimError MovInfo := do
  let top ← atomsIn bytes 0 bytes.size (top := true)
  let moov ← theAtom top "moov"
  let movie ← atomsIn bytes moov.start moov.stop
  let mvhd ← theAtom movie "mvhd"
  if mvhd.start + 20 > mvhd.stop then throw (.malformed "the mvhd atom is too small")
  let wideMovie := Png.byteAt bytes mvhd.start == 1
  if wideMovie && mvhd.start + 32 > mvhd.stop then throw (.malformed "the mvhd atom is too small")
  let traks := movie.filter (·.kind == typeCode "trak")
  let mut video : Option Atom := none
  for t in traks do
    if video.isNone then
      if (← handlerOf bytes t) == typeCode "vide" then video := some t
  let some trak := video | throw (.malformed "no video track")
  let trakAtoms ← atomsIn bytes trak.start trak.stop
  let mdiaAtom ← theAtom trakAtoms "mdia"
  let mdia ← atomsIn bytes mdiaAtom.start mdiaAtom.stop
  let mdhd ← theAtom mdia "mdhd"
  let wideMedia := Png.byteAt bytes mdhd.start == 1
  if mdhd.start + (if wideMedia then 32 else 20) > mdhd.stop then
    throw (.malformed "the mdhd atom is too small")
  let timeScale := Png.getBe32 bytes (mdhd.start + (if wideMedia then 20 else 12))
  if timeScale == 0 then throw (.malformed "a time scale of 0")
  let minfAtom ← theAtom mdia "minf"
  let stblAtom ← theAtom (← atomsIn bytes minfAtom.start minfAtom.stop) "stbl"
  let stbl ← atomsIn bytes stblAtom.start stblAtom.stop
  -- The sample description.
  let stsd ← theAtom stbl "stsd"
  let (entry, descriptions) ← tableOf bytes stsd "stsd" 0
  if descriptions != 1 then throw (.unsupported "a track without exactly one sample description")
  if entry + 86 > stsd.stop || Png.getBe32 bytes entry < 86 ||
      entry + Png.getBe32 bytes entry > stsd.stop then
    throw (.malformed "the sample description is too small")
  let format := Png.getBe32 bytes (entry + 4)
  let codec ← if format == typeCode "rle " then pure Codec.animation
    else if format == typeCode "png " then pure Codec.png
    else if format == typeCode "raw " then pure Codec.raw
    else
      let name := Png.latin1String (bytes.extract (entry + 4) (entry + 8))
      throw (.unsupported s!"the codec {name}")
  let width := getBe16 bytes (entry + 32)
  let height := getBe16 bytes (entry + 34)
  let depth := getBe16 bytes (entry + 82)
  if width == 0 || height == 0 then throw (.malformed "zero width or height")
  if width * height > lim.maxPixels || width * height * 4 > lim.maxBytes then
    throw (.tooLarge "frame size")
  if depth != 24 && depth != 32 then throw (.unsupported s!"a pixel depth of {depth}")
  if (← optionalAtom stbl "ctts").isSome then throw (.unsupported "composition offsets")
  -- The sizes of the samples.
  let stsz ← theAtom stbl "stsz"
  let (sizeTable, count) ← tableOf bytes stsz "stsz" 0 (extra := 4)
  let oneSize := Png.getBe32 bytes (stsz.start + 4)
  if count == 0 then throw (.malformed "no samples")
  if count > lim.maxFrames then throw (.tooLarge "number of frames")
  if oneSize == 0 && sizeTable + 4 * count > stsz.stop then
    throw (.malformed "the table of stsz does not fit in its atom")
  let sizes := (Array.range count).map fun i =>
    if oneSize == 0 then Png.getBe32 bytes (sizeTable + 4 * i) else oneSize
  -- The durations and the key frames.
  let durations ← readDurations bytes (← theAtom stbl "stts") count
  let movieTimeScale := Png.getBe32 bytes (mvhd.start + (if wideMovie then 20 else 12))
  checkEdits bytes trakAtoms movieTimeScale timeScale (durations.foldl (· + ·) 0)
  let mut keys := Array.replicate count true
  if let some stss ← optionalAtom stbl "stss" then
    let (at_, n) ← tableOf bytes stss "stss" 4
    keys := Array.replicate count false
    let mut before := 0
    for i in [0:n] do
      let k := Png.getBe32 bytes (at_ + 4 * i)
      if k ≤ before || k > count then throw (.malformed "the key-frame table is out of order")
      keys := keys.set! (k - 1) true
      before := k
  -- The offsets: of the chunks, then of the samples.
  let chunks ← match ← optionalAtom stbl "stco", ← optionalAtom stbl "co64" with
    | some a, none => do
      let (at_, n) ← tableOf bytes a "stco" 4
      pure ((Array.range n).map fun i => Png.getBe32 bytes (at_ + 4 * i))
    | none, some a => do
      let (at_, n) ← tableOf bytes a "co64" 8
      pure ((Array.range n).map fun i => getBe64 bytes (at_ + 8 * i))
    | _, _ => throw (.malformed "the chunk offsets must be one stco atom or one co64 atom")
  if chunks.size > count then throw (.malformed "more chunks than samples")
  let offsets ← readOffsets bytes (← theAtom stbl "stsc") chunks sizes
  let media := top.filter (·.kind == typeCode "mdat")
  for (o, s) in offsets.zip sizes do
    if !media.any fun m => m.start ≤ o && o + s ≤ m.stop then
      throw (.malformed "a sample is outside the media data")
  return { codec, width, height, depth, timeScale, durations, sizes, offsets, keys, movieTimeScale
           movieDuration := if wideMovie then getBe64 bytes (mvhd.start + 24)
             else Png.getBe32 bytes (mvhd.start + 16)
           tracks := traks.size }

/-- The frame that sample `i` gives, as RGBA samples: the Animation codec applies the sample
to `canvas`, the frame before; the other codecs give the frame alone. -/
def decodeSample (bytes : ByteArray) (info : MovInfo) (lim : Limits) (canvas : ByteArray)
    (i : Nat) : Except AnimError ByteArray := do
  let (w, h) := (info.width, info.height)
  let o := info.offsets.getD i 0
  let s := info.sizes.getD i 0
  match info.codec with
  | .animation => QtRle.decodeFrame canvas w h info.depth (bytes.extract o (o + s))
  | .raw =>
    let bpp := info.depth / 8
    if s != w * h * bpp then
      throw (.malformed "a sample with no compression has another size than a frame")
    let mut data := ByteArray.emptyWithCapacity (w * h * 4)
    for k in [0:w * h] do
      let p := o + k * bpp + (bpp - 3)
      let a := if bpp == 4 then Png.byteAt bytes (o + k * bpp) else 255
      data := (((data.push (Png.byteAt bytes p)).push (Png.byteAt bytes (p + 1))).push
        (Png.byteAt bytes (p + 2))).push a
    return data
  | .png =>
    let caps : Png.Limits := { maxPixels := lim.maxPixels, maxBytes := lim.maxBytes }
    let im ← match Png.decode (bytes.extract o (o + s)) caps with
      | .ok d => pure (Image.ofRaw d.image)
      | .error (.tooLarge m) => throw (.tooLarge m)
      | .error e => throw (.malformed s!"a PNG sample: {e}")
    if im.width != w || im.height != h then
      throw (.malformed "a PNG sample has another size than the video")
    let some data := im.toRgbaData | throw (.malformed "the samples of a PNG sample")
    return data

/-- Reads the video track of a QuickTime file one frame at a time: `step` gets the state, the
number of the frame from 0, the frame as an RGBA image, and its delay in seconds as a fraction in
lowest terms. Only one decoded frame is in memory besides what `step` keeps, so the limit on
bytes applies to one frame. The result is the last state, or an `AnimError` from the reader or
from `step`. -/
def readMovFrames {σ : Type} (bytes : ByteArray) (init : σ)
    (step : σ → Nat → Image → Nat × Nat → Except AnimError σ) (lim : Limits := defaultLimits) :
    Except AnimError σ := do
  let info ← readMovInfo bytes lim
  let (w, h) := (info.width, info.height)
  let mut canvas := Png.filledBytes (w * h * 4)
  if info.codec == .animation && info.depth == 24 then
    canvas := QtRle.fill canvas 0 (w * h) (Png.filledBytes 3) 0 3
  let mut state := init
  for i in [0:info.sizes.size] do
    canvas ← decodeSample bytes info lim canvas i
    state ← step state i { mode := .rgba, width := w, height := h, data := canvas }
      (reduceFrac (info.durations.getD i 0) info.timeScale)
  return state

/-- Reads the video track of a QuickTime file and decodes each frame. The frames are RGBA
images. The delays are the durations of the samples in seconds, in lowest terms. `loops` is 1.
All frames are in memory, so the limit on bytes applies to the frames together
(`readMovFrames` reads one frame at a time). The result is an `AnimError` if the file is
malformed, truncated, larger than `lim` permits, or has a feature that the reader does not
have. -/
def readMov (bytes : ByteArray) (lim : Limits := defaultLimits) :
    Except AnimError FrameSeq := do
  let info ← readMovInfo bytes lim
  if info.sizes.size * (info.width * info.height * 4) > lim.maxBytes then
    throw (.tooLarge "decoded frames")
  let (frames, delays) ← readMovFrames bytes ((#[] : Array Image), (#[] : Array (Nat × Nat)))
    (fun (fs, ds) _ im d => pure (fs.push im, ds.push d)) lim
  return { width := info.width, height := info.height, frames, delays, loops := 1 }

end PILean.Video
