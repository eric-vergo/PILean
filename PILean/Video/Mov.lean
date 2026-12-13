/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Video.QtRle
import PILean.Video.Bytes
import PILean.Png

/-!
# The QuickTime writer

`FrameSeq.toMov` writes a QuickTime movie file (`.mov`) with one video track. Each frame is
stored without loss, and each frame is shown for its exact time. The samples are those of the
Animation codec (`Video.Codec.animation`, see `PILean.Video.QtRle`), one PNG file for each
frame (`Video.Codec.png`), or the pixels with no compression (`Video.Codec.raw`).

## Main definitions

* `Video.Codec`, `Video.Options`: the codec, and the settings of the writer.
* `Video.Writer`, `Video.Writer.new`, `Video.Writer.push`, `Video.Writer.finish`: the writer
  that takes one frame at a time. It keeps the samples that it has made and the last frame, not
  the frames before.
* `FrameSeq.toMov`: the file of a frame sequence (`Animation.toMov` is in
  `PILean.Video.Animation`).
* `Video.timeScale`: the number of ticks in a second that makes each delay a whole number of
  ticks.
* `Video.sampleTable`, `Video.movieHeader`, `Video.trackHeader`, `Video.mediaHeader`,
  `Video.checkedTicks`, `Video.assemble`: the parts of a file that the MP4 writer
  (`PILean.Video.Mp4`) shares.

## The file

The atoms, in order, are:

* `ftyp`: the brand `qt  `.
* `moov`: the movie header `mvhd`, and one track `trak`. The track has its header `tkhd` and its
  media `mdia`. The media has its header `mdhd`, the handler `hdlr` (video), and the media
  information `minf`. The media information has the video header `vmhd`, the data handler `hdlr`,
  the data reference `dinf` with `dref` (the samples are in this file), and the sample table
  `stbl`.
* `mdat`: the samples, one after the other, to the end of the file.

The sample table has these atoms: `stsd` (one sample description), `stts` (the durations, as
runs of equal durations), `stss` (the key frames, only if a frame is not a key frame), `stsc`
(each chunk is one sample), `stsz` (the size of each sample) and `stco` (the offset of each
sample in the file).

## Implementation notes

* `moov` comes before `mdat`. The writer knows each size before it writes the file, so a player
  can start before it has the whole file.
* Time. The time scale is the least common multiple of the denominators of the delays (in lowest
  terms), multiplied up to 600 or more. Thus each delay is a whole number of ticks, and the
  duration of the movie is the exact sum of the delays. The movie and the media have the same
  time scale. The writer refuses a delay of 0, and delays that need a time scale or a duration of
  2 ^ 31 ticks or more.
* All dates are 0, and the output is a function of the arguments alone.
* Offsets. The offsets have 32 bits (`stco`). When the file is 4 GiB or more
  (`needsWideOffsets`), they have 64 bits (`co64`), and `mdat` has a 64-bit size.
  `Options.wideOffsets` asks for both in every case.
* Memory. The writer keeps each sample in an array of its own. `Writer.finish` makes one array
  of the size of the file and copies each sample into it one time. Thus the largest memory in
  use is the samples and the file: two times the size of the file.
* There is no edit list. The track shows its whole media from time 0.
* The sample description says what the samples are. The depth is 24, or 32 with alpha and for
  samples with no compression. The
  extension `colr` (type `nclc`) gives the primaries of ITU-R BT.709, which are the primaries of
  sRGB, and the transfer function of sRGB; the matrix is the identity, because the samples are
  RGB. `fiel` says that a frame is one field (progressive). `pasp` says that the pixels are
  square. No `gama` is written: `colr` says more, and a reader that knows both uses `colr`.
* Alpha. With alpha, the samples have straight alpha, as `Image` has. The video header `vmhd`
  then has the graphics mode "straight alpha" (256). Without alpha, the mode is "copy" (0), and
  the writer refuses a frame with a pixel that is not opaque: it does not change pixels.
* Key frames of the Animation codec: the first frame, each frame whose changed rectangle is the
  whole frame, and each frame that comes `Options.keyInterval` frames after the last key frame.
  Each PNG sample and each sample with no compression is a key frame.
* A sample with no compression (`raw `) is the lines of the frame from the top, with no bytes
  between them: alpha, red, green and blue for each pixel. The depth is always 32, and without
  `alpha` each alpha value is 255. The writer does not write this codec at 24 bits: the decoder
  of macOS gives such frames back with half the color resolution along each line. The writer
  refuses a width that is not a multiple of 8: the decoder of macOS gives no frame at another
  width, and a file with longer lines is not what other readers expect.
* A video has at most `maxFrames` frames.
* The loop count of a frame sequence is not stored. A player loops a movie or not as its user
  asks.

## References

* QuickTime File Format (Apple): the atoms of a movie, the sample table and the video sample
  description with its extensions.
* ISO/IEC 14496-12 (ISO base media file format), which has the same atoms and `co64`.

The writer is written from the specifications.
-/

namespace PILean

namespace Video

open Anim Bytes

/-- The codec of the samples of a video. -/
inductive Codec where
  /-- QuickTime's Animation codec (`rle `): run-length codes, frames stored as differences. -/
  | animation
  /-- One PNG file for each frame (`png `). -/
  | png
  /-- The pixels of each frame with no compression (`raw `), always at 32 bits for each pixel.
  The width must be a multiple of 8. -/
  | raw
deriving BEq, Repr, Inhabited, DecidableEq

/-- The four characters that name the codec in a sample description. -/
def Codec.fourcc : Codec → String
  | .animation => "rle "
  | .png => "png "
  | .raw => "raw "

/-- The name of the compressor in a sample description. -/
def Codec.compressor : Codec → String
  | .animation => "Animation"
  | .png => "PNG"
  | .raw => "Uncompressed"

/-- The pixel depth that the sample description states: 32 with alpha and for samples with no
compression, 24 if not. -/
def Codec.depth (codec : Codec) (alpha : Bool) : Nat :=
  if alpha || codec == .raw then 32 else 24

/-- The largest number of frames in a video: the writer refuses one more, and the reader's
default limits accept as many. -/
def maxFrames : Nat := 65535

/-- The settings of the video writer. -/
structure Options where
  /-- The largest number of frames from one key frame of the Animation codec to the next. With 0
  or 1, each frame is a key frame. -/
  keyInterval : Nat := 60
  /-- The zlib compression level of PNG samples. -/
  pngLevel : Nat := 6
  /-- True if the offsets and the size of `mdat` have 64 bits also when 32 bits are enough. -/
  wideOffsets : Bool := false
deriving Repr, Inhabited

/-! ### The sample description -/

/-- The color parameters that the sample description states (`colr` of type `nclc`): the index
of the primaries (1: ITU-R BT.709, the primaries of sRGB), of the transfer function (13: sRGB) and
of the matrix (0: the identity, for RGB samples). -/
def colorParameters : Nat × Nat × Nat := (1, 13, 0)

/-- The sample description of the video: the codec, the size, the depth (`Codec.depth`)
and the extensions `colr`, `fiel` and `pasp`. -/
def sampleEntry (codec : Codec) (alpha : Bool) (width height : Nat) : ByteArray :=
  let quality := be32 (if codec == .animation then 1024 else 0) ++ be32 1024
  let (primaries, transfer, matrix) := colorParameters
  atom codec.fourcc (Png.filledBytes 6 ++ be16 1 ++ be16 0 ++ be16 0 ++ be32 0 ++ quality ++
    be16 width ++ be16 height ++ be32 0x480000 ++ be32 0x480000 ++ be32 0 ++ be16 1 ++
    counted codec.compressor 32 ++ be16 (codec.depth alpha) ++ be16 0xFFFF ++
    atom "colr" ("nclc".toUTF8 ++ be16 primaries ++ be16 transfer ++ be16 matrix) ++
    atom "fiel" ((ByteArray.empty.push 1).push 0) ++ atom "pasp" (be32 1 ++ be32 1))

/-- The runs of equal neighbors in a list of durations: count and duration, flattened. -/
def durationRuns (ticks : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut count := 0
  let mut last := 0
  for t in ticks do
    if count > 0 && t == last then count := count + 1
    else
      if count > 0 then out := (out.push count).push last
      count := 1
      last := t
  if count > 0 then out := (out.push count).push last
  return out

/-! ### Time -/

/-- The time scale for delays of `(numerator, denominator)` seconds: the least multiple, 600 or
more, of the least common multiple of the denominators in lowest terms. Each delay is a whole
number of ticks of this scale. A denominator of 0 is not counted. -/
def timeScale (delays : Array (Nat × Nat)) : Nat :=
  let l := delays.foldl (fun l d => Nat.lcm l (max 1 (reduceFrac d.1 d.2).2)) 1
  l * ((600 + l - 1) / l)

/-- The delays in ticks of the time scale `scale`, which must be a multiple of each
denominator in lowest terms. -/
def ticksOf (delays : Array (Nat × Nat)) (scale : Nat) : Array Nat :=
  delays.map fun d =>
    let (n, m) := reduceFrac d.1 d.2
    n * (scale / max 1 m)

/-! ### The writer -/

/-- A video being written. It holds the samples made until now, each in its own array of
exactly its size, with their sizes, key-frame
marks and delays, and the last frame, which the next frame is stored against. -/
structure Writer where
  /-- The width of each frame in pixels. -/
  width : Nat
  /-- The height of each frame in pixels. -/
  height : Nat
  /-- The codec. -/
  codec : Codec
  /-- True if the samples store alpha (32 bits for each pixel). -/
  alpha : Bool
  /-- The settings. -/
  opts : Options
  /-- The RGBA samples of the last frame (Animation codec), empty before the first frame. -/
  last : ByteArray := ByteArray.empty
  /-- The number of frames after the last key frame. -/
  sinceKey : Nat := 0
  /-- The samples. -/
  samples : Array ByteArray := #[]
  /-- The number of bytes of all samples together. -/
  bytes : Nat := 0
  /-- The size of each sample. -/
  sizes : Array Nat := #[]
  /-- True for each sample that is a key frame. -/
  keys : Array Bool := #[]
  /-- The delay of each frame, as `(numerator, denominator)` seconds. -/
  delays : Array (Nat × Nat) := #[]

/-- True if every pixel of the RGBA samples is opaque. -/
def opaqueSamples (d : ByteArray) : Bool := Id.run do
  for i in [0:d.size / 4] do
    if Png.byteAt d (4 * i + 3) != 255 then return false
  return true

/-- RGBA samples in the order alpha, red, green, blue. -/
private def alphaFirst (d : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity d.size
  for i in [0:d.size / 4] do
    out := (((out.push (Png.byteAt d (4 * i + 3))).push (Png.byteAt d (4 * i))).push
      (Png.byteAt d (4 * i + 1))).push (Png.byteAt d (4 * i + 2))
  return out

/-- The RGB samples of RGBA samples. -/
private def dropAlpha (d : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (d.size / 4 * 3)
  for i in [0:d.size / 4] do
    out := ((out.push (Png.byteAt d (4 * i))).push (Png.byteAt d (4 * i + 1))).push
      (Png.byteAt d (4 * i + 2))
  return out

/-- True if the smallest rectangle that contains the changes between two frames of `w × h`
pixels is the whole frame (`Anim.diffRect` gives the whole frame). This is the case exactly when
the first line, the last line, the first column and the last column each have a change. -/
private def fullChange (a b : ByteArray) (w h : Nat) : Bool :=
  let differs := fun (x y : Nat) => QtRle.pixelAt a (y * w + x) != QtRle.pixelAt b (y * w + x)
  !QtRle.sameLine a b w 0 && !QtRle.sameLine a b w (h - 1) &&
    (List.range h).any (differs 0 ·) && (List.range h).any (differs (w - 1) ·)

/-- True if the total size of a file with 32-bit offsets is too large for them: the file then
gets 64-bit chunk offsets and a 64-bit size of `mdat`. -/
def needsWideOffsets (total : Nat) : Bool := total ≥ 2 ^ 32

/-- A writer for frames of `width × height` pixels. The result is `AnimError.invalidInput` if a
side is 0 or more than 65535, or if the codec is `raw` and the width is not a multiple of 8. -/
def Writer.new (width height : Nat) (codec : Codec := .animation) (alpha : Bool := false)
    (opts : Options := {}) : Except AnimError Writer := do
  if width == 0 || height == 0 then throw (.invalidInput "zero width or height")
  if width > 65535 || height > 65535 then throw (.invalidInput "a side exceeds 65535")
  if codec == .raw && width % 8 != 0 then
    throw (.invalidInput "samples with no compression need a width that is a multiple of 8: \
      the decoder of macOS gives no frame at another width")
  return { width, height, codec, alpha, opts }

/-- The writer with one more frame, shown for `delay = (numerator, denominator)` seconds. The
result is `AnimError.invalidInput` in these cases:

* The frame has another size, or its sample count does not match its size and mode.
* The delay is 0 or has the denominator 0.
* The video has no alpha and a pixel of the frame is not opaque.
* The video has `maxFrames` frames already.
-/
def Writer.push (w : Writer) (im : Image) (delay : Nat × Nat) : Except AnimError Writer := do
  let ⟨width, height, codec, alpha, opts, last, sinceKey, samples, bytes, sizes, keys,
    delays⟩ := w
  if sizes.size ≥ maxFrames then throw (.invalidInput s!"more than {maxFrames} frames")
  if im.width != width || im.height != height then
    throw (.invalidInput "a frame differs in size from the video")
  let some cur := im.toRgbaData
    | throw (.invalidInput "a frame's sample count does not match its size and mode")
  if delay.2 == 0 then throw (.invalidInput "a delay has denominator 0")
  if delay.1 == 0 then throw (.invalidInput "a frame has a delay of 0")
  if !alpha && !opaqueSamples cur then
    throw (.invalidInput "a frame has a pixel that is not opaque, and the video has no alpha")
  let (sample, key) ← match codec with
    | .png =>
      let raw : Png.RawImage :=
        if alpha then { width, height, mode := .rgba, data := cur }
        else { width, height, mode := .rgb, data := dropAlpha cur }
      match Png.encode raw {} opts.pngLevel with
      | .ok b => pure (b, true)
      | .error e => throw (.invalidInput s!"{e}")
    | .raw => pure (alphaFirst cur, true)
    | .animation =>
      let key := last.isEmpty || sinceKey + 1 ≥ opts.keyInterval ||
        fullChange last cur width height
      pure (QtRle.encodeFrame cur (if key then none else some last) width height alpha, key)
  if sample.size ≥ 2 ^ 31 then throw (.invalidInput "a sample of 2 GiB or more")
  return { width, height, codec, alpha, opts
           last := if codec == .animation then cur else ByteArray.empty
           sinceKey := if key then 0 else sinceKey + 1
           samples := samples.push sample
           bytes := bytes + sample.size
           sizes := sizes.push sample.size
           keys := keys.push key
           delays := delays.push delay }

/-- The sample table `stbl` of a track whose sample description is `entry`, for samples of
`sizes` bytes with the key-frame marks `keys` and durations in ticks, with the first sample at the
offset `first` of the file and the others after it. `stss` is left out when every sample is a key
frame; each chunk is one sample; the offsets have 64 bits (`co64`) when `wideOff`. -/
def sampleTable (entry : ByteArray) (sizes : Array Nat) (keys : Array Bool) (ticks : Array Nat)
    (wideOff : Bool) (first : Nat) : ByteArray := Id.run do
  let mut offsets : Array Nat := Array.emptyWithCapacity sizes.size
  let mut pos := first
  for s in sizes do
    offsets := offsets.push pos
    pos := pos + s
  let mut keyNumbers : Array Nat := #[]
  for h : i in [0:keys.size] do
    if keys[i] then keyNumbers := keyNumbers.push (i + 1)
  let runs := durationRuns ticks
  let stss := if keys.all (·) then ByteArray.empty else fullAtom "stss" 0 (table keyNumbers)
  return atom "stbl" (
    fullAtom "stsd" 0 (be32 1 ++ entry) ++
    fullAtom "stts" 0 (be32 (runs.size / 2) ++ (table runs).extract 4 (4 + 4 * runs.size)) ++
    stss ++
    fullAtom "stsc" 0 (be32 1 ++ be32 1 ++ be32 1 ++ be32 1) ++
    fullAtom "stsz" 0 (be32 0 ++ table sizes) ++
    (if wideOff then fullAtom "co64" 0 (table offsets true) else fullAtom "stco" 0 (table offsets)))

/-- The movie header `mvhd` for the time scale `scale` and a duration of `total` ticks; the next
track number is 2. -/
def movieHeader (scale total : Nat) : ByteArray :=
  fullAtom "mvhd" 0 (be32 0 ++ be32 0 ++ be32 scale ++ be32 total ++ be32 0x10000 ++
    be16 0x100 ++ Png.filledBytes 10 ++ unitMatrix ++ Png.filledBytes 24 ++ be32 2)

/-- The header `tkhd` of track 1 with the flags `flags`, a duration of `total` ticks, and a size
of `width × height`. -/
def trackHeader (flags total width height : Nat) : ByteArray :=
  fullAtom "tkhd" flags (be32 0 ++ be32 0 ++ be32 1 ++ be32 0 ++ be32 total ++
    Png.filledBytes 8 ++ be16 0 ++ be16 0 ++ be16 0 ++ be16 0 ++ unitMatrix ++
    be32 (width <<< 16) ++ be32 (height <<< 16))

/-- The media header `mdhd` for the time scale `scale`, a duration of `total` ticks and the
language code `language`. -/
def mediaHeader (scale total language : Nat) : ByteArray :=
  fullAtom "mdhd" 0 (be32 0 ++ be32 0 ++ be32 scale ++ be32 total ++ be16 language ++ be16 0)

/-- The sample table `stbl` of the writer's samples for durations in ticks, with the first
sample at the offset `first` of the file. -/
def Writer.sampleTable (w : Writer) (ticks : Array Nat) (wideOff : Bool) (first : Nat) :
    ByteArray :=
  Video.sampleTable (sampleEntry w.codec w.alpha w.width w.height) w.sizes w.keys ticks wideOff
    first

/-- The movie atom `moov` for the time scale `scale` and durations in ticks. -/
def Writer.movie (w : Writer) (scale : Nat) (ticks : Array Nat) (wideOff : Bool) (first : Nat) :
    ByteArray :=
  let total := ticks.foldl (· + ·) 0
  let handler := fun (kind sub name : String) =>
    fullAtom "hdlr" 0 (kind.toUTF8 ++ sub.toUTF8 ++ Png.filledBytes 12 ++
      counted name (name.utf8ByteSize + 1))
  let vmhd := fullAtom "vmhd" 1 (be16 (if w.alpha then 0x100 else 0) ++ Png.filledBytes 6)
  let dinf := atom "dinf" (fullAtom "dref" 0 (be32 1 ++ fullAtom "url " 1 ByteArray.empty))
  let minf := atom "minf" (vmhd ++ handler "dhlr" "url " "DataHandler" ++ dinf ++
    w.sampleTable ticks wideOff first)
  let mdia := atom "mdia" (mediaHeader scale total 0x7FFF ++
    handler "mhlr" "vide" "VideoHandler" ++ minf)
  atom "moov" (movieHeader scale total ++
    atom "trak" (trackHeader 0xF total w.width w.height ++ mdia))

/-- The file type atom `ftyp`: the brand `qt  `. -/
private def fileType : ByteArray := atom "ftyp" ("qt  ".toUTF8 ++ be32 0x200 ++ "qt  ".toUTF8)

/-- The time scale of delays and each delay in its ticks. The result is
`AnimError.invalidInput` if there is no delay, or if the delays need a time scale or a duration
of 2 ^ 31 ticks or more. -/
def checkedTicks (delays : Array (Nat × Nat)) : Except AnimError (Nat × Array Nat) := do
  if delays.isEmpty then throw (.invalidInput "no frames")
  let scale := timeScale delays
  let ticks := ticksOf delays scale
  if scale ≥ 2 ^ 31 || ticks.foldl (· + ·) 0 ≥ 2 ^ 31 then
    throw (.invalidInput "the delays need a time scale or a duration of 2^31 ticks or more")
  return (scale, ticks)

/-- A file of the atom `head` (the file type), the movie atom that `movie wide first` gives (with
64-bit offsets when `wide`, the first sample at `first`), and `mdat` with the samples, which
have `bytes` bytes together. The offsets have 64 bits when `wideOpt` or when the file needs them.
The file is put together in one array of exactly its size, and each sample is copied into it one
time. -/
def assemble (head : ByteArray) (movie : Bool → Nat → ByteArray) (samples : Array ByteArray)
    (bytes : Nat) (wideOpt : Bool) : ByteArray := Id.run do
  let wide := wideOpt || needsWideOffsets (head.size + (movie false 0).size + 8 + bytes)
  let mdat := if wide then be32 1 ++ "mdat".toUTF8 ++ be64 (bytes + 16)
    else be32 (bytes + 8) ++ "mdat".toUTF8
  let first := head.size + (movie wide 0).size + mdat.size
  let mut out := ByteArray.emptyWithCapacity (first + bytes)
  out := ((out ++ head) ++ movie wide first) ++ mdat
  for sample in samples do
    out := out ++ sample
  return out

/-- The QuickTime file of the frames that the writer has. The result is
`AnimError.invalidInput` if there is no frame, or if the delays need a time scale or a duration
of 2 ^ 31 ticks or more. The file is put together in one array of exactly its size, and each
sample is copied into it one time. -/
def Writer.finish (w : Writer) : Except AnimError ByteArray := do
  let (scale, ticks) ← checkedTicks w.delays
  return assemble fileType (w.movie scale ticks) w.samples w.bytes w.opts.wideOffsets

end Video

/-- The QuickTime file (`.mov`) of a frame sequence: one video track, each frame stored without
loss by `codec`, at 32 bits for each pixel when `alpha` (and always for `raw`) and at 24 bits if
not, each frame shown for its exact delay. Fails with `AnimError.invalidInput` if `validate`
does, if a delay is 0, if `alpha` is false and a pixel is not opaque, if the codec is `raw` and
the width is not a multiple of 8, or if the delays need a time scale beyond 31 bits. -/
def FrameSeq.toMov (s : FrameSeq) (codec : Video.Codec := .animation) (alpha : Bool := false)
    (opts : Video.Options := {}) : Except Anim.AnimError ByteArray := do
  s.validate
  let mut w ← Video.Writer.new s.width s.height codec alpha opts
  for (im, d) in s.frames.zip s.delays do
    w ← w.push im d
  w.finish

end PILean
