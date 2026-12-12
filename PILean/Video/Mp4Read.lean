/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILean.Video.MovRead
import PILean.Video.H264.Read
import PILean.Video.H264.Color

/-!
# The MP4 reader

`Video.readMp4` reads the video track of an MP4 file of H.264 (the player copy that
`FrameSeq.toMp4` writes) and decodes each frame with the decoder of `PILean.Video.H264.Read`.
`Video.readMp4Ycc` gives the decoded Y′CbCr samples themselves, and `Video.readMp4Info` the
tables.

## Main definitions

* `Video.Mp4Info`: what the tables of a file say.
* `Video.readMp4Info`: the tables, checked against the file.
* `Video.readMp4Frames`: the decoded Y′CbCr frames, given to a function one at a time.
* `Video.readMp4Ycc`: all decoded Y′CbCr frames, and the decoder's counts.
* `Video.readMp4`: the frames as RGBA images, by the documented inverse conversion
  (`H264.toRgb`) of the range that the stream states, with their exact delays.

## Implementation notes

* The boxes are found as by the QuickTime reader (`PILean.Video.MovRead`, whose functions for
  boxes, tables, durations, offsets and edit lists this reader uses): in any order, with 64-bit
  sizes, `stco` or `co64`, chunks of several samples.
* The sample description must be `avc1` or `avc3` with a decoder configuration `avcC` that has
  one sequence and one picture parameter set; the size of the frames is the cropped size of the
  sequence parameter set. Each sample is NAL units, each after its length (1, 2 or 4 bytes, as
  `avcC` says), and holds exactly one picture.
* The input is untrusted. The limits of `Anim.Limits` apply before anything is allocated: the
  cropped frame has at most `maxPixels` pixels (and the coded frame at most four times as many),
  at most `maxFrames` frames, the coded samples of all frames together at most `maxWork`, and
  one decoded frame (three planes; four bytes a pixel for
  `readMp4`, for all frames together) at most `maxBytes` bytes. A crop of 16 samples or more in
  a dimension is `unsupported`, so the coded picture is less than a macroblock larger than the
  frame. A failure is an `AnimError`.
* The colour conversion is the one that the stream states: the matrix must be ITU-R BT.709 (1)
  or unspecified (2), and the range is `video_full_range_flag`.

## References

* ISO/IEC 14496-12 (ISO base media file format), ISO/IEC 14496-15 (`avc1`, `avcC`), ITU-T
  H.264 (08/2021).

The reader is written from the specifications.
-/

namespace PILean.Video

open PILean.Anim Bytes

/-- What the tables of an MP4 file say about its video track. -/
structure Mp4Info where
  /-- The width of a frame in pixels (the cropped width of the stream). -/
  width : Nat
  /-- The height of a frame in pixels. -/
  height : Nat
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
  /-- The sequence parameter set (a NAL unit). -/
  sps : ByteArray
  /-- The picture parameter set (a NAL unit). -/
  pps : ByteArray
  /-- The number of bytes of the length before each NAL unit. -/
  lengthSize : Nat
  /-- True if the samples have the full range. -/
  fullRange : Bool
deriving Inhabited

/-- The parameter sets and the length size of a decoder configuration `avcC`. -/
def readAvcConfig (b : ByteArray) (a : Atom) : Except AnimError (ByteArray × ByteArray × Nat) := do
  if a.start + 7 > a.stop then throw (.malformed "the avcC box is too small")
  if b[a.start]! != 1 then throw (.unsupported "a decoder configuration of another version")
  let lengthSize := (b[a.start + 4]!.toNat % 4) + 1
  if lengthSize == 3 then throw (.malformed "a NAL unit length of 3 bytes")
  let nSps := b[a.start + 5]!.toNat % 32
  if nSps != 1 then throw (.unsupported "a decoder configuration without exactly one SPS")
  let spsLen := getBe16 b (a.start + 6)
  let spsEnd := a.start + 8 + spsLen
  if spsEnd + 3 > a.stop then throw (.malformed "the SPS does not fit in avcC")
  if b[spsEnd]! != 1 then throw (.unsupported "a decoder configuration without exactly one PPS")
  let ppsLen := getBe16 b (spsEnd + 1)
  if spsEnd + 3 + ppsLen > a.stop then throw (.malformed "the PPS does not fit in avcC")
  return (b.extract (a.start + 8) spsEnd, b.extract (spsEnd + 3) (spsEnd + 3 + ppsLen),
    lengthSize)

/-- The tables of the video track of an MP4 file, checked against the file and the limits: see
the module docstring. The result is an `AnimError` if the file is malformed, truncated, larger
than `lim` permits, or has a feature that the reader does not have. -/
def readMp4Info (bytes : ByteArray) (lim : Limits := defaultLimits) :
    Except AnimError Mp4Info := do
  let top ← atomsIn bytes 0 bytes.size (top := true)
  let moov ← theAtom top "moov"
  let movie ← atomsIn bytes moov.start moov.stop
  let mvhd ← theAtom movie "mvhd"
  if mvhd.start + 20 > mvhd.stop then throw (.malformed "the mvhd box is too small")
  let wideMovie := bytes[mvhd.start]! == 1
  if wideMovie && mvhd.start + 32 > mvhd.stop then throw (.malformed "the mvhd box is too small")
  let mut video : Option Atom := none
  for t in movie.filter (·.kind == typeCode "trak") do
    if video.isNone then
      if (← handlerOf bytes t) == typeCode "vide" then video := some t
  let some trak := video | throw (.malformed "no video track")
  let trakAtoms ← atomsIn bytes trak.start trak.stop
  let mdiaAtom ← theAtom trakAtoms "mdia"
  let mdia ← atomsIn bytes mdiaAtom.start mdiaAtom.stop
  let mdhd ← theAtom mdia "mdhd"
  let wideMedia := bytes[mdhd.start]! == 1
  if mdhd.start + (if wideMedia then 32 else 20) > mdhd.stop then
    throw (.malformed "the mdhd box is too small")
  let timeScale := Png.getBe32 bytes (mdhd.start + (if wideMedia then 20 else 12))
  if timeScale == 0 then throw (.malformed "a time scale of 0")
  let minfAtom ← theAtom mdia "minf"
  let stblAtom ← theAtom (← atomsIn bytes minfAtom.start minfAtom.stop) "stbl"
  let stbl ← atomsIn bytes stblAtom.start stblAtom.stop
  -- The sample description and the decoder configuration.
  let stsd ← theAtom stbl "stsd"
  let (entry, descriptions) ← tableOf bytes stsd "stsd" 0
  if descriptions != 1 then throw (.unsupported "a track without exactly one sample description")
  if entry + 86 > stsd.stop || Png.getBe32 bytes entry < 86 ||
      entry + Png.getBe32 bytes entry > stsd.stop then
    throw (.malformed "the sample description is too small")
  let format := Png.getBe32 bytes (entry + 4)
  if format != typeCode "avc1" && format != typeCode "avc3" then
    let name := Png.latin1String (bytes.extract (entry + 4) (entry + 8))
    throw (.unsupported s!"the codec {name}")
  let children ← atomsIn bytes (entry + 86) (entry + Png.getBe32 bytes entry)
  let (sps, pps, lengthSize) ← readAvcConfig bytes (← theAtom children "avcC")
  if sps.size < 2 then throw (.malformed "an empty sequence parameter set")
  let s ← H264.parseSps (H264.payloadOf sps)
  if s.width * s.height > lim.maxPixels || 3 * s.width * s.height > lim.maxBytes ||
      256 * s.mbw * s.mbh > 4 * lim.maxPixels then
    throw (.tooLarge "frame size")
  if s.matrix != 1 && s.matrix != 2 then
    throw (.unsupported s!"matrix_coefficients {s.matrix}: only ITU-R BT.709")
  if (← optionalAtom stbl "ctts").isSome then throw (.unsupported "composition offsets")
  -- The sizes, durations, key frames and offsets of the samples.
  let stsz ← theAtom stbl "stsz"
  let (sizeTable, count) ← tableOf bytes stsz "stsz" 0 (extra := 4)
  let oneSize := Png.getBe32 bytes (stsz.start + 4)
  if count == 0 then throw (.malformed "no samples")
  if count > lim.maxFrames then throw (.tooLarge "number of frames")
  if 3 * 256 * s.mbw * s.mbh * count > lim.maxWork then throw (.tooLarge "decoding work")
  if oneSize == 0 && sizeTable + 4 * count > stsz.stop then
    throw (.malformed "the table of stsz does not fit in its box")
  let sizes := (Array.range count).map fun i =>
    if oneSize == 0 then Png.getBe32 bytes (sizeTable + 4 * i) else oneSize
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
  let chunks ← match ← optionalAtom stbl "stco", ← optionalAtom stbl "co64" with
    | some a, none => do
      let (at_, n) ← tableOf bytes a "stco" 4
      pure ((Array.range n).map fun i => Png.getBe32 bytes (at_ + 4 * i))
    | none, some a => do
      let (at_, n) ← tableOf bytes a "co64" 8
      pure ((Array.range n).map fun i => getBe64 bytes (at_ + 8 * i))
    | _, _ => throw (.malformed "the chunk offsets must be one stco box or one co64 box")
  if chunks.size > count then throw (.malformed "more chunks than samples")
  let offsets ← readOffsets bytes (← theAtom stbl "stsc") chunks sizes
  let media := top.filter (·.kind == typeCode "mdat")
  for (o, n) in offsets.zip sizes do
    if !media.any fun m => m.start ≤ o && o + n ≤ m.stop then
      throw (.malformed "a sample is outside the media data")
  return { width := s.width, height := s.height, timeScale, durations, sizes, offsets, keys, sps
           pps, lengthSize, fullRange := s.fullRange }

/-- The NAL units of a sample, each after its length of `lengthSize` bytes. -/
def nalUnitsOf (b : ByteArray) (lengthSize : Nat) : Except AnimError (Array ByteArray) := do
  let mut out : Array ByteArray := #[]
  let mut pos := 0
  for _ in [0:b.size + 1] do
    if pos ≥ b.size then break
    if pos + lengthSize > b.size then throw .truncated
    let mut len := 0
    for k in [0:lengthSize] do len := 256 * len + b[pos + k]!.toNat
    if len == 0 then throw (.malformed "a NAL unit of length 0")
    if pos + lengthSize + len > b.size then throw .truncated
    out := out.push (b.extract (pos + lengthSize) (pos + lengthSize + len))
    pos := pos + lengthSize + len
  return out

/-- Reads the video track of an MP4 file one frame at a time: `step` gets the state, the number
of the frame from 0, the decoded Y′CbCr samples of the frame inside the cropping window (the Y′
plane, then Cb, then Cr), and its delay in seconds as a fraction in lowest terms. Only one decoded
frame and the reference picture are in memory besides what `step` keeps. The result is the last
state with the decoder's counts, or an `AnimError`. -/
def readMp4Frames {σ : Type} (bytes : ByteArray) (init : σ)
    (step : σ → Nat → ByteArray → Nat × Nat → Except AnimError σ)
    (lim : Limits := defaultLimits) : Except AnimError (σ × H264.Stats) := do
  let info ← readMp4Info bytes lim
  let mut dec ← H264.Decoder.new info.sps info.pps (4 * lim.maxPixels)
  let mut state := init
  for i in [0:info.sizes.size] do
    let o := info.offsets[i]!
    let mut pic : Option H264.Frame := none
    for nal in ← nalUnitsOf (bytes.extract o (o + info.sizes[i]!)) info.lengthSize do
      let (f, d) ← dec.decode nal
      dec := d
      if let some f := f then
        if pic.isSome then throw (.unsupported "more than one picture in a sample")
        pic := some f
    let some f := pic | throw (.malformed "a sample with no picture")
    state ← step state i (dec.crop f) (reduceFrac (info.durations[i]!) info.timeScale)
  return (state, dec.stats)

/-- The decoded Y′CbCr frames of an MP4 file (each the Y′ plane, then Cb, then Cr, inside the
cropping window), and the decoder's counts of macroblock types and modes. All frames are in
memory, so the limit on bytes applies to them together. -/
def readMp4Ycc (bytes : ByteArray) (lim : Limits := defaultLimits) :
    Except AnimError (Array ByteArray × H264.Stats) := do
  let info ← readMp4Info bytes lim
  if info.sizes.size * (3 * info.width * info.height) > lim.maxBytes then
    throw (.tooLarge "decoded frames")
  readMp4Frames bytes #[] (fun fs _ f _ => pure (fs.push f)) lim

/-- The RGBA samples of decoded Y′CbCr samples of `w × h` pixels (three planes), by the inverse
conversion of `range`; alpha is 255. -/
def rgbaOfYcc (range : H264.Range) (d : ByteArray) (w h : Nat) : ByteArray := Id.run do
  let m := H264.inverseMatrix range
  let n := w * h
  let mut out := ByteArray.emptyWithCapacity (4 * n)
  for i in [0:n] do
    let (r, g, b) := H264.toRgb range m d[i]! d[n + i]! d[2 * n + i]!
    out := (((out.push r).push g).push b).push 255
  return out

/-- Reads the video track of an MP4 file of H.264 and decodes each frame to an RGBA image by the
inverse conversion of the range that the stream states. The delays are the durations of the
samples in seconds, in lowest terms; `loops` is 1. All frames are in memory, so the limit on
bytes applies to the frames together (four bytes a pixel). -/
def readMp4 (bytes : ByteArray) (lim : Limits := defaultLimits) : Except AnimError FrameSeq := do
  let info ← readMp4Info bytes lim
  if info.sizes.size * (4 * info.width * info.height) > lim.maxBytes then
    throw (.tooLarge "decoded frames")
  let range := if info.fullRange then H264.Range.full else .limited
  let ((frames, delays), _) ← readMp4Frames bytes ((#[] : Array Image), (#[] : Array (Nat × Nat)))
    (fun (fs, ds) _ f d =>
      pure (fs.push { mode := .rgba, width := info.width, height := info.height
                      data := rgbaOfYcc range f info.width info.height }, ds.push d)) lim
  return { width := info.width, height := info.height, frames, delays, loops := 1 }

end PILean.Video
