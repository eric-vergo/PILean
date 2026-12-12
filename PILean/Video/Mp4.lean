/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILean.Video.Mov
import PILean.Video.H264.Encode

/-!
# The MP4 writer: the player copy

`FrameSeq.toMp4` writes an MP4 file (ISO base media file format) with one video track of
H.264: the *player copy* of a video. The pictures are Y′CbCr 4:4:4 of ITU-R BT.709, coded
without loss by `PILean.Video.H264.Encode`; the conversion from RGB to Y′CbCr
(`PILean.Video.H264.Color`) is the only loss. The *exact archive* is the QuickTime file of
`FrameSeq.toMov`, which keeps every pixel but which the players of Apple's systems do not
decode.

## Main definitions

* `Video.Mp4Options`: the settings of the writer.
* `Video.Mp4Writer`, `Mp4Writer.new`, `Mp4Writer.push`, `Mp4Writer.finish`: the writer that takes
  one frame at a time. It keeps the samples that it has made and the last picture.
* `FrameSeq.toMp4`: the file of a frame sequence (`Animation.toMp4` is in
  `PILean.Video.Animation`).
* `Video.Mp4Writer.maxSide`: the largest width and height.

## The file

The boxes, in order, are:

* `ftyp`: the major brand `isom`, and the brands `isom`, `iso2`, `avc1` and `mp41`.
* `moov`: `mvhd`, and one track `trak` with `tkhd` and `mdia`. `mdia` has `mdhd` (language
  `und`), `hdlr` (`vide`) and `minf` with `vmhd`, `dinf`/`dref`, and the sample table `stbl`
  (`stsd`, `stts`, `stss`, `stsc`, `stsz`, `stco` or `co64`), shared with the QuickTime writer
  (`Video.sampleTable`).
* `mdat`: the samples. Each sample is one NAL unit of one picture with a 4-byte length.

The sample description `avc1` has the decoder configuration `avcC` (the sequence and picture
parameter sets, a length size of 4, and the chroma format and bit depths), `colr` of type `nclx`
(primaries 1, transfer function 13, matrix 1, and the range), and `pasp` 1:1.

## Implementation notes

* `moov` comes before `mdat` ("fast start"): a player can start before it has the whole file.
* Time is as in `FrameSeq.toMov`: the time scale makes each delay a whole number of ticks
  (`Video.timeScale`), and the duration is their exact sum.
* The level of the stream is the least level of H.264 whose limits on the frame size, the
  macroblock rate (at the shortest delay) and the mean bit rate hold (`H264.levelFor`).
* Frames must be opaque: the player copy has no alpha, and the writer does not change pixels.
* `Mp4Writer.finish` refuses a frame rate or a mean bit rate that no level permits.
* A side is at most `Mp4Writer.maxSide` (16880) samples and a picture at most
  `H264.maxFrameMbs` macroblocks: the limits of the largest level.
* Memory: the samples made so far, one reference picture and the picture being coded.

## References

* ISO/IEC 14496-12 (ISO base media file format): the boxes; `colr` of type `nclx`.
* ISO/IEC 14496-15 (carriage of NAL unit structured video): the sample entry `avc1` and
  `AVCDecoderConfigurationRecord`.
* ITU-T H.264 (08/2021).

The writer is written from the specifications.
-/

namespace PILean

namespace Video

open Anim Bytes

/-- The settings of the MP4 writer. -/
structure Mp4Options where
  /-- The largest number of frames from one key frame (an IDR picture) to the next. With 0 or 1,
  each frame is a key frame. -/
  keyInterval : Nat := 60
  /-- The range of the Y′CbCr samples. -/
  range : H264.Range := .full
  /-- The macroblock types and prediction modes that the encoder may choose. -/
  tools : H264.Tools := {}
  /-- True if the offsets and the size of `mdat` have 64 bits also when 32 bits are enough. -/
  wideOffsets : Bool := false
deriving Repr, Inhabited

/-- An MP4 file being written. It holds the samples made until now, with their sizes, key-frame
marks and delays, and the encoder, which holds the last picture. -/
structure Mp4Writer where
  /-- The width of each frame in pixels. -/
  width : Nat
  /-- The height of each frame in pixels. -/
  height : Nat
  /-- The settings. -/
  opts : Mp4Options
  /-- The encoder. -/
  enc : H264.Encoder
  /-- The samples: each is one NAL unit with its length. -/
  samples : Array ByteArray := #[]
  /-- The number of bytes of all samples together. -/
  bytes : Nat := 0
  /-- The size of each sample. -/
  sizes : Array Nat := #[]
  /-- True for each sample that is a key frame. -/
  keys : Array Bool := #[]
  /-- The delay of each frame, as `(numerator, denominator)` seconds. -/
  delays : Array (Nat × Nat) := #[]

/-- The largest width and height: a side of 1055 macroblocks, the most that the largest level of
H.264 permits (`8 * MaxFS ≥ side²`). -/
def Mp4Writer.maxSide : Nat := 16880

/-- A writer for frames of `width × height` pixels. The result is `AnimError.invalidInput` if a
side is 0 or more than `Mp4Writer.maxSide`, or if a picture has more macroblocks than the largest
level of H.264 permits. Smaller sizes are written as well, but Apple's video framework (macOS 26,
as measured) gives no frame when a side is 48 pixels or less; 49 decodes. -/
def Mp4Writer.new (width height : Nat) (opts : Mp4Options := {}) : Except AnimError Mp4Writer := do
  if width == 0 || height == 0 then throw (.invalidInput "zero width or height")
  if width > Mp4Writer.maxSide || height > Mp4Writer.maxSide then
    throw (.invalidInput s!"a side exceeds {Mp4Writer.maxSide}, the most that H.264 permits")
  if (H264.roundUp16 width / 16) * (H264.roundUp16 height / 16) > H264.maxFrameMbs then
    throw (.invalidInput "a frame has more macroblocks than H.264 permits")
  return { width, height, opts
           enc := { width, height
                    opts := { range := opts.range, keyInterval := opts.keyInterval
                              tools := opts.tools } } }

/-- The writer with one more frame, shown for `delay = (numerator, denominator)` seconds. The
result is `AnimError.invalidInput` in these cases:

* The frame has another size, or its sample count does not match its size and mode.
* The delay is 0 or has the denominator 0.
* A pixel of the frame is not opaque.
* The video has `maxFrames` frames already.
-/
def Mp4Writer.push (w : Mp4Writer) (im : Image) (delay : Nat × Nat) :
    Except AnimError Mp4Writer := do
  if w.sizes.size ≥ maxFrames then throw (.invalidInput s!"more than {maxFrames} frames")
  if im.width != w.width || im.height != w.height then
    throw (.invalidInput "a frame differs in size from the video")
  let some cur := im.toRgbaData
    | throw (.invalidInput "a frame's sample count does not match its size and mode")
  if delay.2 == 0 then throw (.invalidInput "a delay has denominator 0")
  if delay.1 == 0 then throw (.invalidInput "a frame has a delay of 0")
  if !opaqueSamples cur then
    throw (.invalidInput "a frame has a pixel that is not opaque; the player copy has no alpha")
  let pic := H264.Picture.ofRgba (H264.forwardMatrix w.opts.range) cur w.width w.height
  let (nal, key, enc) := w.enc.encode pic
  let sample := be32 nal.size ++ nal
  if sample.size ≥ 2 ^ 31 then throw (.invalidInput "a sample of 2 GiB or more")
  return { w with enc, samples := w.samples.push sample, bytes := w.bytes + sample.size
                  sizes := w.sizes.push sample.size, keys := w.keys.push key
                  delays := w.delays.push delay }

/-- What the levels limit, for a duration of `total` ticks of `scale`: the width and height in
macroblocks, the macroblock rate at the shortest delay (frames a second rounded up), and the mean
bit rate over the whole duration. -/
def Mp4Writer.rates (w : Mp4Writer) (scale total : Nat) : Nat × Nat × Nat × Nat :=
  let (mbw, mbh) := (H264.roundUp16 w.width / 16, H264.roundUp16 w.height / 16)
  let rate := w.delays.foldl (fun r d => max r ((d.2 + d.1 - 1) / max d.1 1)) 1
  let bps := (8 * w.bytes * scale + total - 1) / max total 1
  (mbw, mbh, mbw * mbh * rate, bps)

/-- The level of the stream (`H264.levelFor` of `Mp4Writer.rates`). -/
def Mp4Writer.level (w : Mp4Writer) (scale total : Nat) : Nat :=
  let (mbw, mbh, mbps, bps) := w.rates scale total
  H264.levelFor mbw mbh mbps bps

/-- True if some level of H.264 permits the stream (`H264.levelFits` of `Mp4Writer.rates`). -/
def Mp4Writer.fits (w : Mp4Writer) (scale total : Nat) : Bool :=
  let (mbw, mbh, mbps, bps) := w.rates scale total
  H264.levelFits mbw mbh mbps bps

/-- The decoder configuration `avcC` (ISO/IEC 14496-15, 5.3.3.1): version 1, the profile, the
constraint flags and the level of the sequence parameter set, lengths of 4 bytes, one sequence
and one picture parameter set, then chroma format 3 and bit depths of 8. -/
def avcConfig (sps pps : ByteArray) : ByteArray :=
  let one := fun (n : Nat) => ByteArray.empty.push n.toUInt8
  atom "avcC" (one 1 ++ one sps[1]!.toNat ++ one sps[2]!.toNat ++ one sps[3]!.toNat ++ one 0xFF ++
    one 0xE1 ++ be16 sps.size ++ sps ++ one 1 ++ be16 pps.size ++ pps ++
    one (0xFC ||| 3) ++ one 0xF8 ++ one 0xF8 ++ one 0)

/-- The sample entry `avc1` (ISO/IEC 14496-15, 5.4.2.1) for pictures of `width × height` with
the parameter sets `sps` and `pps` (NAL units) of samples of `range`. -/
def avcEntry (width height : Nat) (sps pps : ByteArray) (range : H264.Range) : ByteArray :=
  atom "avc1" (Png.filledBytes 6 ++ be16 1 ++ Png.filledBytes 16 ++ be16 width ++ be16 height ++
    be32 0x480000 ++ be32 0x480000 ++ be32 0 ++ be16 1 ++ counted "PILean H.264" 32 ++
    be16 0x18 ++ be16 0xFFFF ++ avcConfig sps pps ++
    atom "colr" ("nclx".toUTF8 ++ be16 1 ++ be16 13 ++ be16 1 ++
      ByteArray.empty.push (if range == .full then 0x80 else 0)) ++
    atom "pasp" (be32 1 ++ be32 1))

/-- The file type box `ftyp` of an MP4 file. -/
def mp4FileType : ByteArray :=
  atom "ftyp" ("isom".toUTF8 ++ be32 0x200 ++ "isom".toUTF8 ++ "iso2".toUTF8 ++ "avc1".toUTF8 ++
    "mp41".toUTF8)

/-- The movie box `moov` of the writer's samples for the time scale `scale` and durations in
ticks, with 64-bit offsets when `wideOff`, the first sample at `first`. -/
def Mp4Writer.movie (w : Mp4Writer) (entry : ByteArray) (scale : Nat) (ticks : Array Nat)
    (wideOff : Bool) (first : Nat) : ByteArray :=
  let total := ticks.foldl (· + ·) 0
  let hdlr := fullAtom "hdlr" 0 (be32 0 ++ "vide".toUTF8 ++ Png.filledBytes 12 ++
    "VideoHandler".toUTF8 ++ ByteArray.empty.push 0)
  let vmhd := fullAtom "vmhd" 1 (Png.filledBytes 8)
  let dinf := atom "dinf" (fullAtom "dref" 0 (be32 1 ++ fullAtom "url " 1 ByteArray.empty))
  let minf := atom "minf" (vmhd ++ dinf ++ sampleTable entry w.sizes w.keys ticks wideOff first)
  let mdia := atom "mdia" (mediaHeader scale total 0x55C4 ++ hdlr ++ minf)
  atom "moov" (movieHeader scale total ++
    atom "trak" (trackHeader 3 total w.width w.height ++ mdia))

/-- The MP4 file of the frames that the writer has. The result is `AnimError.invalidInput` if
there is no frame, or if the delays need a time scale or a duration of 2 ^ 31 ticks or more. -/
def Mp4Writer.finish (w : Mp4Writer) : Except AnimError ByteArray := do
  let (scale, ticks) ← checkedTicks w.delays
  if !w.fits scale (ticks.foldl (· + ·) 0) then
    throw (.invalidInput "no level of H.264 permits this frame rate or bit rate at this size")
  let level := w.level scale (ticks.foldl (· + ·) 0)
  let sps := H264.nalUnit 3 7 (H264.spsPayload w.width w.height level w.opts.range)
  let pps := H264.nalUnit 3 8 H264.ppsPayload
  let entry := avcEntry w.width w.height sps pps w.opts.range
  return assemble mp4FileType (w.movie entry scale ticks) w.samples w.bytes w.opts.wideOffsets

end Video

/-- The MP4 file (`.mp4`) of a frame sequence, the player copy: one H.264 video track, each
frame converted to Y′CbCr 4:4:4 of ITU-R BT.709 and coded without loss of the Y′CbCr samples,
each frame shown for its exact delay. In RGB, after the documented inverse conversion, each
component is within 1 level of 255 of the source (full range) or 2 (limited range). As measured
(not by the tests): Apple's video framework of macOS 26 decodes these files within 2 levels (full
range) or 3 (limited range), and gives no frame when a side is 48 pixels or less; ffmpeg decodes
them to the exact Y′CbCr samples. Fails with `AnimError.invalidInput` if `validate` does, if a
delay is 0, if a pixel is not opaque, if the size is beyond the limits of H.264, if no level of
H.264 permits the frame rate or bit rate, or if the delays need a time scale beyond 31 bits. -/
def FrameSeq.toMp4 (s : FrameSeq) (opts : Video.Mp4Options := {}) :
    Except Anim.AnimError ByteArray := do
  s.validate
  let mut w ← Video.Mp4Writer.new s.width s.height opts
  for (im, d) in s.frames.zip s.delays do
    w ← w.push im d
  w.finish

end PILean
