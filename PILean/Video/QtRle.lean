/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Frames

/-!
# The Animation codec: the encoder

`Video.QtRle.encodeFrame` writes one sample of QuickTime's Animation codec (`rle `) at 24 bits
(red, green, blue) or 32 bits (alpha, red, green, blue) for each pixel. The codec is lossless: a
sample holds run-length codes of the pixels, and a frame that is stored as a difference skips the
pixels that the frame before it has already.

## Main definitions

* `Video.QtRle.encodeFrame`: the sample of a frame, as a key frame or against the frame before.
* `Video.QtRle.encodeLine`: the codes of one line.
* `Video.QtRle.changedLines`: the first and the last line at which two frames differ.

## The sample format

A sample is a 32-bit size (of the whole sample), a 16-bit header, the lines, and a zero byte.

* The header is 0 when the sample holds every line of the frame. The header is 8 when four more
  16-bit fields follow: the first line that the sample holds, zero, the number of lines, zero.
* Each line starts with a skip byte: one more than the number of pixels to leave as they are. Then
  come codes of one signed byte each:
  * A code from 1 to 127 is followed by that many pixels (a literal run).
  * A code from -2 to -127 is followed by one pixel, which is repeated (a run): -2 is two pixels.
  * The code 0 is followed by one more skip byte.
  * The code -1 ends the line. The pixels after the last code stay as they are.
* A skip byte of 0 where a line would start ends the frame.

## Implementation notes

* A key frame has the header 0 and no skip: it does not depend on another frame.
* A difference has the header 8 with the range from the first to the last changed line. A line
  in that range with no change is the skip byte 1 and the end code. A frame with no change at all
  is a range of one such line. Thus each sample has at least one line, and each line ends with
  its end code.
* The codes of a line are chosen from left to right. A pixel that the frame before has already
  starts a skip. Two or more equal pixels are a run of at most 127 pixels. Other pixels go into
  a literal run of at most 127 pixels, which stops before a skip or a run. A skip is at most 254
  pixels for each skip byte.
* The pixels are RGBA samples, as `FrameSeq` holds them. At 24 bits the alpha is not stored, so
  the caller must give opaque frames (`Video.Writer.push` checks this).
* The result is a function of the arguments alone. All indexing is total.

## References

* QuickTime File Format (Apple): the video sample description names the compressor `rle ` and
  its depths. It does not describe the sample data.
* "Apple QuickTime RLE" (MultimediaWiki), a description of the sample data. The encoder is
  written from that description. No code is taken from another encoder.
-/

namespace PILean.Video.QtRle

/-- Pixel `i` of RGBA samples as one number: red in the high byte, alpha in the low byte. A
pixel outside the samples is 0. -/
@[inline] def pixelAt (d : ByteArray) (i : Nat) : UInt32 :=
  let j := 4 * i
  ((Png.byteAt d j).toUInt32 <<< 24) ||| ((Png.byteAt d (j + 1)).toUInt32 <<< 16) |||
    ((Png.byteAt d (j + 2)).toUInt32 <<< 8) ||| (Png.byteAt d (j + 3)).toUInt32

/-- The bytes with one pixel added in the codec's order: alpha first when `alpha`, then red,
green and blue. -/
@[inline] def pushPixel (out : ByteArray) (alpha : Bool) (p : UInt32) : ByteArray :=
  let out := if alpha then out.push p.toUInt8 else out
  ((out.push (p >>> 24).toUInt8).push (p >>> 16).toUInt8).push (p >>> 8).toUInt8

/-- The bytes with skip bytes for `n` pixels added. When `first`, the first skip byte is the one
that starts the line, and it is written even for no pixel. Each other skip byte comes after the
code 0. -/
def pushSkip (out : ByteArray) (n : Nat) (first : Bool) : ByteArray := Id.run do
  let mut out := out
  let mut left := n
  if first then
    out := out.push (min left 254 + 1).toUInt8
    left := left - min left 254
  for _ in [0:n / 254 + 1] do
    if left == 0 then break
    out := (out.push 0).push (min left 254 + 1).toUInt8
    left := left - min left 254
  return out

/-- The bytes with the codes of line `y` added. `cur` is the frame (`w` pixels wide, RGBA). With
a frame `prev` before it, the pixels equal to those of `prev` are skipped. -/
def encodeLine (out cur : ByteArray) (prev : Option ByteArray) (w y : Nat) (alpha : Bool) :
    ByteArray := Id.run do
  let base := y * w
  let same := fun (x : Nat) => match prev with
    | some p => pixelAt p (base + x) == pixelAt cur (base + x)
    | none => false
  let mut out := out
  let mut x := 0
  let mut first := true
  for _ in [0:w] do
    if x ≥ w then break
    let mut skip := 0
    for k in [x:w] do
      if !same k then break
      skip := skip + 1
    if x + skip ≥ w then break
    if first || skip > 0 then
      out := pushSkip out skip first
      first := false
    x := x + skip
    let p := pixelAt cur (base + x)
    let mut run := 1
    for k in [x + 1:min w (x + 127)] do
      if pixelAt cur (base + k) != p then break
      run := run + 1
    if run ≥ 2 then
      out := pushPixel (out.push (256 - run).toUInt8) alpha p
      x := x + run
    else
      let mut n := 1
      for k in [x + 1:min w (x + 127)] do
        if same k then break
        if k + 1 < w && pixelAt cur (base + k) == pixelAt cur (base + k + 1) then break
        n := n + 1
      out := out.push n.toUInt8
      for k in [x:x + n] do
        out := pushPixel out alpha (pixelAt cur (base + k))
      x := x + n
  if first then out := out.push 1
  return out.push 0xFF

/-- True if line `y` is the same in both frames. -/
def sameLine (a b : ByteArray) (w y : Nat) : Bool := Id.run do
  for x in [0:w] do
    if pixelAt a (y * w + x) != pixelAt b (y * w + x) then return false
  return true

/-- The first and the last line at which two frames of `w × h` pixels differ, or none if the
frames are equal. -/
def changedLines (a b : ByteArray) (w h : Nat) : Option (Nat × Nat) := Id.run do
  let mut top := h
  for y in [0:h] do
    if !sameLine a b w y then
      top := y
      break
  if top ≥ h then return none
  let mut bottom := top
  for k in [0:h - top] do
    let y := h - 1 - k
    if !sameLine a b w y then
      bottom := y
      break
  return some (top, bottom)

/-- Two bytes, most significant first. -/
def be16 (n : Nat) : ByteArray :=
  ((ByteArray.emptyWithCapacity 2).push (n >>> 8).toUInt8).push n.toUInt8

/-- The sample of the frame `cur` (`w × h` pixels, RGBA samples), at 32 bits for each pixel when
`alpha` and at 24 bits if not. Without `prev` the sample is a key frame. With `prev`, the frame
before, the sample holds only the lines from the first to the last changed line, and it skips
the pixels that did not change. -/
def encodeFrame (cur : ByteArray) (prev : Option ByteArray) (w h : Nat) (alpha : Bool) :
    ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 64
  out := out ++ Png.be32 0
  let mut range := (0, h)
  match prev with
  | none => out := out ++ be16 0
  | some p =>
    range := match changedLines p cur w h with
      | some (top, bottom) => (top, bottom + 1 - top)
      | none => (0, min h 1)
    out := out ++ be16 8 ++ be16 range.1 ++ be16 0 ++ be16 range.2 ++ be16 0
  for y in [range.1:range.1 + range.2] do
    out := encodeLine out cur prev w y alpha
  out := out.push 0
  let n := out.size
  out := Png.setByte out 0 (n >>> 24).toUInt8
  out := Png.setByte out 1 (n >>> 16).toUInt8
  out := Png.setByte out 2 (n >>> 8).toUInt8
  return Png.setByte out 3 n.toUInt8

end PILean.Video.QtRle
