/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Frames

/-!
# The Animation codec: the decoder

`Video.QtRle.decodeFrame` applies one sample of QuickTime's Animation codec (`rle `) to the frame
before it and gives the new frame. It reads the depths of 24 bits (red, green, blue) and 32 bits
(alpha, red, green, blue).

## Main definitions

* `Video.QtRle.decodeFrame`: the frame after a sample, from the frame before the sample.

## Implementation notes

* The decoder is written from the description of the format (see `PILean.Video.QtRle` for the
  format). It shares no code with the encoder, and it reads what the encoder never writes: a
  sample with all lines that skips pixels, a run of 128 pixels (the code -128), a frame that ends
  with a skip byte of 0 before its last line, and a sample without the last zero byte.
* The input is untrusted. The sample's own size field gives the end of the data. It must not be
  larger than the sample. Each read is checked against that end, and each write against the end of
  its line. The header must be 0 or 8, and a line range must be inside the frame. A line must end
  with its end code. The length of the sample bounds each loop. A failure is an `AnimError`, never
  a panic.
* The frames are RGBA samples. A pixel written at 24 bits is opaque. A pixel that a sample skips
  keeps the value of the frame before, alpha included.

## References

* "Apple QuickTime RLE" (MultimediaWiki), a description of the sample data. The decoder is
  written from that description.
-/

namespace PILean.Video.QtRle

open PILean.Anim

/-- The 16-bit number at `i`, most significant byte first. -/
def getBe16 (d : ByteArray) (i : Nat) : Nat :=
  (Png.byteAt d i).toNat * 256 + (Png.byteAt d (i + 1)).toNat

/-- The frame with `n` pixels from pixel `i` set to the pixel that the sample stores at `pos`, in
`bpp` bytes: red, green and blue, with alpha before them when `bpp` is 4. -/
def fill (frame : ByteArray) (i n : Nat) (sample : ByteArray) (pos bpp : Nat) : ByteArray :=
  Id.run do
  let off := bpp - 3
  let a := if bpp == 4 then Png.byteAt sample pos else 255
  let r := Png.byteAt sample (pos + off)
  let g := Png.byteAt sample (pos + off + 1)
  let b := Png.byteAt sample (pos + off + 2)
  let mut out := frame
  for k in [0:n] do
    let j := 4 * (i + k)
    out := Png.setByte (Png.setByte (Png.setByte (Png.setByte out j r) (j + 1) g) (j + 2) b)
      (j + 3) a
  return out

/-- The frame of `w × h` pixels (RGBA samples) that a sample gives when it is applied to the
frame `canvas`. `depth` is the pixel depth of the sample description, 24 or 32. The result is an
`AnimError` if the sample is malformed or ends too early, or if the depth is another one. -/
def decodeFrame (canvas : ByteArray) (w h depth : Nat) (sample : ByteArray) :
    Except AnimError ByteArray := do
  if depth != 24 && depth != 32 then
    throw (.unsupported s!"the Animation codec at {depth} bits for each pixel")
  if canvas.size != w * h * 4 then throw (.malformed "the frame before has another size")
  if sample.size < 6 then throw .truncated
  let stop := Png.getBe32 sample 0
  if stop < 6 then throw (.malformed "a sample of the Animation codec states a size below 6")
  if stop > sample.size then throw .truncated
  let header := getBe16 sample 4
  if header != 0 && header != 8 then
    throw (.malformed "a sample of the Animation codec has an unknown header")
  let mut pos := 6
  let mut top := 0
  let mut lines := h
  if header == 8 then
    if stop < 14 then throw .truncated
    top := getBe16 sample 6
    lines := getBe16 sample 10
    pos := 14
    if top + lines > h then throw (.malformed "a line range is outside the frame")
  let bpp := depth / 8
  let mut out := canvas
  for y in [top:top + lines] do
    if pos ≥ stop then throw .truncated
    let start := (Png.byteAt sample pos).toNat
    pos := pos + 1
    if start == 0 then return out
    let mut x := start - 1
    if x > w then throw (.malformed "a skip goes past the end of the line")
    let mut ended := false
    for _ in [0:stop - pos] do
      if pos ≥ stop then break
      let code := (Png.byteAt sample pos).toNat
      pos := pos + 1
      if code == 255 then
        ended := true
        break
      if code == 0 then
        if pos ≥ stop then throw .truncated
        let more := (Png.byteAt sample pos).toNat
        pos := pos + 1
        if more == 0 then throw (.malformed "a skip byte of 0 inside a line")
        x := x + more - 1
        if x > w then throw (.malformed "a skip goes past the end of the line")
      else if code ≥ 128 then
        let n := 256 - code
        if pos + bpp > stop then throw .truncated
        if x + n > w then throw (.malformed "a run goes past the end of the line")
        out := fill out (y * w + x) n sample pos bpp
        pos := pos + bpp
        x := x + n
      else
        if pos + code * bpp > stop then throw .truncated
        if x + code > w then throw (.malformed "a literal run goes past the end of the line")
        for k in [0:code] do
          out := fill out (y * w + x + k) 1 sample (pos + k * bpp) bpp
        pos := pos + code * bpp
        x := x + code
    if !ended then throw .truncated
  return out

end PILean.Video.QtRle
