/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Color
import PILean.Png

/-!
# Images

An image in the spirit of Pillow's `Image`: a mode, a size and its pixels. The pixels have 8 bits
per channel, row by row from the top left. Modes are `L` (gray), `RGB` and `RGBA`. The alpha of
`RGBA` is straight, not premultiplied, as in Pillow. Images are values. Every operation returns a
new image.

## Main definitions

* `Image`, `Image.new`, `Image.getpixel`, `Image.putpixel`.
* `Image.ofRaw`, `Image.toRaw`, `Image.writePng`, `Image.readPng`.

## Implementation notes

The samples are a `ByteArray` of `width * height * channels` bytes. `Image.WellFormed` says so, and
every operation keeps it. An operation given a malformed image treats missing samples as 0.
-/

namespace PILean

/-- The pixel layouts: one gray channel, three color channels, or color with alpha. -/
abbrev Mode := Png.Mode

/-- An image: its mode, its size in pixels and its samples, row by row, left to right, the
channels of a pixel together. -/
structure Image where
  /-- The mode. -/
  mode : Mode
  /-- Width in pixels. -/
  width : Nat
  /-- Height in pixels. -/
  height : Nat
  /-- The samples. -/
  data : ByteArray

namespace Image

/-- The property that the samples are as many as the size and mode ask for. -/
def WellFormed (im : Image) : Prop := im.data.size = im.width * im.height * im.mode.channels

/-- The samples of one color in a mode: gray by ITU-R BT.601 luma (Pillow's `L` conversion,
`(299 R + 587 G + 114 B) / 1000`), RGB without alpha, RGBA. -/
def samplesOf (mode : Mode) (c : Rgba) : Array UInt8 :=
  match mode with
  | .l => #[((c.r.toNat * 299 + c.g.toNat * 587 + c.b.toNat * 114 + 500) / 1000).toUInt8]
  | .rgb => #[c.r, c.g, c.b]
  | .rgba => #[c.r, c.g, c.b, c.a]

/-- A new image filled with one color (Pillow's `Image.new`). -/
def new (mode : Mode) (width height : Nat) (fill : Rgba := ⟨0, 0, 0, 255⟩) : Image := Id.run do
  let px := samplesOf mode fill
  let mut data := ByteArray.emptyWithCapacity (width * height * mode.channels)
  for _ in [0:width * height] do
    for b in px do data := data.push b
  return { mode, width, height, data }

/-- The color at `(x, y)` (Pillow's `getpixel`), opaque black outside the image. A gray pixel reads
as that gray, and an RGB pixel reads as opaque. -/
def getpixel (im : Image) (x y : Nat) : Rgba :=
  if x < im.width && y < im.height then
    let n := im.mode.channels
    let i := (y * im.width + x) * n
    let at_ := fun (k : Nat) => if h : i + k < im.data.size then im.data[i + k] else 0
    match im.mode with
    | .l => ⟨at_ 0, at_ 0, at_ 0, 255⟩
    | .rgb => ⟨at_ 0, at_ 1, at_ 2, 255⟩
    | .rgba => ⟨at_ 0, at_ 1, at_ 2, at_ 3⟩
  else ⟨0, 0, 0, 255⟩

/-- The image with the color at `(x, y)` replaced (Pillow's `putpixel`), unchanged outside the
image. -/
def putpixel (im : Image) (x y : Nat) (c : Rgba) : Image := Id.run do
  if !(x < im.width && y < im.height) then return im
  let n := im.mode.channels
  let i := (y * im.width + x) * n
  let px := samplesOf im.mode c
  let mut data := im.data
  for k in [0:n] do
    if i + k < data.size then data := data.set! (i + k) (px[k]?.getD 0)
  return { im with data }

/-- The image as the PNG codec's raw image. -/
def toRaw (im : Image) : Png.RawImage :=
  { width := im.width, height := im.height, mode := im.mode, data := im.data }

/-- An image from the PNG codec's raw image. -/
def ofRaw (r : Png.RawImage) : Image :=
  { mode := r.mode, width := r.width, height := r.height, data := r.data }

/-- The image as PNG bytes (deterministic), with the given metadata. -/
def writePng (im : Image) (md : Png.Metadata := {}) : Except Png.PngError ByteArray :=
  Png.encode im.toRaw md

/-- An image read from PNG bytes, under the reader's caps. -/
def readPng (bytes : ByteArray) (lim : Png.Limits := {}) : Except Png.PngError Image :=
  (fun d => ofRaw d.image) <$> Png.decode bytes lim

end Image

end PILean
