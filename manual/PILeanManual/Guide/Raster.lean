/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Raster Images, Writers and Readers" =>
%%%
tag := "raster"
%%%

```lean -show
namespace PILeanManual.RasterGuide
```

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
```

```lean
open PILean PILean.Raster
```

# Images
%%%
tag := "raster-image"
%%%

An {name}`PILean.Image` is a mode, a size, and its pixels in a `ByteArray`, row by row. The mode
is `L` (gray), `RGB` or `RGBA` ({name}`PILean.Png.Mode`), with straight alpha as in the `RGBA` of
Pillow. The operations keep the names and the box conventions of Pillow:

* {name}`PILean.Image.new`, {name}`PILean.Image.getpixel` and {name}`PILean.Image.putpixel`
* {name}`PILean.Image.crop`, and {name}`PILean.Image.paste` with a mask
* {name}`PILean.Image.convert`, the flips and the quarter turns
* {name}`PILean.Image.resize`, with the filters nearest, bilinear, box and Lanczos.

```lean (name := imageEx)
def checker : Image :=
  Image.generate .l 8 8 fun x y _ =>
    if (x / 2 + y / 2) % 2 == 0 then 255 else 0

#eval (checker.crop 2 2 6 6).width
#eval (checker.getpixel 0 0, checker.getpixel 2 0)
#eval ((checker.resize 4 4 .box).getpixel 0 0)
#eval checker.flipLeftRight.flipLeftRight.data.toList == checker.data.toList
```

```leanResult imageEx
```

These facts are proved ({api}`PILean.Image.Proofs`):

* the sizes of the results of the operations
* that the operations keep an image well formed. That is, its buffer has
  `width × height × channels` bytes ({name}`PILean.Image.WellFormed`).
* that a flip done two times is the identity ({name}`PILean.Image.flipLeftRight_flipLeftRight`).

`resize` is tested.

# The Rasterizer
%%%
tag := "raster-draw"
%%%

{name}`PILean.Raster.Draw` draws filled and stroked paths into a canvas, as the `ImageDraw` of
Pillow does. It has these operations:

* lines, rectangles and rounded rectangles, ellipses and arcs, and polygons
* each {name}`PILean.Outline`, with the non-zero rule or the even-odd rule
* clipping to rectangles and paths
* groups at an opacity
* solid, linear and radial paints.

This is how the rasterizer calculates. It flattens each path and rounds its coordinates to 1/256
pixel. After that, all arithmetic is integer arithmetic. The coverage of each pixel is the exact
area of the shape inside the pixel, for edges on that grid. The exception is where two edges
cross inside one pixel, which is the usual approximation of the two fill rules.

The canvas holds premultiplied linear light at 16 bits for each channel. It composites source
over destination in that space. At the end, it converts to 8-bit sRGB with straight alpha.

Thus the same outlines give the same coverage on all machines. But the color of a pixel also
depends on these values:

* its paint. The parameter of a gradient at a pixel is calculated in floating point.
* the clips and the compositing
* the outlines, which are calculated in floating point. There, the trigonometric functions of
  the platform (round caps and joins, arcs) can be different in a last bit.

The rasterizer is tested, not proved. It is tested against shapes of known area, and against the
SVG renderer of macOS.

Strokes ({name}`PILean.Raster.Stroke`) have caps, joins, a miter limit and dashes. A Gaussian blur
of a coverage mask ({name}`PILean.Raster.Mask.blur`) and a drop shadow
({name}`PILean.Raster.Draw.dropShadow`) use integer weights. These weights are calculated with
the basic operations only. Thus the blur and the shadow are also the same on all machines.

```lean
open PILean.Raster in
/-- Two cards with drop shadows, a dashed arc and a star filled by the
even-odd rule. -/
def cards : Image := Id.run do
  let mut d := Draw.new 360 200 ⟨244, 245, 248, 255⟩
  for (x, c) in [(30, (⟨0, 114, 178, 255⟩ : Rgba)),
      (190, ⟨213, 94, 0, 255⟩)] do
    let card := Outline.roundedRect x.toFloat 30 140 100 12
    d := d.dropShadow card 0 6 8 ⟨0, 0, 0, 90⟩
    d := d.fill card (.solid ⟨255, 255, 255, 255⟩)
    d := d.fill (Outline.roundedRect x.toFloat 30 140 24 12) (.solid c)
  d := d.stroke (Outline.polyline (Draw.arcPoints 40 140 320 260 200 340))
    { width := 3, dash := #[9, 6] } (.solid ⟨72, 72, 80, 255⟩)
  let star := (List.range 5).toArray.map fun i =>
    let a := 4 * 3.141592653589793 * i.toFloat / 5 - 1.5707963267948966
    (⟨180 + 34 * a.cos, 150 + 34 * a.sin⟩ : Point)
  d := d.fill (Outline.polyline star |>.close)
    (.solid ⟨0, 158, 115, 255⟩) .evenOdd
  return d.toImage
```

```lean -show
/-- The image `cards`. -/
@[figure]
def cardsPicture : PILeanManual.Picture := ⟨cards⟩
```

:::figure PILeanManual.RasterGuide.cardsPicture (alt := "Two white cards with soft shadows on a pale gray background, each with a colored band at the top, blue and orange. Under them are a dashed gray arc and a green five-pointed star filled by the even-odd rule.") (format := "png") (width := "360px")
:::

Plots, graphs, canvas drawings and animation frames go to the rasterizer through their SVG nodes
({name}`PILean.Raster.Svg.rasterize`). Thus the PNG of a figure is drawn from the nodes that its
SVG is written from.

# PNG
%%%
tag := "raster-png"
%%%

{name}`PILean.Image.writePng` writes gray, RGB and RGBA images with these parts:

* the five row filters
* DEFLATE: stored, or fixed or dynamic Huffman codes, with LZ77 matching
* the chunks `sRGB`, `gAMA`, `pHYs`, `tEXt` and `iTXt` ({name}`PILean.Png.Metadata`).

It is proved that the CRC-32 and Adler-32 code is equal to its definition
({name}`PILean.Png.crc32_eq_crc32Bits`, {name}`PILean.Png.adler32_eq_adlerSpec`). Three facts of
the zlib framing are also proved. The codec itself is tested, against the `zlib` of Python and
the `sips` of macOS.

```lean (name := pngEx)
#eval match checker.writePng { pixelsPerMetre := Png.Metadata.dpi 144 } with
  | .ok b => match Image.readPng b with
    | .ok back =>
      let same := back.data.toList == checker.data.toList
      s!"{b.size} bytes; read back equal: {same}"
    | .error e => e.toString
  | .error e => e.toString
```

```leanResult pngEx
```

# Reading Untrusted Files
%%%
tag := "raster-read"
%%%

The readers take bytes from all sources, so they treat the bytes as hostile. They check each
length. They cap the size of the output before they allocate anything. A damaged file gives an
error value, not a crash. The caps are fields of the `Limits` of the readers, with these
defaults:

:::table +header
*
  * Reader
  * Cap
  * Default
*
  * PNG ({name}`PILean.Png.decode`, {name}`PILean.Image.readPng`)
  * `width × height` ({name}`PILean.Png.Limits.maxPixels`)
  * 2^26 pixels
*
  * PNG
  * decompressed image data plus decoded samples ({name}`PILean.Png.Limits.maxBytes`)
  * 2^29 bytes (512 MiB)
*
  * PNG
  * text entries, all chunks together: their strings and 128 bytes for each
    ({name}`PILean.Png.Limits.maxTextBytes`)
  * 2^22 bytes
*
  * APNG, GIF ({name}`PILean.Anim.readApng`, {name}`PILean.Anim.readGif`)
  * canvas `width × height` ({name}`PILean.Anim.Limits.maxPixels`)
  * 2^24 pixels
*
  * APNG, GIF
  * number of frames ({name}`PILean.Anim.Limits.maxFrames`)
  * 65535
*
  * APNG, GIF
  * all composed frames together, and any decompressed data ({name}`PILean.Anim.Limits.maxBytes`)
  * 2^28 bytes
*
  * source records ({name}`PILean.Trust.Source.read?`)
  * input ({name}`PILean.Trust.maxInput`), each value ({name}`PILean.Trust.maxField`)
  * 64 MiB, 4096 bytes
*
  * DOT ({name}`PILean.Graph.Dot.parse`)
  * bytes, items, nesting, attributes, string length ({name}`PILean.Graph.Dot.Limits`)
  * 16 MiB, 200000, 64, 128, 65536
:::

The defaults are the values in the code, printed here when the manual was built:

```lean (name := limitsEx)
#eval ((({} : Png.Limits).maxPixels, ({} : Png.Limits).maxBytes,
  ({} : Png.Limits).maxTextBytes))
#eval ((({} : Anim.Limits).maxPixels, ({} : Anim.Limits).maxFrames,
  ({} : Anim.Limits).maxBytes))
#eval (Trust.maxInput, Trust.maxField)
```

```leanResult limitsEx
```

With the default limits, the reader of a PNG of `n` bytes holds only these data:

* the input
* its image data, `n` bytes or less
* the data of one other chunk at a time, with the strings decoded from it. `PLTE` and `tRNS` are
  kept.
* the text entries. Their strings, with 128 bytes for each entry, come to `Limits.maxTextBytes`
  or less. An entry over the budget is removed and counted in `Decoded.textDropped`.
* two buffers whose sizes together are `Limits.maxBytes` or less. The reader allocates them only
  after it checks the header against the caps.

Its work is linear in those sizes. The size of the buffer for the decompressed image data comes
from the header. Before that, a check makes sure that the compressed data is long enough for that
size at the greatest ratio of DEFLATE. Inflation stops with an error at the end of the buffer.

A zlib stream decoded without an expected size (`zlibDecompress` without `expected`) is measured
first. Thus a stream that expands past the cap is refused, and its output is not made. GIF and
APNG hold the composed frames (`Limits.maxBytes` or less, checked before each frame is decoded).
They also hold a constant number of buffers of the size of a frame.

These limits apply to the buffers that the readers allocate, not to the memory of the whole
process. `lake test` runs the readers on hostile inputs in child processes, and checks their
memory and CPU time.

```lean (name := hostileEx)
#eval match Image.readPng
    (ByteArray.mk #[137, 80, 78, 71, 13, 10, 26, 10, 0, 0]) with
  | .ok _ => "read"
  | .error e => e.toString
#eval match Anim.readGif "GIF89a".toUTF8 with
  | .ok _ => "read"
  | .error e => e.toString
```

```leanResult hostileEx
```

## Animated PNG and GIF
%%%
tag := "raster-anim-read"
%%%

{name}`PILean.Anim.readApng` and {name}`PILean.Anim.readGif` read an animation back as a
{name}`PILean.FrameSeq` of composed RGBA frames. The APNG reader reads all color types,
`dispose_op` and `blend_op`. The GIF reader reads global and local tables, interlacing, disposal
0 to 3, and transparency.

What PILean writes reads back exactly, and a GIF reads back exactly if it has 256 colors or fewer.
The tests also decode the files with their own decoder, written in Python, and open them with
the `sips` of macOS. Mutated or truncated files are rejected cleanly.

```lean (name := animReadEx)
def flash : FrameSeq :=
  { width := 2, height := 2, delays := #[(1, 10), (1, 10)], loops := 0,
    frames := #[Image.new .rgba 2 2 ⟨255, 0, 0, 255⟩,
      Image.new .rgba 2 2 ⟨0, 0, 255, 255⟩] }

#eval (flash.toApng.toOption.bind fun b =>
  (Anim.readApng b).toOption).map fun s =>
    (s.frames.size, s.delays, s.frames.map (·.getpixel 0 0))
#eval (flash.toGif.toOption.bind fun b =>
  (Anim.readGif b).toOption).map fun s => (s.frames.size, s.delays)
```

```leanResult animReadEx
```
