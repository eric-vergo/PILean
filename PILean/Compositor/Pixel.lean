/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Pixels of the compositor

A pixel of the compositor is four 8-bit channels: blue, green, red and alpha, in that order in
memory (BGRA, the order of a macOS `IOSurface` and of a Metal `bgra8Unorm` texture). The color
channels are premultiplied by alpha. The compositor mixes the stored 8-bit values directly, so it
blends in gamma space (the sRGB encoding), as the OpenGL path of IDEiL and most user-interface
renderers do. PILean's `Raster.Canvas` mixes in linear light instead.

A pixel is packed into a `UInt32` with blue in the low byte (`Pixel.pack`), so that one value
carries one pixel between the loops of `PILean.Compositor.Span`.

## Main definitions

* `Pixel`, `Pixel.pack`, `Pixel.blue`, `Pixel.green`, `Pixel.red`, `Pixel.alpha`.
* `div255`: `x / 255` rounded to the nearest integer, without a division.
* `blendChannel` and `Pixel.over`: source over destination, premultiplied.
* `Pixel.scale` (a color times a coverage) and `Pixel.modulate` (a texel times a color).
* `Pixel.ofStraight`: a premultiplied pixel from straight-alpha channels.

The theorems about these definitions are in `PILean.Compositor.Proofs`.
-/

namespace PILean.Compositor

/-- A pixel: blue in bits 0 to 7, green in bits 8 to 15, red in bits 16 to 23 and alpha in
bits 24 to 31. The colors are premultiplied by alpha. -/
abbrev Pixel := UInt32

namespace Pixel

/-- The pixel of four channels. -/
@[inline] def pack (b g r a : UInt8) : Pixel :=
  b.toUInt32 ||| (g.toUInt32 <<< 8) ||| (r.toUInt32 <<< 16) ||| (a.toUInt32 <<< 24)

/-- The blue channel. -/
@[inline] def blue (p : Pixel) : UInt8 := p.toUInt8

/-- The green channel. -/
@[inline] def green (p : Pixel) : UInt8 := (p >>> 8).toUInt8

/-- The red channel. -/
@[inline] def red (p : Pixel) : UInt8 := (p >>> 16).toUInt8

/-- The alpha channel. -/
@[inline] def alpha (p : Pixel) : UInt8 := (p >>> 24).toUInt8

end Pixel

/-- `x / 255` rounded to the nearest integer, for `x ≤ 255 * 255`. It is computed as
`(y + y / 256) / 256` with `y = x + 128`. The test driver checks every such `x` against
`(x + 127) / 255`. -/
@[inline] def div255 (x : UInt32) : UInt32 :=
  let y := x + 128
  (y + (y >>> 8)) >>> 8

/-- One channel of source over destination: `s + d · ia / 255`, where `ia` is 255 minus the
source's alpha. -/
@[inline] def blendChannel (s d : UInt8) (ia : UInt32) : UInt8 :=
  (s.toUInt32 + div255 (d.toUInt32 * ia)).toUInt8

/-- The product of two channels, `a · b / 255` rounded. -/
@[inline] def mulChannel (a b : UInt8) : UInt8 :=
  (div255 (a.toUInt32 * b.toUInt32)).toUInt8

namespace Pixel

/-- The fully transparent pixel. -/
def transparent : Pixel := 0

/-- Source `s` over destination `d` (Porter and Duff), both premultiplied: each channel is
`blendChannel` of the two with `ia = 255 - alpha s`. -/
@[inline] def over (s d : Pixel) : Pixel :=
  let ia := 255 - s.alpha.toUInt32
  pack (blendChannel s.blue d.blue ia) (blendChannel s.green d.green ia)
    (blendChannel s.red d.red ia) (blendChannel s.alpha d.alpha ia)

/-- Every channel of `p` times `k / 255`: a color under a coverage of `k`. -/
@[inline] def scale (p : Pixel) (k : UInt8) : Pixel :=
  pack (mulChannel p.blue k) (mulChannel p.green k) (mulChannel p.red k) (mulChannel p.alpha k)

/-- The channel-wise product of a texel and a color (a tint). -/
@[inline] def modulate (t c : Pixel) : Pixel :=
  pack (mulChannel t.blue c.blue) (mulChannel t.green c.green) (mulChannel t.red c.red)
    (mulChannel t.alpha c.alpha)

/-- The premultiplied pixel of a straight-alpha color. -/
def ofStraight (r g b a : UInt8) : Pixel :=
  pack (mulChannel b a) (mulChannel g a) (mulChannel r a) a

end Pixel

end PILean.Compositor
