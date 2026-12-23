/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Compositor.Span
import PILean.Raster.Coverage
import PILean.Image.Basic

/-!
# Drawing a display list

The compositor draws a display list of primitives into a `Surface`, a BGRA pixel buffer with
premultiplied alpha. The primitives are those that the drawing interface of a code editor needs:

* `Prim.rect`: a rectangle of one color.
* `Prim.quad`: a rectangle of a texture, a glyph mask or a BGRA image, scaled from a source
  rectangle to a destination rectangle (nearest texel) and multiplied by a color.
* `Prim.sdf`: a rounded box, filled, stroked or as a soft shadow, from its signed distance.
* `Prim.pushClip` and `Prim.popClip`: a stack of clip rectangles. A pushed clip is the
  intersection of its rectangle with the clip below it.

Coordinates are whole device pixels: the caller snaps them before it draws. Every primitive writes
only the pixels of one rectangle: its own rectangle, intersected with the current clip and the
surface. `drawRect` runs a span function for each row of that rectangle, so this rule holds by
construction, and `PILean.Compositor.Proofs` proves it (`draw_outside`).

## Speed

* An opaque rectangle copies a prepared row into each row of its rectangle (`fillSpan`, one
  `memcpy` a row). A transparent one (alpha 0) writes nothing.
* Other primitives composite pixel by pixel (`overSpan`). A transparent source pixel (a texel or
  coverage of 0) is skipped, and an opaque one is written without reading the destination.
  `Pixel.over` gives the same pixels (`over_transparent`, `over_opaque`).
* A rounded box draws an interval of each row whose pixels have one coverage as a rectangle (or
  skips it, inside a stroke). Only the pixels near a corner or a side compute a distance.

The surface must have one reference while a display list is drawn. Otherwise the first write
copies all of it.

## Main definitions

* `Surface`, `Surface.toImage`, `Texture`, `Edge`, `Prim`.
* `IRect.Contains`, `Clips`.
* `draw`: one primitive under a clip. `step` and `run`: a display list.
-/

namespace PILean.Compositor

open PILean.Raster (IRect)

/-- A BGRA pixel buffer with premultiplied alpha: `width * height` pixels of four bytes, row by
row from the top left. -/
structure Surface where
  /-- Width in pixels. -/
  width : Nat
  /-- Height in pixels. -/
  height : Nat
  /-- The pixels, `width * height * 4` bytes. -/
  data : ByteArray

/-- The layout of a texture's texels. -/
inductive Format where
  /-- One byte a texel, a coverage (a glyph mask). -/
  | mask
  /-- Four bytes a texel, BGRA with premultiplied alpha (an image). -/
  | bgra
  deriving BEq, Inhabited, Repr

/-- A texture: a glyph mask or an image. -/
structure Texture where
  /-- Width in texels. -/
  width : Nat
  /-- Height in texels. -/
  height : Nat
  /-- The layout of the texels. -/
  format : Format
  /-- The texels, row by row. -/
  data : ByteArray

/-- How a rounded box is drawn. -/
inductive Edge where
  /-- Filled, with an anti-aliased edge. -/
  | fill
  /-- A stroke of this width in pixels, inside the box's edge. -/
  | stroke (width : Float)
  /-- A shadow whose edge fades over this distance in pixels on each side of the box's edge. -/
  | shadow (blur : Float)
  deriving Inhabited

/-- A primitive of a display list. Colors are premultiplied pixels. -/
inductive Prim where
  /-- The texels of `src` drawn over `dst`, multiplied by `color`. -/
  | quad (tex : Texture) (src dst : IRect) (color : Pixel)
  /-- A rectangle of one color. -/
  | rect (r : IRect) (color : Pixel)
  /-- A rounded box with corner radius `radius`. -/
  | sdf (box : IRect) (radius : Float) (edge : Edge) (color : Pixel)
  /-- Intersects the clip with `r` until the matching `popClip`. -/
  | pushClip (r : IRect)
  /-- Restores the clip that the matching `pushClip` replaced. -/
  | popClip
  deriving Inhabited

/-- The property that the pixel `(x, y)` is inside `r`. -/
def _root_.PILean.Raster.IRect.Contains (r : IRect) (x y : Nat) : Prop :=
  r.x0 ≤ x ∧ x < r.x1 ∧ r.y0 ≤ y ∧ y < r.y1

instance (r : IRect) (x y : Nat) : Decidable (r.Contains x y) := by
  unfold PILean.Raster.IRect.Contains; infer_instance

namespace Surface

/-- A surface filled with one pixel. -/
def new (width height : Nat) (fill : Pixel := Pixel.pack 0 0 0 255) : Surface :=
  { width, height, data := rowOf fill (width * height) }

/-- The rectangle of the whole surface. -/
def bounds (s : Surface) : IRect := ⟨0, 0, s.width, s.height⟩

/-- The pixel at `(x, y)`, transparent outside the surface. -/
def pixel (s : Surface) (x y : Nat) : Pixel :=
  let o := 4 * (y * s.width + x)
  if h : x < s.width ∧ o + 4 ≤ s.data.size then get4 s.data o h.2 else 0

/-- The surface as an `RGBA` image with straight alpha (each color divided by alpha, rounded), for
the PNG writer. -/
def toImage (s : Surface) : Image := Id.run do
  let mut data := ByteArray.emptyWithCapacity (s.width * s.height * 4)
  for y in [0:s.height] do
    for x in [0:s.width] do
      let p := s.pixel x y
      let a := p.alpha.toNat
      let un (c : UInt8) : UInt8 :=
        if a == 0 then 0 else (min 255 ((c.toNat * 255 + a / 2) / a)).toUInt8
      data := data.push (un p.red) |>.push (un p.green) |>.push (un p.blue) |>.push p.alpha
  return { mode := .rgba, width := s.width, height := s.height, data }

end Surface

/-- The rectangle that a primitive writes in, before the clip. For a quad, it is the destination.
For a rect, it is the rectangle. For a rounded box, it is the box, grown by the blur of a
shadow. -/
def Prim.extent : Prim → IRect
  | .quad _ _ dst _ => dst
  | .rect r _ => r
  | .sdf box _ (.shadow blur) _ =>
    let g := blur.ceil.toUInt64.toNat
    ⟨box.x0 - g, box.y0 - g, box.x1 + g, box.y1 + g⟩
  | .sdf box _ _ _ => box
  | .pushClip _ | .popClip => ⟨0, 0, 0, 0⟩

/-- Applies `span y o stop` to each row `y` of `k`, in a surface `w` pixels wide. The bytes
`[o, stop)` are those of the row's pixels inside `k`. -/
@[inline] def drawRect (w : Nat) (k : IRect) (span : Nat → Nat → Nat → ByteArray → ByteArray)
    (buf : ByteArray) : ByteArray :=
  forRows (fun y b => span y (4 * (y * w + k.x0)) (4 * (y * w + k.x1)) b) k.y0 k.y1 buf

/-! ### The span functions of the primitives -/

/-- The span of a rectangle of color `c`: copied from `row` if `c` is opaque, composited if not. -/
@[inline] def rectSpan (c : Pixel) (row : ByteArray) (o stop : Nat) (b : ByteArray) : ByteArray :=
  if c.alpha == 255 then fillSpan row b o (stop - o)
  else overSpan (fun _ => c) b o stop 0

/-- The source coordinate of a quad for the pixel at `x`: the nearest texel. The source interval
`[s0, s1)` is drawn over the destination interval `[d0, d1)`. -/
@[inline] def srcCoord (s0 s1 d0 d1 x : Nat) : Nat :=
  let dw := d1 - d0
  let sw := s1 - s0
  if sw == dw then s0 + (x - d0) else s0 + (x - d0) * sw / dw

/-- The byte at `i` of a texture, 0 outside it. -/
@[inline] def byteAt (tex : Texture) (i : Nat) : UInt8 :=
  if h : i < tex.data.size then tex.data[i] else 0

/-- The texel of a BGRA texture whose first byte is at `o`, transparent outside it. -/
@[inline] def texelAt (tex : Texture) (o : Nat) : Pixel :=
  if h : o + 4 ≤ tex.data.size then get4 tex.data o h else 0

/-- A color under a coverage: `c.scale k`, with 0 for a coverage of 0 without the products
(`scale_zero`). -/
@[inline] def covered (c : Pixel) (k : UInt8) : Pixel := if k == 0 then 0 else c.scale k

/-- The span of a quad, whose first pixel is in column `x0`. An unscaled row reads its texels at
consecutive offsets. -/
@[inline] def quadSpan (tex : Texture) (src dst : IRect) (c : Pixel) (x0 y o stop : Nat)
    (b : ByteArray) : ByteArray :=
  let sy := srcCoord src.y0 src.y1 dst.y0 dst.y1 y
  let base := sy * tex.width + src.x0
  let unscaled := src.x1 - src.x0 == dst.x1 - dst.x0
  match tex.format, unscaled with
  | .mask, true =>
    overSpan (fun x => covered c (byteAt tex (base + x - dst.x0))) b o stop x0
  | .mask, false =>
    overSpan (fun x => covered c (byteAt tex (sy * tex.width +
      srcCoord src.x0 src.x1 dst.x0 dst.x1 x))) b o stop x0
  | .bgra, true =>
    overSpan (fun x => (texelAt tex (4 * (base + x - dst.x0))).modulate c) b o stop x0
  | .bgra, false =>
    overSpan (fun x => (texelAt tex (4 * (sy * tex.width +
      srcCoord src.x0 src.x1 dst.x0 dst.x1 x))).modulate c) b o stop x0

/-- One half. A named constant, so that compiled code reads it instead of converting the literal
`0.5` (`Float.ofScientific`) at every pixel. -/
def oneHalf : Float := 0.5

/-- The signed distance from the point `(px, py)` to a rounded box. The box has the center
`(cx, cy)`, the half width `hw`, the half height `hh` and the corner radius `r`. The distance is
negative inside. -/
@[inline] def roundedBoxDistance (cx cy hw hh r px py : Float) : Float :=
  let qx := (px - cx).abs - hw + r
  let qy := (py - cy).abs - hh + r
  let ox := max qx 0
  let oy := max qy 0
  Float.sqrt (ox * ox + oy * oy) + min (max qx qy) 0 - r

/-- The coverage, 0 to 255, of a pixel whose center is at distance `d` from a rounded box's edge.
A shadow fades over at least half a pixel on each side. -/
@[inline] def edgeCoverage (edge : Edge) (d : Float) : UInt8 :=
  let t : Float := match edge with
    | .fill => oneHalf - d
    | .stroke w => oneHalf - ((d + w / 2).abs - w / 2)
    | .shadow blur =>
      let b := max blur oneHalf
      let u := max 0 (min 1 ((b - d) / (2 * b)))
      u * u * (3 - 2 * u)
  (max 0 (min 1 t) * 255 + oneHalf).toUInt8

/-- The depth `T` inside the edge from which the coverage of an edge no longer changes, and that
coverage. A pixel whose center is at a distance `d ≤ -T` has that coverage,
`edgeCoverage edge d`. -/
@[inline] def Edge.inner : Edge → Float × UInt8
  | .fill => (oneHalf, 255)
  | .stroke w => (w + oneHalf, 0)
  | .shadow blur => (max blur oneHalf, 255)

/-- A float as a natural number: rounded toward zero, 0 if negative. -/
@[inline] def natOfFloat (f : Float) : Nat := f.toUInt64.toNat

/-- A rounded box as floating-point numbers: its center, half width, half height and corner
radius (at most the half width and the half height). -/
structure BoxGeom where
  /-- The center's column. -/
  cx : Float
  /-- The center's row. -/
  cy : Float
  /-- Half the width. -/
  hw : Float
  /-- Half the height. -/
  hh : Float
  /-- The corner radius. -/
  r : Float

/-- The geometry of a rounded box. -/
def BoxGeom.of (box : IRect) (radius : Float) : BoxGeom :=
  let hw := (box.x1 - box.x0).toFloat / 2
  let hh := (box.y1 - box.y0).toFloat / 2
  { cx := box.x0.toFloat + hw, cy := box.y0.toFloat + hh, hw, hh,
    r := max 0 (min radius (min hw hh)) }

/-- The source pixel of a rounded box at column `x` of the row whose center is at `py`. -/
@[inline] def sdfPixel (g : BoxGeom) (edge : Edge) (c : Pixel) (py : Float) (x : Nat) : Pixel :=
  covered c <|
    edgeCoverage edge (roundedBoxDistance g.cx g.cy g.hw g.hh g.r (x.toFloat + oneHalf) py)

/-- The interval of row `y` whose pixels all have one coverage, and that coverage. The interval
is given as byte offsets `(a, b)` from the run's start `o`, whose pixel is in column `x0`. It is
the wider of two intervals:

* The pixels deep inside the edge, at depth `Edge.inner`. Their coverage is that of `Edge.inner`.
* The pixels between the corners, `|x + 1/2 - cx| ≤ hw - max r (hh - dy)`. Their distance to the
  edge is the vertical distance of the row, `dy - hh`. -/
def sdfInterval (g : BoxGeom) (edge : Edge) (x0 y o stop : Nat) : Nat × Nat × UInt8 :=
  let (t, kIn) := edge.inner
  let dy := (y.toFloat + oneHalf - g.cy).abs
  let deep :=
    if dy ≤ g.hh - max t g.r then g.hw - t else if dy ≤ g.hh - t then g.hw - max t g.r else -1
  let middle := g.hw - max g.r (g.hh - dy)
  let (half, k) := if deep ≥ middle then (deep, kIn) else (middle, edgeCoverage edge (dy - g.hh))
  -- The interval is the columns `x` with `|x + 1/2 - cx| ≤ half`.
  if half < 0 then (stop, stop, 0)
  else
    (o + 4 * (natOfFloat (g.cx - half - oneHalf).ceil - x0),
      o + 4 * (natOfFloat (g.cx + half - oneHalf).floor + 1 - x0), k)

/-- Draws the pixels `[p, q)` of the color `c` under the coverage `k`. A full coverage copies
them from `row`, a row of `c`. A coverage of 0 skips them. Any other coverage composites them. -/
@[inline] def midSpan (c : Pixel) (row : ByteArray) (k : UInt8) (p q : Nat) (b : ByteArray) :
    ByteArray :=
  if k == 255 then rectSpan c row p q b
  else if k == 0 then b
  else overSpan (fun _ => c.scale k) b p q 0

/-- The span of a rounded box, whose first pixel is in column `x0`. The pixels of the interval of
`sdfInterval` are drawn as a rectangle, and only the pixels on either side of it compute a
distance. -/
@[inline] def sdfSpan (g : BoxGeom) (edge : Edge) (c : Pixel) (row : ByteArray)
    (x0 y o stop : Nat) (b : ByteArray) : ByteArray :=
  let py := y.toFloat + oneHalf
  let iv := sdfInterval g edge x0 y o stop
  splitSpan (fun p q b => overSpan (sdfPixel g edge c py) b p q (x0 + (p - o) / 4))
    (midSpan c row iv.2.2) (fun p q b => overSpan (sdfPixel g edge c py) b p q (x0 + (p - o) / 4))
    o stop iv.1 iv.2.1 b

/-! ### Drawing -/

/-- One primitive drawn under the clip `clip`. It writes only inside the intersection of its
extent, the clip and the surface. `pushClip` and `popClip` draw nothing. -/
def draw (clip : IRect) (s : Surface) (p : Prim) : Surface :=
  let k := (p.extent.inter clip).inter s.bounds
  match s, p with
  | ⟨w, h, data⟩, .rect _ c =>
    if c.alpha == 0 then ⟨w, h, data⟩ else
    let row := if c.alpha == 255 then rowOf c (k.x1 - k.x0) else ByteArray.empty
    ⟨w, h, drawRect w k (fun _ => rectSpan c row) data⟩
  | ⟨w, h, data⟩, .quad tex src dst c =>
    ⟨w, h, drawRect w k (quadSpan tex src dst c k.x0) data⟩
  | ⟨w, h, data⟩, .sdf box radius edge c =>
    let row := if c.alpha == 255 then rowOf c (k.x1 - k.x0) else ByteArray.empty
    ⟨w, h, drawRect w k (sdfSpan (BoxGeom.of box radius) edge c row k.x0) data⟩
  | s, .pushClip _ => s
  | s, .popClip => s

/-- A stack of clip rectangles over a base rectangle (the surface). The current clip is the top
of the stack, or the base when the stack is empty. -/
structure Clips where
  /-- The clip when nothing is pushed. -/
  base : IRect
  /-- The pushed clips, the current one first. -/
  stack : List IRect

namespace Clips

/-- The current clip. -/
def top (c : Clips) : IRect := c.stack.headD c.base

/-- `r` pushed: the new clip is `r` intersected with the current clip. -/
def push (c : Clips) (r : IRect) : Clips := { c with stack := r.inter c.top :: c.stack }

/-- The last pushed clip removed. Nothing changes when none is pushed. -/
def pop (c : Clips) : Clips := { c with stack := c.stack.tail }

end Clips

/-- The clips after one primitive. -/
def Prim.clipStep (c : Clips) : Prim → Clips
  | .pushClip r => c.push r
  | .popClip => c.pop
  | _ => c

/-- One primitive of a display list: drawn under the current clip, or a change of the clips. -/
def step (st : Surface × Clips) (p : Prim) : Surface × Clips :=
  match st with
  | (s, c) => (draw c.top s p, p.clipStep c)

/-- A display list drawn on a surface, starting with `clip` (by default the whole surface) as
the clip. -/
def run (ops : Array Prim) (s : Surface) (clip : IRect := s.bounds) : Surface :=
  (ops.foldl step (s, ⟨clip, []⟩)).1

end PILean.Compositor
