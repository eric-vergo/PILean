/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Build
import PILean.Picture.Geometry

/-!
# Plane geometry as elements of a picture

The words of plane geometry that the builders of the picture core do not have, for a picture over
any field of numbers `K`: a line and a ray cut at a box, the regions of two disks, a tick across a
line, and a text beside a segment. Each gives an `Elem K`, so every modifier applies to it and it
stands in one picture with the elements of every other kind.

```
[ lineIn ((0, 0), (4, 3)) (1, 0) (2, 1) |>.accent 1 |>.named "l",
  tickAt (2, 1) (1, 0) (2, 1),
  labelBeside "$\\ell$" (1, 0) (2, 1) ]
```

The functions of the same names in `PILean.Plane.Exact` give items of a plane figure
(`Plane.Figure`), whose points become floating-point numbers. The elements here keep the numbers of
the field.

An element that has nothing to draw (a line that does not pass through its box, a lens of two disks
that are apart) is the problem `misused`, with the reason in words. No element is dropped.

## The cut at a box

`Geo.clipParams?` cuts the line `a + t (b - a)` at a box by the method of Liang and Barsky: each
side of the box is an inequality `e t ≤ q`, which bounds `t` on one side, or decides that the line
misses the box when `e` is zero. The start of a ray is one more inequality. The ends that
`Geo.clipLine?` and `Geo.clipRay?` give are in the field: no square root is needed.

## Main definitions

* `Geo.inBox`, `Geo.clipParams?`, `Geo.clipLine?`, `Geo.clipRay?`: the cut at a box.
* `lineIn`, `rayIn`: a line and a ray, cut at a box.
* `lens`, `diskUnion`, `diskDifference`: the regions of two disks, given by centers and radii.
* `tickAt`: a tick across a line at a point.
* `labelBeside`: a text on the left of a segment, at its middle.

-/

namespace PILean.Picture

open Vec

namespace Geo

variable {K : Type} [Scalar K]

/-! ### The cut of a line at a box -/

/-- True if the point `p` is in the closed box with the lower left corner `box.1` and the upper
right corner `box.2`. -/
def inBox (box : (K × K) × (K × K)) (p : K × K) : Bool :=
  !klt p.1 box.1.1 && !klt box.2.1 p.1 && !klt p.2 box.1.2 && !klt box.2.2 p.2

/-- The bounds of the numbers `t` between `lo` and `hi` (`none` for no bound) that have `e t ≤ q`
for each pair `(e, q)` of the list. `none` when a pair has no such `t` at all (`e` is zero and `q`
is negative). A lower bound can be above the upper bound: then no number has all the
inequalities. -/
def clipBounds? : List (K × K) → Option K → Option K → Option (Option K × Option K)
  | [], lo, hi => some (lo, hi)
  | (e, q) :: rest, lo, hi =>
    if Scalar.isZero e then if Scalar.pos (-q) then none else clipBounds? rest lo hi
    else
      let t := q / e
      if Scalar.pos e then
        clipBounds? rest lo (some (match hi with | some s => if klt s t then s else t | none => t))
      else
        clipBounds? rest (some (match lo with | some s => if klt t s then s else t | none => t)) hi

/-- The inequalities `e t ≤ q` that the point `a + t (b - a)` is in the box: its left, right,
lower and upper side. -/
def boxSides (box : (K × K) × (K × K)) (a b : K × K) : List (K × K) :=
  let d := vsub b a
  [(-d.1, a.1 - box.1.1), (d.1, box.2.1 - a.1), (-d.2, a.2 - box.1.2), (d.2, box.2.2 - a.2)]

/-- The parameters `s < t` of the ends of the part in the box `box` of the line `a + t (b - a)`, or
of the ray from `a` through `b` when `ray`. `none` when that part has no length: the line misses
the box or only touches a corner of it, or `a` and `b` are one point. -/
def clipParams? (box : (K × K) × (K × K)) (a b : K × K) (ray : Bool := false) :
    Option (K × K) :=
  let sides := boxSides box a b
  match clipBounds? (if ray then (-one, zero) :: sides else sides) none none with
  | some (some s, some t) => if klt s t then some (s, t) else none
  | _ => none

/-- The ends of the part in the box `box` of the line through `a` and `b`, in the direction from
`a` to `b`; `none` when that part has no length (`clipParams?`). -/
def clipLine? (box : (K × K) × (K × K)) (a b : K × K) : Option ((K × K) × (K × K)) :=
  (clipParams? box a b).map fun (s, t) => (between a b s, between a b t)

/-- The ends of the part in the box `box` of the ray from `a` through `b`, in the direction of the
ray; `none` when that part has no length (`clipParams?`). -/
def clipRay? (box : (K × K) × (K × K)) (a b : K × K) : Option ((K × K) × (K × K)) :=
  (clipParams? box a b true).map fun (s, t) => (between a b s, between a b t)

/-! ### The side of a line -/

/-- The side of the page to which the left of the direction `v` points: of the two sides of a
slanted direction, the corner between them. For a box attached by the corner or the side
opposite to it (`Side.anchors`), the attached point is the nearest one to the line. -/
def leftSide (v : K × K) : Side :=
  if Scalar.pos v.1 then
    if Scalar.pos v.2 then .aboveLeft else if Scalar.isZero v.2 then .above else .aboveRight
  else if Scalar.isZero v.1 then
    if Scalar.pos v.2 then .left else if Scalar.isZero v.2 then .center else .right
  else if Scalar.pos v.2 then .belowLeft else if Scalar.isZero v.2 then .below else .belowRight

/-! ### Disks -/

/-- True if the disks about `c₁` and `c₂` with the radii `r₁` and `r₂` have no inner point in
common: `|c₁ c₂| ≥ r₁ + r₂`. The radii are positive. -/
def disksApart (c₁ c₂ : K × K) (r₁ r₂ : K) : Bool :=
  !klt (radiusSq c₁ c₂) ((r₁ + r₂) * (r₁ + r₂))

/-- True if the disk about `c₁` with the radius `r₁` is in the disk about `c₂` with the radius
`r₂`: `r₁ ≤ r₂` and `|c₁ c₂| ≤ r₂ - r₁`. The radii are positive. -/
def diskWithin (c₁ c₂ : K × K) (r₁ r₂ : K) : Bool :=
  !klt r₂ r₁ && !klt ((r₂ - r₁) * (r₂ - r₁)) (radiusSq c₁ c₂)

end Geo

/-! ### Lines and rays -/

section Builders

variable {K : Type} [Scalar K]

/-- The segment between the ends of a cut, or, without a cut, the segment from `a` to `b` marked
`misused` for the reason `why`. -/
def Impl.cutElem (why : String) (a b : K × K) : Option ((K × K) × (K × K)) → Elem K
  | some (p, q) => segment (.pt p) (.pt q)
  | none => .leaf (.misused why (.path "" (.segment (.pt a) (.pt b))))

/-- The line through `a` and `b`, cut at the box with the lower left corner `box.1` and the upper
right corner `box.2` (`Geo.clipLine?`): a segment in the direction from `a` to `b`, whose ends are
in the field. A line that does not pass through the box is the problem `misused`. -/
def lineIn (box : (K × K) × (K × K)) (a b : K × K) : Elem K :=
  Impl.cutElem (Leaf.fault "the line does not pass through its box") a b (Geo.clipLine? box a b)

/-- The ray from `a` through `b`, cut at the box with the lower left corner `box.1` and the upper
right corner `box.2` (`Geo.clipRay?`): a segment in the direction of the ray, whose ends are in the
field. A ray that does not pass through the box is the problem `misused`. -/
def rayIn (box : (K × K) × (K × K)) (a b : K × K) : Elem K :=
  Impl.cutElem (Leaf.fault "the ray does not pass through its box") a b (Geo.clipRay? box a b)

/-! ### The regions of two disks -/

/-- The region `op` of the disk about `c₁` with the radius `r₁` and the disk about `c₂` with the
radius `r₂`, its outline in the ink `i` and its inside in the tint of `i`. A radius that is not
positive, and a region without a point inside (`empty`), are the problem `misused`. -/
def Impl.disksElem (op : BoolOp) (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink) (empty : Bool) : Elem K :=
  let l : Leaf K := .path "" (.op op (.disk (.pt c₁) r₁) (.disk (.pt c₂) r₂))
    { stroke := some i, fill := some (.flat i) }
  .leaf (if !Scalar.pos r₁ || !Scalar.pos r₂ then .misused (Leaf.fault "a radius is not positive") l
    else if empty then .misused (Leaf.fault "the region of the disks is empty") l else l)

/-- The intersection of the disk about `c₁` with the radius `r₁` and the disk about `c₂` with the
radius `r₂`: a lens when the circles cross. Its outline is in the ink `i`, and its inside in the
tint of `i`. The mark states the two disks and the operation.

Two disks that are apart, or only touch, are the problem `misused`. For two circles through given
points, the path is `Path.circle c₁ p₁ ∩ Path.circle c₂ p₂`. Like every filled mark that is not a
polygon, a lens can be the figure of a trusted standing only before the marks that it can cover:
put it first, or on the layer `background`. -/
def lens (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink := .ink) : Elem K :=
  Impl.disksElem .inter c₁ c₂ r₁ r₂ i (Geo.disksApart c₁ c₂ r₁ r₂)

/-- The union of the disk about `c₁` with the radius `r₁` and the disk about `c₂` with the radius
`r₂`, drawn as `lens`. -/
def diskUnion (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink := .ink) : Elem K :=
  Impl.disksElem .union c₁ c₂ r₁ r₂ i false

/-- The disk about `c₁` with the radius `r₁` without the disk about `c₂` with the radius `r₂`,
drawn as `lens`. A first disk that is in the second one is the problem `misused`. -/
def diskDifference (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink := .ink) : Elem K :=
  Impl.disksElem .diff c₁ c₂ r₁ r₂ i (Geo.diskWithin c₁ c₂ r₁ r₂)

/-! ### Ticks and labels -/

/-- The part of the way from `a` to `b` that the line under a tick has. -/
def Impl.tickBase : Rat := 1 / 1000

/-- A tick at the point `p` across the direction from `a` to `b`, `length` points long whatever the
scale of the picture. The point `p` can be on the segment from `a` to `b`, or on a curve whose
direction there is from `a` to `b`.

The mark is a path that starts at `p` and goes a thousandth of the way from `a` to `b`, with a
stroke across it at its start (`Marking.tick`). So its first location is `p`, and the renderer
takes the direction of the stroke from exact points: the tick turns with its scope. The path itself
lies on the line that it marks, and is shorter than the line is wide. A direction between equal
points is the problem `misused`. -/
def tickAt (p a b : K × K) (length : Rat := 7) : Elem K :=
  let q := vadd p (vsmul (Scalar.ofRat Impl.tickBase) (vsub b a))
  let l : Leaf K := .path "" (.segment (.pt p) (.pt q))
    { decoration := some { kind := .markings [(0, .tick length)] } }
  .leaf (if veq a b then .misused (Leaf.fault "the two points of its line are one point") l else l)

/-- The text `s` beside the segment from `a` to `b`, at its middle, on the left of the direction
from `a` to `b`: `labelBeside s b a` is on the other side. The segment is not drawn.

The text is a node. The corner of its box that is nearest to the line (the middle of a side, for a
horizontal or a vertical segment) is `gap` points from the middle of the segment in each direction
of the page that leads away from the line. The box is then clear of the line by `gap` points at the
least, whatever its size. The side is chosen for the direction from `a` to
`b` as it is given, so in a scope that turns, label the segment itself (`Elem.label`). Do the same
in a picture with a view that needs a trusted standing: the kernel does not know the size of the
text, so it does not decide that the center of the node is in the view (`Hide.view`). A segment
between equal points is the problem `misused`. -/
def labelBeside (s : String) (a b : K × K) (gap : Rat := 4) : Elem K :=
  let side := Geo.leftSide (vsub b a)
  let l : Leaf K := .node ""
    (.nudge (.pt (Geo.midpoint a b)) (gap * side.dir.1, gap * side.dir.2)) s side.anchors.2
  .leaf (if veq a b then .misused (Leaf.fault "the two points of its line are one point") l else l)

end Builders

end PILean.Picture
