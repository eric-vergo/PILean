/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "The Hyperbolic Plane" =>
%%%
tag := "hyperbolic-plane"
%%%

```lean -show
namespace HyperbolicGuide
```

The library `PILean.Hyperbolic` draws the hyperbolic plane in two models: the upper half-plane and
the disk. A geodesic, a polygon and a circle of the hyperbolic plane consist of arcs of circles and
of segments. These curves are exact in the field of the picture.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture PILean.Hyperbolic
open PILean.Exact (QSqrt)
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

With the package `pilean-mathlib`, you can draw a fundamental domain of a subgroup of `SL(2, ℤ)`,
and the theorems are about the plane `ℍ` of Mathlib
({ref "mathlib-objects-hyperbolic"}[Drawing Mathlib Objects]).

# The Upper Half-Plane
%%%
tag := "hyperbolic-half-plane"
%%%

* {name}`PILean.Hyperbolic.UHP.segment` is the segment of the geodesic between two points.
* {name}`PILean.Hyperbolic.UHP.line` is the full geodesic through two points. The ends of the
  geodesic on the axis can need a square root. If the field does not hold the root, the picture
  has a problem.
* {name}`PILean.Hyperbolic.UHP.Geodesic.bisector` is the perpendicular bisector of two points.
  {name}`PILean.Hyperbolic.UHP.geodesic` draws it.
* {name}`PILean.Hyperbolic.UHP.circle` is the circle about a point through a different point.
  Its Euclidean center is above the hyperbolic center.
* {name}`PILean.Hyperbolic.UHP.polygon` is a polygon. A vertex can be on the axis. A polygon
  with one more vertex at infinity is {name}`PILean.Hyperbolic.UHP.cusp`.

A picture cannot show the point at infinity. The argument `top` of these functions gives the height
up to which a figure is drawn. If a part of the figure is not below `top`, the function uses a
larger height ({name}`PILean.Hyperbolic.UHP.cutHeight`). Thus the picture always shows all vertices
that are not at infinity. The color of a polygon goes up to this height, but there is no line at
this height, because it is not a side of the polygon.

```lean
/-- Two points of the upper half-plane. -/
def p : QPoint := (0, 1)
def q : QPoint := (4, 4)
```

```lean
/-- Two points of the upper half-plane with the geodesic segment between
them, the perpendicular bisector, the circle about the one through the
other, a geodesic, and an ideal triangle. -/
@[figure]
def halfPlane : Picture Rat where
  title := "The upper half-plane"
  elems :=
    [ UHP.polygon [(7, 0), (9, 0), (13, 0)] |>.tint (.accent 2),
      UHP.line (-3, 4) (0, 5) |>.faint,
      UHP.geodesic (.bisector p q) |>.accent 1,
      UHP.circle p q |>.dashed,
      UHP.segment p q |>.accent 0 |>.thick,
      UHP.axis (-6) 14,
      dot p |>.label "$p$" .left,
      dot q |>.label "$q$" .aboveRight ]
```

:::figure HyperbolicGuide.halfPlane (alt := "The upper half-plane above a horizontal axis. A thick blue arc connects p and q, an orange half circle is their perpendicular bisector, and a dashed circle about p goes through q. A gray half circle is one more geodesic. On the right, a green triangle has its three vertices on the axis.")
:::

{name}`PILean.Hyperbolic.UHP.cosh` is the hyperbolic cosine of the distance. It is a number of
the field, and the distance is not. These theorems are for all points:

* {name}`PILean.Hyperbolic.UHP.Geodesic.contains_through`: the geodesic through two points
  contains them.
* {name}`PILean.Hyperbolic.UHP.Geodesic.contains_bisector`: a point is on the bisector if and
  only if its distances to the two points are equal.
* {name}`PILean.Hyperbolic.UHP.cosh_of_circle`: the points of a circle have one distance to the
  center.
* {name}`PILean.Hyperbolic.UHP.cosh_act`: a map of the group keeps distances.

# The Disk
%%%
tag := "hyperbolic-disk"
%%%

{name}`PILean.Hyperbolic.Disk.segment`, {name}`PILean.Hyperbolic.Disk.line`,
{name}`PILean.Hyperbolic.Disk.polygon` and {name}`PILean.Hyperbolic.Disk.circle` are the same
elements in the disk, and {name}`PILean.Hyperbolic.Disk.boundary` is its circle.
{name}`PILean.Hyperbolic.Disk.toDisk` and {name}`PILean.Hyperbolic.Disk.toUHP` are the maps
between the two models. They keep distances ({name}`PILean.Hyperbolic.Disk.cosh_toDisk`).

{name}`PILean.Hyperbolic.Disk.regular?` gives the vertices of a regular polygon about the
center. The hexagon needs $`\sqrt3`, so the picture is over `QSqrt 3`.

```lean
/-- The two ends of the horizontal diameter. -/
def a : QSqrt 3 × QSqrt 3 := (-1, 0)
def b : QSqrt 3 × QSqrt 3 := (1, 0)

/-- A point above the center. -/
def c : QSqrt 3 × QSqrt 3 := (0, ⟨3 / 10, 0⟩)

/-- The vertices of the ideal hexagon, if the field holds them. -/
def hexagon : Option (List (QSqrt 3 × QSqrt 3)) := Disk.regular? 6 b
```

```lean
/-- The disk with an ideal hexagon, two circles about one point, and the
geodesics from the point to two vertices. -/
@[figure]
def disk : Picture (QSqrt 3) where
  title := "The disk"
  elems :=
    [ given hexagon (fun vs => [Disk.polygon vs |>.tint]),
      Disk.circle c (0, ⟨1 / 2, 0⟩) |>.accent 1,
      Disk.circle c (0, 0) |>.accent 1,
      Disk.segment a c |>.accent 0,
      Disk.segment c b |>.accent 0,
      dot c,
      Disk.boundary ]
```

:::figure HyperbolicGuide.disk (alt := "A disk with a blue hexagon whose six vertices are on the boundary and whose sides are arcs. Two orange circles are about a point above the center, and two blue geodesics go from this point to the left vertex and to the right vertex.")
:::

{name}`PILean.Hyperbolic.Disk.geodesic_orthogonal` states that a geodesic that is not
a diameter meets the boundary at right angles.

# Translates of the Modular Domain
%%%
tag := "hyperbolic-modular"
%%%

The modular domain is the set of the points $`z` with $`|z| \ge 1` and
$`|\operatorname{Re} z| \le 1/2`. Its vertices are $`\pm 1/2 + i\sqrt3/2` and infinity. A matrix
of whole numbers with the determinant 1 maps it to a triangle whose vertices are also exact in
$`\mathbb Q(\sqrt3)`.

* {name}`PILean.Hyperbolic.Modular.S` and {name}`PILean.Hyperbolic.Modular.T` are the two
  generators of the group.
* {name}`PILean.Hyperbolic.Modular.ofWord` gives the matrix of a word, for example `"TS"`.
* {name}`PILean.Hyperbolic.Modular.translates` gives the different matrices of the words up to a
  length.
* {name}`PILean.Hyperbolic.Modular.drawTiling` draws the triangles in the half-plane, and
  {name}`PILean.Hyperbolic.Modular.drawTilingDisk` in the disk. A matrix with a different
  determinant is a problem of the picture.

```lean
/-- The matrices of the words of at most four letters. -/
def tiles : List (Mob Int) := Modular.translates 4
```

```lean
/-- The modular domain and its translates by the words of at most four
letters, up to the height 2. A tile goes up without an end; the view cuts
it. -/
@[figure]
def modular : Picture (QSqrt 3) where
  title := "Translates of the modular domain"
  width := 480
  view := some ((⟨-5 / 2, 0⟩, 0), (⟨5 / 2, 0⟩, 2))
  elems :=
    [ Modular.drawTiling tiles |>.thin,
      Modular.drawTile Modular.I |>.tint (.accent 0),
      UHP.axis ⟨-5 / 2, 0⟩ ⟨5 / 2, 0⟩ ]
```

:::figure HyperbolicGuide.modular (alt := "The upper half-plane with the modular domain in blue and its translates. Vertical lines divide the upper part into equal strips, and arcs divide the lower part into triangles that become smaller near the axis.")
:::

```lean
/-- The matrices of the words of at most five letters. -/
def moreTiles : List (Mob Int) := Modular.translates 5
```

```lean
/-- The modular domain in the disk, with its translates by the words of at
most five letters. -/
@[figure]
def modularDisk : Picture (QSqrt 3) where
  title := "Translates of the modular domain, in the disk"
  elems :=
    [ Modular.drawTilingDisk moreTiles |>.thin,
      Modular.drawTilingDisk [Modular.I] |>.tint (.accent 0),
      Disk.boundary ]
```

:::figure HyperbolicGuide.modularDisk (alt := "The same triangles in the disk. The modular domain is a blue triangle with one vertex on the right side of the boundary, and the triangles become smaller near the boundary.")
:::

```lean
theorem modular_exact :
    (∀ m ∈ tiles, Modular.det m = 1) ∧
      modular.problems = [] ∧ modular.inexact = [] := by
  decide +kernel
```

{name}`PILean.Hyperbolic.Modular.farey` is a side of the Farey tessellation: the geodesic
between two fractions $`a/b` and $`c/d` with $`ad - bc = \pm 1`. Two fractions that are not such
neighbors are a problem of the picture. {name}`PILean.Hyperbolic.Modular.fareySequence` gives the
fractions from 0 to 1 with denominators up to a number, and
{name}`PILean.Hyperbolic.Modular.fareySides` gives all pairs of neighbors.

```lean
/-- The fractions from 0 to 1 with denominators up to 5. -/
def fractions : List Rat := Modular.fareySequence 5

/-- The pairs of neighbors of these fractions. -/
def neighbors : List (Rat × Rat) := Modular.fareySides 5
```

```lean
/-- The fractions between 0 and 1 with denominators up to 5, and the
geodesics between neighbors. -/
@[figure]
def fareySides : Picture Rat where
  title := "The Farey tessellation"
  elems :=
    let ticks := fractions.map fun x =>
      let s := if x.den = 1 then s!"{x.num}" else s!"\\frac{x.num}{x.den}"
      node "" s!"${s}$" |>.pos at(x, 0) .north
    [ scope (neighbors.map fun (x, y) => Modular.farey x y),
      Modular.farey 0 1 |>.accent 0,
      UHP.axis (-1 / 8) (9 / 8) ] ++ ticks
```

:::figure HyperbolicGuide.fareySides (alt := "Half circles above a horizontal axis between fractions from 0 to 1. A large blue half circle connects 0 and 1, and smaller half circles connect neighbors such as 0 and 1/2, 1/3 and 1/2, 2/5 and 1/2.")
:::

```lean -show
end HyperbolicGuide
```
