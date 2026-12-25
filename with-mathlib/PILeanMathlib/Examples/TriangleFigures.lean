/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Trust.Attr
import PILeanMathlib.Triangle

/-!
# Figures of triangles of Mathlib

Each figure defines a triangle of Mathlib, an `Affine.Triangle` with exact coordinates, and then the
picture of it. `PILeanMathlib.Examples.Triangle` proves that the points and the circles drawn are
those of Mathlib.

## Main definitions

* `scalene`, `centersFigure`: the circumcircle, the incircle and the nine-point circle of a triangle
  with the sides 13, 20 and 21, and its Euler line.
* `equilateral`, `excirclesFigure`: the four circles that touch the lines of the sides of an
  equilateral triangle over `ℚ(√3)`.
* `triangleFigures`: the pictures by the names of their files.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Exact PILean.Picture PILean.Picture.Geo
open scoped PILean.Picture.ExactField

/-- The triangle with the sides 13, 20 and 21. -/
def scalene : Affine.Triangle ℚ (ℚ × ℚ) := .ofPoints (0, 0) (21, 0) (5, 12)

/-- The circumcircle, the incircle and the nine-point circle of a triangle.
The circumcenter `O`, the centroid `G`, the center `N` of the nine-point
circle and the orthocenter `H` are on the Euler line. -/
@[figure] def centersFigure : Picture ℚ where
  title := "The centers and the circles of a triangle"
  elems :=
    let t := scalene.toTri
    [ t.circumcircle.draw,
      t.incircle.draw |>.accent 1,
      t.ninePointCircle.draw |>.accent 0,
      (Line.mk t.orthocenter t.circumcenter).draw (1 / 3) (1 / 3) |>.dashed,
      scalene.draw |>.thick,
      dot t.incenter |>.accent 1 |>.label "$I$" .belowLeft,
      dot t.circumcenter |>.label "$O$" .below,
      dot t.centroid |>.label "$G$" .above,
      dot t.ninePointCenter |>.accent 0 |>.label "$N$" .above,
      dot t.orthocenter |>.label "$H$" .aboveRight,
      dot (scalene.points 0) |>.label "$A$" .left,
      dot (scalene.points 1) |>.label "$B$" .right,
      dot (scalene.points 2) |>.label "$C$" .above ]

/-- An equilateral triangle with the side 6. Its height is in the field `ℚ(√3)`. -/
def equilateral : Affine.Triangle (QSqrt 3) (QSqrt 3 × QSqrt 3) :=
  .ofPoints (0, 0) (6, 0) (3, ⟨0, 3⟩)

/-- The incircle and the three excircles of an equilateral triangle, and the triangle of the
excenters. -/
@[figure] def excirclesFigure : Picture (QSqrt 3) where
  title := "The four circles that touch the lines of a triangle"
  elems :=
    let t := equilateral.toTri
    [ t.incircle.draw |>.tint (.accent 1) |>.accent 1,
      (Line.mk t.a t.b).draw (2 / 3) (2 / 3),
      (Line.mk t.b t.c).draw (2 / 3) (2 / 3),
      (Line.mk t.c t.a).draw (2 / 3) (2 / 3),
      (t.excircle 0).draw |>.accent 0,
      (t.excircle 1).draw |>.accent 0,
      (t.excircle 2).draw |>.accent 0,
      polygon [t.excenter 0, t.excenter 1, t.excenter 2] |>.faint |>.dashed,
      equilateral.draw |>.thick,
      dot t.incenter |>.label "$I$" .above,
      dot (t.excenter 0) |>.label "$I_A$" .right,
      dot (t.excenter 1) |>.label "$I_B$" .left,
      dot (t.excenter 2) |>.label "$I_C$" .below ]

/-- The pictures of triangles, by the names of their files. -/
def triangleFigures : List (String × (Picture.DrawOptions → Picture.Drawing)) :=
  [("triangle-centers", (centersFigure.drawing ·)), ("excircles", (excirclesFigure.drawing ·))]

end PILeanMathlib.Examples
