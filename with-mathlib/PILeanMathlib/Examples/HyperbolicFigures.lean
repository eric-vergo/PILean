/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Hyperbolic.UHP
import PILean.Trust.Attr

/-!
# The hyperbolic plane: the figure

The first proposition of Euclid in the upper half-plane: two circles of the same radius, each about
the center of the other, meet at the third vertex of an equilateral triangle. The points have
rational coordinates. This module imports nothing from Mathlib, so the program that draws the figure
does not contain it. `PILeanMathlib.Examples.Hyperbolic` proves what the figure shows, with
Mathlib's metric of the half-plane.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Hyperbolic PILean.Picture

/-- The first vertex of the triangle. -/
def vertexA : Rat × Rat := (0, 1)

/-- The second vertex of the triangle. -/
def vertexB : Rat × Rat := (1, 2)

/-- The third vertex of the triangle. -/
def vertexC : Rat × Rat := (-1, 2)

/-- Euclid's construction of an equilateral triangle, in the hyperbolic plane: the circle about `A`
through `B`, the circle about `B` through `A`, the triangle `A B C`, and the perpendicular bisector
of `A` and `B` (dashed), which goes through `C`. -/
@[figure]
def equilateralFigure : Picture Rat where
  title := "An equilateral triangle in the hyperbolic plane"
  width := 460
  elems := [
    UHP.axis (-7 / 2) (7 / 2),
    UHP.circle vertexA vertexB |>.accent 0,
    UHP.circle vertexB vertexA |>.accent 0,
    UHP.geodesic (.bisector vertexA vertexB) |>.accent 1 |>.dashed,
    UHP.segment vertexA vertexB |>.thick,
    UHP.segment vertexB vertexC |>.thick,
    UHP.segment vertexC vertexA |>.thick,
    dot (.pt vertexA) |>.label "$A$" .below,
    dot (.pt vertexB) |>.label "$B$" .right,
    dot (.pt vertexC) |>.label "$C$" .aboveLeft]

/-- The pictures of this module with the names of their files. -/
def hyperbolicPictures : Array (String × Picture Rat) :=
  #[("hyperbolic-triangle", equilateralFigure)]

end PILeanMathlib.Examples
