/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Tactic.Ring
import PILean.Picture
import PILean.Trust.Attr
import PILeanMathlib.NewtonPolygon

/-!
# Figures of the Newton polygon and the Newton polytope

Each figure defines a polynomial of Mathlib, then the list of its coefficients or its terms with the
proof that they are those of the polynomial, and then the picture. `PILeanMathlib.Examples.Newton`
proves what each shows. The definitions of the Newton polygon and the Newton polytope are those of
`PILeanMathlib.NewtonPolygon`; Mathlib has none.

## Main definitions

* `sextic`, `newtonPolygonFigure`: the Newton polygon at 2 of a polynomial in one variable.
* `planeCurve`, `newtonPolytopeFigure`: the Newton polytope of a polynomial in two variables.
* `newtonFigures`: the pictures by the names of their files.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.CompGeom

/-- A polynomial in one variable. -/
noncomputable def sextic : Polynomial ℚ :=
  .C 2 * .X ^ 6 + .C 4 * .X ^ 5 + .X ^ 4 + .C 6 * .X ^ 3 + .C 4 * .X + .C 8

/-- The coefficients of the polynomial. -/
def sexticCoeffs : CoeffList sextic where
  coeffs := [8, 4, 0, 6, 1, 4, 2]
  eq := by
    simp only [sextic, ofCoeffs, map_zero, map_one]
    ring

/-- The Newton polygon at 2: a point for each coefficient that is not zero, and the lower border of
their hull. -/
@[figure] def newtonPolygonFigure : Picture ℚ where
  title := "The Newton polygon of a polynomial at the prime 2"
  elems :=
    [ grid (0, 0) (6, 4) (6, 4) |>.faint,
      sexticCoeffs.drawNewtonPolygon 2 |>.thick,
      arrow at(0, 0) at(7, 0) |>.label "$i$" .below 1,
      arrow at(0, 0) at(0, 5) |>.label "$v_2(a_i)$" .left 1 ]

/-- A polynomial in two variables. -/
noncomputable def planeCurve : MvPolynomial (Fin 2) ℚ :=
  .C 1 + .X 0 ^ 3 + .X 1 ^ 2 + .X 0 * .X 1 + .X 0 ^ 2 * .X 1 ^ 3 + .C 5 * .X 0 ^ 4 * .X 1 ^ 2

/-- The terms of the polynomial. -/
def planeCurveTerms : TermList planeCurve where
  terms := [((0, 0), 1), ((3, 0), 1), ((0, 2), 1), ((1, 1), 1), ((2, 3), 1), ((4, 2), 5)]
  eq := by
    simp only [planeCurve, ofTerms, map_one]
    ring

/-- The Newton polytope: the hull of the exponents of the terms. -/
@[figure] def newtonPolytopeFigure : Picture ℚ where
  title := "The Newton polytope of a polynomial in two variables"
  elems :=
    [ planeCurveTerms.drawNewtonPolytope |>.accent 0,
      grid (0, 0) (5, 4) (5, 4) |>.faint |>.thin,
      arrow at(0, 0) at(6, 0) |>.label "$i$" .below 1,
      arrow at(0, 0) at(0, 5) |>.label "$j$" .left 1 ]

/-- The pictures of Newton polygons and polytopes, by the names of their files. -/
def newtonFigures : List (String × (Picture.DrawOptions → Picture.Drawing)) :=
  [("newton-polygon", (newtonPolygonFigure.drawing ·)),
    ("newton-polytope", (newtonPolytopeFigure.drawing ·))]

end PILeanMathlib.Examples
