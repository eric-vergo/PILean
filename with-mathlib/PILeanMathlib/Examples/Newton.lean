/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.NewtonFigures

/-!
# The figures of the Newton polygon and the Newton polytope

For each figure of `PILeanMathlib.Examples.NewtonFigures`, a theorem that determines the whole
figure and says what it shows for the polynomial of Mathlib.

## Main results

* `newtonPolygonFigure_spec`: the polygon is the lower border of `newtonRegion 2 sextic`.
* `newtonPolytopeFigure_spec`: the polytope is `convexHull ℝ` of the support of `planeCurve`.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.CompGeom

/-- **The figure draws the Newton polygon of the polynomial `sextic` at 2.** The dots are the points
`(i, v)`, for `i` in the support, where `v` is Mathlib's `2`-adic valuation of the coefficient. The
points of the real plane on or above the chain with the corners `(0, 3)`, `(1, 2)`, `(4, 0)` and
`(6, 1)` are the convex hull `newtonRegion 2 sextic`. Mathlib has no Newton polygon; `newtonRegion`
is the definition of PILean.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem newtonPolygonFigure_spec :
    figure_pins% newtonPolygonFigure trusting Mathlib ∧
    newtonPolygonFigure = {
      title := "The Newton polygon of a polynomial at the prime 2"
      elems :=
        [ grid (0, 0) (6, 4) (6, 4) |>.faint,
          sexticCoeffs.drawNewtonPolygon 2 |>.thick,
          arrow at(0, 0) at(7, 0) |>.label "$i$" .below 1,
          arrow at(0, 0) at(0, 5) |>.label "$v_2(a_i)$" .left 1 ] } ∧
    sextic = .C 2 * .X ^ 6 + .C 4 * .X ^ 5 + .X ^ 4 + .C 6 * .X ^ 3 + .C 4 * .X + .C 8 ∧
    sexticCoeffs.coeffs = [8, 4, 0, 6, 1, 4, 2] ∧
    (∀ x, x ∈ newtonPoints 2 sexticCoeffs.coeffs ↔
      ∃ i ∈ sextic.support, x = ((i : ℚ), (padicValRat 2 (sextic.coeff i) : ℚ))) ∧
    newtonPolygon 2 sexticCoeffs.coeffs = [(0, 3), (1, 2), (4, 0), (6, 1)] ∧
    above (polyline (newtonPolygon 2 sexticCoeffs.coeffs)) = newtonRegion 2 sextic ∧
    newtonPolygonFigure.problems = [] ∧ newtonPolygonFigure.inexact = [] :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨by figure_pins, rfl, rfl, rfl, sexticCoeffs.mem_newtonPoints, by decide +kernel,
    sexticCoeffs.above_newtonPolygon Nat.prime_two (by decide +kernel), by decide +kernel⟩

figure_links newtonPolygonFigure newtonPolygonFigure_spec trusting Mathlib

/-- **The figure draws the Newton polytope of the polynomial `planeCurve`.** The dots are the
exponents of the support, and the region of the polygon is `convexHull ℝ` of them. Mathlib has no
Newton polytope; the hull of the support is the definition of PILean.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem newtonPolytopeFigure_spec :
    figure_pins% newtonPolytopeFigure trusting Mathlib ∧
    newtonPolytopeFigure = {
      title := "The Newton polytope of a polynomial in two variables"
      elems :=
        [ planeCurveTerms.drawNewtonPolytope |>.accent 0,
          grid (0, 0) (5, 4) (5, 4) |>.faint |>.thin,
          arrow at(0, 0) at(6, 0) |>.label "$i$" .below 1,
          arrow at(0, 0) at(0, 5) |>.label "$j$" .left 1 ] } ∧
    planeCurve = .C 1 + .X 0 ^ 3 + .X 1 ^ 2 + .X 0 * .X 1 + .X 0 ^ 2 * .X 1 ^ 3 +
      .C 5 * .X 0 ^ 4 * .X 1 ^ 2 ∧
    planeCurveTerms.terms =
      [((0, 0), 1), ((3, 0), 1), ((0, 2), 1), ((1, 1), 1), ((2, 3), 1), ((4, 2), 5)] ∧
    (∀ m : Fin 2 →₀ ℕ, m ∈ planeCurve.support ↔ (m 0, m 1) ∈ planeCurveTerms.exponents) ∧
    newtonPolytope planeCurveTerms.exponents = [(0, 0), (3, 0), (4, 2), (2, 3), (0, 2)] ∧
    region (newtonPolytope planeCurveTerms.exponents) = convexHull ℝ
      ((fun m : Fin 2 →₀ ℕ => ((m 0 : ℝ), (m 1 : ℝ))) '' (planeCurve.support : Set _)) ∧
    newtonPolytopeFigure.problems = [] ∧ newtonPolytopeFigure.inexact = [] :=
  ⟨by figure_pins, rfl, rfl, rfl, planeCurveTerms.mem_support, by decide +kernel,
    planeCurveTerms.region_newtonPolytope (by decide +kernel), by decide +kernel⟩

figure_links newtonPolytopeFigure newtonPolytopeFigure_spec trusting Mathlib

end PILeanMathlib.Examples
