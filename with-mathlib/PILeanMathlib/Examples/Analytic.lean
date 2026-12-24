/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Cantor
import PILeanMathlib.Distribution
import PILeanMathlib.Examples.AnalyticFigures
import PILeanMathlib.Meromorphic
import PILeanMathlib.NumberTheory
import PILeanMathlib.PeriodLattice
import PILeanMathlib.PolynomialPlots
import PILeanMathlib.RootsOfUnity

/-!
# Roots of unity, Pascal's triangle, the Cantor set, distributions, polynomials, periods: the
theorems

Each figure of `PILeanMathlib.Examples.AnalyticFigures` is linked by `figure_links` to a theorem in
terms of an object of Mathlib.

## Main results

* `rootsFigure_spec`: the dots are the complex numbers with `z ^ 12 = 1`, and the accent marks the
  primitive roots (`IsPrimitiveRoot`).
* `pascalFigure_spec`: the filled cells are the odd numbers `n.choose k` with `n < 32`.
* `cantorFigure_spec`: the row `n` of the drawing is the set `preCantorSet n`.
* `binomialFigure_spec`: the heights of the bars are the probabilities of `Bin(12, 1/3)`.
* `chebyshevFigure_spec`, `bernsteinFigure_spec`: each line goes through points of the graph of
  `Polynomial.Chebyshev.T ℝ n`, of `bernsteinPolynomial ℝ 4 k`.
* `ordersFigure_spec`: the marks give `meromorphicOrderAt` at every point of `ℂ`.
* `periodFigure_spec`: the dots are the points of `PeriodPair.lattice` in the window.
-/

open scoped unitInterval
open Polynomial ProbabilityTheory

namespace PILeanMathlib.Examples

open PILean PILean.Exact PILean.Picture PILean.Diagram PILeanMathlib PathTrace

/-- **The twelfth roots of unity.** The dots are at the complex numbers with `z ^ 12 = 1`, and a dot
has the accent exactly when it is a primitive twelfth root. -/
theorem rootsFigure_spec :
    rootsFigure = ({
      title := "The twelfth roots of unity"
      width := 300
      view := some ((Scalar.ofRat (-13 / 10), Scalar.ofRat (-13 / 10)),
        (Scalar.ofRat (13 / 10), Scalar.ofRat (13 / 10)))
      elems := [
        circle (.pt Vec.origin) (.pt (vertex 12 0)) |>.faint,
        drawRootsOfUnity 12,
        .scope {} ((List.range 12).map powerLabel)] } : Picture (PolygonField 12)) ∧
    figure_pins% rootsFigure trusting Mathlib, Batteries ∧
    (∀ k : Nat, powerLabel k = (
      node s!"power{k}"
          (if k = 0 then "$1$" else if k = 1 then "$\\zeta$" else s!"$\\zeta^\{{k}}$")
        |>.pos (.pt (Vec.vsmul (Scalar.ofRat (23 / 20)) (vertex 12 k))) :
          Elem (PolygonField 12))) ∧
    rootsFigure.problems = [] ∧ rootsFigure.inexact = [] ∧
    drawRootsOfUnity 12 = .scope {} ((List.range 12).map (rootOfUnity 12)) ∧
    (∀ z : ℂ, (∃ k < 12, z = point (vertex 12 k : PolygonField 12 × PolygonField 12)) ↔
      z ^ 12 = 1) ∧
    (∀ k, IsPrimitiveRoot (point (vertex 12 k : PolygonField 12 × PolygonField 12)) 12 →
      rootOfUnity 12 k = (dot (.pt (vertex 12 k)) |>.named s!"z{k}" |>.accent 1
        |>.paint (.flat (.accent 1) true))) ∧
    ∀ k, ¬IsPrimitiveRoot (point (vertex 12 k : PolygonField 12 × PolygonField 12)) 12 →
      rootOfUnity 12 k = (dot (.pt (vertex 12 k)) |>.named s!"z{k}") := by
  refine ⟨rfl, by figure_pins, fun _ => rfl, by decide +kernel, by decide +kernel, rfl,
    exists_point_vertex_iff (by decide), fun k hk => ?_, fun k hk => ?_⟩
  · rw [isPrimitiveRoot_point_vertex_iff (by decide)] at hk
    exact ite_eq_left hk
  · rw [isPrimitiveRoot_point_vertex_iff (by decide)] at hk
    exact ite_eq_right hk

figure_links rootsFigure rootsFigure_spec trusting Mathlib, Batteries

/-- **The odd binomial coefficients.** The filled cells are those of the odd numbers `n.choose k`
with `n < 32`, each at the place `(2 k - n, -n)`. -/
theorem pascalFigure_spec :
    pascalFigure = ({ pascalTwo.figure with
      title := "The odd binomial coefficients", width := 560 } : Diagram) ∧
    figure_pins% pascalFigure trusting Mathlib, Batteries ∧
    pascalTwo = (pascalMod 32 2 : CellPlot) ∧
    (pascalFigure.title = "The odd binomial coefficients" ∧ pascalFigure.style = {}) ∧
    pascalTwo.Faithful pascalFigure ∧
    (∀ c, c ∈ pascalTwo.cells ↔ ∃ n k : ℕ, n < 32 ∧ k ≤ n ∧ c = pascalCell 32 2 n k) ∧
    ∀ p : ℤ × ℤ, (∃ c ∈ pascalTwo.cells, c.pos = p ∧ c.marked = true) ↔
      ∃ n k : ℕ, n < 32 ∧ k ≤ n ∧ p = (2 * (k : ℤ) - n, -(n : ℤ)) ∧ Odd (n.choose k) := by
  refine ⟨rfl, by figure_pins, rfl, ⟨rfl, ?_⟩, CellPlot.faithful_of_marks (d := pascalTwo.figure)
    (pascalTwo.builder_faithful (by decide +kernel)) (by simp only [pascalFigure]),
    pascalMod_mem_iff 32 2, fun p => ?_⟩
  · unfold pascalFigure CellPlot.figure Diagram.capped
    split <;> rfl
  · simp only [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact pascalMod_marked_iff 32 2 p

figure_links pascalFigure pascalFigure_spec trusting Mathlib, Batteries

/-- **The first stages of the Cantor set.** A point is on a drawn line exactly when it is in the row
of a stage `n < 6` and its abscissa is in Mathlib's `preCantorSet n`. -/
theorem cantorFigure_spec :
    cantorFigure = ({
      title := "The first six stages of the Cantor set"
      width := 560
      elems := [drawCantor 6 |>.accent 0 |>.width 4] } : Picture Rat) ∧
    figure_pins% cantorFigure trusting Mathlib, Batteries ∧
    cantorFigure.problems = [] ∧ cantorFigure.inexact = [] ∧
    ∀ z : ℂ, z ∈ elem (drawCantor 6 : Elem Rat) ↔
      ∃ n < 6, z.re ∈ preCantorSet n ∧ z.im = -(n / 24) := by
  refine ⟨rfl, by figure_pins, by decide +kernel, by decide +kernel, fun z => ?_⟩
  rw [mem_drawCantor_iff]
  push_cast
  simp only [mul_one_div]

figure_links cantorFigure cantorFigure_spec trusting Mathlib, Batteries

/-- **The binomial distribution.** The tops of the bars are the points `(k, y)` for `k ≤ 12`, where
`y` is the probability of `k` in the distribution `Bin(12, 1/3)`. -/
theorem binomialFigure_spec :
    binomialFigure = (binomialAxes.plot [drawBinomial 12 (1 / 3)]
      |>.picture (title := "The binomial distribution with n = 12 and p = 1/3")) ∧
    figure_pins% binomialFigure trusting Mathlib, Batteries ∧
    binomialAxes = ({
      x := { lo := -1 / 2, hi := 25 / 2, label := "$k$"
             ticks := (List.range 13).map fun k : Nat => ⟨(k : Rat), s!"${k}$"⟩ }
      y := { Axis.every 0 (1 / 4) (1 / 20) (decimalText 2) with
        grid := true, label := "probability" }
      size := (6, 3) } : Axes Rat) ∧
    binomialFigure.problems = [] ∧ binomialFigure.inexact = [] ∧
    drawBinomial 12 (1 / 3) = bars "pmf" (binomialPoints 12 (1 / 3)) (4 / 5) ∧
    ∀ p : I, (p : ℝ) = 1 / 3 → ∀ x y : ℚ, (x, y) ∈ binomialPoints 12 (1 / 3) ↔
      ∃ k : ℕ, k ≤ 12 ∧ x = k ∧ (y : ℝ) = Bin(12, p).real {k} := by
  refine ⟨rfl, by figure_pins, rfl, by decide +kernel, by decide +kernel, rfl,
    fun ⟨p, hp⟩ e x y => ?_⟩
  obtain rfl : p = ((1 / 3 : ℚ) : ℝ) := by simpa using e
  rw [mem_binomialPoints_iff]
  refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← binomialWeight_eq 12 k (1 / 3) hp, Rat.cast_inj]

figure_links binomialFigure binomialFigure_spec trusting Mathlib, Batteries

/-- **Chebyshev polynomials.** The line `n` goes through 129 points with abscissas from -1 to 1,
each of them on the graph of the polynomial `Polynomial.Chebyshev.T ℝ n`. -/
theorem chebyshevFigure_spec :
    figure_pins% chebyshevFigure trusting Mathlib, Batteries ∧
    chebyshevFigure = ({
      title := "Chebyshev polynomials"
      panels := #[{
        x := { label := "$x$" }
        y := { label := "$T_n(x)$" }
        series := #[chebyshevSeries 1, chebyshevSeries 2, chebyshevSeries 3, chebyshevSeries 4,
          chebyshevSeries 5] }] } : Plot.Figure) ∧
    ∀ n, (chebyshevSeries n).points =
        ((Exact.samples (chebyshevValue n) (-1) 1 128).map Exact.toPoint).toArray ∧
      (Exact.samples (chebyshevValue n) (-1) 1 128).length = 129 ∧
      ∀ p ∈ Exact.samples (chebyshevValue n) (-1) 1 128,
        (p.2 : ℝ) = (Chebyshev.T ℝ n).eval (p.1 : ℝ) :=
  ⟨by figure_pins, rfl, fun n => ⟨Plot.Series.ofExact_points .., Exact.samples_length ..,
    fun _ h => mem_chebyshev_samples h⟩⟩

figure_links chebyshevFigure chebyshevFigure_spec trusting Mathlib, Batteries

/-- **The Bernstein polynomials of degree 4.** The line `k` goes through 129 points with abscissas
from 0 to 1, each of them on the graph of the polynomial `bernsteinPolynomial ℝ 4 k`. -/
theorem bernsteinFigure_spec :
    figure_pins% bernsteinFigure trusting Mathlib, Batteries ∧
    bernsteinFigure = ({
      title := "The Bernstein polynomials of degree 4"
      panels := #[{
        x := { label := "$x$" }
        y := { label := "$B_{4,k}(x)$" }
        series := #[bernsteinSeries 4 0, bernsteinSeries 4 1, bernsteinSeries 4 2,
          bernsteinSeries 4 3, bernsteinSeries 4 4] }] } : Plot.Figure) ∧
    ∀ k, (bernsteinSeries 4 k).points =
        ((Exact.samples (bernsteinValue 4 k) 0 1 128).map Exact.toPoint).toArray ∧
      (Exact.samples (bernsteinValue 4 k) 0 1 128).length = 129 ∧
      ∀ p ∈ Exact.samples (bernsteinValue 4 k) 0 1 128,
        (p.2 : ℝ) = (bernsteinPolynomial ℝ 4 k).eval (p.1 : ℝ) :=
  ⟨by figure_pins, rfl, fun k => ⟨Plot.Series.ofExact_points .., Exact.samples_length ..,
    fun _ h => mem_bernstein_samples h⟩⟩

figure_links bernsteinFigure bernsteinFigure_spec trusting Mathlib, Batteries

/-- **Zeros and poles as orders.** The function `z³ / (z⁴ - 1)²` has at each circled point the
written order, at each crossed point the opposite of the written order, and at every other point of
`ℂ` the order 0. -/
theorem ordersFigure_spec :
    ordersFigure = (quotient.figure : Diagram) ∧
    quotient = ({
      name := "$z^3 / (z^4 - 1)^2$"
      num := [0, 0, 0, 1]
      den := [1, 0, 0, 0, -2, 0, 0, 0, 1]
      zeros := [((0, 0), 3)]
      poles := [((1, 0), 2), ((0, 1), 2), ((-1, 0), 2), ((0, -1), 2)]
      lo := (-3 / 2, -3 / 2)
      hi := (3 / 2, 3 / 2) } : RationalPlot) ∧
    quotient.Faithful ordersFigure ∧
    (∀ z, quotient.fn z = z ^ 3 / (z ^ 4 - 1) ^ 2) ∧
    (∀ zm ∈ quotient.zeros, meromorphicOrderAt quotient.fn (toC zm.1) = (zm.2 : ℤ)) ∧
    (∀ zm ∈ quotient.poles, meromorphicOrderAt quotient.fn (toC zm.1) = (-(zm.2 : ℤ) : ℤ)) ∧
    ∀ w, (∀ zm ∈ quotient.zeros, w ≠ toC zm.1) → (∀ zm ∈ quotient.poles, w ≠ toC zm.1) →
      meromorphicOrderAt quotient.fn w = 0 := by
  refine ⟨rfl, rfl, quotient.builder_faithful (by decide +kernel), fun z => ?_,
    RationalPlot.meromorphicOrderAt_fn (by decide +kernel) (by decide +kernel)⟩
  simp only [RationalPlot.fn, quotient, ofCoeffsC, ofCoeffs]
  congr 1 <;> simp <;> ring

figure_links ordersFigure ordersFigure_spec trusting Mathlib, Batteries

/-- **A period lattice.** The dots are the points of the lattice of Mathlib's `PeriodPair` with the
periods `1 + i / 4` and `1 / 4 + i` in the window from `-3 - 2 i` to `3 + 2 i`, and the dots in the
accent are those in the sublattice of the periods `ω₁ + ω₂` and `ω₁ - ω₂`. -/
theorem periodFigure_spec :
    periodFigure = ({ periods.figure with
      title := "A period lattice with a sublattice of index 2" } : Diagram) ∧
    periods = ({
      w1 := (1, 1 / 4), w2 := (1 / 4, 1), lo := (-3, -2), hi := (3, 2)
      marked := fun m n => (m + n) % 2 == 0 } : PlaneLattice) ∧
    (periodFigure.title = "A period lattice with a sublattice of index 2" ∧
      periodFigure.style = {}) ∧
    periods.Faithful periodFigure ∧
    ∃ L : PeriodPair, L.ω₁ = 1 + Complex.I / 4 ∧ L.ω₂ = 1 / 4 + Complex.I ∧
      (∀ z : ℂ, (∃ i p col, (i, p, col) ∈ periodFigure.dots ∧ toC p = z) ↔
        z ∈ L.lattice ∧ -3 ≤ z.re ∧ z.re ≤ 3 ∧ -2 ≤ z.im ∧ z.im ≤ 2) ∧
      ∀ z : ℂ, (∃ i p, (i, p, Diagram.Ink.accent 1) ∈ periodFigure.dots ∧ toC p = z) ↔
        z ∈ Submodule.span ℤ {L.ω₁ + L.ω₂, L.ω₁ - L.ω₂} ∧
          -3 ≤ z.re ∧ z.re ≤ 3 ∧ -2 ≤ z.im ∧ z.im ≤ 2 := by
  have h : periods.Faithful periodFigure :=
    PlaneLattice.faithful_of_marks (periods.builder_faithful (by decide +kernel)) rfl
  have hdet : periods.det ≠ 0 := by decide +kernel
  refine ⟨rfl, rfl, ⟨rfl, ?_⟩, h, periods.periodPair hdet, ?_, ?_, fun z => ?_, fun z => ?_⟩
  · unfold periodFigure PlaneLattice.figure Diagram.capped
    split <;> rfl
  · apply Complex.ext <;> simp [PlaneLattice.periodPair, periods, toC]
  · apply Complex.ext <;> simp [PlaneLattice.periodPair, periods, toC]
  · rw [periods.mem_dots_iff_mem_lattice hdet h]
    simp [periods]
  · rw [periods.mem_accent_dots_iff hdet (by decide) h]
    refine and_congr ?_ (by simp [periods])
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨m, n, hm, rfl⟩
      have hm' : (m + n) % 2 = 0 := by simpa [periods] using hm
      refine ⟨(m + n) / 2, m - (m + n) / 2, ?_⟩
      have : n = (m + n) / 2 - (m - (m + n) / 2) := by omega
      conv_rhs => rw [this]
      module
    · rintro ⟨a, b, rfl⟩
      exact ⟨a + b, a - b, by simp only [periods, beq_iff_eq]; omega, by module⟩

figure_links periodFigure periodFigure_spec trusting Mathlib, Batteries

end PILeanMathlib.Examples
