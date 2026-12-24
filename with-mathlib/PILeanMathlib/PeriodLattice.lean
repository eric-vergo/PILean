/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import PILeanMathlib.Lattice
import PILeanMathlib.RationalPlot

/-!
# The lattice of a pair of periods

`PILean.Diagram.PlaneLattice` draws the points `m ω₁ + n ω₂` of a lattice in a window. For two
independent periods this file gives Mathlib's `PeriodPair`, the data of the Weierstrass `℘`
function, and states that the dots are the points of `PeriodPair.lattice` in the window.

## Main definitions

* `PlaneLattice.periodPair`: the two periods as a `PeriodPair`.

## Main results

* `PlaneLattice.mem_dots_iff_mem_lattice`: a point of the window is a dot of a faithful figure
  exactly when it is in the lattice of the period pair.
* `PlaneLattice.mem_accent_dots_iff`: the marked dots are the points `m ω₁ + n ω₂` of the window
  whose coefficients pass the test `marked`.
-/

namespace PILean.Diagram.PlaneLattice

open PILeanMathlib

/-- The two periods of a plot as a pair of periods of Mathlib. They are independent when the
determinant is not zero. -/
noncomputable def periodPair (Λ : PlaneLattice) (h : Λ.det ≠ 0) : PeriodPair where
  ω₁ := toC Λ.w1
  ω₂ := toC Λ.w2
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg Complex.re hst
    have h2 := congrArg Complex.im hst
    simp only [toC, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im,
      add_zero, Complex.zero_im] at h1 h2
    have hd : (Λ.w1.1 : ℝ) * Λ.w2.2 - Λ.w1.2 * Λ.w2.1 ≠ 0 := by
      simp only [det] at h
      exact_mod_cast h
    constructor <;> apply mul_right_cancel₀ hd
    · linear_combination (Λ.w2.2 : ℝ) * h1 - Λ.w2.1 * h2
    · linear_combination (Λ.w1.1 : ℝ) * h2 - Λ.w1.2 * h1

/-- The points of the period lattice with rational coordinates. -/
theorem toC_mem_lattice_iff (Λ : PlaneLattice) (h : Λ.det ≠ 0) (p : ℚ × ℚ) :
    toC p ∈ (Λ.periodPair h).lattice ↔ p ∈ Submodule.span ℤ {Λ.w1, Λ.w2} := by
  rw [PeriodPair.lattice, Submodule.mem_span_pair, Submodule.mem_span_pair]
  refine exists₂_congr fun m n => ⟨fun e => toC_injective ?_, fun e => ?_⟩
  · rw [← e]
    apply Complex.ext <;> simp [toC, periodPair]
  · rw [← e]
    apply Complex.ext <;> simp [toC, periodPair]

/-- Every point of the period lattice has rational coordinates. -/
theorem exists_eq_toC (Λ : PlaneLattice) (h : Λ.det ≠ 0) {z : ℂ}
    (hz : z ∈ (Λ.periodPair h).lattice) : ∃ p : ℚ × ℚ, z = toC p := by
  rw [PeriodPair.lattice, Submodule.mem_span_pair] at hz
  obtain ⟨m, n, rfl⟩ := hz
  exact ⟨m • Λ.w1 + n • Λ.w2, by apply Complex.ext <;> simp [toC, periodPair]⟩

/-- **The dots are the period lattice.** In a faithful figure of a lattice of two independent
periods, a complex number is a dot exactly when it is in the lattice of the period pair and in the
window. -/
theorem mem_dots_iff_mem_lattice (Λ : PlaneLattice) (hdet : Λ.det ≠ 0) {d : Diagram}
    (h : Λ.Faithful d) (z : ℂ) :
    (∃ i p col, (i, p, col) ∈ d.dots ∧ toC p = z) ↔
      z ∈ (Λ.periodPair hdet).lattice ∧ (Λ.lo.1 : ℝ) ≤ z.re ∧ z.re ≤ Λ.hi.1 ∧
        (Λ.lo.2 : ℝ) ≤ z.im ∧ z.im ≤ Λ.hi.2 := by
  have win (p : ℚ × ℚ) : Λ.inWindow p = true ↔ (Λ.lo.1 : ℝ) ≤ (toC p).re ∧
      (toC p).re ≤ Λ.hi.1 ∧ (Λ.lo.2 : ℝ) ≤ (toC p).im ∧ (toC p).im ≤ Λ.hi.2 := by
    simp [inWindow, toC, and_assoc]
  constructor
  · rintro ⟨i, p, col, hp, rfl⟩
    obtain ⟨h1, h2⟩ := (Λ.mem_dots_iff hdet h p).1 ⟨i, col, hp⟩
    exact ⟨(Λ.toC_mem_lattice_iff hdet p).2 h1, (win p).1 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨p, rfl⟩ := Λ.exists_eq_toC hdet h1
    obtain ⟨i, col, hp⟩ := (Λ.mem_dots_iff hdet h p).2
      ⟨(Λ.toC_mem_lattice_iff hdet p).1 h1, (win p).2 h2⟩
    exact ⟨i, p, col, hp, rfl⟩

/-- **The marked dots.** In a faithful figure, a complex number is a dot in the accent of the marked
points exactly when it is `m ω₁ + n ω₂` for coefficients that pass the test `marked`, and in the
window. -/
theorem mem_accent_dots_iff (Λ : PlaneLattice) (hdet : Λ.det ≠ 0) (hink : Λ.plainInk ≠ .accent 1)
    {d : Diagram} (h : Λ.Faithful d) (z : ℂ) :
    (∃ i p, (i, p, Ink.accent 1) ∈ d.dots ∧ toC p = z) ↔
      (∃ m n : ℤ, Λ.marked m n = true ∧
        z = m • (Λ.periodPair hdet).ω₁ + n • (Λ.periodPair hdet).ω₂) ∧
      (Λ.lo.1 : ℝ) ≤ z.re ∧ z.re ≤ Λ.hi.1 ∧ (Λ.lo.2 : ℝ) ≤ z.im ∧ z.im ≤ Λ.hi.2 := by
  have at_eq (m n : ℤ) : toC (Λ.at_ m n) =
      m • (Λ.periodPair hdet).ω₁ + n • (Λ.periodPair hdet).ω₂ := by
    rw [Λ.at_eq]
    apply Complex.ext <;> simp [toC, periodPair]
  constructor
  · rintro ⟨i, p, hp, rfl⟩
    refine ⟨?_, ((Λ.mem_dots_iff_mem_lattice hdet h _).1 ⟨i, p, _, hp, rfl⟩).2⟩
    rw [h.1] at hp
    obtain ⟨⟨⟨m, n⟩, j⟩, -, he⟩ := List.mem_map.1 hp
    simp only [Prod.mk.injEq] at he
    refine ⟨m, n, ?_, by rw [← he.2.1, at_eq]⟩
    by_contra hm
    exact hink (by simpa [pointInk, hm] using he.2.2)
  · rintro ⟨⟨m, n, hm, rfl⟩, hw⟩
    rw [← at_eq] at hw ⊢
    have hw' : Λ.inWindow (Λ.at_ m n) = true := by
      simpa [inWindow, toC, and_assoc] using hw
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ((Λ.mem_points_iff hdet m n).2 hw')
    refine ⟨k, Λ.at_ m n, ?_, rfl⟩
    rw [h.1]
    exact List.mem_map.2 ⟨((m, n), k), List.mk_mem_zipIdx_iff_getElem?.2 hk, by
      simp [pointInk, hm]⟩

end PILean.Diagram.PlaneLattice
