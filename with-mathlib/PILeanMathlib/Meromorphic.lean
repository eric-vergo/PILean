/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import PILeanMathlib.RationalPlot

/-!
# Zeros and poles as orders of a meromorphic function

A plot of the zeros and the poles of a rational function (`PILean.Diagram.RationalPlot`) circles
each zero and crosses each pole, with the order beside it when it is not 1. This file states what
the plot shows with Mathlib's order of a meromorphic function at a point.

## Main definitions

* `RationalPlot.fn`: the function of a plot, from `ℂ` to `ℂ`.

## Main results

* `Polynomial.meromorphicOrderAt_eval`: the order of a polynomial at a point is the multiplicity of
  the point as a root.
* `RationalPlot.meromorphicOrderAt_fn`: at a circled point of order `m` the function has the order
  `m`, at a crossed point of order `m` it has the order `-m`, and at every other point of `ℂ` it has
  the order 0.
-/

open Polynomial

/-- The order of a polynomial at a point is the multiplicity of the point as a root. -/
theorem Polynomial.meromorphicOrderAt_eval {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w => p.eval w) z = p.rootMultiplicity z := by
  obtain ⟨q, hq, hd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  rw [show ((p.rootMultiplicity z : ℕ) : WithTop ℤ) = ((p.rootMultiplicity z : ℤ) : WithTop ℤ) by
    simp, meromorphicOrderAt_eq_int_iff (p.differentiable.analyticAt z).meromorphicAt]
  refine ⟨fun w => q.eval w, q.differentiable.analyticAt _, ?_, .of_forall fun w => ?_⟩
  · rwa [Ne, ← IsRoot.def, ← dvd_iff_isRoot]
  · conv_lhs => rw [hq]
    simp

namespace PILean.Diagram.RationalPlot

open PILeanMathlib

/-- The function of a plot: the quotient of its numerator and its denominator. -/
noncomputable def fn (R : RationalPlot) (w : ℂ) : ℂ :=
  (ofCoeffsC R.num).eval w / (ofCoeffsC R.den).eval w

/-- The order of the function of a plot is the difference of two multiplicities. -/
theorem meromorphicOrderAt_fn_eq_sub {R : RationalPlot} (hn : ofCoeffsC R.num ≠ 0)
    (hd : ofCoeffsC R.den ≠ 0) (z : ℂ) :
    meromorphicOrderAt R.fn z = (((ofCoeffsC R.num).rootMultiplicity z : ℤ) -
      ((ofCoeffsC R.den).rootMultiplicity z : ℤ) : ℤ) := by
  have h (p : ℂ[X]) : MeromorphicAt (fun w => p.eval w) z :=
    (p.differentiable.analyticAt z).meromorphicAt
  have := meromorphicOrderAt_div (h (ofCoeffsC R.num)) (h (ofCoeffsC R.den))
  rw [meromorphicOrderAt_eval hn, meromorphicOrderAt_eval hd] at this
  exact this

/-- The numerator and the denominator of a complete plot are not zero. -/
theorem ne_zero_of_complete {R : RationalPlot} (hc : R.Complete = true) :
    ofCoeffsC R.num ≠ 0 ∧ ofCoeffsC R.den ≠ 0 := by
  simp only [Complete, Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨RationalPlot.zeros_complete.nonzero_of hc.1.2,
    RationalPlot.zeros_complete.nonzero_of hc.2.2⟩

/-- **The marks are the orders of the function.** Let the two checks of a plot be true. Then the
function has the order `m` at a zero `(z, m)` of the plot, the order `-m` at a pole `(z, m)`, and
the order 0 at every other point of `ℂ`. -/
theorem meromorphicOrderAt_fn {R : RationalPlot} (hv : R.Verified = true)
    (hc : R.Complete = true) :
    (∀ zm ∈ R.zeros, meromorphicOrderAt R.fn (toC zm.1) = (zm.2 : ℤ)) ∧
    (∀ zm ∈ R.poles, meromorphicOrderAt R.fn (toC zm.1) = (-(zm.2 : ℤ) : ℤ)) ∧
    ∀ w, (∀ zm ∈ R.zeros, w ≠ toC zm.1) → (∀ zm ∈ R.poles, w ≠ toC zm.1) →
      meromorphicOrderAt R.fn w = 0 := by
  obtain ⟨hn, hd⟩ := ne_zero_of_complete hc
  have dis (z : GaussQ) (m n : ℕ) (h1 : (z, m) ∈ R.zeros) (h2 : (z, n) ∈ R.poles) : False := by
    simp only [Verified, Bool.and_eq_true] at hv
    have := List.all_eq_true.1 hv.2 _ h1
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (List.mem_map.2 ⟨_, h2, rfl⟩)
  refine ⟨fun zm h => ?_, fun zm h => ?_, fun w hz hp => ?_⟩
  · rw [meromorphicOrderAt_fn_eq_sub hn hd, RationalPlot.zero_rootMultiplicity hv h,
      rootMultiplicity_eq_zero (p := ofCoeffsC R.den)]
    · simp
    · intro hr
      obtain ⟨⟨z, n⟩, h', e⟩ := RationalPlot.poles_complete hv hc hr
      have := toC_injective e
      subst this
      exact dis _ _ _ h h'
  · rw [meromorphicOrderAt_fn_eq_sub hn hd, RationalPlot.pole_rootMultiplicity hv h,
      rootMultiplicity_eq_zero (p := ofCoeffsC R.num)]
    · simp
    · intro hr
      obtain ⟨⟨z, n⟩, h', e⟩ := RationalPlot.zeros_complete hv hc hr
      have := toC_injective e
      subst this
      exact dis _ _ _ h' h
  · rw [meromorphicOrderAt_fn_eq_sub hn hd, rootMultiplicity_eq_zero, rootMultiplicity_eq_zero]
    · simp
    · intro hr
      obtain ⟨_, h, e⟩ := RationalPlot.poles_complete hv hc hr
      exact hp _ h e
    · intro hr
      obtain ⟨_, h, e⟩ := RationalPlot.zeros_complete hv hc hr
      exact hz _ h e

end PILean.Diagram.RationalPlot
