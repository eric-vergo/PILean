/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.RingTheory.Polynomial.Chebyshev
import PILeanMathlib.Pascal

/-!
# Chebyshev and Bernstein polynomials

`chebyshevSeries n` and `bernsteinSeries n k` are lines of a plot through exact values of Mathlib's
polynomials `Polynomial.Chebyshev.T` and `bernsteinPolynomial`. The values are computed by the
functions `chebyshevValue` and `bernsteinValue` on the rational numbers.

## Main results

* `chebyshevValue_eq`, `bernsteinValue_eq`: the computed values are those of Mathlib's
  polynomials over `ℝ`.
* `mem_chebyshev_samples`, `mem_bernstein_samples`: each point that a line goes through is on the
  graph of the polynomial.

The theorems are about the points. Between two of them the line is straight.
-/

open Polynomial

namespace PILeanMathlib

open PILean

/-- The computed value is that of the polynomial `Polynomial.Chebyshev.T ℝ n`. -/
theorem chebyshevValue_eq (n : ℕ) (x : ℚ) :
    (chebyshevValue n x : ℝ) = (Chebyshev.T ℝ n).eval (x : ℝ) := by
  have h (n : ℕ) : ((chebyshevPair n x).1 : ℝ) = (Chebyshev.T ℝ n).eval (x : ℝ) ∧
      ((chebyshevPair n x).2 : ℝ) = (Chebyshev.T ℝ (n + 1)).eval (x : ℝ) := by
    induction n with
    | zero => simp [chebyshevPair]
    | succ n ih =>
      refine ⟨by simpa [chebyshevPair] using ih.2, ?_⟩
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, Chebyshev.T_add_two]
      simp [chebyshevPair, ih.1, ih.2]
  exact (h n).1

/-- The computed value is that of the polynomial `bernsteinPolynomial ℝ n k`. -/
theorem bernsteinValue_eq (n k : ℕ) (x : ℚ) :
    (bernsteinValue n k x : ℝ) = (bernsteinPolynomial ℝ n k).eval (x : ℝ) := by
  rw [bernsteinValue, binomialCoeff_eq]
  push_cast
  simp [bernsteinPolynomial]

/-- **Each point of the line is on the graph** of the Chebyshev polynomial. -/
theorem mem_chebyshev_samples {n steps : ℕ} {p : ℚ × ℚ}
    (h : p ∈ Exact.samples (chebyshevValue n) (-1) 1 steps) :
    (p.2 : ℝ) = (Chebyshev.T ℝ n).eval (p.1 : ℝ) := by
  rw [((Exact.mem_samples _ _ _ _ _).1 h).2, chebyshevValue_eq]

/-- **Each point of the line is on the graph** of the Bernstein polynomial. -/
theorem mem_bernstein_samples {n k steps : ℕ} {p : ℚ × ℚ}
    (h : p ∈ Exact.samples (bernsteinValue n k) 0 1 steps) :
    (p.2 : ℝ) = (bernsteinPolynomial ℝ n k).eval (p.1 : ℝ) := by
  rw [((Exact.mem_samples _ _ _ _ _).1 h).2, bernsteinValue_eq]

end PILeanMathlib
