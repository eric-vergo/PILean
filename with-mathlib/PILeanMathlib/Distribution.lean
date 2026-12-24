/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Probability.Distributions.Binomial
import PILeanMathlib.Pascal

/-!
# The binomial distribution

`drawBinomial n p` draws a bar for each number `k = 0, …, n`, with the height of the probability of
`k` in Mathlib's binomial distribution `Bin(n, p)`. The heights are exact rational numbers.

## Main results

* `binomialWeight_eq`: the height of the bar `k` is `Bin(n, p).real {k}`.
* `sum_binomialWeight`: the heights have the sum 1.
-/

namespace PILeanMathlib

open PILean PILean.Picture ProbabilityTheory

/-- **The heights are the probabilities** of the binomial distribution. -/
theorem binomialWeight_eq (n k : ℕ) (p : ℚ) (hp : (p : ℝ) ∈ unitInterval) :
    (binomialWeight n p k : ℝ) = Bin(n, ⟨p, hp⟩).real {k} := by
  rw [binomial_real_singleton]
  simp [binomialWeight, binomialCoeff_eq]

/-- The heights have the sum 1. -/
theorem sum_binomialWeight (n : ℕ) (p : ℚ) :
    ∑ k ∈ Finset.range (n + 1), binomialWeight n p k = 1 := by
  have := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at this
  rw [this]
  exact Finset.sum_congr rfl fun k _ => by rw [binomialWeight, binomialCoeff_eq]; ring

/-- The tops of the bars. -/
theorem mem_binomialPoints_iff (n : ℕ) (p x y : ℚ) :
    (x, y) ∈ binomialPoints n p ↔ ∃ k ≤ n, x = k ∧ y = binomialWeight n p k := by
  simp only [binomialPoints, List.mem_map, List.mem_range, Nat.lt_succ_iff, Prod.mk.injEq]
  exact exists_congr fun k => and_congr_right fun _ => and_congr eq_comm eq_comm

end PILeanMathlib
