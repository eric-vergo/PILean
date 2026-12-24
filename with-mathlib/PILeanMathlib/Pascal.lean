/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Data.Nat.Choose.Basic
import PILeanMathlib.AnalyticDrawings

/-!
# Pascal's triangle modulo a number

`pascalMod rows m` is the plot of cells of the first rows of Pascal's triangle in which the
binomial coefficients that `m` does not divide are filled. Row `n` is at the height `-n`, and `k`
goes from left to right, with the rows centered.

## Main results

* `binomialCoeff_eq`: the coefficients that the drawings compute are those of `Nat.choose`.
* `pascalMod_marked_iff`: the plot has a filled cell at a place exactly when it is the place of a
  coefficient `n.choose k` that `m` does not divide.
-/

namespace PILeanMathlib

open PILean.Diagram

/-- The computed coefficient is `Nat.choose`. -/
theorem binomialCoeff_eq (n k : ℕ) : binomialCoeff n k = n.choose k := by
  induction k with
  | zero => simp [binomialCoeff]
  | succ k ih =>
    rw [binomialCoeff, List.range_succ, List.foldl_append, ← binomialCoeff, ih]
    simp [← Nat.choose_succ_right_eq]

/-- **The filled cells are the coefficients that `m` does not divide.** -/
theorem pascalMod_marked_iff (rows m : ℕ) (p : ℤ × ℤ) :
    (∃ c ∈ (pascalMod rows m).cells, c.pos = p ∧ c.marked = true) ↔
      ∃ n k, n < rows ∧ k ≤ n ∧ p = (2 * (k : ℤ) - n, -(n : ℤ)) ∧ ¬m ∣ n.choose k := by
  simp only [pascalMod, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, ⟨n, hn, k, hk, rfl⟩, h, hm⟩
    exact ⟨n, k, hn, by omega, h.symm,
      by simpa [pascalCell, binomialCoeff_eq, Nat.dvd_iff_mod_eq_zero] using hm⟩
  · rintro ⟨n, k, hn, hk, rfl, hd⟩
    exact ⟨_, ⟨n, hn, k, by omega, rfl⟩, rfl,
      by simpa [pascalCell, binomialCoeff_eq, Nat.dvd_iff_mod_eq_zero] using hd⟩

/-- The plot has a cell for each coefficient of its rows, and no other cell. -/
theorem pascalMod_mem_iff (rows m : ℕ) (c : NumberCell) :
    c ∈ (pascalMod rows m).cells ↔ ∃ n k, n < rows ∧ k ≤ n ∧ c = pascalCell rows m n k := by
  simp only [pascalMod, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨n, hn, k, hk, h⟩ => ⟨n, k, hn, hk, h.symm⟩,
    fun ⟨n, k, hn, hk, h⟩ => ⟨n, hn, k, hk, h.symm⟩⟩

end PILeanMathlib
