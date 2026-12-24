/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Transvection
import PILean.Logic.RowOp

/-!
# Linear systems and the rank of a matrix, by elimination

The elimination of Gauss and Jordan for a matrix or a linear system of Mathlib, in one call:

```
open PILean PILean.Logic

def A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, -1; 2, 1, 1; 3, 0, 3]
def b : Fin 3 → ℚ := ![1, 5, 9]

#check (Elimination.ofSystem A b).picture
#check (Elimination.ofMatrix A).picture
```

The first picture has the augmented matrix of `A *ᵥ x = b` and each matrix after it, with the row
operations over the arrows. Every matrix of it has the solutions of the system, without a condition
on `A` or `b`. The second one ends in the reduced row echelon form of `A`, whose rows with a leading
entry are as many as the rank.

The entries are rational numbers, because the elimination computes with them. A matrix over another
type, such as `ℤ` or `ℝ`, is not accepted; `A.map (↑)` is the matrix over `ℚ` of a matrix `A` over
`ℤ`.

## Main definitions

* `rowsOf`: the rows of a matrix, as the pictures of PILean use them.
* `RowOp.toMatrix`: the elementary matrix of a row operation.
* `augment`: the augmented matrix of a system.
* `Elimination.ofSystem`, `Elimination.ofMatrix`: the elimination of a system and of a matrix.

## Main results

* `Elimination.ofSystem_solutions`: each matrix of the picture has exactly the solutions of
  `A *ᵥ x = b`.
* `Elimination.ofMatrix_rank`: `A.rank` is the number of the rows with a leading entry in the last
  matrix of the picture.
* `Elimination.ofMatrix_last`: the last matrix is `P * A` with `P` invertible, and it is in reduced
  row echelon form (`Matrix.IsReducedRowEchelon`).
* `Elimination.ofSystem_last`: the last matrix is the augmented matrix of the system
  `(P * A) *ᵥ x = P *ᵥ b` with `P` invertible, and `P * A` is in reduced row echelon form.
* `RowOp.apply_rowsOf`: a row operation is the product with its elementary matrix from the left.
* `Elimination.isReduced_gauss`: `Elimination.gauss` always ends in a reduced matrix.
* `isReduced_rowsOf`: `IsReduced` is Mathlib's reduced row echelon form.
-/

namespace PILean.Logic

open Matrix

variable {m n : ℕ}

/-! ### The rows of a matrix -/

/-- The rows of a matrix. -/
def rowsOf (A : Matrix (Fin m) (Fin n) ℚ) : RatRows := List.ofFn fun i => List.ofFn (A i)

/-- There is a row for each row of the matrix. -/
@[simp] theorem length_rowsOf (A : Matrix (Fin m) (Fin n) ℚ) : (rowsOf A).length = m := by
  simp [rowsOf]

/-- Row `i` has the entries `A i j`. -/
theorem rowsOf_getD (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    (rowsOf A).getD i [] = List.ofFn (A i) := by
  simp [rowsOf, List.getD_eq_getElem?_getD]

/-- Each row has an entry for each column. -/
theorem hasWidth_rowsOf (A : Matrix (Fin m) (Fin n) ℚ) : HasWidth n (rowsOf A) := by
  intro r hr
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hr
  simp

/-- Different matrices have different rows. -/
theorem rowsOf_injective : Function.Injective (rowsOf : Matrix (Fin m) (Fin n) ℚ → RatRows) := by
  intro A B h
  funext i
  have := congrArg (fun M => M.getD i []) h
  simp only [rowsOf_getD] at this
  exact List.ofFn_injective this

/-! ### Row operations as elementary matrices -/

namespace RowOp

/-- The elementary matrix of a row operation: `Matrix.swap`, a diagonal matrix or
`Matrix.transvection`. It is 1 for rows that do not exist. -/
def toMatrix (m : ℕ) : RowOp → Matrix (Fin m) (Fin m) ℚ
  | .swap i j => if h : i < m ∧ j < m then Matrix.swap ℚ ⟨i, h.1⟩ ⟨j, h.2⟩ else 1
  | .scale i c => if h : i < m then Matrix.diagonal (Function.update 1 ⟨i, h⟩ c) else 1
  | .add i j c => if h : i < m ∧ j < m then Matrix.transvection ⟨i, h.1⟩ ⟨j, h.2⟩ c else 1

/-- The matrix after a row operation is the product with the elementary matrix. -/
theorem apply_rowsOf (op : RowOp) (h : op.Valid m) (A : Matrix (Fin m) (Fin n) ℚ) :
    op.apply (rowsOf A) = rowsOf (op.toMatrix m * A) := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_apply]
  by_cases hk : k < m
  swap
  · simp [rowsOf, hk]
  have e : ∀ B : Matrix (Fin m) (Fin n) ℚ, (rowsOf B)[k]? = some (List.ofFn (B ⟨k, hk⟩)) := by
    intro B; simp [rowsOf, hk]
  rw [e, e, Option.map_some]
  congr 1
  cases op with
  | swap i j =>
    obtain ⟨hi, hj, hij⟩ := h
    simp only [rowAfter, toMatrix, hi, hj, and_self, dite_eq_left]
    rw [show (rowsOf A).getD j [] = _ from rowsOf_getD A ⟨j, hj⟩,
      show (rowsOf A).getD i [] = _ from rowsOf_getD A ⟨i, hi⟩]
    rw [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
    split_ifs with h1 h2
    · subst h1; congr 1; funext x; simp
    · subst h2; congr 1; funext x; simp
    · congr 1; funext x
      rw [Matrix.submatrix_apply,
        Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2)]
      rfl
  | scale i c =>
    obtain ⟨hi, hc⟩ := h
    simp only [rowAfter, toMatrix, hi, dite_eq_left]
    split_ifs with h1
    · subst h1
      simp only [scaled, List.map_ofFn]
      congr 1; funext x; simp [Matrix.diagonal_mul]
    · congr 1; funext x
      simp [Matrix.diagonal_mul, Function.update, h1]
  | add i j c =>
    obtain ⟨hi, hj, hij⟩ := h
    simp only [rowAfter, toMatrix, hi, hj, and_self, dite_eq_left]
    rw [show (rowsOf A).getD j [] = _ from rowsOf_getD A ⟨j, hj⟩]
    split_ifs with h1
    · subst h1
      apply List.ext_getElem
      · simp [plus]
      · intro x h1 h2
        simp [plus, Matrix.transvection_mul_apply_same]
    · congr 1; funext x
      rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by simpa using h1)]

/-- The elementary matrix of an operation that can be undone is invertible. -/
theorem isUnit_toMatrix (op : RowOp) (h : op.Valid m) : IsUnit (op.toMatrix m) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases op with
  | swap i j =>
    obtain ⟨hi, hj, hij⟩ := h
    simp only [toMatrix, hi, hj, and_self, dite_eq_left, Matrix.swap, Matrix.det_permutation]
    rw [Equiv.Perm.sign_swap (by simpa using hij)]; simp
  | scale i c =>
    obtain ⟨hi, hc⟩ := h
    simp [toMatrix, hi, Finset.prod_update_of_mem, hc]
  | add i j c =>
    obtain ⟨hi, hj, hij⟩ := h
    simp only [toMatrix, hi, hj, and_self, dite_eq_left]
    rw [Matrix.det_transvection_of_ne _ _ (by simpa using hij)]; simp

end RowOp

/-! ### Systems -/

/-- `x` solves the system with the augmented matrix `B` exactly when `A *ᵥ x = b`, where `A` has the
columns of `B` but the last one, which is `b`. -/
theorem solvesSystem_rowsOf (B : Matrix (Fin m) (Fin (n + 1)) ℚ) (x : Fin n → ℚ) :
    SolvesSystem (List.ofFn x) (rowsOf B) ↔
      (B.submatrix id Fin.castSucc) *ᵥ x = fun i => B i (Fin.last n) := by
  have hw := hasWidth_rowsOf B
  rw [SolvesSystem, List.length_ofFn, and_iff_right hw, Solves]
  simp only [rowsOf, List.forall_mem_ofFn_iff]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [List.ofFn_succ', List.concat_eq_append, rowDot_append _ _ _ (by simp)]
  have : rowDot (List.ofFn fun j : Fin n => B i j.castSucc) (List.ofFn x) =
      ∑ j, B i j.castSucc * x j := by
    rw [rowDot, ← List.sum_ofFn]; congr 1
    apply List.ext_getElem <;> simp
  rw [this]
  simp [Matrix.mulVec, dotProduct, sub_eq_zero]

/-- The augmented matrix of the system `A *ᵥ x = b`: the matrix `A` with `b` as its last column. -/
def augment (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Matrix (Fin m) (Fin (n + 1)) ℚ :=
  Matrix.of fun i => Fin.snoc (A i) (b i)

/-- `x` solves the system with the augmented matrix of `A` and `b` exactly when `A *ᵥ x = b`. -/
theorem solvesSystem_augment (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℚ) :
    SolvesSystem (List.ofFn x) (rowsOf (augment A b)) ↔ A *ᵥ x = b := by
  rw [solvesSystem_rowsOf]
  have h1 : (augment A b).submatrix id Fin.castSucc = A := by ext i j; simp [augment]
  have h2 : (fun i => augment A b i (Fin.last n)) = b := by ext i; simp [augment]
  rw [h1, h2]

/-! ### Reduced row echelon form -/

/-- `leading?` is Mathlib's leading entry (`Matrix.IsLeadingEntry`). -/
theorem leading?_eq_some_iff (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (c : Fin n) :
    leading? (List.ofFn (A i)) = some (c : ℕ) ↔ A.IsLeadingEntry i c := by
  rw [leading?, List.findIdx?_eq_some_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn, Fin.eta, decide_eq_true_eq, Matrix.IsLeadingEntry]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨fun j hj => by simpa using h2 j hj, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨c.2, h2, fun j hj => by simpa using h1 ⟨j, hj.trans c.2⟩ hj⟩

/-- A row has no leading entry exactly when it is zero. -/
theorem leading?_eq_none_iff (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    leading? (List.ofFn (A i)) = none ↔ A i = 0 := by
  rw [leading?, List.findIdx?_eq_none_iff]
  simp [List.mem_ofFn, funext_iff]

/-- `IsReduced` is Mathlib's reduced row echelon form (`Matrix.IsReducedRowEchelon`). -/
theorem isReduced_rowsOf (A : Matrix (Fin m) (Fin n) ℚ) :
    IsReduced n (rowsOf A) ↔ A.IsReducedRowEchelon := by
  have hl : ((rowsOf A).map fun r => leading? (r.take n)) =
      List.ofFn fun i => leading? (List.ofFn (A i)) := by
    rw [rowsOf, List.map_ofFn]
    congr 1; funext i
    simp only [Function.comp]
    rw [List.take_of_length_le (by simp)]
  have hlead : ∀ i : Fin m, (∃ c, A.IsLeadingEntry i c ∧ leading? (List.ofFn (A i)) = some c.1) ∨
      (A i = 0 ∧ leading? (List.ofFn (A i)) = none) := by
    intro i
    by_cases h : A i = 0
    · exact .inr ⟨h, (leading?_eq_none_iff A i).2 h⟩
    · obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.1 h
      exact .inl ⟨c, hc, (leading?_eq_some_iff A i c).2 hc⟩
  rw [IsReduced]
  simp only [hl]
  -- the second part
  have h2 : (∀ q ∈ (List.ofFn fun i => leading? (List.ofFn (A i))).zipIdx, ∀ j ∈ q.1,
      ∀ p ∈ (rowsOf A).zipIdx, p.1.getD j 0 = if p.2 = q.2 then 1 else 0) ↔
      ∀ i c, A.IsLeadingEntry i c → ∀ k, A k c = if k = i then 1 else 0 := by
    constructor
    · intro H i c hc k
      have := H (some c.1, i.1) (by
        rw [List.mk_mem_zipIdx_iff_getElem?]
        simp [(leading?_eq_some_iff A i c).2 hc]) c.1 rfl (List.ofFn (A k), k.1) (by
        rw [List.mk_mem_zipIdx_iff_getElem?]; simp [rowsOf])
      simpa [List.getD_eq_getElem?_getD, Fin.ext_iff] using this
    · rintro H ⟨o, i⟩ hi j hj ⟨r, k⟩ hk
      rw [List.mk_mem_zipIdx_iff_getElem?] at hi hk
      obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.1 hk
      simp only [rowsOf, List.length_ofFn] at hi1 hk1
      simp only [rowsOf, List.getElem_ofFn] at hi2 hk2
      subst hk2
      rcases hlead ⟨i, hi1⟩ with ⟨c, hc, he⟩ | ⟨_, he⟩
      · rw [he] at hi2
        subst hi2
        obtain rfl : c.1 = j := by simpa using hj
        simpa [List.getD_eq_getElem?_getD, Fin.ext_iff] using H _ c hc ⟨k, hk1⟩
      · rw [he] at hi2; subst hi2; simp at hj
  rw [h2]
  -- the first part: neighbours
  have h1 : (∀ p ∈ (List.ofFn fun i => leading? (List.ofFn (A i))).zip
      ((List.ofFn fun i => leading? (List.ofFn (A i))).drop 1), match p with
        | (some a, some b) => a < b
        | (none, some _) => False
        | (_, none) => True) ↔
      ∀ (i : ℕ) (hi : i + 1 < m), ∀ c, A.IsLeadingEntry ⟨i + 1, hi⟩ c →
        ∃ d < c, A.IsLeadingEntry ⟨i, by omega⟩ d := by
    rw [List.forall_mem_iff_forall_getElem]
    constructor
    · intro H i hi c hc
      have := H i (by simp; omega)
      simp only [List.getElem_zip, List.getElem_drop, List.getElem_ofFn] at this
      rw [show leading? (List.ofFn (A ⟨1 + i, _⟩)) = some c.1 from
        (leading?_eq_some_iff A _ c).2 (by simpa [Nat.add_comm] using hc)] at this
      rcases hlead ⟨i, by omega⟩ with ⟨d, hd, he⟩ | ⟨_, he⟩
      · rw [he] at this; exact ⟨d, this, hd⟩
      · rw [he] at this; exact this.elim
    · intro H i hi
      simp only [List.length_zip, List.length_ofFn, List.length_drop] at hi
      simp only [List.getElem_zip, List.getElem_drop, List.getElem_ofFn]
      rcases hlead ⟨1 + i, by omega⟩ with ⟨c, hc, he⟩ | ⟨_, he⟩
      · obtain ⟨d, hd, hd'⟩ := H i (by omega) c (by simpa [Nat.add_comm] using hc)
        rw [he, (leading?_eq_some_iff A _ d).2 hd']; exact hd
      · rw [he]; split <;> simp_all
  refine (and_congr_left' h1).trans ?_
  constructor
  · rintro ⟨H1, H2⟩
    -- all rows, not only neighbours
    have key : ∀ (k i : ℕ) (hi : i + (k + 1) < m) (c : Fin n),
        A.IsLeadingEntry ⟨i + (k + 1), hi⟩ c → ∃ d < c, A.IsLeadingEntry ⟨i, by omega⟩ d := by
      intro k
      induction k with
      | zero => exact fun i hi c hc => H1 i hi c hc
      | succ k ih =>
        intro i hi c hc
        obtain ⟨d, hd, hd'⟩ := H1 (i + (k + 1)) (by omega) c hc
        obtain ⟨e, he, he'⟩ := ih i (by omega) d hd'
        exact ⟨e, he.trans hd, he'⟩
    have key' : ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ c, A.IsLeadingEntry i₂ c →
        ∃ d < c, A.IsLeadingEntry i₁ d := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij c hc
      obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by simp at hij; omega⟩
      exact key k i hj c hc
    refine ⟨fun i₁ i₂ hi j hj => ?_, fun i c hc => by simpa using H2 i c hc i,
      fun i₁ i₂ c hi hc => by simpa [hi.ne] using H2 i₂ c hc i₁⟩
    by_contra hne
    obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.1 (fun h => hne (congrFun h j))
    obtain ⟨d, hd, hd'⟩ := key' i₁ i₂ hi c hc
    have hcj : c ≤ j := not_lt.1 fun h => hne (hc.1 j h)
    exact hd'.2 (hj d (hd.trans_le hcj))
  · intro H
    refine ⟨fun i hi c hc => ?_, fun i c hc k => ?_⟩
    · by_contra hcon
      push Not at hcon
      have h0 : ∀ j ≤ c, A ⟨i, by omega⟩ j = 0 := by
        by_contra h
        push Not at h
        obtain ⟨j, hj, hj'⟩ := h
        obtain ⟨d, hd⟩ := row_ne_zero_iff_exists_isLeadingEntry.1
          (fun h => hj' (congrFun h j))
        have hdj : d ≤ j := not_lt.1 fun h => hj' (hd.1 j h)
        rcases (hdj.trans hj).lt_or_eq with h | rfl
        · exact hcon d h hd
        · have := H.eq_zero (i₁ := ⟨i, by omega⟩) (i₂ := ⟨i + 1, hi⟩) (by simp) hc
          exact hd.2 this
      exact hc.2 (H.isRowEchelon (i₁ := ⟨i, by omega⟩) (by simp) fun j hj => h0 j hj.le)
    · split_ifs with h
      · subst h; exact H.eq_one hc
      · exact H.eq_zero_of_ne_of_isLeadingEntry h hc

/-- A product with an augmented matrix is the augmented matrix of the products. -/
theorem mul_augment (P : Matrix (Fin m) (Fin m) ℚ) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : P * augment A b = augment (P * A) (P *ᵥ b) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [augment, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- When the left side of an augmented matrix is reduced, the matrix on this side is. -/
theorem isReduced_of_augment {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (h : IsReduced n (rowsOf (augment A b))) : IsReduced n (rowsOf A) := by
  have hr : ∀ i, List.ofFn (augment A b i) = List.ofFn (A i) ++ [b i] := fun i => by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [augment]
  have hl : ((rowsOf (augment A b)).map fun r => leading? (r.take n)) =
      (rowsOf A).map fun r => leading? (r.take n) := by
    simp only [rowsOf, List.map_ofFn]
    congr 1
    funext i
    simp [hr, -List.ofFn_succ, List.take_of_length_le]
  rw [IsReduced] at h ⊢
  simp only [hl] at h
  refine ⟨h.1, fun q hq j hj p hp => ?_⟩
  -- a leading entry is in one of the first `n` columns
  have hjn : j < n := by
    obtain ⟨r, -, hr'⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hq)
    rw [← hr', leading?, Option.mem_def, List.findIdx?_eq_some_iff_getElem] at hj
    exact hj.1.trans_le (by simp)
  obtain ⟨r, k⟩ := p
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hp)
  have hk' : k < m := by simpa using hk
  have := h.2 q hq j hj (List.ofFn (augment A b ⟨k, hk'⟩), k) (by
    rw [List.mk_mem_zipIdx_iff_getElem?]; simp [rowsOf, hk'])
  rw [← this]
  simp [rowsOf, hr, List.getD_eq_getElem?_getD, List.getElem?_append_left, hjn, -List.ofFn_succ]

/-! ### The algorithm of Gauss and Jordan ends in a reduced matrix -/

/-- The entry `(i, j)` of a list of rows, and zero outside of them. -/
private def entryAt (M : RatRows) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

private theorem getElem?_eq_getD {M : RatRows} {i : ℕ} (h : i < M.length) :
    M[i]? = some (M.getD i []) := by
  simp [List.getD, h]

private theorem entryAt_apply (op : RowOp) {M : RatRows} {k : ℕ} (hk : k < M.length) (j : ℕ) :
    entryAt (op.apply M) k j = (op.rowAfter M k (M.getD k [])).getD j 0 := by
  have := op.getElem?_apply M k
  rw [getElem?_eq_getD hk, Option.map_some] at this
  rw [entryAt, List.getD_eq_getElem?_getD (l := op.apply M), this, Option.getD_some]

private theorem entryAt_swap {M : RatRows} {a b k : ℕ} (hk : k < M.length) (j : ℕ) :
    entryAt ((RowOp.swap a b).apply M) k j =
      if k = a then entryAt M b j else if k = b then entryAt M a j else entryAt M k j := by
  rw [entryAt_apply _ hk, RowOp.rowAfter]
  split_ifs <;> rfl

private theorem entryAt_scale {M : RatRows} {a k : ℕ} (c : ℚ) (hk : k < M.length) (j : ℕ) :
    entryAt ((RowOp.scale a c).apply M) k j =
      if k = a then c * entryAt M k j else entryAt M k j := by
  rw [entryAt_apply _ hk, RowOp.rowAfter]
  split_ifs
  · simp only [RowOp.scaled, entryAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (M[k]?.getD [])[j]? <;> simp
  · rfl

private theorem entryAt_add {M : RatRows} {w a b k : ℕ} (hw : HasWidth w M) (c : ℚ)
    (hk : k < M.length) (hb : b < M.length) (j : ℕ) :
    entryAt ((RowOp.add a b c).apply M) k j =
      if k = a then entryAt M k j + c * entryAt M b j else entryAt M k j := by
  rw [entryAt_apply _ hk, RowOp.rowAfter]
  split_ifs
  · have h1 := hw _ (List.mem_of_getElem? (getElem?_eq_getD hk))
    have h2 := hw _ (List.mem_of_getElem? (getElem?_eq_getD hb))
    simp only [RowOp.plus, entryAt]
    generalize M.getD k [] = r at h1
    generalize M.getD b [] = s at h2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    by_cases hj : j < w
    · simp [List.getElem?_eq_getElem (h1 ▸ hj), List.getElem?_eq_getElem (h2 ▸ hj)]
    · simp [List.getElem?_eq_none (h1 ▸ not_lt.1 hj), List.getElem?_eq_none (h2 ▸ not_lt.1 hj)]
  · rfl

private theorem length_applyAll (ops : List RowOp) (M : RatRows) :
    (Elimination.applyAll M ops).length = M.length := by
  induction ops generalizing M with
  | nil => rfl
  | cons o ops ih => exact (ih _).trans (RowOp.length_apply _ _)

private theorem hasWidth_applyAll {ops : List RowOp} {M : RatRows} {w : ℕ} (hw : HasWidth w M)
    (h : ∀ op ∈ ops, op.Valid M.length) : HasWidth w (Elimination.applyAll M ops) := by
  induction ops generalizing M with
  | nil => exact hw
  | cons o ops ih =>
    exact ih (RowOp.hasWidth_apply (h o (List.mem_cons_self ..)) hw) fun p hp => by
      rw [RowOp.length_apply]; exact h p (List.mem_cons_of_mem _ hp)

private theorem applyAll_append (ops ops' : List RowOp) (M : RatRows) :
    Elimination.applyAll M (ops ++ ops') =
      Elimination.applyAll (Elimination.applyAll M ops) ops' :=
  List.foldl_append ..

/-- Multiples of one row are added to other rows. -/
private theorem entryAt_clear {w row : ℕ} (x : ℕ → ℚ) (L : List ℕ) (hL : L.Nodup) {M : RatRows}
    (hw : HasWidth w M) (hrow : row < M.length) (hlt : ∀ i ∈ L, i < M.length) {k : ℕ}
    (hk : k < M.length) (j : ℕ) :
    entryAt (Elimination.applyAll M (L.filterMap fun i =>
      if i = row || x i = 0 then none else some (.add i row (-x i)))) k j =
      if k ∈ L ∧ k ≠ row then entryAt M k j - x k * entryAt M row j else entryAt M k j := by
  induction L generalizing M with
  | nil => simp [Elimination.applyAll]
  | cons i L ih =>
    obtain ⟨hi, hL'⟩ := List.nodup_cons.1 hL
    have hlt' : ∀ i ∈ L, i < M.length := fun i h => hlt i (List.mem_cons_of_mem _ h)
    by_cases h : i = row ∨ x i = 0
    · rw [List.filterMap_cons_none (by rw [ite_eq_left (by simpa using h)]), ih hL' hw hrow hlt' hk]
      by_cases hki : k = i
      · subst hki
        rcases h with rfl | h
        · simp
        · simp [hi, h]
      · simp [hki]
    · obtain ⟨h1, h2⟩ := not_or.1 h
      have hil := hlt i (List.mem_cons_self ..)
      rw [List.filterMap_cons_some (b := .add i row (-x i)) (by simp [h1, h2])]
      have hv : (RowOp.add i row (-x i)).Valid M.length := ⟨hil, hrow, h1⟩
      change entryAt (Elimination.applyAll ((RowOp.add i row (-x i)).apply M) _) k j = _
      rw [ih hL' (RowOp.hasWidth_apply hv hw) (by simpa using hrow) (by simpa using hlt')
        (by simpa using hk), entryAt_add hw _ hk hrow, entryAt_add hw _ hrow hrow]
      by_cases hki : k = i
      · subst hki
        simp [hi, h1, sub_eq_add_neg]
      · simp [hki, Ne.symm h1]

/-- The property that the first `col` columns are done: the rows before `row` have leading entries
in the columns `p`, and the other ones start with `col` zeros. -/
private structure Done (M : RatRows) (row col : ℕ) (p : ℕ → ℕ) : Prop where
  row_le : row ≤ M.length
  lt : ∀ i < row, p i < col
  mono : ∀ i k, i < k → k < row → p i < p k
  zero : ∀ i < row, ∀ j < p i, entryAt M i j = 0
  pivot : ∀ i < row, ∀ k < M.length, entryAt M k (p i) = if k = i then 1 else 0
  rest : ∀ k, row ≤ k → k < M.length → ∀ j < col, entryAt M k j = 0

/-- The step of the algorithm for one column with a row that goes up. -/
private theorem Done.step {M N : RatRows} {row col q : ℕ} {p : ℕ → ℕ} (h : Done M row col p)
    (hq : row ≤ q) (hq' : q < M.length) (hc : entryAt M q col ≠ 0) (hN : N.length = M.length)
    (hrow : ∀ j, entryAt N row j = (entryAt M q col)⁻¹ * entryAt M q j)
    (hother : ∀ k < M.length, k ≠ row → ∀ j, entryAt N k j =
      entryAt M (if k = q then row else k) j -
        entryAt M (if k = q then row else k) col * entryAt N row j) :
    Done N (row + 1) (col + 1) (Function.update p row col) := by
  have hup : ∀ i < row, Function.update p row col i = p i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hrow0 : ∀ j < col, entryAt N row j = 0 := fun j hj => by
    rw [hrow, h.rest q hq hq' j hj, mul_zero]
  have hrl : row < M.length := hq.trans_lt hq'
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [hup i hi]; exact (h.lt i hi).trans (Nat.lt_succ_self _)
    · simp
  · intro i k hik hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hup i (hik.trans hk), hup k hk]; exact h.mono i k hik hk
    · rw [hup i hik, Function.update_self]; exact h.lt i hik
  · intro i hi j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [hup i hi] at hj
      rw [hother i (by omega) hi.ne, ite_eq_right (by omega), h.zero i hi j hj,
        hrow0 j (hj.trans (h.lt i hi))]
      simp
    · rw [Function.update_self] at hj; exact hrow0 j hj
  · intro i hi k hk
    rw [hN] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [hup i hi]
      by_cases hkr : k = row
      · subst hkr
        rw [hrow0 _ (h.lt i hi), ite_eq_right hi.ne']
      · rw [hother k hk hkr, hrow0 _ (h.lt i hi), mul_zero, sub_zero]
        split_ifs with h1 h2 h2
        · omega
        · rw [h.pivot i hi row hrl, ite_eq_right hi.ne']
        · rw [h.pivot i hi k hk, ite_eq_left h2]
        · rw [h.pivot i hi k hk, ite_eq_right h2]
    · rw [Function.update_self]
      have h1 : entryAt N i col = 1 := by rw [hrow, inv_mul_cancel₀ hc]
      split_ifs with hki
      · rw [hki, h1]
      · rw [hother k hk hki, h1]; simp
  · intro k hk hk' j hj
    rw [hN] at hk'
    have hkr : k ≠ row := by omega
    rw [hother k hk' hkr]
    have h2 : ∀ j < col, entryAt M (if k = q then row else k) j = 0 := fun j hj => by
      split_ifs
      · exact h.rest row le_rfl hrl j hj
      · exact h.rest k (by omega) hk' j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [h2 j hj, hrow0 j hj]; simp
    · rw [hrow, inv_mul_cancel₀ hc]; simp

private theorem Done.isReduced {M : RatRows} {row n : ℕ} {p : ℕ → ℕ} (h : Done M row n p) :
    IsReduced n M := by
  have hl : ∀ i < M.length,
      leading? ((M.getD i []).take n) = if i < row then some (p i) else none := by
    intro i hi
    have hg : ∀ j < n, ((M.getD i []).take n)[j]?.getD 0 = entryAt M i j := fun j hj => by
      rw [List.getElem?_take_of_lt hj, entryAt, List.getD_eq_getElem?_getD (l := M.getD i [])]
    split_ifs with hir
    · have hp := h.pivot i hir i hi
      rw [ite_eq_left rfl, ← hg _ (h.lt i hir)] at hp
      have hlt : p i < ((M.getD i []).take n).length := by
        by_contra hcon
        rw [List.getElem?_eq_none (not_lt.1 hcon)] at hp
        simp at hp
      rw [leading?, List.findIdx?_eq_some_iff_getElem]
      refine ⟨hlt, ?_, fun j hj => ?_⟩
      · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hp
        rw [hp]; decide
      · have := hg j (hj.trans (h.lt i hir))
        rw [h.zero i hir j hj, List.getElem?_eq_getElem (hj.trans hlt), Option.getD_some] at this
        rw [this]; decide
    · rw [leading?, List.findIdx?_eq_none_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      have hjn : j < n := lt_of_lt_of_le hj (List.length_take_le _ _)
      have := hg j hjn
      rw [h.rest i (not_lt.1 hir) hi j hjn, List.getElem?_eq_getElem hj, Option.getD_some] at this
      rw [this]; decide
  have hleads : ∀ i (hi : i < M.length),
      leading? (M[i].take n) = if i < row then some (p i) else none := fun i hi => by
    rw [← hl i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨?_, ?_⟩
  · rw [List.forall_mem_iff_forall_getElem]
    intro i hi
    simp only [List.length_zip, List.length_map, List.length_drop] at hi
    simp only [List.getElem_zip, List.getElem_drop, List.getElem_map]
    rw [hleads i (by omega), hleads (1 + i) (by omega)]
    by_cases h1 : 1 + i < row
    · rw [ite_eq_left (show i < row by omega), ite_eq_left h1]
      exact h.mono i (1 + i) (by omega) h1
    · rw [ite_eq_right h1]
      split <;> simp_all
  · rintro ⟨o, i⟩ hq j hj ⟨r, k⟩ hk
    rw [List.mk_mem_zipIdx_iff_getElem?] at hq hk
    obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.1 hq
    simp only [List.length_map] at hi
    simp only [List.getElem_map, hleads i hi] at hi'
    subst hi'
    split_ifs at hj with hir
    · obtain rfl : p i = j := by simpa using hj
      obtain ⟨hk1, -⟩ := List.getElem?_eq_some_iff.1 hk
      have := h.pivot i hir k hk1
      rwa [entryAt, List.getD_eq_getElem?_getD (l := M), hk, Option.getD_some] at this
    · simp at hj

namespace Elimination

/-- Every operation of `gaussFrom` can be undone. -/
theorem gaussFrom_valid (fuel col row : ℕ) (M : RatRows) :
    ∀ op ∈ (gaussFrom fuel col row M).flatten, op.Valid M.length := by
  have hall : ∀ (ops : List RowOp) (M : RatRows), (applyAll M ops).length = M.length := by
    intro ops
    induction ops with
    | nil => intro M; rfl
    | cons o ops ih => intro M; exact (ih _).trans (RowOp.length_apply _ _)
  induction fuel generalizing col row M with
  | zero => simp [gaussFrom]
  | succ fuel ih =>
    intro op hop
    simp only [gaussFrom] at hop
    split at hop
    · exact ih _ _ _ op hop
    · next p hp =>
      have hmem := List.mem_of_find?_eq_some hp
      have hne : (M.getD p []).getD col 0 ≠ 0 := by simpa using List.find?_some hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
      simp only [List.length_drop, List.length_range] at hk
      simp only [List.getElem_drop, List.getElem_range] at hop hne
      rw [PILean.Topology.withReduced_eq, List.flatten_append, List.mem_append] at hop
      rcases hop with hop | hop
      · obtain ⟨s, hs, hop⟩ := List.mem_flatten.1 hop
        have hs := (List.mem_filter.1 hs).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · split_ifs at hop with h
          · simp at hop
          · obtain rfl := List.mem_singleton.1 hop
            exact ⟨by omega, by omega, fun h' => h h'.symm⟩
        · split_ifs at hop with h
          · simp at hop
          · obtain rfl := List.mem_singleton.1 hop
            exact ⟨by omega, inv_ne_zero hne⟩
        · obtain ⟨i, hi, he⟩ := List.mem_filterMap.1 hop
          have hi := List.mem_range.1 hi
          split_ifs at he with h1 h2
          all_goals
            obtain rfl := Option.some.inj he
            simp only at *
            exact ⟨hi, by omega, by intro h'; simp_all⟩
      · simpa only [hall] using ih _ _ _ op hop

private theorem flatten_filter_ne_nil {α : Type*} (l : List (List α)) :
    (l.filter (!·.isEmpty)).flatten = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

private theorem isReduced_gaussFrom {w n : ℕ} : ∀ (fuel col row : ℕ) (M : RatRows) (p : ℕ → ℕ),
    col + fuel = n → HasWidth w M → Done M row col p →
      IsReduced n (applyAll M (gaussFrom fuel col row M).flatten) := by
  intro fuel
  induction fuel with
  | zero =>
    intro col row M p hn _ h
    obtain rfl : col = n := by omega
    exact h.isReduced
  | succ fuel ih =>
    intro col row M p hn hw h
    simp only [gaussFrom]
    split
    · next hp =>
      refine ih (col + 1) row M p (by omega) hw ⟨h.row_le, fun i hi => (h.lt i hi).trans
        (Nat.lt_succ_self _), h.mono, h.zero, h.pivot, fun k hk hk' j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h.rest k hk hk' j hj
      · have := List.find?_eq_none.1 hp k (List.mem_iff_getElem.2 ⟨k - row, by simp; omega, by
          simp; omega⟩)
        simpa [entryAt] using this
    · next q hp =>
      have hmem := List.mem_of_find?_eq_some hp
      have hne : entryAt M q col ≠ 0 := by simpa [entryAt] using List.find?_some hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
      simp only [List.length_drop, List.length_range] at hk
      simp only [List.getElem_drop, List.getElem_range] at hne ⊢
      rw [PILean.Topology.withReduced_eq, List.flatten_append, flatten_filter_ne_nil]
      set q := row + k with hq
      have hrl : row < M.length := by omega
      set s₁ : List RowOp := if q = row then [] else [.swap row q] with hs₁
      set c := (M.getD q []).getD col 0 with hcdef
      set s₂ : List RowOp := if c = 1 then [] else [.scale row c⁻¹] with hs₂
      set x : ℕ → ℚ := fun i => if i = q then (M.getD row []).getD col 0
        else (M.getD i []).getD col 0 with hx
      set s₃ : List RowOp := (List.range M.length).filterMap fun i =>
        if i = row || x i = 0 then none else some (.add i row (-x i)) with hs₃
      have hcat : [s₁, s₂, s₃].flatten = s₁ ++ s₂ ++ s₃ := by simp
      have hv₁ : ∀ op ∈ s₁, op.Valid M.length := by
        intro op hop
        rw [hs₁] at hop
        split_ifs at hop with h1
        · simp at hop
        · obtain rfl := List.mem_singleton.1 hop
          exact ⟨hrl, by omega, fun h => h1 h.symm⟩
      have hv₂ : ∀ op ∈ s₂, op.Valid M.length := by
        intro op hop
        rw [hs₂] at hop
        split_ifs at hop with h1
        · simp at hop
        · obtain rfl := List.mem_singleton.1 hop
          exact ⟨hrl, inv_ne_zero hne⟩
      have hv₃ : ∀ op ∈ s₃, op.Valid M.length := by
        intro op hop
        obtain ⟨i, hi, he⟩ := List.mem_filterMap.1 hop
        split_ifs at he with h1
        obtain rfl := Option.some.inj he
        exact ⟨List.mem_range.1 hi, hrl, fun h => h1 (by simp [h])⟩
      set M₁ := applyAll M s₁ with hM₁
      set M₂ := applyAll M₁ s₂ with hM₂
      set N := applyAll M₂ s₃ with hN
      have hl₁ : M₁.length = M.length := length_applyAll _ _
      have hl₂ : M₂.length = M.length := (length_applyAll _ _).trans hl₁
      have hw₁ : HasWidth w M₁ := hasWidth_applyAll hw hv₁
      have hw₂ : HasWidth w M₂ := hasWidth_applyAll hw₁ (by rwa [hl₁])
      have hNM : applyAll M (s₁ ++ s₂ ++ s₃) = N := by
        rw [applyAll_append, applyAll_append]
      rw [hcat, applyAll_append, hNM]
      have e₁ : ∀ k < M.length, ∀ j, entryAt M₁ k j =
          entryAt M (if k = row then q else if k = q then row else k) j := by
        intro k hk j
        rw [hM₁, hs₁]
        split_ifs with h1 h2 h3 h3
        · rw [h1, h2]; rfl
        · have : k = row := by omega
          omega
        · rfl
        all_goals
          change entryAt ((RowOp.swap row q).apply M) k j = _
          rw [entryAt_swap hk]
          simp_all
      have e₂ : ∀ k < M.length, ∀ j, entryAt M₂ k j =
          if k = row then c⁻¹ * entryAt M₁ k j else entryAt M₁ k j := by
        intro k hk j
        rw [hM₂, hs₂]
        by_cases h1 : c = 1
        · rw [ite_eq_left h1, h1]; simp [applyAll]
        · rw [ite_eq_right h1]
          exact entryAt_scale _ (by rwa [hl₁]) j
      have e₃ : ∀ k < M.length, ∀ j, entryAt N k j =
          if k ≠ row then entryAt M₂ k j - x k * entryAt M₂ row j else entryAt M₂ k j := by
        intro k hk j
        rw [hN, hs₃, entryAt_clear x _ List.nodup_range hw₂ (by omega)
          (by simp [hl₂]) (by omega)]
        simp [hk]
      have hrow : ∀ j, entryAt N row j = (entryAt M q col)⁻¹ * entryAt M q j := fun j => by
        rw [e₃ row hrl, ite_eq_right (by simp), e₂ row hrl, ite_eq_left rfl, e₁ row hrl,
          ite_eq_left rfl]
        rfl
      refine ih (col + 1) (row + 1) N _ (by omega) (hasWidth_applyAll hw₂ (by rwa [hl₂]))
        (h.step (by omega) (by omega) hne ((length_applyAll _ _).trans hl₂) hrow ?_)
      intro k hk hkr j
      have hrow' : entryAt M₂ row j = entryAt N row j := by rw [e₃ row hrl, ite_eq_right (by simp)]
      rw [e₃ k hk, ite_eq_left hkr, hrow', e₂ k hk, ite_eq_right hkr, e₁ k hk, ite_eq_right hkr]
      congr 2
      simp only [hx]
      split_ifs <;> rfl

/-- The algorithm of Gauss and Jordan ends in a matrix whose first `n` columns are in reduced row
echelon form, for every matrix with rows of one length. -/
theorem isReduced_gauss {M : RatRows} {w : ℕ} (hw : HasWidth w M) (n : ℕ) :
    IsReduced n (gauss M n).last :=
  isReduced_gaussFrom n 0 0 M id (by omega) hw
    ⟨Nat.zero_le _, by simp, by simp, by simp, by simp, by simp⟩

/-! ### The matrices of the picture -/

private theorem matricesFrom_spec (steps : List (List RowOp)) (M : RatRows) :
    (∀ N ∈ M :: matricesFrom M steps, ∃ ops, ops <+: steps.flatten ∧ N = applyAll M ops) ∧
      (M :: matricesFrom M steps).getLast? = some (applyAll M steps.flatten) := by
  induction steps generalizing M with
  | nil => simp [matricesFrom, applyAll]
  | cons s ss ih =>
    simp only [matricesFrom, PILean.Topology.withReduced_eq, List.flatten_cons]
    obtain ⟨h1, h2⟩ := ih (applyAll M s)
    refine ⟨fun N hN => ?_, ?_⟩
    · rcases List.mem_cons.1 hN with rfl | hN
      · exact ⟨[], List.nil_prefix, rfl⟩
      · obtain ⟨ops, ho, rfl⟩ := h1 N hN
        exact ⟨s ++ ops, (List.prefix_append_right_inj s).2 ho, (applyAll_append ..).symm⟩
    · rw [List.getLast?_cons_cons, h2, applyAll_append]

/-- Each matrix of the picture comes from the first one by some of the row operations. -/
theorem exists_of_mem_matrices (E : Elimination) {M : RatRows} (h : M ∈ E.matrices) :
    ∃ ops, ops <+: E.steps.flatten ∧ M = applyAll E.start ops :=
  (matricesFrom_spec E.steps E.start).1 M h

/-- The last matrix of the picture is `E.last`. -/
theorem getLast?_matrices (E : Elimination) : E.matrices.getLast? = some E.last :=
  (matricesFrom_spec E.steps E.start).2

end Elimination

/-! ### The elimination of a system and of a matrix -/

namespace Elimination

/-- The elimination of the system `A *ᵥ x = b`: the algorithm of Gauss and Jordan on the augmented
matrix, with a line before the right side. -/
def ofSystem (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Elimination :=
  { gauss (rowsOf (augment A b)) n with bar := some n }

/-- The elimination of a matrix: the algorithm of Gauss and Jordan on all columns. -/
def ofMatrix (A : Matrix (Fin m) (Fin n) ℚ) : Elimination := gauss (rowsOf A) n

/-- **Each matrix of the picture has exactly the solutions of `A *ᵥ x = b`.** -/
theorem ofSystem_solutions (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {M : RatRows}
    (hM : M ∈ (ofSystem A b).matrices) (x : Fin n → ℚ) :
    SolvesSystem (List.ofFn x) M ↔ A *ᵥ x = b := by
  obtain ⟨ops, ho, rfl⟩ := exists_of_mem_matrices _ hM
  have := solvesSystem_last ⟨rowsOf (augment A b), [ops], none, .paren, false, 4⟩ (List.ofFn x)
    (by simpa using hasWidth_rowsOf (augment A b)) fun op hop => by
      refine gaussFrom_valid n 0 0 _ op (ho.subset ?_)
      simpa using hop
  simp only [last, List.flatten_cons, List.flatten_nil, List.append_nil] at this
  exact this.trans (solvesSystem_augment A b x)

/-- The left side of the last matrix of the picture is in reduced row echelon form. -/
theorem ofSystem_isReduced (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsReduced n (ofSystem A b).last :=
  isReduced_gauss (hasWidth_rowsOf (augment A b)) n

private theorem applyAll_rowsOf (ops : List RowOp) (h : ∀ op ∈ ops, op.Valid m)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ P : GL (Fin m) ℚ, applyAll (rowsOf A) ops = rowsOf ((P : Matrix (Fin m) (Fin m) ℚ) * A) := by
  induction ops generalizing A with
  | nil => exact ⟨1, by simp [applyAll]⟩
  | cons op ops ih =>
    have h1 := h op (List.mem_cons_self ..)
    obtain ⟨P, hP⟩ := ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) (op.toMatrix m * A)
    obtain ⟨U, hU⟩ := op.isUnit_toMatrix h1
    refine ⟨P * U, ?_⟩
    rw [applyAll, List.foldl_cons, RowOp.apply_rowsOf op h1]
    change applyAll _ ops = _
    rw [hP, Units.val_mul, hU, Matrix.mul_assoc]

/-- **The left side of the last matrix of the picture is the reduced row echelon form of `A`**: the
last matrix is the augmented matrix of the system `(P * A) *ᵥ x = P *ᵥ b` with an invertible
matrix `P`. -/
theorem ofSystem_last (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ P : GL (Fin m) ℚ, (ofSystem A b).last =
        rowsOf (augment ((P : Matrix (Fin m) (Fin m) ℚ) * A) (P.1 *ᵥ b)) ∧
      ((P : Matrix (Fin m) (Fin m) ℚ) * A).IsReducedRowEchelon := by
  obtain ⟨P, hP⟩ := applyAll_rowsOf (ofSystem A b).steps.flatten (fun op hop => by
    simpa [ofSystem, gauss] using gaussFrom_valid _ _ _ _ op hop) (augment A b)
  have hl : (ofSystem A b).last = rowsOf (augment ((P : Matrix (Fin m) (Fin m) ℚ) * A)
      (P.1 *ᵥ b)) := by
    rw [← mul_augment]; exact hP
  refine ⟨P, hl, (isReduced_rowsOf _).1 (isReduced_of_augment (b := P.1 *ᵥ b) ?_)⟩
  rw [← hl]
  exact ofSystem_isReduced A b

/-- The last matrix of the picture is `P * A` with an invertible matrix `P`, and it is in reduced
row echelon form. -/
theorem ofMatrix_last (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ P : GL (Fin m) ℚ, (ofMatrix A).last = rowsOf ((P : Matrix (Fin m) (Fin m) ℚ) * A) ∧
      ((P : Matrix (Fin m) (Fin m) ℚ) * A).IsReducedRowEchelon := by
  obtain ⟨P, hP⟩ := applyAll_rowsOf (ofMatrix A).steps.flatten (fun op hop => by
    simpa [ofMatrix, gauss] using gaussFrom_valid _ _ _ _ op hop) A
  refine ⟨P, hP, (isReduced_rowsOf _).1 ?_⟩
  rw [← hP]
  exact isReduced_gauss (hasWidth_rowsOf A) n

/-- **The rank of `A` is the number of the rows with a leading entry in the last matrix of the
picture.** -/
theorem ofMatrix_rank (A : Matrix (Fin m) (Fin n) ℚ) :
    A.rank = ((ofMatrix A).last.filter fun r => (leading? r).isSome).length := by
  obtain ⟨P, hP, he⟩ := ofMatrix_last A
  rw [hP]
  set B := (P : Matrix (Fin m) (Fin m) ℚ) * A with hB
  have hr : A.rank = B.rank :=
    (Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)).symm
  classical
  let l : Fin m → WithTop (Fin n) := fun i =>
    if h : ∃ c, B.IsLeadingEntry i c then (h.choose : WithTop (Fin n)) else ⊤
  have hl : B.IsPivotedBy l := by
    refine ⟨he.isRowEchelon, fun i => ?_⟩
    by_cases h : ∃ c, B.IsLeadingEntry i c
    · simp only [l, h, dite_true, WithTop.coe_lt_coe, WithTop.coe_inj]
      exact ⟨h.choose_spec.1, fun c hc => hc ▸ h.choose_spec.2⟩
    · have h0 : B i = 0 := by
        by_contra h'; exact h (row_ne_zero_iff_exists_isLeadingEntry.1 h')
      simp only [l, h, dite_false]
      exact ⟨fun j _ => congrFun h0 j, fun c hc => by simp at hc⟩
  rw [hr, hl.rank_eq, ← List.countP_eq_length_filter, rowsOf, List.countP_ofFn]
  congr 1
  ext i
  by_cases h : ∃ c, B.IsLeadingEntry i c
  · obtain ⟨c, hc⟩ := id h
    simp [l, h, (leading?_eq_some_iff B i c).2 hc]
  · have h0 : B i = 0 := by
      by_contra h'; exact h (row_ne_zero_iff_exists_isLeadingEntry.1 h')
    simp [l, h, (leading?_eq_none_iff B i).2 h0]

end Elimination

end PILean.Logic
