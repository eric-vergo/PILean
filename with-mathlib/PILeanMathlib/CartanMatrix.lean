/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import PILean.Algebra.Dynkin

/-!
# Dynkin diagrams of Mathlib's Cartan matrices

A matrix `A : Matrix (Fin n) (Fin n) ℤ` is drawn by `A.dynkin`:

```
(CartanMatrix.E 8).dynkin
(CartanMatrix.B 5).dynkin (labels := .roots)
```

`PILean.Algebra.Cartan.ofMatrix` is the matrix as PILean's data, and the diagram draws its bonds.
`Cartan.mem_bonds_ofMatrix` says what they are: two vertices are joined exactly when the entry is
not zero, and the sign of the bond (its lines and its arrow) is that of the two entries. Both sides
have the entry `⟨αᵢ, αⱼ^∨⟩` in row `i` and column `j`.

PILean draws every generalized Cartan matrix, so a finite Cartan matrix of Mathlib
(`Matrix.IsFiniteCartan`) is never refused (`Matrix.IsFiniteCartan.isCartan`). The converse is
false: affine matrices are drawn too. A matrix that is not a Cartan matrix is a problem of the
picture.

The matrices of PILean's types `Dynkin.A n`, …, `Dynkin.G` are those of Mathlib, for every rank.

Mathlib makes a root system from a finite Cartan matrix. The theorems
`CartanMatrix.isFiniteCartan_A`, …, `CartanMatrix.isFiniteCartan_G₂` say that the named matrices are
finite: `A n`, `B n`, `C n` and `D n` for every `n`, and `E n` for `n ≤ 8`.

## Main definitions

* `PILean.Algebra.Cartan.ofMatrix`, `Matrix.dynkin`: a matrix of Mathlib as data, and its diagram.
* `Matrix.GramCertificate`: a decidable reason that a matrix is a finite Cartan matrix.

## Main results

* `PILean.Algebra.Cartan.mem_bonds_ofMatrix`: what is drawn between two vertices.
* `PILean.Algebra.Cartan.isCartan_ofMatrix`: the matrices that are not refused.
* `PILean.Algebra.Cartan.eq_of_bonds_eq`: a finite Cartan matrix is determined by its diagram.
* `PILean.Algebra.nonempty_equiv_of_bonds_eq`, `nonempty_lieEquiv_of_bonds_eq`: root systems, and
  simple Lie algebras, with the same diagram are isomorphic.
* `PILean.Algebra.DynkinType.cartan_A`, …, `cartan_G`: PILean's types and Mathlib's matrices.
* `Matrix.GramCertificate.isFiniteCartan`, `CartanMatrix.isFiniteCartan_A`, …,
  `CartanMatrix.isFiniteCartan_G₂`: the named matrices are finite Cartan matrices.
-/

open Matrix

namespace PILean.Algebra

/-! ### The conversion -/

namespace Cartan

variable {n : ℕ}

/-- A matrix of Mathlib as the data of a Dynkin diagram. -/
def ofMatrix (A : Matrix (Fin n) (Fin n) ℤ) : Cartan :=
  .ofFn n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The diagram has a vertex for each row. -/
@[simp] theorem size_ofMatrix (A : Matrix (Fin n) (Fin n) ℤ) : (ofMatrix A).size = n := by
  simp [ofMatrix]

/-- The entries are those of the matrix. -/
@[simp] theorem entry_ofMatrix (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (ofMatrix A).entry i j = A i j := by
  simp [ofMatrix, entry_ofFn i.2 j.2]

/-- Two matrices with the same data are equal. -/
theorem ofMatrix_injective : Function.Injective (ofMatrix (n := n)) := fun A B h => by
  ext i j
  rw [← entry_ofMatrix A, h, entry_ofMatrix]

/-- PILean accepts exactly the generalized Cartan matrices: 2 on the diagonal, no positive entry
elsewhere, and zeros in symmetric places. -/
theorem isCartan_ofMatrix (A : Matrix (Fin n) (Fin n) ℤ) :
    (ofMatrix A).IsCartan ↔
      (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ ∀ i j, A i j = 0 ↔ A j i = 0 := by
  unfold IsCartan
  rw [size_ofMatrix]
  constructor
  · rintro ⟨-, h⟩
    have key (i j : Fin n) := h i i.2 j j.2
    simp only [entry_ofMatrix, Fin.val_inj] at key
    refine ⟨fun i => by simpa using key i i, fun i j hij => ?_, fun i j => ?_⟩
    · have := key i j
      rw [ite_eq_right hij] at this
      exact this.1
    · by_cases hij : i = j
      · rw [hij]
      · have := key i j
        rw [ite_eq_right hij] at this
        exact this.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun i hi j hj => ?_⟩
    · intro r hr
      simp only [ofMatrix, ofFn, List.mem_map] at hr
      obtain ⟨_, -, rfl⟩ := hr
      simp
    · have e1 := entry_ofMatrix A ⟨i, hi⟩ ⟨j, hj⟩
      have e2 := entry_ofMatrix A ⟨j, hj⟩ ⟨i, hi⟩
      simp only at e1 e2
      split
      · next h =>
        subst h
        rw [e1]
        exact h1 _
      · next h =>
        rw [e1, e2]
        exact ⟨h2 _ _ (by simpa using h), h3 _ _⟩

/-- A finite Cartan matrix of Mathlib is never refused. -/
theorem _root_.Matrix.IsFiniteCartan.isCartan {A : Matrix (Fin n) (Fin n) ℤ}
    (h : A.IsFiniteCartan) : (ofMatrix A).IsCartan :=
  (isCartan_ofMatrix A).2 ⟨h.diag, h.offDiag_nonpos, h.zero_comm⟩

/-- **What is drawn between two vertices**: a bond exactly when the entry is not zero, with the sign
of the two entries. -/
theorem mem_bonds_ofMatrix (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (s : BondSign) :
    (((i : ℕ), (j : ℕ)), s) ∈ (ofMatrix A).bonds ↔
      i < j ∧ A i j ≠ 0 ∧ s = BondSign.ofEntries (A i j) (A j i) := by
  simp only [bonds, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, bondAt]
  constructor
  · rintro ⟨p, hp, b, hb, rfl, rfl⟩
    rw [mem_pairs] at hp
    simp only [entry_ofMatrix] at hb
    split at hb
    · cases hb
    · next h =>
      cases hb
      exact ⟨hp.1, h, rfl⟩
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨(i, j), mem_pairs.2 ⟨h1, by rw [size_ofMatrix]; exact j.2⟩, _,
      by simp [entry_ofMatrix, h2], rfl, rfl⟩

/-- A generalized Cartan matrix is determined by the bonds of its diagram. -/
theorem eq_of_bonds_eq_of_isCartan {A B : Matrix (Fin n) (Fin n) ℤ} (hA : (ofMatrix A).IsCartan)
    (hB : (ofMatrix B).IsCartan) (h : (ofMatrix A).bonds = (ofMatrix B).bonds) : A = B := by
  apply ofMatrix_injective
  rw [← ofBonds_bonds hA, ← ofBonds_bonds hB, h, size_ofMatrix, size_ofMatrix]

/-- **The diagram determines the matrix**: two finite Cartan matrices with the same bonds are
equal. -/
theorem eq_of_bonds_eq {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsFiniteCartan)
    (hB : B.IsFiniteCartan) (h : (ofMatrix A).bonds = (ofMatrix B).bonds) : A = B :=
  eq_of_bonds_eq_of_isCartan hA.isCartan hB.isCartan h

/-- Two functions with the same values inside the matrix give the same matrix. -/
theorem ofFn_congr {f g : ℕ → ℕ → ℤ} (h : ∀ i < n, ∀ j < n, f i j = g i j) :
    ofFn n f = ofFn n g := by
  simp only [ofFn, mk.injEq]
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  exact h i (List.mem_range.1 hi) j (List.mem_range.1 hj)

end Cartan

open PILean.Picture in
/-- The Dynkin diagram of a matrix, as an element of a picture (`PILean.Algebra.Cartan.draw`). For a
matrix that is not a Cartan matrix the picture has a problem.

* `labels` says what is written at the vertices: the numbers from 1, the names of the simple roots,
  the marks of an affine matrix, or your own formulas.
* `filled` and `crossed` have the vertices that are filled or crossed.
* `name` names the diagram: with `name := "E"`, `E.v3` is the center of the vertex number 3, from
  0. -/
def _root_.Matrix.dynkin {n : ℕ} {K : Type} [Scalar K] (A : Matrix (Fin n) (Fin n) ℤ)
    (labels : DynkinLabels := .numbers) (filled crossed : List (Fin n) := [])
    (name : String := "") : Elem K :=
  (Cartan.ofMatrix A).draw labels (filled.map (·.val)) (crossed.map (·.val)) name

/-! ### The diagram determines the root system and the Lie algebra -/

section Isomorphism

variable {n : ℕ} {ι ι₂ R M N M₂ N₂ : Type*} [Finite ι] [Finite ι₂] [CommRing R] [CharZero R]
  [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup N₂] [Module R N₂]

/-- **Equal diagrams, isomorphic root systems.** Two reduced crystallographic root systems with
bases, enumerated by `e` and `e₂`, are isomorphic when the diagrams of their Cartan matrices have
the same bonds. -/
theorem nonempty_equiv_of_bonds_eq
    {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsRootSystem] [P₂.IsCrystallographic] [P₂.IsReduced]
    (b₂ : P₂.Base) (e : Fin n ≃ b.support) (e₂ : Fin n ≃ b₂.support)
    (h : (Cartan.ofMatrix (b.cartanMatrix.submatrix e e)).bonds =
      (Cartan.ofMatrix (b₂.cartanMatrix.submatrix e₂ e₂)).bonds) : Nonempty (P.Equiv P₂) := by
  classical
  have c1 : (Cartan.ofMatrix (b.cartanMatrix.submatrix e e)).IsCartan := by
    rw [Cartan.isCartan_ofMatrix]
    have H := b.cartanMatrix_isFiniteCartan
    exact ⟨fun i => H.diag _, fun i j hij => H.offDiag_nonpos _ _ (e.injective.ne hij),
      fun i j => H.zero_comm _ _⟩
  have c2 : (Cartan.ofMatrix (b₂.cartanMatrix.submatrix e₂ e₂)).IsCartan := by
    rw [Cartan.isCartan_ofMatrix]
    have H := b₂.cartanMatrix_isFiniteCartan
    exact ⟨fun i => H.diag _, fun i j hij => H.offDiag_nonpos _ _ (e₂.injective.ne hij),
      fun i j => H.zero_comm _ _⟩
  have key := Cartan.eq_of_bonds_eq_of_isCartan c1 c2 h
  refine ⟨b.equivOfCartanMatrixEq b₂ (e.symm.trans e₂) fun i j => ?_⟩
  have := congrFun (congrFun key (e.symm i)) (e.symm j)
  simpa using this.symm

open LieAlgebra LieModule IsKilling in
/-- **Equal diagrams, isomorphic Lie algebras.** Two simple Lie algebras of finite dimension over a
field of characteristic 0, with splitting Cartan subalgebras `H` and `H₂`, are isomorphic when the
diagrams of the Cartan matrices of their root systems have the same bonds. -/
theorem nonempty_lieEquiv_of_bonds_eq {K L L₂ : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsSimple K L] [LieRing L₂] [LieAlgebra K L₂]
    [FiniteDimensional K L₂] [IsSimple K L₂] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] {H₂ : LieSubalgebra K L₂} [H₂.IsCartanSubalgebra]
    [IsTriangularizable K H₂ L₂] (b : (rootSystem H).Base) (b₂ : (rootSystem H₂).Base)
    (e : Fin n ≃ b.support) (e₂ : Fin n ≃ b₂.support)
    (h : (Cartan.ofMatrix (b.cartanMatrix.submatrix e e)).bonds =
      (Cartan.ofMatrix (b₂.cartanMatrix.submatrix e₂ e₂)).bonds) : Nonempty (L ≃ₗ⁅K⁆ L₂) :=
  (nonempty_equiv_of_bonds_eq b b₂ e e₂ h).map equivOfRootSystemEquiv

end Isomorphism

/-! ### The named matrices -/

namespace DynkinType

/-- The members of a chain of bonds. -/
theorem mem_chain {s k a b x y : ℕ} :
    (a, b, x, y) ∈ chain s k ↔ s ≤ a ∧ a < s + k ∧ b = a + 1 ∧ x = 1 ∧ y = 1 := by
  simp only [chain, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨m, h, rfl, rfl, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, rfl, rfl, rfl⟩
    exact ⟨a - s, by omega, by omega, by omega, rfl, rfl⟩

/-- The matrix of a type is `A` when each bond of the list has the entries of `A`, and each pair of
vertices without a bond has the entry 0. -/
theorem cartan_eq_ofMatrix {n : ℕ} {t : DynkinType} (hs : t.size = n)
    {A : Matrix (Fin n) (Fin n) ℤ} (hd : ∀ i, A i i = 2)
    (hb : ∀ a b x y (ha : a < n) (hb : b < n), (a, b, x, y) ∈ t.links → a ≠ b →
      A ⟨a, ha⟩ ⟨b, hb⟩ = -(x : ℤ) ∧ A ⟨b, hb⟩ ⟨a, ha⟩ = -(y : ℤ))
    (h0 : ∀ i j : Fin n, i ≠ j → A i j ≠ 0 →
      ∃ x y, ((i : ℕ), (j : ℕ), x, y) ∈ t.links ∨ ((j : ℕ), (i : ℕ), x, y) ∈ t.links) :
    t.cartan = Cartan.ofMatrix A := by
  subst hs
  unfold cartan Cartan.ofMatrix
  refine Cartan.ofFn_congr fun i hi j hj => ?_
  simp only [hi, hj, and_self, dite_true]
  split
  · next h =>
    subst h
    exact (hd _).symm
  next hij =>
  split
  · next a b x y hf =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left rfl]
      exact (hb _ _ _ _ hi hj hm hij).1.symm
    · rw [ite_eq_right (Ne.symm hij)]
      exact (hb _ _ _ _ hj hi hm (Ne.symm hij)).2.symm
  · next hf =>
    by_contra hne
    obtain ⟨x, y, h⟩ := h0 ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij) (Ne.symm hne)
    rw [List.find?_eq_none] at hf
    rcases h with h | h <;> simpa using hf _ h

/-- The type `Aₙ` of PILean has the matrix `CartanMatrix.A n`. -/
theorem cartan_A (n : ℕ) : (Dynkin.A n).cartan = .ofMatrix (CartanMatrix.A n) := by
  refine cartan_eq_ofMatrix (n := n) rfl (by simp [CartanMatrix.A]) ?_ ?_
  · intro a b x y ha hb h hab
    simp only [Dynkin.A, links, finiteLinks, mem_chain] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    simp [CartanMatrix.A]
  · intro i j hij h
    refine ⟨1, 1, ?_⟩
    simp only [Dynkin.A, links, finiteLinks, mem_chain, and_true]
    simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right hij] at h
    split_ifs at h with h'
    · have hi := i.2
      have hj := j.2
      omega
    · exact absurd rfl h

/-- The type `Bₙ` of PILean has the matrix `CartanMatrix.B n`. -/
theorem cartan_B (n : ℕ) : (Dynkin.B n).cartan = .ofMatrix (CartanMatrix.B n) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> decide +kernel
  refine cartan_eq_ofMatrix (n := n) rfl (by simp) ?_ ?_
  · intro a b x y ha hb h hab
    simp only [Dynkin.B, links, finiteLinks, mem_chain, List.mem_append, List.mem_singleton,
      Prod.mk.injEq] at h
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · intro i j hij h
    simp only [Dynkin.B, links, finiteLinks, mem_chain, List.mem_append, List.mem_singleton,
      Prod.mk.injEq]
    simp only [CartanMatrix.B, Matrix.of_apply, ite_eq_right hij] at h
    refine ⟨if (i : ℕ) = n - 1 ∨ (j : ℕ) = n - 1 then 2 else 1, 1, ?_⟩
    split_ifs at h ⊢ <;> omega

/-- The type `Cₙ` of PILean has the matrix `CartanMatrix.C n`. -/
theorem cartan_C (n : ℕ) : (Dynkin.C n).cartan = .ofMatrix (CartanMatrix.C n) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> decide +kernel
  refine cartan_eq_ofMatrix (n := n) rfl (by simp) ?_ ?_
  · intro a b x y ha hb h hab
    simp only [Dynkin.C, links, finiteLinks, mem_chain, List.mem_append, List.mem_singleton,
      Prod.mk.injEq] at h
    simp only [CartanMatrix.C, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · intro i j hij h
    simp only [Dynkin.C, links, finiteLinks, mem_chain, List.mem_append, List.mem_singleton,
      Prod.mk.injEq]
    simp only [CartanMatrix.C, Matrix.of_apply, ite_eq_right hij] at h
    refine ⟨1, if (i : ℕ) = n - 1 ∨ (j : ℕ) = n - 1 then 2 else 1, ?_⟩
    split_ifs at h ⊢ <;> omega

/-- The type `Dₙ` of PILean has the matrix `CartanMatrix.D n`. -/
theorem cartan_D (n : ℕ) : (Dynkin.D n).cartan = .ofMatrix (CartanMatrix.D n) := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> decide +kernel
  have hl : (Dynkin.D n).links = chain 0 (n - 2) ++ [(0 + n - 3, 0 + n - 1, 1, 1)] :=
    ite_eq_right (show ¬ n < 3 by omega)
  refine cartan_eq_ofMatrix (n := n) rfl (by simp) ?_ ?_
  · intro a b x y ha hb h hab
    simp only [hl, mem_chain, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · intro i j hij h
    simp only [hl, mem_chain, List.mem_append, List.mem_singleton, Prod.mk.injEq]
    simp only [CartanMatrix.D, Matrix.of_apply, ite_eq_right hij] at h
    refine ⟨1, 1, ?_⟩
    split_ifs at h <;> omega

/-- The type `Eₙ` of PILean has the matrix `CartanMatrix.E n`. -/
theorem cartan_E (n : ℕ) : (Dynkin.E n).cartan = .ofMatrix (CartanMatrix.E n) := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> decide +kernel
  refine cartan_eq_ofMatrix (n := n) rfl (by simp) ?_ ?_
  · intro a b x y ha hb h hab
    simp only [Dynkin.E, links, finiteLinks, mem_chain, List.mem_cons, Prod.mk.injEq] at h
    have hxy : x = 1 ∧ y = 1 := by omega
    obtain ⟨rfl, rfl⟩ := hxy
    simp only [CartanMatrix.E, Matrix.of_apply, Fin.mk.injEq]
    constructor
    · rw [ite_eq_right hab, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right (Ne.symm hab), ite_eq_left (by omega)]
      rfl
  · intro i j hij h
    simp only [Dynkin.E, links, finiteLinks, mem_chain, List.mem_cons, Prod.mk.injEq]
    simp only [CartanMatrix.E, Matrix.of_apply, ite_eq_right hij] at h
    refine ⟨1, 1, ?_⟩
    split_ifs at h with h'
    · clear h hij
      have hi := i.2
      have hj := j.2
      omega
    · exact absurd rfl h

/-- The type `F₄` of PILean has the matrix `CartanMatrix.F₄`. -/
theorem cartan_F : Dynkin.F.cartan = .ofMatrix CartanMatrix.F₄ := by decide +kernel

/-- The type `G₂` of PILean has the matrix `CartanMatrix.G₂`. -/
theorem cartan_G : Dynkin.G.cartan = .ofMatrix CartanMatrix.G₂ := by decide +kernel

end DynkinType

end PILean.Algebra

/-! ### Finite Cartan matrices -/

namespace Matrix

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

/-- A Cartan matrix whose rows, times positive numbers, are a Gram matrix `Qᵀ E Q` with a positive
diagonal matrix `E` and an injective `Q` is a finite Cartan matrix. The columns of `Q` are then the
simple coroots in an orthogonal basis. -/
theorem isFiniteCartan_of_gram {m : Type*} [Fintype m] (h1 : ∀ i, A i i = 2)
    (h2 : ∀ i j, i ≠ j → A i j ≤ 0) (h3 : ∀ i j, A i j = 0 ↔ A j i = 0) {d : Fin n → ℤ}
    (hd : ∀ i, 0 < d i) {c : ℤ} (hc : 0 < c) {e : m → ℤ} (he : ∀ k, 0 < e k)
    {Q : Matrix m (Fin n) ℤ} (hQ : ∀ i j, c * (d i * A i j) = ∑ k, Q k i * (e k * Q k j))
    (hinj : ∀ x, Q *ᵥ x = 0 → x = 0) : A.IsFiniteCartan := by
  refine ⟨h1, h2, h3, d, hd, posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun {x} hx => ?_⟩⟩
  · ext i j
    have : c * (d j * A j i) = c * (d i * A i j) := by
      rw [hQ, hQ]
      exact Finset.sum_congr rfl fun k _ => by ring
    simpa using mul_left_cancel₀ hc.ne' this
  · have key : c * (star x ⬝ᵥ (diagonal d * A) *ᵥ x) = ∑ k, e k * (Q *ᵥ x) k ^ 2 := by
      calc c * (star x ⬝ᵥ (diagonal d * A) *ᵥ x)
          = ∑ i, ∑ j, x i * x j * (c * (d i * A i j)) := by
            simp only [star_trivial, dotProduct, mulVec, diagonal_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ j, ∑ k, x i * x j * (Q k i * (e k * Q k j)) := by
            simp only [hQ, Finset.mul_sum]
        _ = ∑ i, ∑ k, ∑ j, x i * x j * (Q k i * (e k * Q k j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, x i * x j * (Q k i * (e k * Q k j)) := Finset.sum_comm
        _ = ∑ k, e k * (Q *ᵥ x) k ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, mulVec, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have pos : 0 < ∑ k, e k * (Q *ᵥ x) k ^ 2 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h => hx (hinj x h)
      exact Finset.sum_pos' (fun k _ => mul_nonneg (he k).le (sq_nonneg _))
        ⟨k, Finset.mem_univ _, mul_pos (he k) (sq_pos_of_ne_zero hk)⟩
    rw [← key] at pos
    exact (mul_pos_iff_of_pos_left hc).1 pos

/-- A reason that `A` is a finite Cartan matrix, which can be decided: `c • diag d * A` is
`Qᵀ * diag e * Q` for positive numbers `c`, `d i` and `e i` and an upper triangular `Q` without a
zero on its diagonal. -/
def GramCertificate (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (c : ℤ) (e : Fin n → ℤ)
    (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i j, A i j = 0 ↔ A j i = 0) ∧
  (∀ i, 0 < d i) ∧ 0 < c ∧ (∀ i, 0 < e i) ∧
  (∀ i j, c * (d i * A i j) = ∑ k, Q k i * (e k * Q k j)) ∧ (∀ i, Q i i ≠ 0) ∧
  ∀ i j, j < i → Q i j = 0

instance (A : Matrix (Fin n) (Fin n) ℤ) (d c e Q) : Decidable (GramCertificate A d c e Q) :=
  haveI := fun i : Fin n => Nat.decidableForallFin fun j => i ≠ j → A i j ≤ 0
  haveI := fun i : Fin n => Nat.decidableForallFin fun j => A i j = 0 ↔ A j i = 0
  haveI := fun i : Fin n => Nat.decidableForallFin fun j => j < i → Q i j = 0
  haveI := Nat.decidableForallFin fun i => ∀ j, i ≠ j → A i j ≤ 0
  haveI := Nat.decidableForallFin fun i => ∀ j, A i j = 0 ↔ A j i = 0
  haveI := Nat.decidableForallFin fun i => ∀ j, j < i → Q i j = 0
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A matrix with a certificate is a finite Cartan matrix. -/
theorem GramCertificate.isFiniteCartan {d : Fin n → ℤ} {c : ℤ} {e : Fin n → ℤ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (h : GramCertificate A d c e Q) : A.IsFiniteCartan := by
  obtain ⟨h1, h2, h3, hd, hc, he, hQ, hdiag, htri⟩ := h
  refine isFiniteCartan_of_gram h1 h2 h3 hd hc he hQ fun x hx => ?_
  refine eq_zero_of_mulVec_eq_zero ?_ hx
  rw [det_of_isUpperTriangular fun i j hij => htri i j hij]
  exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag i

end Matrix

namespace CartanMatrix

/-! #### The classical types

The simple coroot number `i` is `a i • ε i + b i • ε (t i)` in the standard basis `ε`. -/

/-- The coordinate `k` of the vector `a i • ε i + b i • ε (t i)`. -/
private def coord (a b : ℕ → ℤ) (t : ℕ → ℕ) (i k : ℕ) : ℤ :=
  (if k = i then a i else 0) + if k = t i then b i else 0

/-- The product of two of the vectors. -/
private theorem sum_coord {m : ℕ} (a b : ℕ → ℤ) (t : ℕ → ℕ) {i j : ℕ} (hi : i < m) (hj : j < m) :
    ∑ k : Fin m, coord a b t i k * coord a b t j k =
      (if i = j then a i * a j else 0) + (if i = t j then a i * b j else 0) +
        (if t i = j then b i * a j else 0) + if t i = t j ∧ t i < m then b i * b j else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun k => coord a b t i k * coord a b t j k]
  simp only [coord, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first | (exfalso; omega) | ring

/-- The matrix whose columns are the first `n` vectors. -/
private def coordMatrix (m n : ℕ) (a b : ℕ → ℤ) (t : ℕ → ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  .of fun k i => coord a b t i k

/-- A combination of the vectors that is zero has no part in the first `p` vectors when these go on
from their first coordinate, and the others have no coordinate before the number `p`. -/
private theorem coord_eq_zero {m n p : ℕ} {a b : ℕ → ℤ} {t : ℕ → ℕ} (hnm : n ≤ m)
    (ha : ∀ i, a i ≠ 0) (ht : ∀ i < p, i < t i) (ht' : ∀ i < n, p ≤ i → p ≤ t i) {x : Fin n → ℤ}
    (h : coordMatrix m n a b t *ᵥ x = 0) (k : Fin n) (hkp : k.val < p) : x k = 0 := by
  obtain ⟨k, hk⟩ := k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    simp only at hkp
    have := congrFun h ⟨k, by omega⟩
    simp only [coordMatrix, mulVec, dotProduct, of_apply, Pi.zero_apply] at this
    rw [Finset.sum_eq_single ⟨k, hk⟩] at this
    · simpa [coord, ha, (ht k hkp).ne] using this
    · intro i _ hik
      have hne : k ≠ i.val := fun e => hik (Fin.ext e.symm)
      by_cases hi : i.val < k
      · rw [ih i hi i.2 (hi.trans hkp), mul_zero]
      · have : k ≠ t i := by
          by_cases hip : i.val < p
          · have := ht i hip
            omega
          · have := ht' i i.2 (by omega)
            omega
        simp [coord, hne, this]
    · simp

/-- `CartanMatrix.A n` is a finite Cartan matrix: the coroots are `εᵢ - εᵢ₊₁` in `ℤⁿ⁺¹`. -/
theorem isFiniteCartan_A (n : ℕ) : (CartanMatrix.A n).IsFiniteCartan := by
  refine isFiniteCartan_of_gram (m := Fin (n + 1)) (d := fun _ => 1) (c := 1) (e := fun _ => 1)
    (Q := coordMatrix _ _ (fun _ => 1) (fun _ => -1) (· + 1)) (by simp [CartanMatrix.A])
    (A_apply_le_zero_of_ne n) (fun i j => ?_) (by simp) one_pos (by simp) (fun i j => ?_)
    fun x hx => funext fun k => coord_eq_zero (p := n) (Nat.le_succ n) (by simp) (by simp)
      (fun i hi hi' => absurd hi hi'.not_gt) hx k k.2
  · simp only [CartanMatrix.A, of_apply, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  · simp only [coordMatrix, of_apply, one_mul]
    rw [sum_coord _ _ _ (by omega) (by omega)]
    simp only [CartanMatrix.A, of_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- `CartanMatrix.B n` is a finite Cartan matrix: the coroots are `εᵢ - εᵢ₊₁` and `2 εₙ`. -/
theorem isFiniteCartan_B (n : ℕ) : (CartanMatrix.B n).IsFiniteCartan := by
  refine isFiniteCartan_of_gram (m := Fin n) (d := fun i => if i.val = n - 1 then 2 else 1)
    (c := 1) (e := fun _ => 1)
    (Q := coordMatrix _ _ (fun i => if i = n - 1 then 2 else 1) (fun _ => -1) (· + 1))
    (by simp) (B_off_diag_nonpos n) (fun i j => ?_) (fun i => ?_) one_pos (by simp) (fun i j => ?_)
    fun x hx => funext fun k => coord_eq_zero (p := n) le_rfl (fun i => ?_) (by simp)
      (fun i hi hi' => absurd hi hi'.not_gt) hx k k.2
  · simp only [CartanMatrix.B, of_apply, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  · split_ifs <;> decide
  · simp only [coordMatrix, of_apply, one_mul]
    rw [sum_coord _ _ _ i.2 j.2]
    simp only [CartanMatrix.B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · split_ifs <;> decide

/-- `CartanMatrix.C n` is a finite Cartan matrix: the coroots are `εᵢ - εᵢ₊₁` and `εₙ`. -/
theorem isFiniteCartan_C (n : ℕ) : (CartanMatrix.C n).IsFiniteCartan := by
  refine isFiniteCartan_of_gram (m := Fin n) (d := fun i => if i.val = n - 1 then 1 else 2)
    (c := 1) (e := fun _ => 2) (Q := coordMatrix _ _ (fun _ => 1) (fun _ => -1) (· + 1))
    (by simp) (C_off_diag_nonpos n) (fun i j => ?_) (fun i => ?_) one_pos (by simp) (fun i j => ?_)
    fun x hx => funext fun k => coord_eq_zero (p := n) le_rfl (by simp) (by simp)
      (fun i hi hi' => absurd hi hi'.not_gt) hx k k.2
  · simp only [CartanMatrix.C, of_apply, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  · split_ifs <;> decide
  · simp only [coordMatrix, of_apply, one_mul, mul_left_comm _ (2 : ℤ)]
    rw [← Finset.mul_sum, sum_coord _ _ _ i.2 j.2]
    simp only [CartanMatrix.C, of_apply, Fin.ext_iff]
    split_ifs <;> omega

/-- `CartanMatrix.D n` is a finite Cartan matrix: the coroots are `εᵢ - εᵢ₊₁` and `εₙ₋₁ + εₙ`. -/
theorem isFiniteCartan_D (n : ℕ) : (CartanMatrix.D n).IsFiniteCartan := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact ⟨by simp, by simp, by simp, 1, by simp,
        posDef_iff_dotProduct_mulVec.2 ⟨by ext i; exact i.elim0,
          fun {_} h => absurd (Subsingleton.elim _ _) h⟩⟩
    · rw [D_one]
      exact isFiniteCartan_A 1
  refine isFiniteCartan_of_gram (m := Fin n) (d := fun _ => 1) (c := 1) (e := fun _ => 1)
    (Q := coordMatrix _ _ (fun _ => 1) (fun i => if i = n - 1 then 1 else -1)
      (fun i => if i = n - 1 then n - 2 else i + 1))
    (by simp) (D_off_diag_nonpos n) (fun i j => ?_) (by simp) one_pos (by simp) (fun i j => ?_)
    fun x hx => ?_
  · simp only [CartanMatrix.D, of_apply, Fin.ext_iff]
    split_ifs <;> simp <;> omega
  · simp only [coordMatrix, of_apply, one_mul]
    rw [sum_coord _ _ _ i.2 j.2]
    simp only [CartanMatrix.D, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · have h0 := coord_eq_zero (p := n - 2) le_rfl (by simp)
      (fun i hi => by simp [show i ≠ n - 1 by omega]) (fun i hi hi' => by split_ifs <;> omega) hx
    have row (k : Fin n) : (∑ i : Fin n, coord (fun _ => 1) (fun i => if i = n - 1 then 1 else -1)
        (fun i => if i = n - 1 then n - 2 else i + 1) i k * x i) = 0 := congrFun hx k
    have two (k : Fin n) := (Fintype.sum_eq_add (f := fun i : Fin n => _ * x i)
      (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ (by simp; omega) fun i hi => by
        rw [h0 i (by simp only [ne_eq, Fin.ext_iff] at hi; omega), mul_zero]).symm.trans (row k)
    have r1 := two ⟨n - 2, by omega⟩
    have r2 := two ⟨n - 1, by omega⟩
    simp only [coord] at r1 r2
    simp only [show n - 2 ≠ n - 1 by omega, show n - 1 ≠ n - 2 by omega,
      show n - 2 + 1 = n - 1 by omega, ite_true, ite_false] at r1 r2
    funext i
    by_cases hi : i.val < n - 2
    · exact h0 i hi
    · rcases (show i = ⟨n - 2, by omega⟩ ∨ i = ⟨n - 1, by omega⟩ by
        simp only [Fin.ext_iff]; omega) with e | e <;> rw [e, Pi.zero_apply] <;> linarith

/-! #### The exceptional types -/

/-- `CartanMatrix.E n` is a finite Cartan matrix for `n ≤ 8`. -/
theorem isFiniteCartan_E {n : ℕ} (hn : n ≤ 8) : (CartanMatrix.E n).IsFiniteCartan := by
  interval_cases n
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 1) (e := 1) (Q := 1) (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 1) (e := 2) (Q := 1) (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 1) (e := 2) (Q := 1) (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 2) (e := ![1, 4, 3])
      (Q := !![2, 0, -1; 0, 1, 0; 0, 0, 1]) (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 6) (e := ![3, 3, 1, 5])
      (Q := !![2, 0, -1, 0; 0, 2, 0, -1; 0, 0, 3, -2; 0, 0, 0, 1]) (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 30) (e := ![15, 15, 5, 1, 24])
      (Q := !![2, 0, -1, 0, 0; 0, 2, 0, -1, 0; 0, 0, 3, -2, 0; 0, 0, 0, 5, -6; 0, 0, 0, 0, 1])
      (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 60) (e := ![30, 30, 10, 2, 3, 45])
      (Q := !![2, 0, -1, 0, 0, 0; 0, 2, 0, -1, 0, 0; 0, 0, 3, -2, 0, 0; 0, 0, 0, 5, -6, 0;
        0, 0, 0, 0, 4, -5; 0, 0, 0, 0, 0, 1]) (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 60) (e := ![30, 30, 10, 2, 3, 5, 40])
      (Q := !![2, 0, -1, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0;
        0, 0, 0, 5, -6, 0, 0; 0, 0, 0, 0, 4, -5, 0; 0, 0, 0, 0, 0, 3, -4; 0, 0, 0, 0, 0, 0, 1])
      (by decide +kernel)
  · exact GramCertificate.isFiniteCartan (d := 1) (c := 60) (e := ![30, 30, 10, 2, 3, 5, 10, 30])
      (Q := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; 0, 0, 3, -2, 0, 0, 0, 0;
        0, 0, 0, 5, -6, 0, 0, 0; 0, 0, 0, 0, 4, -5, 0, 0; 0, 0, 0, 0, 0, 3, -4, 0;
        0, 0, 0, 0, 0, 0, 2, -3; 0, 0, 0, 0, 0, 0, 0, 1]) (by decide +kernel)

/-- `CartanMatrix.F₄` is a finite Cartan matrix. -/
theorem isFiniteCartan_F₄ : CartanMatrix.F₄.IsFiniteCartan :=
  GramCertificate.isFiniteCartan (d := ![1, 1, 2, 2]) (c := 6) (e := ![3, 1, 2, 6])
    (Q := !![2, -1, 0, 0; 0, 3, -4, 0; 0, 0, 2, -3; 0, 0, 0, 1]) (by decide +kernel)

/-- `CartanMatrix.G₂` is a finite Cartan matrix. -/
theorem isFiniteCartan_G₂ : CartanMatrix.G₂.IsFiniteCartan :=
  GramCertificate.isFiniteCartan (d := ![1, 3]) (c := 2) (e := ![1, 3])
    (Q := !![2, -3; 0, 1]) (by decide +kernel)

end CartanMatrix
