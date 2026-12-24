/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import PILean.Algebra.Coxeter
import PILeanMathlib.CartanMatrix

/-!
# Diagrams of Mathlib's Coxeter matrices

A Coxeter matrix `M : CoxeterMatrix (Fin n)` is drawn by `M.diagram`:

```
CoxeterMatrix.H₄.diagram
(CoxeterMatrix.I 5).diagram (labels := .generators)
```

For a matrix on another index type, give an enumeration `e` of it: `(M.reindex e).diagram`.

`PILean.Algebra.Coxeter.ofMatrix` is the matrix as PILean's data, and the diagram draws its lines.
`Coxeter.mem_edges_ofMatrix` says what they are: two generators are joined exactly when their number
is not 2, and the line has this number. The number 0, which is `∞`, is written so, and 3 is not
written. In the group, generators that are not joined commute (`commute_of_notMem_edges`), and for
joined ones the number is the power in the relation (`simple_mul_simple_pow_of_mem_edges`).

Every Coxeter matrix of Mathlib is drawn (`Coxeter.isCoxeter_ofMatrix`), and it is determined by its
diagram (`Coxeter.eq_of_edges_eq`).

## The named matrices

`CoxeterMatrix.I m` is the matrix of the dihedral group with the number `m + 2`. The numbers of
`H₃` and `H₄` end with the 5; PILean's `Coxeter.H n` begins with it.

## Weyl groups

`(Cartan.ofMatrix A).coxeter` is the Coxeter matrix that the usual rule gives for a Cartan matrix
`A`. For a root pairing with this Cartan matrix, its entries are the orders of the products of two
simple reflections in Mathlib's `RootPairing.weylGroup` (`Cartan.entry_coxeter_eq_orderOf`). For
`CartanMatrix.A n`, `B n`, `C n`, `E 6`, `E 7`, `E 8`, `F₄` and `G₂` it is Mathlib's Coxeter matrix
of the type, with the type B for `C n` (`Cartan.coxeter_A`, …). So the entries of these matrices are
the orders in the Weyl groups (`Cartan.apply_eq_orderOf`). That the relations with these numbers
present the Weyl group, which is then a Coxeter group, is not proved here.

There is no such theorem for type D. In this version of Mathlib `CoxeterMatrix.D n` joins the last
two generators, so its diagram has a triangle (`Coxeter.edges_D_four`): it is not the diagram of
type D. `(Cartan.ofMatrix (CartanMatrix.D n)).coxeter.draw` draws that one.

## Main definitions

* `PILean.Algebra.Coxeter.ofMatrix`, `CoxeterMatrix.diagram`.
* `Matrix.IsFiniteCartan.simpleReflection`: the simple reflections in the Weyl group.

## Main results

* `PILean.Algebra.Coxeter.mem_edges_ofMatrix`: what is drawn between two vertices.
* `PILean.Algebra.Coxeter.eq_of_edges_eq`, `nonempty_mulEquiv_of_edges_eq`: the diagram determines
  the matrix and the group.
* `PILean.Algebra.Coxeter.commute_of_notMem_edges`, `simple_mul_simple_pow_of_mem_edges`: the
  relations of the group.
* `PILean.Algebra.Cartan.coxeter_A`, …, `coxeter_G₂`: the Coxeter matrices of the named Cartan
  matrices.
* `PILean.Algebra.orderOf_reflection_mul_reflection`, `Cartan.entry_coxeter_eq_orderOf`,
  `Cartan.apply_eq_orderOf`: the entries are orders in Mathlib's Weyl group.
-/

open Matrix

namespace PILean.Algebra

namespace Coxeter

variable {n : ℕ}

/-- A Coxeter matrix of Mathlib as the data of a diagram. -/
def ofMatrix (M : CoxeterMatrix (Fin n)) : Coxeter :=
  ofFn n fun i j => if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 2

/-- The number of the vertices. -/
@[simp] theorem size_ofMatrix (M : CoxeterMatrix (Fin n)) : (ofMatrix M).size = n := size_ofFn _ _

/-- The entries are the same. -/
@[simp] theorem entry_ofMatrix (M : CoxeterMatrix (Fin n)) (i j : Fin n) :
    (ofMatrix M).entry i j = M i j := by
  rw [ofMatrix, entry_ofFn i.2 j.2, dite_eq_left ⟨i.2, j.2⟩]

/-- Different matrices give different data. -/
theorem ofMatrix_injective : Function.Injective (ofMatrix (n := n)) := fun M N h => by
  ext i j
  rw [← entry_ofMatrix, h, entry_ofMatrix]

/-- **Every Coxeter matrix of Mathlib is drawn**: PILean's check accepts it. -/
theorem isCoxeter_ofMatrix (M : CoxeterMatrix (Fin n)) : (ofMatrix M).IsCoxeter := by
  refine ⟨fun r hr => (length_of_mem_ofFn hr).trans (size_ofMatrix M).symm, fun i hi j hj => ?_⟩
  rw [size_ofMatrix] at hi hj
  have h1 := entry_ofMatrix M ⟨i, hi⟩ ⟨j, hj⟩
  have h2 := entry_ofMatrix M ⟨j, hj⟩ ⟨i, hi⟩
  simp only at h1 h2
  rw [h1, h2]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, M.symmetric _ _⟩
  · by_contra hij
    exact M.off_diagonal ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij) h
  · subst h
    exact M.diagonal _

/-- **What is drawn between two vertices**: a line exactly when the entry is not 2, with this
entry as its number. -/
theorem mem_edges_ofMatrix (M : CoxeterMatrix (Fin n)) (i j : Fin n) (m : ℕ) :
    (((i : ℕ), (j : ℕ)), m) ∈ (ofMatrix M).edges ↔ i < j ∧ M i j ≠ 2 ∧ m = M i j := by
  rw [mem_edges, size_ofMatrix, entry_ofMatrix]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, j.2, h.2⟩⟩

/-- **The diagram determines the matrix**: Coxeter matrices with the same lines are equal. -/
theorem eq_of_edges_eq {M N : CoxeterMatrix (Fin n)} (h : (ofMatrix M).edges = (ofMatrix N).edges) :
    M = N := by
  apply ofMatrix_injective
  rw [← ofEdges_edges (isCoxeter_ofMatrix M), ← ofEdges_edges (isCoxeter_ofMatrix N), h,
    size_ofMatrix, size_ofMatrix]

/-- **Equal diagrams, isomorphic groups**: two groups with Coxeter systems whose diagrams have the
same lines are isomorphic. The index types are enumerated by `e` and `e'`. -/
theorem nonempty_mulEquiv_of_edges_eq {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (e : B ≃ Fin n) (e' : B' ≃ Fin n)
    (h : (ofMatrix (M.reindex e)).edges = (ofMatrix (M'.reindex e')).edges) :
    Nonempty (W ≃* W') := by
  have key := eq_of_edges_eq h
  have f := (cs.reindex e).mulEquiv
  rw [key] at f
  exact ⟨f.trans (cs'.reindex e').mulEquiv.symm⟩

section Relations

variable {M : CoxeterMatrix (Fin n)} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- Two generators commute when the diagram has no line between them. -/
theorem commute_of_notMem_edges {i j : Fin n} (hij : i < j)
    (h : ∀ m, (((i : ℕ), (j : ℕ)), m) ∉ (ofMatrix M).edges) :
    Commute (cs.simple i) (cs.simple j) := by
  have hm : M i j = 2 := by
    by_contra h2
    exact h _ ((mem_edges_ofMatrix M i j _).2 ⟨hij, h2, rfl⟩)
  have hp := cs.simple_mul_simple_pow i j
  rw [hm, sq] at hp
  have := eq_inv_of_mul_eq_one_left hp
  rwa [_root_.mul_inv_rev, cs.inv_simple, cs.inv_simple] at this

/-- For two generators with a line with the number `m`, the power `m` of their product is 1. The
number 0 gives no relation. -/
theorem simple_mul_simple_pow_of_mem_edges {i j : Fin n} {m : ℕ}
    (h : (((i : ℕ), (j : ℕ)), m) ∈ (ofMatrix M).edges) :
    (cs.simple i * cs.simple j) ^ m = 1 := by
  rw [((mem_edges_ofMatrix M i j m).1 h).2.2]
  exact cs.simple_mul_simple_pow i j

end Relations

end Coxeter

open PILean.Picture in
/-- The Coxeter diagram of a matrix, as an element of a picture (`PILean.Algebra.Coxeter.draw`). A
line without a number has the number 3.

* `labels` says what is written at the vertices: nothing, the generators `s₁`, `s₂`, …, the numbers
  from 1, or your own formulas.
* `filled` has the vertices that are filled.
* `name` names the diagram: with `name := "W"`, `W.v3` is the center of the vertex number 3, from
  0. -/
def _root_.CoxeterMatrix.diagram {n : ℕ} {K : Type} [Scalar K] (M : CoxeterMatrix (Fin n))
    (labels : CoxeterLabels := .none) (filled : List (Fin n) := [])
    (name : String := "") : Elem K :=
  (Coxeter.ofMatrix M).draw labels (filled.map (·.val)) name

/-! ### The Coxeter matrices of Cartan matrices

`Cartan.coxeter` takes the products 0, 1, 2 and 3 of `A i j` and `A j i` to the numbers 2, 3, 4
and 6. This is the usual rule. -/

namespace Cartan

variable {n : ℕ}

/-- The Coxeter matrix of a Cartan matrix is `M` when the products of the entries give the entries
of `M`. -/
theorem coxeter_ofMatrix_eq {A : Matrix (Fin n) (Fin n) ℤ} {M : CoxeterMatrix (Fin n)}
    (h : ∀ i j, i ≠ j → (match (A i j * A j i).natAbs with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) = M i j) :
    (ofMatrix A).coxeter = .ofMatrix M := by
  refine Coxeter.ext_entry (by simp [coxeter])
    (fun r hr => by simpa [coxeter] using Coxeter.length_of_mem_ofFn hr)
    (fun r hr => (Coxeter.length_of_mem_ofFn hr).trans (Coxeter.size_ofMatrix M).symm) ?_
  intro i hi j hj
  simp only [coxeter, Coxeter.size_ofFn, size_ofMatrix] at hi hj
  have h1 := entry_ofMatrix A ⟨i, hi⟩ ⟨j, hj⟩
  have h2 := entry_ofMatrix A ⟨j, hj⟩ ⟨i, hi⟩
  have h3 := Coxeter.entry_ofMatrix M ⟨i, hi⟩ ⟨j, hj⟩
  simp only at h1 h2 h3
  rw [h3, coxeter, size_ofMatrix, Coxeter.entry_ofFn hi hj, h1, h2]
  split
  · next e =>
    subst e
    exact (M.diagonal _).symm
  · next e => exact h _ _ (by simpa using e)

/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.A n`. -/
theorem coxeter_A (n : ℕ) : (ofMatrix (CartanMatrix.A n)).coxeter = .ofMatrix (.A n) := by
  refine coxeter_ofMatrix_eq fun i j hij => ?_
  have hij' := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.A, CoxeterMatrix.A, of_apply, hij, hij.symm, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.B n`. -/
theorem coxeter_B (n : ℕ) : (ofMatrix (CartanMatrix.B n)).coxeter = .ofMatrix (.B n) := by
  refine coxeter_ofMatrix_eq fun i j hij => ?_
  have hij' := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.B, CoxeterMatrix.B, of_apply, hij, hij.symm, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The usual rule gives Mathlib's matrix of type B for `CartanMatrix.C n` too. -/
theorem coxeter_C (n : ℕ) : (ofMatrix (CartanMatrix.C n)).coxeter = .ofMatrix (.B n) := by
  refine coxeter_ofMatrix_eq fun i j hij => ?_
  have hij' := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.C, CoxeterMatrix.B, of_apply, hij, hij.symm, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.E 6`. -/
theorem coxeter_E₆ : (ofMatrix (CartanMatrix.E 6)).coxeter = .ofMatrix .E₆ := by decide +kernel
/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.E 7`. -/
theorem coxeter_E₇ : (ofMatrix (CartanMatrix.E 7)).coxeter = .ofMatrix .E₇ := by decide +kernel
/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.E 8`. -/
theorem coxeter_E₈ : (ofMatrix (CartanMatrix.E 8)).coxeter = .ofMatrix .E₈ := by decide +kernel
/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.F₄`. -/
theorem coxeter_F₄ : (ofMatrix CartanMatrix.F₄).coxeter = .ofMatrix .F₄ := by decide +kernel
/-- The usual rule gives Mathlib's matrix of this type for `CartanMatrix.G₂`. -/
theorem coxeter_G₂ : (ofMatrix CartanMatrix.G₂).coxeter = .ofMatrix .G₂ := by decide +kernel

end Cartan

/-! ### The orders in the Weyl group -/

section WeylGroup

open Module RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The product of two reflections on a vector. -/
private theorem refl_mul_refl_smul (i j : ι) (x : M) :
    (Equiv.reflection P i * Equiv.reflection P j) • x =
      x - (P.coroot' i x - P.coroot' j x * P.pairing j i) • P.root i -
        P.coroot' j x • P.root j := by
  rw [mul_smul, Equiv.reflection_smul, Equiv.reflection_smul]
  simp only [RootPairing.reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing]
  module

/-- The product of two reflections satisfies `t³ - (d - 1) t² + (d - 1) t - 1 = 0`, where `d` is the
product of the two pairings. -/
private theorem refl_mul_refl_cube (i j : ι) (x : M) (t : Aut P)
    (ht : t = Equiv.reflection P i * Equiv.reflection P j) :
    t • t • t • x = (P.pairing i j * P.pairing j i - 1) • t • t • x -
      (P.pairing i j * P.pairing j i - 1) • t • x + x := by
  subst ht
  simp only [refl_mul_refl_smul, map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul,
    pairing_same]
  module

/-- The square of the product of two reflections on the first root. -/
private theorem refl_mul_refl_sq_root (i j : ι) (t : Aut P)
    (ht : t = Equiv.reflection P i * Equiv.reflection P j) :
    t • t • P.root i = (P.pairing i j * P.pairing j i - 2) • t • P.root i - P.root i := by
  subst ht
  simp only [refl_mul_refl_smul, map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul,
    pairing_same]
  module

/-- **The order of the product of two reflections** of a root pairing in independent roots: 2, 3, 4
or 6 when the product of the two pairings is 0, 1, 2 or 3. -/
theorem orderOf_reflection_mul_reflection [CharZero R] [IsDomain R] {i j : ι}
    (hli : LinearIndependent R ![P.root i, P.root j])
    (h0 : P.pairing i j = 0 ↔ P.pairing j i = 0) {d : ℕ}
    (hd : P.pairing i j * P.pairing j i = d) (hd4 : d < 4) :
    orderOf (Equiv.reflection P i * Equiv.reflection P j) =
      match (generalizing := false) d with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0 := by
  obtain ⟨t, ht⟩ : ∃ t, t = Equiv.reflection P i * Equiv.reflection P j := ⟨_, rfl⟩
  rw [← ht]
  have hone {g : Aut P} (h : ∀ x : M, g • x = x) : g = 1 :=
    Equiv.weightHom_injective P (LinearEquiv.ext fun x => (h x).trans (one_smul (Aut P) x).symm)
  have cube := fun x => refl_mul_refl_cube P i j x t ht
  have sq := refl_mul_refl_sq_root P i j t ht
  have hx : t • P.root i =
      (P.pairing i j * P.pairing j i - 1) • P.root i - P.pairing i j • P.root j := by
    rw [ht, refl_mul_refl_smul]
    simp only [root_coroot'_eq_pairing, pairing_same]
    module
  rw [hd] at cube sq hx
  -- an automorphism that moves the root `i` is not the identity
  have move {g : Aut P} (a b : R) (hab : a = 1 → b ≠ 0)
      (h : g • P.root i = a • P.root i + b • P.root j) : g ≠ 1 := by
    rintro rfl
    rw [one_smul] at h
    have := LinearIndependent.pair_iff.1 hli (a - 1) b (by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, ← h, sub_self])
    exact hab (sub_eq_zero.1 this.1) this.2
  have neg : (-1 : R) = 1 → (0 : R) ≠ 0 := fun h => absurd h (by norm_num)
  have hp (h : d ≠ 0) : P.pairing i j ≠ 0 := fun h' => h (by simpa [h'] using hd.symm)
  interval_cases d
  · change orderOf t = 2
    have : P.pairing i j = 0 ∧ P.pairing j i = 0 := by
      rcases mul_eq_zero.1 (hd.trans Nat.cast_zero) with h | h
      · exact ⟨h, h0.1 h⟩
      · exact ⟨h0.2 h, h⟩
    refine orderOf_eq_prime (hone fun x => ?_) (move (-1) 0 neg ?_)
    · rw [pow_two, mul_smul, ht]
      simp only [refl_mul_refl_smul, map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul,
        pairing_same, this.1, this.2]
      module
    · rw [hx, this.1]
      module
  · change orderOf t = 3
    refine orderOf_eq_prime (hone fun x => ?_)
      (move 0 (-P.pairing i j) (fun h => absurd h zero_ne_one) ?_)
    · simp only [pow_succ, pow_zero, one_mul, mul_smul]
      rw [cube]
      generalize t • t • x = y
      generalize t • x = z
      module
    · rw [hx]
      module
  · change orderOf t = 2 ^ (1 + 1)
    refine orderOf_eq_prime_pow (move (-1) 0 neg ?_) (hone fun x => ?_)
    · rw [pow_one, pow_two, mul_smul, sq, hx]
      module
    · change t ^ 4 • x = x
      simp only [pow_succ, pow_zero, one_mul, mul_smul]
      rw [cube (t • x), cube]
      generalize t • t • x = y
      generalize t • x = z
      module
  · change orderOf t = 6
    refine orderOf_eq_of_pow_and_pow_div_prime (hone fun x => ?_) fun q hq hdvd => ?_
    · simp only [pow_succ, pow_zero, one_mul, mul_smul]
      rw [cube (t • t • t • x), cube (t • t • x), cube (t • x), cube]
      generalize t • t • x = y
      generalize t • x = z
      module
    · have : q = 2 ∨ q = 3 := by
        have : q ≤ 6 := Nat.le_of_dvd (by decide) hdvd
        interval_cases q <;> revert hq hdvd <;> decide
      rcases this with rfl | rfl
      · refine move (-1) 0 neg ?_
        simp only [Nat.reduceDiv, pow_succ, pow_zero, one_mul, mul_smul]
        rw [cube, sq, hx]
        module
      · refine move 1 (-P.pairing i j) (fun _ => neg_ne_zero.2 (hp (by decide))) ?_
        simp only [Nat.reduceDiv, pow_succ, pow_zero, one_mul, mul_smul]
        rw [sq, hx]
        module

namespace Cartan

/-- **The Coxeter matrix of a Cartan matrix has the orders of the Weyl group.** Let `P` be a
crystallographic root pairing with a base `b`, enumerated by `e`, whose Cartan matrix is `A`. Then
the entry `(i, j)` of `(Cartan.ofMatrix A).coxeter` is the order of the product of the simple
reflections `i` and `j` in Mathlib's `RootPairing.weylGroup`. -/
theorem entry_coxeter_eq_orderOf {n : ℕ} [CharZero R] [IsDomain R] [Finite ι]
    [P.IsCrystallographic] (b : P.Base) (e : Fin n ≃ b.support) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.submatrix e e = A) (i j : Fin n) :
    (Cartan.ofMatrix A).coxeter.entry i j =
      orderOf (weylGroup.ofIdx P (e i) * weylGroup.ofIdx P (e j)) := by
  have hpair (i j : Fin n) : (A i j : R) = P.pairing (e i) (e j) := by
    rw [← hA]
    exact P.algebraMap_pairingIn ℤ _ _
  rw [Cartan.coxeter, Coxeter.entry_ofFn (by simp) (by simp), Cartan.entry_ofMatrix,
    Cartan.entry_ofMatrix, ← Subgroup.orderOf_coe]
  change _ = orderOf (Equiv.reflection P (e i) * Equiv.reflection P (e j))
  split
  · next h =>
    have h : i = j := Fin.ext h
    subst h
    have : Equiv.reflection P (e i) * Equiv.reflection P (e i) = 1 := by
      rw [mul_eq_one_iff_inv_eq, Equiv.reflection_inv]
    rw [this, orderOf_one]
  · next h =>
    have hij : e i ≠ e j := fun h' => h (congrArg _ (e.injective h'))
    have hli := b.linearIndependent_pair_of_ne hij
    have : IsReflexive R M := .of_isPerfPair P.toLinearMap
    have : IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
    have h4 := P.coxeterWeightIn_mem_set_of_isCrystallographic (e i) (e j)
    have h4' := (linearIndependent_iff_coxeterWeightIn_ne_four P ℤ).1 hli
    have hd : P.coxeterWeightIn ℤ (e i) (e j) = A i j * A j i := by rw [← hA]; rfl
    rw [hd] at h4 h4'
    have hd' : A i j * A j i = (A i j * A j i).natAbs := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4
      omega
    refine (orderOf_reflection_mul_reflection P hli P.pairing_eq_zero_iff ?_ ?_).symm
    · rw [← hpair, ← hpair, ← Int.cast_mul, hd', Int.cast_natCast, Int.natAbs_natCast]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4
      omega

/-- When the usual rule gives Mathlib's Coxeter matrix `M` for the Cartan matrix `A` (`coxeter_A`,
…), the entries of `M` are the orders of the products of two simple reflections in the Weyl group of
a root pairing with this Cartan matrix. -/
theorem apply_eq_orderOf {n : ℕ} [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic]
    (b : P.Base) (e : Fin n ≃ b.support) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.submatrix e e = A) {M : CoxeterMatrix (Fin n)}
    (h : (ofMatrix A).coxeter = .ofMatrix M) (i j : Fin n) :
    M i j = orderOf (weylGroup.ofIdx P (e i) * weylGroup.ofIdx P (e j)) := by
  rw [← entry_coxeter_eq_orderOf P b e hA, h, Coxeter.entry_ofMatrix]

end Cartan

end WeylGroup

/-- The simple reflection number `i` in the Weyl group of the root system that Mathlib makes from a
finite Cartan matrix. -/
noncomputable def _root_.Matrix.IsFiniteCartan.simpleReflection {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℤ} (hA : A.IsFiniteCartan) (k : Type*) [Field k]
    [CharZero k] (i : n) : (hA.toRootPairing k).weylGroup :=
  RootPairing.weylGroup.ofIdx _ (hA.rootPairingBaseEquiv k i)

/-- `Cartan.apply_eq_orderOf` for the root system that Mathlib makes from the Cartan matrix. -/
theorem Cartan.apply_eq_orderOf_simpleReflection {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsFiniteCartan) (k : Type*) [Field k] [CharZero k] {M : CoxeterMatrix (Fin n)}
    (h : (ofMatrix A).coxeter = .ofMatrix M) (i j : Fin n) :
    M i j = orderOf (hA.simpleReflection k i * hA.simpleReflection k j) :=
  apply_eq_orderOf _ (hA.rootPairingBase k) (hA.rootPairingBaseEquiv k)
    (hA.rootPairingBase_cartanMatrix_eq k) h i j

/-- Mathlib's `CoxeterMatrix.D 4` has four lines, with a triangle on the last three generators. The
diagram of type D₄ has three lines from one vertex. -/
theorem Coxeter.edges_D_four : (ofMatrix (.D 4)).edges =
    [((0, 1), 3), ((1, 2), 3), ((1, 3), 3), ((2, 3), 3)] := by decide +kernel

/-- PILean's `Coxeter.I m` is the matrix of the dihedral group with the number `m`. -/
theorem Coxeter.ofMatrix_I (m : ℕ) : ofMatrix (.I m) = I (m + 2) := by
  refine ext_entry (size_ofMatrix _) (isCoxeter_ofMatrix _).1 (by simp [I, size]) ?_
  intro i hi j hj
  rw [size_ofMatrix] at hi hj
  have h := entry_ofMatrix (.I m) ⟨i, hi⟩ ⟨j, hj⟩
  simp only at h
  rw [h]
  interval_cases i <;> interval_cases j <;> rfl

end PILean.Algebra
