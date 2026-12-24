/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.Coxeter.Basic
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

`CoxeterMatrix.I m` is the matrix of the dihedral group with the number `m + 2`. The Coxeter
matrices of the Weyl groups of `CartanMatrix.A n`, `B n`, `C n`, `E 6`, `E 7`, `E 8`, `F₄` and `G₂`
are Mathlib's Coxeter matrices of these types (`Cartan.coxeter_A`, …).

There is no such theorem for type D. In this version of Mathlib `CoxeterMatrix.D n` joins the last
two generators, so its diagram has a triangle (`Coxeter.edges_D_four`): it is not the diagram of the
Weyl group of type D. `(Cartan.ofMatrix (CartanMatrix.D n)).coxeter.draw` draws that one.

## Main definitions

* `PILean.Algebra.Coxeter.ofMatrix`, `CoxeterMatrix.diagram`.

## Main results

* `PILean.Algebra.Coxeter.mem_edges_ofMatrix`: what is drawn between two vertices.
* `PILean.Algebra.Coxeter.eq_of_edges_eq`, `nonempty_mulEquiv_of_edges_eq`: the diagram determines
  the matrix and the group.
* `PILean.Algebra.Coxeter.commute_of_notMem_edges`, `simple_mul_simple_pow_of_mem_edges`: the
  relations of the group.
* `PILean.Algebra.Cartan.coxeter_A`, …, `coxeter_G₂`: the matrices of Weyl groups.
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

/-! ### The matrices of Weyl groups -/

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

/-- The Weyl group of `CartanMatrix.A n` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_A (n : ℕ) : (ofMatrix (CartanMatrix.A n)).coxeter = .ofMatrix (.A n) := by
  refine coxeter_ofMatrix_eq fun i j hij => ?_
  have hij' := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.A, CoxeterMatrix.A, of_apply, hij, hij.symm, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The Weyl group of `CartanMatrix.B n` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_B (n : ℕ) : (ofMatrix (CartanMatrix.B n)).coxeter = .ofMatrix (.B n) := by
  refine coxeter_ofMatrix_eq fun i j hij => ?_
  have hij' := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.B, CoxeterMatrix.B, of_apply, hij, hij.symm, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The Weyl group of `CartanMatrix.C n` has Mathlib's Coxeter matrix of type B: the types B and C
have the same Weyl group. -/
theorem coxeter_C (n : ℕ) : (ofMatrix (CartanMatrix.C n)).coxeter = .ofMatrix (.B n) := by
  refine coxeter_ofMatrix_eq fun i j hij => ?_
  have hij' := Fin.val_ne_of_ne hij
  simp only [CartanMatrix.C, CoxeterMatrix.B, of_apply, hij, hij.symm, ite_false]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The Weyl group of `CartanMatrix.E 6` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_E₆ : (ofMatrix (CartanMatrix.E 6)).coxeter = .ofMatrix .E₆ := by decide +kernel
/-- The Weyl group of `CartanMatrix.E 7` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_E₇ : (ofMatrix (CartanMatrix.E 7)).coxeter = .ofMatrix .E₇ := by decide +kernel
/-- The Weyl group of `CartanMatrix.E 8` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_E₈ : (ofMatrix (CartanMatrix.E 8)).coxeter = .ofMatrix .E₈ := by decide +kernel
/-- The Weyl group of `CartanMatrix.F₄` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_F₄ : (ofMatrix CartanMatrix.F₄).coxeter = .ofMatrix .F₄ := by decide +kernel
/-- The Weyl group of `CartanMatrix.G₂` has Mathlib's Coxeter matrix of this type. -/
theorem coxeter_G₂ : (ofMatrix CartanMatrix.G₂).coxeter = .ofMatrix .G₂ := by decide +kernel

end Cartan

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
