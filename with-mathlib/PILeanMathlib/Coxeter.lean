/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.Coxeter.Basic
import PILean.Algebra.Coxeter

/-!
# Diagrams of Mathlib's Coxeter matrices

A Coxeter matrix `M : CoxeterMatrix (Fin n)` is drawn by `M.diagram`:

```
CoxeterMatrix.H₄.diagram
(CoxeterMatrix.I 5).diagram (labels := .generators)
```

For a matrix on another index type, give an enumeration `e` of it: `(M.reindex e).diagram`.

`PILean.Algebra.Coxeter.ofMatrix` is the matrix as PILean's data, and the diagram draws its lines:
two generators are joined when their number is not 2, and the line has this number. The number 0,
which is `∞`, is written so, and 3 is not written.

## The named matrices

`CoxeterMatrix.I m` is the matrix of the dihedral group with the number `m + 2`. The numbers of
`H₃` and `H₄` end with the 5; PILean's `Coxeter.H n` begins with it.

## Weyl groups

`(Cartan.ofMatrix A).coxeter` is the Coxeter matrix that the usual rule gives for a Cartan matrix
`A`, and `(Cartan.ofMatrix A).coxeter.draw` draws it.

In this version of Mathlib `CoxeterMatrix.D n` joins the last two generators, so its diagram has a
triangle: it is not the diagram of type D. `(Cartan.ofMatrix (CartanMatrix.D n)).coxeter.draw` draws
that one.

## Main definitions

* `PILean.Algebra.Coxeter.ofMatrix`, `CoxeterMatrix.diagram`.
-/

open Matrix

namespace PILean.Algebra

namespace Coxeter

variable {n : ℕ}

/-- A Coxeter matrix of Mathlib as the data of a diagram. -/
def ofMatrix (M : CoxeterMatrix (Fin n)) : Coxeter :=
  ofFn n fun i j => if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 2

end Coxeter

open PILean.Picture in
/-- The Coxeter diagram of a matrix, as an element of a picture (`PILean.Algebra.Coxeter.draw`). A
line without a number has the number 3. The picture needs about 34 points for one unit: write
`unit := some 34`.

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

end PILean.Algebra
