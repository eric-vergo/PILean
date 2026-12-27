/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import PILean.Algebra.Dynkin

/-!
# Dynkin diagrams of Mathlib's Cartan matrices

A matrix `A : Matrix (Fin n) (Fin n) ℤ` is drawn by `A.dynkin`:

```
(CartanMatrix.E 8).dynkin
(CartanMatrix.B 5).dynkin (labels := .roots)
```

`PILean.Algebra.Cartan.ofMatrix` is the matrix as PILean's data, and the diagram draws its bonds.
Two vertices are joined when the entry is not zero, and the sign of the bond (its lines and its
arrow) is that of the two entries. Both sides have the entry `⟨αᵢ, αⱼ^∨⟩` in row `i` and column `j`.
An arrow points to the shorter root.

PILean draws every generalized Cartan matrix: the finite ones, and also the affine ones. A matrix
that is not a Cartan matrix is a problem of the picture.

## Main definitions

* `PILean.Algebra.Cartan.ofMatrix`, `Matrix.dynkin`: a matrix of Mathlib as data, and its diagram.
-/

open Matrix

namespace PILean.Algebra

/-! ### The conversion -/

namespace Cartan

variable {n : ℕ}

/-- A matrix of Mathlib as the data of a Dynkin diagram. -/
def ofMatrix (A : Matrix (Fin n) (Fin n) ℤ) : Cartan :=
  .ofFn n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

end Cartan

open PILean.Picture in
/-- The Dynkin diagram of a matrix, as an element of a picture (`PILean.Algebra.Cartan.draw`). For a
matrix that is not a Cartan matrix the picture has a problem. The picture needs about 34 points for
one unit: write `unit := some 34`.

* `labels` says what is written at the vertices: the numbers from 1, the names of the simple roots,
  the marks of an affine matrix, or your own formulas.
* `filled` and `crossed` have the vertices that are filled or crossed.
* `name` names the diagram: with `name := "E"`, `E.v3` is the center of the vertex number 3, from
  0. -/
def _root_.Matrix.dynkin {n : ℕ} {K : Type} [Scalar K] (A : Matrix (Fin n) (Fin n) ℤ)
    (labels : DynkinLabels := .numbers) (filled crossed : List (Fin n) := [])
    (name : String := "") : Elem K :=
  (Cartan.ofMatrix A).draw labels (filled.map (·.val)) (crossed.map (·.val)) name

end PILean.Algebra
