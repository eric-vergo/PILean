/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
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
operations over the arrows. A system without an equation has no matrix to draw, and its picture is a
problem. The second one ends in the reduced row echelon form of `A`.

The entries are rational numbers, because the elimination computes with them. A matrix over another
type, such as `ℤ` or `ℝ`, is not accepted; `A.map (↑)` is the matrix over `ℚ` of a matrix `A` over
`ℤ`.

## Main definitions

* `rowsOf`: the rows of a matrix, as the pictures of PILean use them.
* `augment`: the augmented matrix of a system.
* `Elimination.ofSystem`, `Elimination.ofMatrix`: the elimination of a system and of a matrix.
-/

namespace PILean.Logic

open Matrix

variable {m n : ℕ}

/-! ### The rows of a matrix -/

/-- The rows of a matrix. -/
def rowsOf (A : Matrix (Fin m) (Fin n) ℚ) : RatRows := List.ofFn fun i => List.ofFn (A i)

/-! ### Systems -/

/-- The augmented matrix of the system `A *ᵥ x = b`: the matrix `A` with `b` as its last column. -/
def augment (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Matrix (Fin m) (Fin (n + 1)) ℚ :=
  Matrix.of fun i => Fin.snoc (A i) (b i)

/-! ### The algorithm of Gauss and Jordan ends in a reduced matrix -/

/-! ### The elimination of a system and of a matrix -/

namespace Elimination

/-- The elimination of the system `A *ᵥ x = b`: the algorithm of Gauss and Jordan on the augmented
matrix, with a line before the right side. -/
def ofSystem (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Elimination :=
  { gauss (rowsOf (augment A b)) n with bar := some n }

/-- The elimination of a matrix: the algorithm of Gauss and Jordan on all columns. -/
def ofMatrix (A : Matrix (Fin m) (Fin n) ℚ) : Elimination := gauss (rowsOf A) n

end Elimination

end PILean.Logic
