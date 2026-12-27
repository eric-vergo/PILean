/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import PILean.Logic.Table
import PILeanMathlib.Enumeration

/-!
# Mathlib's matrices as tables

A `Matrix` of Mathlib is drawn in one call:

```
open PILean PILean.Logic

def rotation : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

#check (Table.ofMatrix rotation).picture
```

`Table.ofMatrix` is for the index types `Fin m` and `Fin n`. `Table.ofIndexed` is for a matrix over
any types with a `FinEnum`, and writes the names of the indices at the rows and the columns.
`Table.ofBlocks` draws a matrix of blocks, such as `Matrix.fromBlocks A B C D`, with dashed lines
between the blocks.

The class `ToEntry` says how an entry is written. Natural numbers, integers and rational numbers are
numbers of the table, and every other type with a `PicName` is written by its names. The argument
`entry` replaces the class. A matrix over another type, such as `ℝ`, needs one of the two:

```
#check fun x : ℝ => (Table.ofMatrix !![x, 0; 0, x] (entry := fun y =>
  if y = 0 then .num 0 else .tex "x")).picture
```

## Main definitions

* `ToEntry`, `toEntry`: an element of a type as an entry of a table.
* `Table.ofMatrix`, `Table.ofIndexed`, `Table.ofBlocks`: the table of a matrix.
-/

namespace PILean.Logic

open PILean.Diagram (picName PicName nth enumNames)

/-! ### Entries -/

/-- How an element of `R` is written in a matrix. -/
class ToEntry (R : Type*) where
  /-- The entry of a table for the element. -/
  toEntry : R → Entry

export ToEntry (toEntry)

/-- An element with a name is written as its name. -/
instance (priority := 10) {R : Type*} [PicName R] : ToEntry R := ⟨fun a => .tex (picName a)⟩

instance : ToEntry ℕ := ⟨fun a => .num a⟩
instance : ToEntry ℤ := ⟨fun a => .num a⟩
instance : ToEntry ℚ := ⟨.num⟩

namespace Table

variable {R : Type*} {m n : ℕ}

/-! ### Matrices with numbered rows and columns -/

/-- The table of a matrix. -/
def ofMatrix (A : Matrix (Fin m) (Fin n) R)
    (entry : R → Entry := by exact PILean.Logic.ToEntry.toEntry)
    (delim : Delim := .paren) : Table :=
  matrix (List.ofFn fun i => List.ofFn fun j => entry (A i j)) delim

/-! ### Matrices with named rows and columns -/

section Indexed

variable {ι κ : Type*} [FinEnum ι] [FinEnum κ]

/-- The table of a matrix whose rows and columns are the elements of two types, in the order of
`FinEnum`, with their names beside the rows and above the columns. -/
def ofIndexed [PicName ι] [PicName κ] (A : Matrix ι κ R)
    (entry : R → Entry := by exact PILean.Logic.ToEntry.toEntry)
    (delim : Delim := .paren) : Table :=
  ofMatrix (A.submatrix (nth ι) (nth κ)) entry delim |>.rowNames (enumNames ι).toList
    |>.colNames (enumNames κ).toList

variable [PicName ι] [PicName κ]

end Indexed

/-! ### Matrices of blocks -/

variable {k l : ℕ}

/-- The table of a matrix of blocks, such as `Matrix.fromBlocks A B C D`, with dashed lines between
the blocks. -/
def ofBlocks (A : Matrix (Fin m ⊕ Fin k) (Fin n ⊕ Fin l) R)
    (entry : R → Entry := by exact PILean.Logic.ToEntry.toEntry)
    (delim : Delim := .paren) : Table :=
  ofMatrix (A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) entry delim |>.partition [m] [n]

end Table

end PILean.Logic
