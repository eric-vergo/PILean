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

## Main results

* `Table.entry_ofMatrix`: entry `(i, j)` of the table is `A i j`. `Table.nRows_ofMatrix` and
  `Table.nCols_ofMatrix` give the size.
* `Table.ofMatrix_injective`: when different elements are written differently, different matrices
  have different tables.
* `Table.entry_ofIndexed`: the same for index types with a `FinEnum`.
* `Table.entry_ofBlocks`: the same for a matrix of blocks.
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

/-- Different natural numbers are different entries. -/
theorem toEntry_nat_injective : Function.Injective (toEntry : ℕ → Entry) := fun _ _ h =>
  Nat.cast_injective (R := ℚ) (Entry.num.inj h)

/-- Different integers are different entries. -/
theorem toEntry_int_injective : Function.Injective (toEntry : ℤ → Entry) := fun _ _ h =>
  Int.cast_injective (α := ℚ) (Entry.num.inj h)

/-- Different rational numbers are different entries. -/
theorem toEntry_rat_injective : Function.Injective (toEntry : ℚ → Entry) := fun _ _ h =>
  Entry.num.inj h

namespace Table

variable {R : Type*} {m n : ℕ}

/-! ### Matrices with numbered rows and columns -/

/-- The table of a matrix. -/
def ofMatrix (A : Matrix (Fin m) (Fin n) R)
    (entry : R → Entry := by exact PILean.Logic.ToEntry.toEntry)
    (delim : Delim := .paren) : Table :=
  matrix (List.ofFn fun i => List.ofFn fun j => entry (A i j)) delim

/-- The entry that is written at `(i, j)` is `A i j`. -/
@[simp] theorem entry_ofMatrix (A : Matrix (Fin m) (Fin n) R) (entry : R → Entry) (delim : Delim)
    (i : Fin m) (j : Fin n) : (ofMatrix A entry delim).entry i j = entry (A i j) := by
  simp [ofMatrix, matrix, Table.entry, List.getD_eq_getElem?_getD]

/-- The table has a row for each row of the matrix. -/
@[simp] theorem nRows_ofMatrix (A : Matrix (Fin m) (Fin n) R) (entry : R → Entry) (delim : Delim) :
    (ofMatrix A entry delim).nRows = m := by
  simp [ofMatrix, matrix, nRows]

/-- The table has a column for each column of the matrix, when there is a row. -/
@[simp] theorem nCols_ofMatrix [NeZero m] (A : Matrix (Fin m) (Fin n) R) (entry : R → Entry)
    (delim : Delim) : (ofMatrix A entry delim).nCols = n := by
  have key : ∀ (l : List ℕ) (b : ℕ), (∀ x ∈ l, x = n) → (b = n ∨ b ≤ n ∧ l ≠ []) →
      l.foldl max b = n := by
    intro l
    induction l with
    | nil => intro b _ hb; simpa using hb
    | cons x l ih =>
      intro b hl hb
      obtain rfl := hl x (List.mem_cons_self ..)
      refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (.inl ?_)
      rcases hb with rfl | hb
      · exact max_self _
      · exact max_eq_right hb.1
  refine key _ _ (fun x hx => ?_) (.inr ⟨Nat.zero_le n, ?_⟩)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hr
    simp
  · simp [ofMatrix, matrix, NeZero.ne m]

/-- Different matrices have different tables, when different elements are written differently. -/
theorem ofMatrix_injective {entry : R → Entry} (h : Function.Injective entry) (delim : Delim) :
    Function.Injective fun A : Matrix (Fin m) (Fin n) R => ofMatrix A entry delim := by
  intro A B hAB
  funext i j
  have := congrArg (fun t => t.entry i j) hAB
  simp only [entry_ofMatrix] at this
  exact h this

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

/-- The entry in row `i` and column `j` is the one of element `i` of `ι` and element `j` of `κ`. -/
@[simp] theorem entry_ofIndexed (A : Matrix ι κ R) (entry : R → Entry) (delim : Delim)
    (i : Fin (FinEnum.card ι)) (j : Fin (FinEnum.card κ)) :
    (ofIndexed A entry delim).entry i j = entry (A (nth ι i) (nth κ j)) :=
  entry_ofMatrix (A.submatrix (nth ι) (nth κ)) entry delim i j

/-- The name beside row `i` is the one of element `i` of `ι`. -/
theorem rowLabels_ofIndexed (A : Matrix ι κ R) (entry : R → Entry) (delim : Delim)
    (i : Fin (FinEnum.card ι)) :
    (ofIndexed A entry delim).rowLabels.getD i "" = picName (nth ι i) := by
  simp [ofIndexed, rowNames, colNames, enumNames, List.getD_eq_getElem?_getD]

/-- The name above column `j` is the one of element `j` of `κ`. -/
theorem colLabels_ofIndexed (A : Matrix ι κ R) (entry : R → Entry) (delim : Delim)
    (j : Fin (FinEnum.card κ)) :
    (ofIndexed A entry delim).colLabels.getD j "" = picName (nth κ j) := by
  simp [ofIndexed, colNames, enumNames, List.getD_eq_getElem?_getD]

end Indexed

/-! ### Matrices of blocks -/

variable {k l : ℕ}

/-- The table of a matrix of blocks, such as `Matrix.fromBlocks A B C D`, with dashed lines between
the blocks. -/
def ofBlocks (A : Matrix (Fin m ⊕ Fin k) (Fin n ⊕ Fin l) R)
    (entry : R → Entry := by exact PILean.Logic.ToEntry.toEntry)
    (delim : Delim := .paren) : Table :=
  ofMatrix (A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) entry delim |>.partition [m] [n]

/-- The entry in row `i` and column `j`, which are counted through the blocks, is `A i j`. -/
theorem entry_ofBlocks (A : Matrix (Fin m ⊕ Fin k) (Fin n ⊕ Fin l) R) (entry : R → Entry)
    (delim : Delim) (i : Fin m ⊕ Fin k) (j : Fin n ⊕ Fin l) :
    (ofBlocks A entry delim).entry (finSumFinEquiv i) (finSumFinEquiv j) = entry (A i j) := by
  refine (entry_ofMatrix _ entry delim (finSumFinEquiv i) (finSumFinEquiv j)).trans ?_
  simp

end Table

end PILean.Logic
