/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.NumberTheory.Divisors
import PILean.Algebra.IndexLattice
import PILean.Diagram.Hasse
import PILeanMathlib.Enumeration
import PILeanMathlib.Group

/-!
# Finite orders and divisors as Hasse diagrams

Any partial order of Mathlib whose elements are numbered (`FinEnum`) and named (`PicName`) is drawn
by one call, in one of two ways:

* `FinPoset.of α` is a diagram with a dot for each element: `(FinPoset.of α).figure`.
* `IndexLattice.ofOrder α` is an element of a picture, with the names as nodes and, when wanted, a
  number at each line: `(IndexLattice.ofOrder α).draw (degrees := false)`. A number that has no free
  place beside its line is left out of the drawing, and `IndexLattice.omittedDegrees` lists the
  covers without one. A larger `rise` makes room.

```
/-- The order of the subsets of a set of four elements. -/
def subsets : IndexLattice := .ofOrder (Finset (Fin 4))

/-- Its picture. -/
def subsetsPicture : Picture Rat where
  elems := [subsets.draw (degrees := false)]
```

The order `≤` of `ℕ` on the divisors of a number is a chain, so the divisors ordered by divisibility
have a type of their own, `Divisor n`.

The covers are found by comparing each two elements with each third one. `FinPoset.figure` draws at
most `FinPoset.maxElements` elements. A picture that can be read has about thirty.

## Main definitions

* `FinPoset.of`, `IndexLattice.ofOrder`: the data of the two pictures of an order.
* `formulaName`: a name as a formula, for the members of a lattice.
* `Divisor n`: the divisors of `n`, ordered by divisibility. `IndexLattice.divisors n`: their
  picture, with the quotient as the number of each line.
-/

/-! ### Names as formulas -/

namespace PILean.Diagram

/-- The digit or the sign that a superscript of Unicode stands for. -/
def superscriptSign (c : Char) : Option Char :=
  ("⁰¹²³⁴⁵⁶⁷⁸⁹⁻".toList.zip "0123456789-".toList).lookup c

/-- A name as a formula: the text of the name, with the superscripts of Unicode (`powerName`) as
superscripts of the formula. The name `r²` is the formula `\text{r}^{2}`. -/
def formulaName (name : String) : String :=
  let go := name.toList.foldl (init := ("\\text{", false)) fun (out, raised) c =>
    match superscriptSign c, raised with
    | some d, true => (out.push d, true)
    | some d, false => ((out ++ "}^{").push d, true)
    | none, true => ((out ++ "}\\text{").push c, false)
    | none, false => (out.push c, false)
  go.1 ++ "}"

end PILean.Diagram

/-! ### A numbered order -/

namespace PILean.Diagram.FinPoset

variable (α : Type*) [FinEnum α] [PicName α] [PartialOrder α] [DecidableLE α]

/-- The Hasse diagram of a numbered partial order: element `i` is `nth α i`, with its name
(`picName`). The elements with the property `marked` have a dot in color. Each element and each
comparison is computed once. -/
def of (marked : α → Prop := fun _ => False) [DecidablePred marked] : FinPoset :=
  let f := Vector.ofFn (nth α)
  let le := Vector.ofFn fun i => Vector.ofFn fun j => decide (f[i] ≤ f[j])
  ⟨FinEnum.card α, fun i j => le[i][j], enumNames α, enumMarks α marked⟩

variable (marked : α → Prop) [DecidablePred marked]

end PILean.Diagram.FinPoset

/-! ### What the Hasse diagram of an order shows -/

namespace PILean.Algebra.IndexLattice

open PILean.Diagram

variable (α : Type*) [FinEnum α] [PicName α] [PartialOrder α] [DecidableLE α]

/-- The picture data of a numbered partial order: the names of the elements (`picName`), a line for
each cover with the number `deg a b`, and the elements with the property `marked` in color. A name
is LaTeX text, and `formulaName` makes the formula of it. -/
def ofOrder (deg : α → α → ℕ := fun _ _ => 1) (marked : α → Prop := fun _ => False)
    [DecidablePred marked] : IndexLattice where
  names := (FinEnum.toList α).map fun a => formulaName (picName a)
  covers := (FinPoset.of α).coverPairs.filterMap fun (i, j) =>
    if h : i < FinEnum.card α ∧ j < FinEnum.card α then
      some (i, j, deg (nth α ⟨i, h.1⟩) (nth α ⟨j, h.2⟩)) else none
  marked := ((List.finRange (FinEnum.card α)).filter fun i => marked (nth α i)).map Fin.val

variable (deg : α → α → ℕ) (marked : α → Prop) [DecidablePred marked]

end PILean.Algebra.IndexLattice

/-! ### Divisors -/

namespace PILean.Diagram

/-- The divisors of `n`, ordered by divisibility. -/
def Divisor (n : ℕ) : Type := {d : ℕ // d ∈ n.divisors}

namespace Divisor

variable {n : ℕ}

/-- `a ≤ b` says that `a` divides `b`. -/
instance : PartialOrder (Divisor n) where
  le a b := a.1 ∣ b.1
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Subtype.ext (Nat.dvd_antisymm h h')

instance : DecidableLE (Divisor n) := fun a b => inferInstanceAs (Decidable (a.1 ∣ b.1))

instance : DecidableLT (Divisor n) := decidableLTOfDecidableLE

/-- The divisors in increasing order. -/
instance : FinEnum (Divisor n) := inferInstanceAs (FinEnum {d : ℕ // d ∈ n.divisors})

instance : PicName (Divisor n) := ⟨fun d => picName d.1⟩

end Divisor

end PILean.Diagram

namespace PILean.Algebra.IndexLattice

open PILean.Diagram

/-- The divisors of `n`, with the quotient, a prime number, as the number of each line. The divisors
with the property `marked` are in color. -/
def divisors (n : ℕ) (marked : ℕ → Prop := fun _ => False) [DecidablePred marked] : IndexLattice :=
  ofOrder (Divisor n) (fun a b => b.1 / a.1) (fun a => marked a.1)

end PILean.Algebra.IndexLattice
