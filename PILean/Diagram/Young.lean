/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Basic

/-!
# Young diagrams and tableaux

A Young diagram is given by its row lengths `λ = [λ₀, λ₁, …]`. It is a partition when the
lengths are positive and weakly decreasing, but the drawing does not require this. Cell
`(i, j)`, in row `i` and column `j`, is drawn exactly when `j < λᵢ`.

* In English notation, row 0 is at the top and the rows go down.
* In French notation, row 0 is at the bottom and the rows go up.
* In the two notations, the columns go right.

Each cell is the unit square `[j, j + 1] × [-(i + 1), -i]` (English) or
`[j, j + 1] × [i, i + 1]` (French).

A tableau is a filling: row `i` is the list of its entries. Thus its shape is the list of the
lengths of the rows. The entry of cell `(i, j)` is written at the center of the cell.

## Main definitions

* `Convention`, `cellBox`, `cellList`
* `YoungShape`: a shape and a convention. `Tableau`: a filling and a convention.
* `Tableau.IsSemistandard`, `Tableau.IsStandard` (decidable)
* `draw`, `figure` for the two types
-/

namespace PILean.Diagram

/-- How a Young diagram is laid out: English (row 0 at the top) or French (row 0 at the
bottom). -/
inductive Convention where
  /-- Row 0 at the top, and the rows go down. -/
  | english
  /-- Row 0 at the bottom, and the rows go up. -/
  | french
  deriving DecidableEq, Repr, Inhabited

/-- The unit square of cell `(i, j)` in a convention, as its lower-left and upper-right
corners. -/
def cellBox : Convention → Nat → Nat → QPoint × QPoint
  | .english, i, j => (((j : Rat), -((i : Rat) + 1)), ((j : Rat) + 1, -(i : Rat)))
  | .french, i, j => (((j : Rat), (i : Rat)), ((j : Rat) + 1, (i : Rat) + 1))

/-- The center of the cell `(i, j)` in a convention. -/
def cellCentre (c : Convention) (i j : Nat) : QPoint :=
  let (lo, hi) := cellBox c i j
  ((lo.1 + hi.1) / 2, (lo.2 + hi.2) / 2)

/-- The cells of the shape `λ`, row by row and left to right. -/
def cellList (rows : List Nat) : List (Nat × Nat) :=
  (List.range rows.length).flatMap fun i => (List.range (rows.getD i 0)).map fun j => (i, j)

/-- The most cells `figure` draws. -/
def maxCells : Nat := 4096

/-- The mark of a cell in a convention: its unit square, in the ink `k`. -/
def cellMark (c : Convention) (k : Ink) (e : Nat × Nat) : Mark :=
  { part := .cell e.1 e.2, shape := .rect (cellBox c e.1 e.2).1 (cellBox c e.1 e.2).2, ink := k }

/-- A Young diagram to draw: its row lengths and its convention. (Mathlib's `YoungDiagram`, a
lower set of cells, is bound to it in the package `pilean-mathlib`.) -/
structure YoungShape where
  /-- The row lengths `λ₀, λ₁, …`. -/
  rows : List Nat
  /-- English or French. -/
  convention : Convention := .english

namespace YoungShape

/-- The marks of the diagram: one unit square per cell, row by row, tinted with accent 0. -/
def cellMarks (Y : YoungShape) : List Mark :=
  (cellList Y.rows).map (cellMark Y.convention (.tint 0))

/-- The diagram (`cellMarks`). -/
def draw (Y : YoungShape) : Diagram where
  marks := Y.cellMarks

/-- The figure: the diagram, or a note when the shape has more than `maxCells` cells (counted
up to the cap). -/
def figure (Y : YoungShape) : Diagram :=
  if Y.rows.foldl (fun s r => min (s + r) (maxCells + 1)) 0 ≤ maxCells then Y.draw
  else { marks := [{ part := .note 0, shape := .text "too many cells to draw" (0, 0) .center }] }

end YoungShape

/-- A tableau: its rows of entries (so its shape is the list of their lengths) and a convention.
-/
structure Tableau where
  /-- The entries, row by row. -/
  entries : List (List Nat)
  /-- English or French. -/
  convention : Convention := .english

namespace Tableau

/-- The shape: the lengths of the rows. -/
def shape (T : Tableau) : List Nat := T.entries.map List.length

/-- The entry of cell `(i, j)` (0 outside the shape). -/
def entry (T : Tableau) (i j : Nat) : Nat := (T.entries.getD i []).getD j 0

/-- The property that the rows weakly increase and the columns strictly increase (and the shape is a
partition: its rows weakly decrease). -/
def IsSemistandard (T : Tableau) : Prop :=
  (T.shape.zip T.shape.tail).all (fun (a, b) => b ≤ a) = true ∧
  (cellList T.shape).all (fun (i, j) =>
    (j + 1 < T.shape.getD i 0 → T.entry i j ≤ T.entry i (j + 1)) &&
    (j < T.shape.getD (i + 1) 0 → T.entry i j < T.entry (i + 1) j)) = true

instance (T : Tableau) : Decidable T.IsSemistandard :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The property that the tableau is standard: semistandard with entries `1, …, n`, each once, for
its `n` cells (each of `1, …, n` occurs exactly once among the `n` entries). -/
def IsStandard (T : Tableau) : Prop :=
  T.IsSemistandard ∧ (List.range (cellList T.shape).length).all (fun k =>
    ((cellList T.shape).map fun (i, j) => T.entry i j).count (k + 1) == 1) = true

instance (T : Tableau) : Decidable T.IsStandard :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The squares of the tableau: the unit square of each cell, in the ink. -/
def cellMarks (T : Tableau) : List Mark := (cellList T.shape).map (cellMark T.convention .ink)

/-- The entries of the tableau: `((i, j), T(i, j))` for each cell, in order. -/
def entryTexts (T : Tableau) : List ((Nat × Nat) × String) :=
  (cellList T.shape).map fun (i, j) => ((i, j), toString (T.entry i j))

/-- The entries of the tableau as marks: the entry of each cell at its center. -/
def entryMarks (T : Tableau) : List Mark :=
  T.entryTexts.map fun e =>
    { part := .entry e.1.1 e.1.2, shape := .text e.2 (cellCentre T.convention e.1.1 e.1.2) .center }

/-- The diagram: the unit square of each cell (`cellMarks`), then its entry at its center
(`entryMarks`). -/
def draw (T : Tableau) : Diagram where
  marks := T.cellMarks ++ T.entryMarks

/-- The figure: the diagram, or a note for more than `maxCells` cells. -/
def figure (T : Tableau) : Diagram :=
  if T.entries.foldl (fun s r => min (s + r.length) (maxCells + 1)) 0 ≤ maxCells then T.draw
  else { marks := [{ part := .note 0, shape := .text "too many cells to draw" (0, 0) .center }] }

end Tableau

end PILean.Diagram
