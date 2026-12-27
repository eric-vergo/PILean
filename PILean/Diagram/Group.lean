/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.CommDiagram
import PILean.Diagram.Graph

/-!
# Finite groups: Cayley tables and Cayley graphs

A `FinMagma` is a binary operation on `Fin n` given by its table, with names for the elements.
The library checks if it is a group, and does not assume it. `FinMagma.isGroup` decides
associativity, an identity and inverses on the table.

* The **Cayley table** (`FinMagma.table`) draws the multiplication table. The headings of the
  rows and columns are the elements. Cell `(a, b)` holds the name of `a * b`, tinted in the color
  of `a * b` (series color `a * b`, `Ink.series`).
* The **Cayley graph** (`FinMagma.cayley`) for a list of generators is a `CommDiagram` whose
  objects are the elements. Take generator number `c`, with `s = gens[c]`. For each element `g`,
  the graph has an arrow `g → g * s` in series color `c`.
  An involution `s` is a generator for which `s * s` is the identity and `s` is not. For an
  involution, the two arrows `g → g s` and `g s → g` are drawn as one line without a tip. The
  line goes from the smaller number to the larger.

## Main definitions

* `FinMagma`, `FinMagma.isAssoc`, `FinMagma.identity?`, `FinMagma.isGroup`,
  `FinMagma.isCommutative`, `FinMagma.isInvolution`
* `FinMagma.table`, `FinMagma.tableFigure`
* `FinMagma.cayleyArrows`, `FinMagma.cayley`, `FinMagma.cayleyFigure`
-/

namespace PILean.Diagram

/-- A binary operation on the elements `0, …, n - 1`, with their names. -/
structure FinMagma where
  /-- The number of elements. -/
  n : Nat
  /-- The operation. -/
  mul : Fin n → Fin n → Fin n
  /-- The elements' names, as a table and a Cayley graph write them. -/
  names : Array String := #[]
  /-- The formula of a name, for the lattice of the subgroups, whose names are formulas. -/
  tex : String → String := id

namespace FinMagma

/-- The most elements a table or a Cayley graph draws: the table has `n²` cells. -/
def maxElements : Nat := 64

/-- The name of element `i`: `names[i]`, or its number. -/
def name (M : FinMagma) (i : Nat) : String := M.names.getD i (toString i)

/-- True if the operation is associative. -/
def isAssoc (M : FinMagma) : Bool :=
  (List.finRange M.n).all fun a => (List.finRange M.n).all fun b => (List.finRange M.n).all fun c =>
    M.mul (M.mul a b) c == M.mul a (M.mul b c)

/-- True if `e` is an identity: `e * a = a = a * e` for every `a`. -/
def isIdentity (M : FinMagma) (e : Fin M.n) : Bool :=
  (List.finRange M.n).all fun a => M.mul e a == a && M.mul a e == a

/-- The identity, if there is one (the first element that is one). -/
def identity? (M : FinMagma) : Option (Fin M.n) := (List.finRange M.n).find? M.isIdentity

/-- True if the table is a group: associative, with an identity `e`, and every `a` has a `b`
with `a * b = e = b * a`. -/
def isGroup (M : FinMagma) : Bool :=
  M.isAssoc && match M.identity? with
    | some e => (List.finRange M.n).all fun a =>
        (List.finRange M.n).any fun b => M.mul a b == e && M.mul b a == e
    | none => false

/-- True if the operation is commutative: `a * b = b * a` for all `a`, `b`. -/
def isCommutative (M : FinMagma) : Bool :=
  (List.finRange M.n).all fun a => (List.finRange M.n).all fun b => M.mul a b == M.mul b a

/-- The elements that commute with each element (the center of a group). -/
def centre (M : FinMagma) : List Nat :=
  ((List.finRange M.n).filter fun a => (List.finRange M.n).all fun b => M.mul a b == M.mul b a).map
    (·.val)

/-- True if `s` is an involution: `s * s` is the identity and `s` is not. -/
def isInvolution (M : FinMagma) (s : Fin M.n) : Bool :=
  match M.identity? with
  | some e => M.mul s s == e && s != e
  | none => false

/-! ### The Cayley table -/

/-- The box of cell `(i, j)`. The rows go down and the columns go right. They start after the row
of headings at the top and the column of headings at the left, each of one unit. -/
def tableBox (i j : Nat) : QPoint × QPoint :=
  (((j : Rat) + 1, -((i : Rat) + 2)), ((j : Rat) + 2, -((i : Rat) + 1)))

/-- The center of cell `(i, j)`. -/
def tableCentre (i j : Nat) : QPoint := ((j : Rat) + 3 / 2, -((i : Rat) + 3 / 2))

/-- The cells `(i, j)`, row by row. -/
def cellPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

/-- The product of the elements numbered `i` and `j` (`0` outside the table). -/
def prod (M : FinMagma) (i j : Nat) : Nat :=
  if h : i < M.n ∧ j < M.n then (M.mul ⟨i, h.1⟩ ⟨j, h.2⟩).val else 0

/-- The marks of the cells: cell `(i, j)` is its box, tinted in the color of `i * j`. -/
def cellMarks (M : FinMagma) : List Mark :=
  (cellPairs M.n).map fun (i, j) =>
    { part := .cell i j, shape := .rect (tableBox i j).1 (tableBox i j).2,
      ink := .series (M.prod i j) true }

/-- The marks of the entries: the name of `i * j` at the center of cell `(i, j)`. -/
def entryMarks (M : FinMagma) : List Mark :=
  (cellPairs M.n).map fun (i, j) =>
    { part := .entry i j, shape := .text (M.name (M.prod i j)) (tableCentre i j) .center }

/-- The marks of the headings: the name of element `j` above column `j`, then the name of `i`
left of row `i`. -/
def headerMarks (M : FinMagma) : List Mark :=
  (List.range M.n).map (fun j =>
      { part := .header 1 j, shape := .text (M.name j) ((j : Rat) + 3 / 2, -1 / 2) .center }) ++
    (List.range M.n).map fun i =>
      { part := .header 0 i, shape := .text (M.name i) (1 / 2, -((i : Rat) + 3 / 2)) .center }

/-- The decorations of the table. These are the rule under the headings of the columns and the
rule to the right of the headings of the rows. They also include the sign of the operation `·` in
the corner.
-/
def tableDecorations (M : FinMagma) : List (Part × Shape) :=
  [(.guide, .segment (0, -1) ((M.n : Rat) + 1, -1)), (.guide, .segment (1, 0) (1, -((M.n : Rat) + 1))),
    (.note 0, .text "·" (1 / 2, -1 / 2) .center)]

/-- The width in pixels of a cell of the table: room for the longest name. -/
def cellPixels (M : FinMagma) : Float :=
  let longest := (List.range M.n).foldl (fun w i => max w (M.name i).length) 1
  max 36 (9 * longest.toFloat + 14)

/-- The marks of the table's decorations, in the faint ink. -/
def decorationMarks (M : FinMagma) : List Mark :=
  M.tableDecorations.map fun (p, s) => { part := p, shape := s, ink := .faint }

/-- The Cayley table: the rules and the corner (under the cells), the cells, the entries, the
headings. -/
def table (M : FinMagma) : Diagram where
  marks := M.decorationMarks ++ M.cellMarks ++ M.entryMarks ++ M.headerMarks
  width := M.cellPixels * (M.n.toFloat + 1) + 40

/-- The table, or a note for more than `maxElements` elements. -/
def tableFigure (M : FinMagma) : Diagram :=
  Diagram.capped (M.n ≤ maxElements) s!"{M.n} elements: too many to draw" fun _ => M.table

/-! ### The Cayley graph -/

/-- The arrows of the Cayley graph for the generators `gens`. For each generator (number `c`, in
series color `c`) and each element `g`, there is an arrow `g → g * s`. For an involution `s`,
there is one line without a tip for each pair `{g, g s}`, from the smaller number. -/
def cayleyArrows (M : FinMagma) (gens : List (Fin M.n)) : List CDArrow :=
  gens.zipIdx.flatMap fun (s, c) => (List.finRange M.n).filterMap fun g =>
    let h := M.mul g s
    if M.isInvolution s then
      if g.val < h.val then some { src := g, tgt := h, style := .line, ink := .series c false }
      else none
    else some { src := g, tgt := h, ink := .series c false }

/-- The Cayley graph as a diagram of the elements at the positions `pos`. -/
def cayley (M : FinMagma) (gens : List (Fin M.n)) (pos : Array QPoint) : CommDiagram where
  objects := ((List.range M.n).map M.name).toArray
  pos := pos
  arrows := M.cayleyArrows gens

/-- The elements on a circle of radius `radius` (`Layout.circular`). -/
def circlePositions (n : Nat) (radius : Rat := 1) : Array QPoint :=
  ((List.range n).map (Layout.circular n radius).pos).toArray

/-- The Cayley graph at the positions `pos`, or a note for more than `maxElements` elements or
more than 8 generators. -/
def cayleyFigure (M : FinMagma) (gens : List (Fin M.n)) (pos : Array QPoint) : Diagram :=
  Diagram.capped (M.n ≤ maxElements && gens.length ≤ 8)
    s!"{M.n} elements and {gens.length} generators: too many to draw" fun _ =>
    (M.cayley gens pos).figure

end FinMagma

end PILean.Diagram
