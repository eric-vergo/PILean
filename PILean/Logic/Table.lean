/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Basic

/-!
# Matrices and tables

`matrix` makes a matrix from its rows. An entry is a number or a formula, and both can be in one
matrix:

```
matrix [[1, "x"], [0, 1/2]]
matrix [["A", "B"], [0, "D"]] |>.partition [1] [1]
matrix [[1, 2, 5], [3, 4, 6]] |>.augmented 2
matrix [[1, 2], [3, 4]] |>.highlight (0, 0) (1, 0) |>.arrow (0, 0) (1, 1) "f"
table ["$n$", "$n!$"] [[1, 1], [2, 2], [3, 6]]
```

`Table.draw` gives an element of a picture, `panel "M" t` a panel, and `Table.picture` a picture.
Rows and columns are counted from 0, as in the other kinds of PILean.

Each column is as wide as its widest entry, and all entries of a row have one baseline. The entry in
row `i` and column `j` is the node `t0-1`, so an element beside the matrix can refer to it.

| Part | Name | Part | Name |
|---|---|---|---|
| entry `(i, j)` | `t0-1` | label of row `i` | `row0` |
| highlighted block `k` | `block0` | label of column `j` | `col0` |
| arrow `k` | `a0` | delimiters | `left`, `right` |

## What is exact

The numbers and the texts of the entries, their rows and columns, the ends of the arrows and the
corners of the blocks are the data. The widths
come from an estimate of the texts (`Entry.width`), so distances, delimiters and rules are a
convention of the drawing. A table whose data do not fit is a problem of the picture
(`Table.problems`).

## Main definitions

* `Entry`: a number, a formula or words.
* `Table`, `matrix`, `determinant`, `table`.
* `Table.augmented`, `partition`, `ruled`, `highlight`, `boxed`, `arrow`, `rowNames`, `colNames`,
  `aligned`, `delimited`.
* `beside`, `above`, `blocks`, `blocksFit`: a matrix put together from blocks.
* `Table.elems`, `Table.draw`, `Table.picture`.

## Main results

* `entry_beside`, `entry_above`: an entry of a matrix of blocks is the entry of its block.
-/

namespace PILean.Logic

open PILean.Picture PILean.Topology
open PILean.Algebra (refusal)

/-! ### Entries -/

/-- An entry of a matrix or of a table. -/
inductive Entry where
  /-- A number. -/
  | num (q : Rat)
  /-- A formula, as LaTeX without dollar signs. The empty formula is an empty place. -/
  | tex (s : String)
  /-- Words, as LaTeX with the formulas between dollar signs. -/
  | words (s : String)
  deriving DecidableEq, Repr, Inhabited

instance (n : Nat) : OfNat Entry n := ⟨.num n⟩
instance : Coe String Entry := ⟨.tex⟩
instance : Coe Rat Entry := ⟨.num⟩
instance : Coe Int Entry := ⟨fun n => .num n⟩
instance : Coe Nat Entry := ⟨fun n => .num n⟩

namespace Entry

/-- The LaTeX of a rational number: a whole number, or a small fraction with its sign in front. -/
def ofRat (q : Rat) : String :=
  if q.den = 1 then toString q.num
  else s!"{if q.num < 0 then "-" else ""}\\tfrac\{{q.num.natAbs}}\{{q.den}}"

/-- The formula of an entry, without dollar signs. -/
def formula : Entry → String
  | .num q => ofRat q
  | .tex s => s
  | .words s => s!"\\text\{{s}}"

/-- The text of the node of an entry. -/
def text : Entry → String
  | .num q => s!"${ofRat q}$"
  | .tex s => Diagram.cdText s
  | .words s => s

/-- True if nothing is written for the entry. -/
def isEmpty : Entry → Bool
  | .num _ => false
  | .tex s | .words s => s.isEmpty

/-- The entry with the opposite sign. -/
instance : Neg Entry where
  neg
    | .num q => .num (-q)
    | e => .tex s!"-{e.formula}"

/-- The quotient of two numbers, or the fraction of two formulas. -/
instance : Div Entry where
  div
    | .num p, .num q => .num (p / q)
    | e, f => .tex s!"\\tfrac\{{e.formula}}\{{f.formula}}"

/-- The number of an entry, if it is one. -/
def number? : Entry → Option Rat
  | .num q => some q
  | _ => none

/-- About the width of the entry, in units of the picture. -/
def width : Entry → Rat
  | .num q =>
    if q.den = 1 then roomOf (ofRat q)
    else
      let digits := max (toString q.num.natAbs).length (toString q.den).length
      points ((if q.num < 0 then 8 else 0) + 4 * digits + 2)
  | .tex s | .words s => roomOf s

/-- About the height of the entry, in units of the picture. -/
def height : Entry → Rat
  | .num q => points (if q.den = 1 then 7 else 13)
  | .tex s | .words s => tallOf s

end Entry

/-! ### Tables -/

/-- A delimiter at a side of a matrix. -/
inductive Delim where
  /-- Nothing. -/
  | none
  /-- A parenthesis. -/
  | paren
  /-- A bracket. -/
  | bracket
  /-- A line, as for a determinant. -/
  | bar
  /-- Two lines, as for a norm. -/
  | bars
  /-- A brace. -/
  | brace
  deriving DecidableEq, Repr, Inhabited

/-- The place of the entries of a column. -/
inductive ColAlign where
  /-- At the left side of the column. -/
  | left
  /-- In the middle. -/
  | center
  /-- At the right side. -/
  | right
  deriving DecidableEq, Repr, Inhabited

/-- How a rule of a table is drawn. -/
inductive RuleLook where
  /-- A line. -/
  | line
  /-- A dashed line. -/
  | dashed
  /-- A thick line. -/
  | heavy
  deriving DecidableEq, Repr, Inhabited

/-- A block of entries that is marked: a tinted rectangle, or a frame. -/
structure Block where
  /-- The row and the column of a corner. -/
  corner : Nat × Nat
  /-- The row and the column of the opposite corner. -/
  opposite : Nat × Nat
  /-- The ink of the tint or of the frame. -/
  ink : Ink := .accent 0
  /-- True for a frame without a tint. -/
  frame : Bool := false
  deriving DecidableEq, Repr

/-- An arrow from an entry to another one. -/
structure EntryArrow where
  /-- The row and the column where the arrow starts. -/
  src : Nat × Nat
  /-- The row and the column where the arrow ends. -/
  tgt : Nat × Nat
  /-- The label, a formula. -/
  label : String := ""
  /-- The bend to the left, as a fraction of the length. -/
  bend : Rat := 0
  /-- The ink. -/
  ink : Ink := .accent 1
  /-- The place of the label, from 0 at the start to 1 at the end. Without it the label is in the
  middle, or away from there when another arrow crosses (`Table.labelPlace`). -/
  pos : Option Rat := none
  deriving DecidableEq, Repr

/-- A matrix or a table: entries in rows and columns, with what is drawn around and over them. -/
structure Table where
  /-- The entries, row by row. -/
  rows : List (List Entry)
  /-- The delimiters on the left and on the right. -/
  delims : Delim × Delim := (.none, .none)
  /-- The labels of the rows, on the left of the matrix; formulas. -/
  rowLabels : List String := []
  /-- The labels of the columns, above the matrix; formulas. -/
  colLabels : List String := []
  /-- The vertical rules, each by the number of the columns on its left. -/
  vrules : List (Nat × RuleLook) := []
  /-- The horizontal rules, each by the number of the rows above it. -/
  hrules : List (Nat × RuleLook) := []
  /-- The marked blocks. -/
  blocks : List Block := []
  /-- The arrows between entries. -/
  arrows : List EntryArrow := []
  /-- The places of the entries in the columns; in the middle for a column that is not listed. -/
  align : List ColAlign := []
  /-- The room between two columns, in points. -/
  colSep : Rat := 13
  /-- The room between two rows, in points. -/
  rowSep : Rat := 7
  /-- What is wrong with the data that the table comes from, such as blocks that do not fit. -/
  fault : Option String := none
  deriving DecidableEq, Repr

/-- The matrix with the rows `rows`, in parentheses. -/
def matrix (rows : List (List Entry)) (delim : Delim := .paren) : Table :=
  { rows, delims := (delim, delim) }

/-- The determinant of the matrix with the rows `rows`: the entries between two lines. -/
def determinant (rows : List (List Entry)) : Table := matrix rows .bar

/-- The matrix of the numbers `rows`. -/
def matrixOf (rows : List (List Rat)) (delim : Delim := .paren) : Table :=
  matrix (rows.map (·.map .num)) delim

/-- The table with the heads `head` of its columns, words, and with the rows `rows`: a thick rule
above and below, and a line under the heads. -/
def table (head : List String) (rows : List (List Entry)) : Table :=
  { rows := head.map .words :: rows
    hrules := [(0, .heavy), (1, .line), (rows.length + 1, .heavy)]
    colSep := 18, rowSep := 6 }

namespace Table

/-- The number of the rows. -/
def nRows (t : Table) : Nat := t.rows.length

/-- The number of the columns: the length of the longest row. -/
def nCols (t : Table) : Nat := (t.rows.map List.length).foldl max 0

/-- The entry in row `i` and column `j`; the empty formula outside the table. -/
def entry (t : Table) (i j : Nat) : Entry := (t.rows.getD i []).getD j (.tex "")

/-- The numbers of the matrix, if each entry is one. -/
def numbers? (t : Table) : Option (List (List Rat)) := t.rows.mapM (·.mapM Entry.number?)

/-! ### Changes -/

/-- The matrix with a line after `n` columns: an augmented matrix. -/
def augmented (t : Table) (n : Nat) (look : RuleLook := .line) : Table :=
  { t with vrules := t.vrules ++ [(n, look)] }

/-- The matrix with dashed lines after the rows `rows` and after the columns `cols`, each by the
number of the rows above it or of the columns on its left: a partition in blocks. -/
def partition (t : Table) (rows cols : List Nat) (look : RuleLook := .dashed) : Table :=
  { t with hrules := t.hrules ++ rows.map (·, look), vrules := t.vrules ++ cols.map (·, look) }

/-- The matrix with a line under the first `n` rows. -/
def ruled (t : Table) (n : Nat) (look : RuleLook := .line) : Table :=
  { t with hrules := t.hrules ++ [(n, look)] }

/-- The matrix with the block between two entries tinted. Without `opposite` it is one entry. -/
def highlight (t : Table) (corner : Nat × Nat) (opposite : Nat × Nat := corner)
    (ink : Ink := .accent 0) : Table :=
  { t with blocks := t.blocks ++ [{ corner, opposite, ink }] }

/-- The matrix with a frame around the block between two entries. -/
def boxed (t : Table) (corner : Nat × Nat) (opposite : Nat × Nat := corner)
    (ink : Ink := .accent 1) : Table :=
  { t with blocks := t.blocks ++ [{ corner, opposite, ink, frame := true }] }

/-- The matrix with row `i` tinted. -/
def highlightRow (t : Table) (i : Nat) (ink : Ink := .accent 0) : Table :=
  t.highlight (i, 0) (i, t.nCols - 1) ink

/-- The matrix with column `j` tinted. -/
def highlightCol (t : Table) (j : Nat) (ink : Ink := .accent 0) : Table :=
  t.highlight (0, j) (t.nRows - 1, j) ink

/-- The matrix with an arrow from an entry to another one. The rows and the columns get room for
arrows between neighbors. The label is in the middle of the arrow, or nearer to an end when another
arrow crosses there; `pos := some (3 / 4)` puts it after three quarters of the way. -/
def arrow (t : Table) (src tgt : Nat × Nat) (label : String := "") (bend : Rat := 0)
    (ink : Ink := .accent 1) (pos : Option Rat := none) : Table :=
  { t with
    arrows := t.arrows ++ [{ src, tgt, label, bend, ink, pos }]
    colSep := max t.colSep 24, rowSep := max t.rowSep 18 }

/-- The matrix with the labels `ls` of its rows. -/
def rowNames (t : Table) (ls : List String) : Table := { t with rowLabels := ls }

/-- The matrix with the labels `ls` of its columns. -/
def colNames (t : Table) (ls : List String) : Table := { t with colLabels := ls }

/-- The table with the places `as` of the entries in its columns. -/
def aligned (t : Table) (as : List ColAlign) : Table := { t with align := as }

/-- The table with the delimiters `left` and `right`. -/
def delimited (t : Table) (left : Delim) (right : Delim := left) : Table :=
  { t with delims := (left, right) }

/-! ### What is wrong -/

/-- True if the table has the row `p.1` and the column `p.2`. -/
def has (t : Table) (p : Nat × Nat) : Bool := p.1 < t.nRows && p.2 < t.nCols

/-- What is wrong with the data of the table: its fault, rows of different lengths, labels that are
too many or too few, rules, blocks and arrows outside the table, and labels outside of their
arrows. -/
def problems (t : Table) : List String :=
  let (m, n) := (t.nRows, t.nCols)
  let place := fun (p : Nat × Nat) => s!"({p.1}, {p.2})"
  t.fault.toList ++
  (if m = 0 ∨ n = 0 then ["there is no entry"] else []) ++
  (t.rows.zipIdx.filter (·.1.length ≠ n)).map (fun (r, i) =>
    s!"row {i} has {r.length} entries, and another row has {n}") ++
  (if t.rowLabels.isEmpty ∨ t.rowLabels.length = m then []
    else [s!"{t.rowLabels.length} labels of {m} rows"]) ++
  (if t.colLabels.isEmpty ∨ t.colLabels.length = n then []
    else [s!"{t.colLabels.length} labels of {n} columns"]) ++
  (t.vrules.filter (n < ·.1)).map (fun r => s!"a line after {r.1} of {n} columns") ++
  (t.hrules.filter (m < ·.1)).map (fun r => s!"a line after {r.1} of {m} rows") ++
  ((t.blocks.flatMap fun b => [b.corner, b.opposite]).filter (!t.has ·)).map
    (fun p => s!"a block with the corner {place p}, which is not in the matrix") ++
  ((t.arrows.flatMap fun a => [a.src, a.tgt]).filter (!t.has ·)).map
    (fun p => s!"an arrow with the end {place p}, which is not in the matrix") ++
  (t.arrows.filter fun a => a.src == a.tgt).map
    (fun a => s!"an arrow from {place a.src} to itself") ++
  (t.arrows.filter fun a => a.pos.any fun u => u < 0 || 1 < u).map
    (fun a => s!"a label outside of the arrow from {place a.src} to {place a.tgt}")

/-! ### The layout -/

/-- The places of the rows and of the columns: for each its middle and half of its size, in units of
the picture. The middle of the table is not the origin: the first column starts at the abscissa 0,
and the first row at the ordinate 0. -/
structure Places where
  /-- The middle and half of the width of each column. -/
  cols : List (Rat × Rat)
  /-- The middle and half of the height of each row. -/
  rows : List (Rat × Rat)
  deriving DecidableEq, Repr

/-- Intervals of the sizes `sizes` one after the other, `sep` apart, from `x` on: the middle and
half of the size of each. -/
def spread (sep : Rat) : Rat → List Rat → List (Rat × Rat)
  | _, [] => []
  | x, w :: ws => (x + w / 2, w / 2) :: spread sep (x + w + sep) ws

/-- The places of the rows and of the columns. -/
def places (t : Table) : Places :=
  let widths := (List.range t.nCols).map fun j =>
    greatest (max (points 5) (roomOf (t.colLabels.getD j ""))) (t.rows.map fun r =>
      (r.getD j (.tex "")).width)
  let heights := t.rows.map fun r => greatest (points 7) (r.map Entry.height)
  { cols := spread (points t.colSep) 0 widths
    rows := (spread (points t.rowSep) 0 heights).map fun (y, h) => (-y, h) }

namespace Places

/-- The middle and half of the width of column `j`. -/
def col (P : Places) (j : Nat) : Rat × Rat := P.cols.getD j (0, 0)

/-- The middle and half of the height of row `i`. -/
def row (P : Places) (i : Nat) : Rat × Rat := P.rows.getD i (0, 0)

/-- The point in the middle of the entry in row `i` and column `j`. -/
def center (P : Places) (i j : Nat) : QPoint := ((P.col j).1, (P.row i).1)

/-- The lower left and the upper right corner of all entries. -/
def box (P : Places) : QPoint × QPoint :=
  let (x, w) := P.col (P.cols.length - 1)
  let (y, h) := P.row (P.rows.length - 1)
  ((0, y - h), (x + w, 0))

/-- The abscissa between column `j - 1` and column `j`, for columns that are `sep` apart. -/
def vline (P : Places) (sep : Rat) (j : Nat) : Rat :=
  if j < P.cols.length then (P.col j).1 - (P.col j).2 - sep / 2
  else (P.col (j - 1)).1 + (P.col (j - 1)).2 + sep / 2

/-- The ordinate between row `i - 1` and row `i`, for rows that are `sep` apart. -/
def hline (P : Places) (sep : Rat) (i : Nat) : Rat :=
  if i < P.rows.length then (P.row i).1 + (P.row i).2 + sep / 2
  else (P.row (i - 1)).1 - (P.row (i - 1)).2 - sep / 2

/-- The lower left and the upper right corner of a block. It leaves a part of the room to the next
block free, and it goes at most `most` over the left and the right side of the entries, where the
delimiters are. -/
def block (P : Places) (colSep rowSep : Rat) (b : Block) (most : Rat := colSep) :
    QPoint × QPoint :=
  let (i, k) := (min b.corner.1 b.opposite.1, max b.corner.1 b.opposite.1)
  let (j, l) := (min b.corner.2 b.opposite.2, max b.corner.2 b.opposite.2)
  let (dx, dy) := (colSep * (2 / 5), rowSep * (2 / 5))
  let left := if j = 0 then min dx most else dx
  let right := if l + 1 = P.cols.length then min dx most else dx
  (((P.col j).1 - (P.col j).2 - left, (P.row k).1 - (P.row k).2 - dy),
    ((P.col l).1 + (P.col l).2 + right, (P.row i).1 + (P.row i).2 + dy))

end Places

/-- Where the segment from `p` to `q` crosses the one from `r` to `s`, as a part of the way from `p`
to `q`; nothing when they have no common point between their ends. -/
def crossing (p q r s : QPoint) : Option Rat :=
  let det := fun (a b : QPoint) => a.1 * b.2 - a.2 * b.1
  let (d, e, f) : QPoint × QPoint × QPoint :=
    ((q.1 - p.1, q.2 - p.2), (s.1 - r.1, s.2 - r.2), (r.1 - p.1, r.2 - p.2))
  let n := det d e
  let (t, u) := (det f e / n, det f d / n)
  if n = 0 ∨ t ≤ 0 ∨ 1 ≤ t ∨ u ≤ 0 ∨ 1 ≤ u then none else some t

/-- The place of the label of arrow `k`: the one that is given, or the first of the middle, the
quarters and the eighths that is not near a crossing with another arrow. The bends do not count. -/
def labelPlace (t : Table) (P : Places) (k : Nat) (a : EntryArrow) : Rat :=
  let at_ := fun (p : Nat × Nat) => P.center p.1 p.2
  let near := (t.arrows.zipIdx.filter (·.2 ≠ k)).filterMap fun (b, _) =>
    crossing (at_ a.src) (at_ a.tgt) (at_ b.src) (at_ b.tgt)
  a.pos.getD <| ([1 / 2, 1 / 4, 3 / 4, 1 / 8, 7 / 8].find? fun u =>
    near.all fun v => 1 / 5 ≤ (u - v).abs).getD (1 / 4)

/-! ### The drawing -/

/-- The name of the entry in row `i` and column `j`. -/
def entryName (i j : Nat) : String := s!"t{i}-{j}"

section Draw

variable {K : Type} [Scalar K]

/-- The left delimiter (or the right one, with `out := 1`) from `(x, lo)` to `(x, hi)`: its points
furthest from the matrix are `points 4` from `x` in the direction `out`. -/
def delimiter (d : Delim) (x lo hi out : Rat) (name : String) : List (Elem K) :=
  let m := (lo + hi) / 2
  let h := hi - lo
  let line := fun (cs : List QPoint) => withReduced cs fun cs => polyline (K := K) (cs.map pt)
  (match d with
  | .none => []
  | .bracket => [line [(x, hi), (x + out * points 3, hi), (x + out * points 3, lo), (x, lo)]]
  | .bar => [line [(x + out * points 1, hi), (x + out * points 1, lo)]]
  | .bars => [line [(x + out * points 1, hi), (x + out * points 1, lo)],
      line [(x + out * points 4, hi), (x + out * points 4, lo)]]
  | .paren =>
    -- the depth grows with the height, up to eight points
    let far := x + out * min (points 8) (h / 6 + points 1)
    [draw (Cubic.path [⟨(x, hi), (x + (far - x) * (3 / 5), hi - h / 8), (far, m + h / 5), (far, m)⟩,
      ⟨(far, m), (far, m - h / 5), (x + (far - x) * (3 / 5), lo + h / 8), (x, lo)⟩])]
  | .brace =>
    let w := out * points (7 / 2)
    let r := min (points 7) (h / 4)
    [draw (Cubic.path [⟨(x, hi), (x + w, hi), (x + w, hi - r / 3), (x + w, hi - r)⟩,
      ⟨(x + w, hi - r), (x + w, m + r), (x + w, m + r), (x + w, m + r)⟩,
      ⟨(x + w, m + r), (x + w, m + r / 3), (x + w, m), (x + 2 * w, m)⟩,
      ⟨(x + 2 * w, m), (x + w, m), (x + w, m - r / 3), (x + w, m - r)⟩,
      ⟨(x + w, m - r), (x + w, lo + r), (x + w, lo + r), (x + w, lo + r)⟩,
      ⟨(x + w, lo + r), (x + w, lo + r / 3), (x + w, lo), (x, lo)⟩])])
  |>.zipIdx.map fun ((e, k) : Elem K × Nat) =>
    e.width (9 / 10) |>.named (Diagram.Impl.numbered name k)

/-- The room that a delimiter of a matrix of the height `h` takes. -/
def _root_.PILean.Logic.Delim.room (d : Delim) (h : Rat) : Rat :=
  match d with
  | .none => 0
  | .paren => min (points 8) (h / 6 + points 1)
  | .bracket => points 3
  | .bar => points 1
  | .bars => points 4
  | .brace => points 7

/-- The node `name` with the text `s` in a line of text: `p` is the middle of its place, and `half`
half of the width of the place. -/
def cellText (name s : String) (p : QPoint) (half : Rat) (a : ColAlign := .center) : Elem K :=
  let x := match a with | .left => p.1 - half | .center => p.1 | .right => p.1 + half
  let side : Anchor := match a with | .left => .baseWest | .center => .base | .right => .baseEast
  withReduced (x, p.2 - axis) fun p => node name s |>.innerSep 2 |>.pos (pt p) side

/-- The entries as nodes, row by row, from the row number `i` on. An empty entry is a named
coordinate. -/
def entryElems (P : Places) (align : List ColAlign) (rows : List (List Entry)) : List (Elem K) :=
  rows.zipIdx.flatMap fun (r, i) => r.zipIdx.map fun (e, j) =>
    if e.isEmpty then withReduced (P.center i j) fun p => coord (entryName i j) (pt p)
    else cellText (entryName i j) e.text (P.center i j) (P.col j).2 (align.getD j .center)

/-- An arrow between two entries, with its label after the part `pos` of the way. -/
def _root_.PILean.Logic.EntryArrow.elem (a : EntryArrow) (k : Nat)
    (pos : Rat := a.pos.getD (1 / 2)) : Elem K :=
  let e : Elem K := Picture.arrow (entryName a.src.1 a.src.2) (entryName a.tgt.1 a.tgt.2)
  let e := (if a.bend = 0 then e else e.bend a.bend).stroke a.ink |>.named s!"a{k}"
  if a.label.isEmpty then e
  else
    let e := e.label (Diagram.cdText a.label) (pos := pos)
    if a.bend < 0 then e.mirror else e

/-- A rule from `p` to `q`. -/
def _root_.PILean.Logic.RuleLook.elem (l : RuleLook) (p q : QPoint) : Elem K :=
  let e : Elem K := line p q
  match l with
  | .line => e |>.width (3 / 5)
  | .dashed => e |>.width (3 / 5) |>.dashed
  | .heavy => e |>.width (6 / 5)

/-- The rectangle with the corners `p` and `q`, with rounded corners. It starts in the middle of a
side and has no closing segment, so a theorem about the picture sees what it covers
(`Hide.exactBox?`). -/
def blockElem (p q : QPoint) : Elem K :=
  let m := ((p.1 + q.1) / 2, p.2)
  withReduced [m, (q.1, p.2), q, (p.1, q.2), p, m] fun ps => polyline (ps.map pt) |>.rounded 2

/-- The corners of the matrix with its delimiters: the entries, and the room around them. -/
def frameBox (t : Table) (P : Places) : QPoint × QPoint :=
  let ((x0, y0), (x1, y1)) := P.box
  let dy := points t.rowSep / 2
  let dx := if t.delims = (.none, .none) then points t.colSep / 2 else points 7
  ((x0 - dx, y0 - dy), (x1 + dx, y1 + dy))

/-- The corners of the box of the drawing, with the delimiters and the labels. -/
def box (t : Table) : QPoint × QPoint :=
  let P := t.places
  let ((x0, y0), (x1, y1)) := t.frameBox P
  let h := y1 - y0
  let labels := if t.rowLabels.isEmpty then 0 else
    greatest 0 (t.rowLabels.map roomOf) + points 7
  ((x0 - t.delims.1.room h - labels, y0),
    (x1 + t.delims.2.room h, y1 + if t.colLabels.isEmpty then 0 else points 13))

/-- The elements of the table: the tinted blocks, the delimiters and the rules, the labels, the
entries, the frames and the arrows. For a table with a problem it is a problem of the picture. -/
def elems (t : Table) : List (Elem K) :=
  match t.problems with
  | p :: _ => [refusal s!"the picture of a matrix: {p}"]
  | [] =>
    withReduced (t.places.cols, t.places.rows) fun (cols, rows) =>
    let P : Places := { cols, rows }
    withReduced (t.frameBox P) fun ((x0, y0), (x1, y1)) =>
    let (sx, sy) := (points t.colSep, points t.rowSep)
    -- the delimiters are 7 points from the entries
    let edge := if t.delims = (.none, .none) then sx else points (26 / 5)
    let blocks : List (Elem K) := t.blocks.zipIdx.map fun (b, k) =>
      withReduced (P.block sx sy b edge) fun (p, q) =>
        let e : Elem K := blockElem p q |>.named s!"block{k}"
        if b.frame then e.stroke b.ink |>.width (9 / 10)
        else e.tint b.ink |>.noStroke |>.onLayer .background
    let rules : List (Elem K) :=
      (t.vrules.map fun (j, l) => l.elem (P.vline sx j, y0) (P.vline sx j, y1)) ++
        t.hrules.map fun (i, l) => l.elem (x0, P.hline sy i) (x1, P.hline sy i)
    let h := y1 - y0
    let rowLabels : List (Elem K) := t.rowLabels.zipIdx.map fun (s, i) =>
      cellText s!"row{i}" (Diagram.cdText s)
        (x0 - t.delims.1.room h - points 5, (P.row i).1) 0 .right
    let colLabels : List (Elem K) := t.colLabels.zipIdx.map fun (s, j) =>
      cellText s!"col{j}" (Diagram.cdText s) ((P.col j).1, y1 + points 7) 0
    blocks ++ delimiter t.delims.1 x0 y0 y1 (-1) "left" ++
      delimiter t.delims.2 x1 y0 y1 1 "right" ++
      rules ++ rowLabels ++ colLabels ++ entryElems P t.align t.rows ++
      t.arrows.zipIdx.map fun (a, k) => withReduced (t.labelPlace P k a) fun u => a.elem k u

/-- The table as an element of a picture, with 28 points to the unit. With `name := "M"` the entry
in row 0 and column 1 is `M.t0-1`. -/
def draw (t : Table) (name : String := "") : Elem K := .scope { name } t.elems

end Draw

instance : ToPanel Table Rat where
  toPanel name t := { name, body := t.elems, lo := t.box.1, hi := t.box.2 }

/-- The picture of the table alone. -/
def picture (t : Table) (title : String := "") (description : String := "") : Picture Rat :=
  sheet t.elems title description

end Table

/-! ### Blocks -/

/-- The entry in row `i` and column `j` of the matrix with the rows `A`. -/
def entryOf {α : Type} (A : List (List α)) (i j : Nat) : Option α := A[i]?.bind (·[j]?)

/-- The matrix `(A B)`. -/
def beside {α : Type} (A B : List (List α)) : List (List α) := List.zipWith (· ++ ·) A B

/-- The matrix with `A` above `B`. -/
def above {α : Type} (A B : List (List α)) : List (List α) := A ++ B

/-- An entry of `(A B)` is an entry of `A` in its `n` columns, and one of `B` after them. -/
theorem entry_beside {α : Type} (A B : List (List α)) (n i j : Nat) (hA : ∀ r ∈ A, r.length = n)
    (h : A.length = B.length) :
    entryOf (beside A B) i j = if j < n then entryOf A i j else entryOf B i (j - n) := by
  unfold entryOf beside
  rw [List.getElem?_zipWith]
  by_cases hi : i < A.length
  · have hi' : i < B.length := h ▸ hi
    have hn := hA A[i] (List.getElem_mem hi)
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.bind_some,
      List.getElem?_append, hn]
  · have hi' : ¬ i < B.length := h ▸ hi
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hi')]

/-- An entry of `A` above `B` is an entry of `A` in its rows, and one of `B` below them. -/
theorem entry_above {α : Type} (A B : List (List α)) (i j : Nat) :
    entryOf (above A B) i j =
      if i < A.length then entryOf A i j else entryOf B (i - A.length) j := by
  unfold entryOf above
  rw [List.getElem?_append]
  split <;> rfl

/-- True if the blocks make a matrix: each block is a rectangle, the blocks of a row have one
height, and those of a column have one width. -/
def blocksFit {α : Type} (bs : List (List (List (List α)))) : Bool :=
  let width := fun (A : List (List α)) => (A.head?.getD []).length
  bs.all fun r =>
    r.map width == (bs.head?.getD []).map width &&
      r.all fun A => A.length == (r.head?.getD []).length && A.all (·.length == width A)

/-- The matrix that the blocks `bs` make, with dashed lines between them: the blocks of a row have
one height, and those of a column one width, or the picture has a problem (`blocksFit`). -/
def blocks (bs : List (List (List (List Entry)))) (delim : Delim := .paren) : Table :=
  let rows := bs.map fun r => match r with
    | [] => []
    | A :: As => As.foldl beside A
  -- the ends of the blocks, without the last one
  let ends := fun (ns : List Nat) =>
    (ns.dropLast.foldl (fun (s, xs) n => (s + n, xs ++ [s + n])) ((0, []) : Nat × List Nat)).2
  let table := { matrix (rows.foldl above []) delim with
    fault := if blocksFit bs then none
      else some "the blocks of a row have different heights, or those of a column different widths" }
  table.partition (ends (rows.map List.length))
    (ends ((bs.head?.getD []).map fun A => (A.head?.getD []).length))

end PILean.Logic
