/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Panel.CommDiagram

/-!
# Commutative diagrams in rows and columns

A `CDGrid` is a commutative diagram as a table of objects. The columns are as wide as their widest
object and the rows as high as their highest one, with a separation between them, as in a matrix of
tikz-cd:

```
def g : Diagram.CDGrid where
  rows := [["A \\times_S B", "B"], ["A", "S"]]
  arrows := [{ src := (0, 0), tgt := (0, 1), label := "p" }, { src := (0, 0), tgt := (1, 0) },
    { src := (0, 1), tgt := (1, 1) }, { src := (1, 0), tgt := (1, 1), style := .mono }]
  corners := [((0, 0), (1, 1))]
  colSep := .large

def fig : Picture Rat := g.picture
```

An empty text is an empty cell. `CDGrid.toCommDiagram` is the diagram with the objects at the
centers of their cells, so its claims (`FinMaps.Commutes`) are those of any other `CommDiagram`.

## The sizes

The size of a text is a function of the grid, `CDGrid.size`. The usual one is `cdTextSize`, an
estimate that the kernel computes. `CDGrid.measured` takes the sizes from the typesetter instead:
the columns then are as wide as the texts that are drawn, and the kernel does not compute the
positions.

A length of the grid is in points, and 28 points are one unit. `CDGrid.picture` has this unit; in a
picture that is fitted to another width, the distances grow or shrink and the texts do not.

## Main definitions

* `CDSep`, `CDGridArrow`, `CDGrid`
* `CDGrid.colAt`, `CDGrid.rowAt`, `CDGrid.center`, `CDGrid.index`
* `CDGrid.toCommDiagram`, `CDGrid.drawOptions`, `CDGrid.panel`, `CDGrid.picture`
* `CDGrid.measured`

-/

namespace PILean.Diagram

/-! ### Grids -/

/-- A separation between rows or between columns: those of tikz-cd by name, or a length in points.
-/
inductive CDSep where
  /-- 4.5 points between rows, 6 between columns. -/
  | tiny
  /-- 9 and 12 points. -/
  | small
  /-- 13.5 and 18 points. -/
  | scriptsize
  /-- 18 and 24 points. -/
  | normal
  /-- 27 and 36 points. -/
  | large
  /-- 36 and 48 points. -/
  | huge
  /-- A length in points. -/
  | points (d : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- The separation of columns, in points. -/
def CDSep.columns : CDSep → Rat
  | .tiny => 6 | .small => 12 | .scriptsize => 18 | .normal => 24 | .large => 36 | .huge => 48
  | .points d => d

/-- The separation of rows, in points. -/
def CDSep.rows : CDSep → Rat
  | .points d => d
  | s => 3 / 4 * s.columns

/-- An arrow between two cells of a grid. -/
structure CDGridArrow where
  /-- The cell of the source: its row and its column, from 0. -/
  src : Nat × Nat
  /-- The cell of the target. -/
  tgt : Nat × Nat
  /-- The label. -/
  label : String := ""
  /-- True for a label on the right of the arrow. -/
  swap : Bool := false
  /-- The style. -/
  style : CDStyle := {}
  deriving DecidableEq, Repr, Inhabited

/-- A commutative diagram as a table of objects. -/
structure CDGrid where
  /-- The texts of the objects, row by row. An empty text is an empty cell. -/
  rows : List (List String)
  /-- The arrows. -/
  arrows : List CDGridArrow := []
  /-- The 2-cells, between arrows by their numbers. -/
  twoCells : List TwoCell := []
  /-- The styles of 2-cells, by their numbers. -/
  cells : List (Nat × CDCell) := []
  /-- The corner marks: the cell that has the mark, and the cell that it is open toward. -/
  corners : List ((Nat × Nat) × (Nat × Nat)) := []
  /-- The claims: from the object of the cell on, the two paths of arrows are the same map. -/
  paths : List ((Nat × Nat) × List Nat × List Nat) := []
  /-- The separation between rows. -/
  rowSep : CDSep := .normal
  /-- The separation between columns. -/
  colSep : CDSep := .normal
  /-- More room in points after single rows. -/
  extraRow : List (Nat × Rat) := []
  /-- More room in points after single columns. -/
  extraCol : List (Nat × Rat) := []
  /-- True if a separation is between the centers of two rows or columns, and not between their
  texts. -/
  origins : Bool := false
  /-- The size in points of the node with a text. -/
  size : String → Rat × Rat := cdTextSize
  /-- The clearance, the distance of parallel arrows and the text size of the labels. The other
  options are those of the grid. -/
  options : CDOptions := {}

namespace CDGrid

/-- The text of a cell; empty outside the table. -/
def text (g : CDGrid) (p : Nat × Nat) : String := (g.rows.getD p.1 []).getD p.2 ""

/-- The largest of the numbers, and at least 0. -/
def Impl.largest (qs : List Rat) : Rat := qs.foldr max 0

/-- The width of column `j`, in points: that of its widest text. -/
def colWidth (g : CDGrid) (j : Nat) : Rat :=
  Impl.largest (g.rows.map fun r =>
    if (r.getD j "").isEmpty then 0 else (g.size (cdText (r.getD j ""))).1)

/-- The height of row `i`, in points: that of its highest text. -/
def rowHeight (g : CDGrid) (i : Nat) : Rat :=
  Impl.largest ((g.rows.getD i []).map fun s => if s.isEmpty then 0 else (g.size (cdText s)).2)

/-- The separation after column `j`, in points. -/
def colGap (g : CDGrid) (j : Nat) : Rat := g.colSep.columns + (g.extraCol.lookup j).getD 0

/-- The separation after row `i`, in points. -/
def rowGap (g : CDGrid) (i : Nat) : Rat := g.rowSep.rows + (g.extraRow.lookup i).getD 0

/-- The distance of the center of column `j` from that of the first column, in points. -/
def colAt (g : CDGrid) : Nat → Rat
  | 0 => 0
  | j + 1 => g.colAt j +
      if g.origins then g.colGap j else g.colWidth j / 2 + g.colGap j + g.colWidth (j + 1) / 2

/-- The distance of the center of row `i` below that of the first row, in points. -/
def rowAt (g : CDGrid) : Nat → Rat
  | 0 => 0
  | i + 1 => g.rowAt i +
      if g.origins then g.rowGap i else g.rowHeight i / 2 + g.rowGap i + g.rowHeight (i + 1) / 2

/-- The center of a cell, in units of 28 points. -/
def center (g : CDGrid) (p : Nat × Nat) : QPoint := (g.colAt p.2 / 28, -g.rowAt p.1 / 28)

/-- The cells that are not empty, row by row, with their texts. -/
def filled (g : CDGrid) : List ((Nat × Nat) × String) :=
  g.rows.zipIdx.flatMap fun (r, i) =>
    (r.zipIdx.map fun (s, j) => ((i, j), s)).filter fun c => !c.2.isEmpty

/-- The number of the object of a cell; for an empty cell, a number that no object has. -/
def index (g : CDGrid) (p : Nat × Nat) : Nat := g.filled.findIdx (·.1 == p)

/-- The diagram of the grid: the cells that are not empty, row by row, each at its center. An arrow
from or to an empty cell makes the diagram not valid (`CommDiagram.Valid`), and its panel has a
problem. -/
def toCommDiagram (g : CDGrid) : CommDiagram where
  objects := (g.filled.map (·.2)).toArray
  pos := (g.filled.map fun c => g.center c.1).toArray
  arrows := g.arrows.map fun a =>
    { src := g.index a.src, tgt := g.index a.tgt, label := a.label, swap := a.swap }
  twoCells := g.twoCells
  paths := g.paths.map fun (p, a, b) => (g.index p, a, b)

/-- The options that the panel of the grid is drawn with. -/
def drawOptions (g : CDGrid) : CDOptions :=
  { g.options with
    unit := 1
    styles := g.arrows.zipIdx.map fun (a, k) => (k, a.style)
    cells := g.cells
    corners := g.corners.map fun (p, q) => (g.index p, g.index q) }

/-- The panel of the grid. -/
def panel (g : CDGrid) : Picture.Panel Rat := g.toCommDiagram.panelWith g.drawOptions

/-- The picture of the grid, in the size that its texts and separations give. -/
def picture (g : CDGrid) (title : String := "") : Picture Rat :=
  { elems := g.panel.body, unit := some 28, title }

/-- The grid with the sizes of its texts taken from the typesetter: `m` is the measure of the theme
that the picture is drawn in, as `Picture.Theme.measure` gives it. Each text is measured once. -/
def measured (g : CDGrid) (m : Picture.Measure) : CDGrid :=
  let sizes := (g.filled.map fun c => cdText c.2).eraseDups.map fun s =>
    let b := m.text s none none
    (s, b.width + 2 * m.innerSep, b.height + b.depth + 2 * m.innerSep)
  { g with size := fun s => (sizes.lookup s).getD (g.size s) }

/-- True if the arrows go between cells that are not empty, and the claims and the 2-cells are about
arrows of the grid. -/
def Valid (g : CDGrid) : Bool := g.toCommDiagram.Valid

/-! ### Where the rows and the columns are -/

/-! ### The objects and the arrows -/

end CDGrid

/-- A grid is a panel. -/
instance : Picture.ToPanel CDGrid Rat := ⟨fun name g => { g.panel with name }⟩

end PILean.Diagram
