/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Panel.CommProofs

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
centers of their cells, so its claims (`FinMaps.Commutes`) and the theorems of
`PILean.Panel.CommProofs` are those of any other `CommDiagram`.

## The sizes

The size of a text is a function of the grid, `CDGrid.size`, and every theorem holds for each such
function. The usual one is `cdTextSize`, an estimate that the kernel computes. `CDGrid.measured`
takes the sizes from the typesetter instead: the columns then are as wide as the texts that are
drawn, and the kernel no longer computes the positions.

A length of the grid is in points, and 28 points are one unit. `CDGrid.picture` has this unit; in a
picture that is fitted to another width, the distances grow or shrink and the texts do not.

## Main definitions

* `CDSep`, `CDGridArrow`, `CDGrid`
* `CDGrid.colAt`, `CDGrid.rowAt`, `CDGrid.center`, `CDGrid.index`
* `CDGrid.toCommDiagram`, `CDGrid.drawOptions`, `CDGrid.panel`, `CDGrid.picture`
* `CDGrid.measured`

## Main results

* `CDGrid.colAt_succ`, `CDGrid.rowAt_succ`: neighboring columns have their separation between
  their widest texts.
* `CDGrid.le_colWidth`, `CDGrid.le_rowHeight`: no text is wider than its column or higher than its
  row.
* `CDGrid.objectLabel_index`, `CDGrid.pos_index`: the object of a cell has the text of the cell, and
  is at its center.
* `CDGrid.drawnArrows_panel`: the arrows are drawn between the objects of their cells.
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

/-- Two neighboring columns have the separation of the grid between their widest texts. -/
theorem colAt_succ (g : CDGrid) (h : g.origins = false) (j : Nat) :
    g.colAt (j + 1) - g.colWidth (j + 1) / 2 = g.colAt j + g.colWidth j / 2 + g.colGap j := by
  simp only [colAt, h]
  grind

/-- Two neighboring rows have the separation of the grid between their highest texts. -/
theorem rowAt_succ (g : CDGrid) (h : g.origins = false) (i : Nat) :
    g.rowAt (i + 1) - g.rowHeight (i + 1) / 2 = g.rowAt i + g.rowHeight i / 2 + g.rowGap i := by
  simp only [rowAt, h]
  grind

/-- With `origins`, the centers of two neighboring columns have the separation between them. -/
theorem colAt_succ_of_origins (g : CDGrid) (h : g.origins = true) (j : Nat) :
    g.colAt (j + 1) = g.colAt j + g.colGap j := by
  simp [colAt, h]

/-- With `origins`, the centers of two neighboring rows have the separation between them. -/
theorem rowAt_succ_of_origins (g : CDGrid) (h : g.origins = true) (i : Nat) :
    g.rowAt (i + 1) = g.rowAt i + g.rowGap i := by
  simp [rowAt, h]

private theorem Impl.le_largest {q : Rat} {qs : List Rat} (h : q ∈ qs) : q ≤ largest qs := by
  induction qs with
  | nil => simp at h
  | cons a qs ih =>
    have : largest (a :: qs) = max a (largest qs) := rfl
    rcases List.mem_cons.1 h with rfl | h
    · grind
    · have := ih h
      grind

/-- No text is wider than its column. -/
theorem le_colWidth (g : CDGrid) (p : Nat × Nat) (h : g.text p ≠ "") :
    (g.size (cdText (g.text p))).1 ≤ g.colWidth p.2 := by
  apply Impl.le_largest
  simp only [text, List.getD_eq_getElem?_getD] at h ⊢
  cases hr : g.rows[p.1]? with
  | none => simp [hr] at h
  | some r =>
    refine List.mem_map.2 ⟨r, List.mem_of_getElem? hr, ?_⟩
    simp only [hr, Option.getD_some] at h ⊢
    simp [h]

/-- No text is higher than its row. -/
theorem le_rowHeight (g : CDGrid) (p : Nat × Nat) (h : g.text p ≠ "") :
    (g.size (cdText (g.text p))).2 ≤ g.rowHeight p.1 := by
  apply Impl.le_largest
  simp only [text, List.getD_eq_getElem?_getD] at h ⊢
  cases hs : (g.rows[p.1]?.getD [])[p.2]? with
  | none => simp [hs] at h
  | some s =>
    refine List.mem_map.2 ⟨s, List.mem_of_getElem? hs, ?_⟩
    simp only [hs, Option.getD_some] at h ⊢
    simp [h]

/-! ### The objects and the arrows -/

/-- The cells that are not empty are listed with their texts. -/
theorem mem_filled {g : CDGrid} {p : Nat × Nat} {s : String} :
    (p, s) ∈ g.filled ↔ g.text p = s ∧ s ≠ "" := by
  obtain ⟨i, j⟩ := p
  simp only [filled, List.mem_flatMap, List.mem_filter, List.mem_map, text,
    List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨⟨r, i'⟩, hr, ⟨⟨s', j'⟩, hs, h⟩, hne⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rw [List.mem_zipIdx_iff_getElem?] at hr hs
    simp only at hr hs
    simp [hr, hs]
    simpa using hne
  · rintro ⟨h, hne⟩
    cases hr : g.rows[i]? with
    | none => simp [hr] at h; exact absurd h hne
    | some r =>
      cases hs : r[j]? with
      | none => simp [hr, hs] at h; exact absurd h hne
      | some s' =>
        simp only [hr, hs, Option.getD_some] at h
        subst h
        exact ⟨(r, i), List.mem_zipIdx_iff_getElem?.2 hr,
          ⟨(s', j), List.mem_zipIdx_iff_getElem?.2 hs, rfl⟩, by simpa using hne⟩

/-- The object of a cell that is not empty, in the list of the cells. -/
theorem filled_index (g : CDGrid) (p : Nat × Nat) (h : g.text p ≠ "") :
    g.filled[g.index p]? = some (p, g.text p) := by
  have hm : (p, g.text p) ∈ g.filled := mem_filled.2 ⟨rfl, h⟩
  have hl : g.index p < g.filled.length := List.findIdx_lt_length_of_exists ⟨_, hm, by simp⟩
  have he : (g.filled[g.index p]).1 = p := by
    have := List.findIdx_getElem (w := hl)
    rw [beq_iff_eq] at this
    exact this
  have ht := (mem_filled (p := (g.filled[g.index p]).1) (s := (g.filled[g.index p]).2)).1
    (List.getElem_mem hl)
  rw [List.getElem?_eq_getElem hl, Option.some.injEq]
  ext1
  · exact he
  · rw [← ht.1, he]

/-- The object of a cell that is not empty has the text of the cell. -/
theorem objectLabel_index (g : CDGrid) (p : Nat × Nat) (h : g.text p ≠ "") :
    g.toCommDiagram.objectLabel (g.index p) = g.text p := by
  simp [CommDiagram.objectLabel, toCommDiagram, filled_index g p h]

/-- The object of a cell that is not empty is at the center of the cell. -/
theorem pos_index (g : CDGrid) (p : Nat × Nat) (h : g.text p ≠ "") :
    g.toCommDiagram.pos.getD (g.index p) (0, 0) = g.center p := by
  simp [toCommDiagram, filled_index g p h]

/-- Different cells that are not empty have different objects. -/
theorem index_injective (g : CDGrid) {p q : Nat × Nat} (hp : g.text p ≠ "") (hq : g.text q ≠ "")
    (h : g.index p = g.index q) : p = q := by
  have h1 := filled_index g p hp
  rw [h, filled_index g q hq] at h1
  simpa using (congrArg (Option.map Prod.fst) h1).symm

/-- An arrow of the grid is drawn in its own style. -/
theorem lookup_styles (as : List CDGridArrow) (n k : Nat) :
    ((as.zipIdx n).map fun (a, k) => (k, a.style)).lookup k =
      if n ≤ k then as[k - n]?.map (·.style) else none := by
  induction as generalizing n with
  | nil => simp
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons, ih]
    by_cases h : k = n
    · simp [h]
    · rw [show (k == n) = false by simpa using h]
      by_cases h' : n ≤ k
      · have : k - n = (k - (n + 1)) + 1 := by omega
        simp [h', show n + 1 ≤ k by omega, this]
      · simp [h', show ¬ n + 1 ≤ k by omega]

private theorem phantom_styleOf (g : CDGrid) {k : Nat} {a : CDGridArrow}
    (h : g.arrows[k]? = some a) :
    (g.toCommDiagram.styleOf g.drawOptions k).phantom = a.style.phantom := by
  have hl : g.drawOptions.styles.lookup k = some a.style := by
    rw [drawOptions, lookup_styles]
    simp [h]
  simp [CommDiagram.styleOf, toCommDiagram, h, CDStyle.fit] at hl ⊢
  simp [hl]

/-- **The arrows of the panel of a grid are those of the grid**, in order, but for phantoms: each is
drawn from the object of its source cell to that of its target cell. -/
theorem drawnArrows_panel (g : CDGrid) :
    g.panel.drawnArrows =
      (g.arrows.zipIdx.filter fun (a, _) => !a.style.phantom).map fun (a, k) =>
        ((cdArrow k, cdObject (g.index a.src)), cdArrow k, cdObject (g.index a.tgt)) := by
  rw [panel, CommDiagram.drawnArrows_panelWith, CommDiagram.drawn, toCommDiagram]
  simp only [List.zipIdx_map, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro x hx
  exact congrArg _ (phantom_styleOf g (List.mem_zipIdx_iff_getElem?.1 hx))

/-- The arrows of the diagram of a grid. -/
theorem arrowTriples_toCommDiagram (g : CDGrid) :
    g.toCommDiagram.arrowTriples =
      g.arrows.zipIdx.map fun (a, k) => (k, g.index a.src, g.index a.tgt) := by
  simp [CommDiagram.arrowTriples, toCommDiagram, List.zipIdx_map]

end CDGrid

/-- A grid is a panel. -/
instance : Picture.ToPanel CDGrid Rat := ⟨fun name g => { g.panel with name }⟩

end PILean.Diagram
