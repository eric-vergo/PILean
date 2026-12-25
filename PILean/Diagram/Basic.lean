/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact.Plane

/-!
# Diagrams: exact drawings of finite mathematical objects

A `Diagram` is a list of `Mark`s. Each mark is an exact shape (rational coordinates, `y` up)
tagged with the `Part` of the object that it shows. Examples of parts are vertex `i`, edge
`(i, j)` and cell `(i, j)`. Other examples are the entry of a cell, the strand of a value, a set,
and a step of a path.
A diagram is drawn as a plane figure (`Diagram.toPlane`). This figure has one plane item for each
mark, in order, built from the exact points of the mark by the builders of `PILean.Exact.Plane`.

The combinatorial kinds (graphs, Hasse diagrams, Young diagrams, permutations, trees, set
systems, lattice paths) share one pattern. Later kinds follow it too:

* a plain-data structure, the mathematical content (a relation on `Fin n`, a partition as a
  list)
* a pure `layout`, the exact positions
* `draw data layout : Diagram` and `figure data := draw data (layout data)`
* a decidable predicate `Faithful data layout diagram`. It reads the diagram back
  (`Diagram.edges`, `Diagram.cells`, …) and compares what it draws with the data. It compares
  full lists: each drawn part, in order, against the canonical list of the parts of the data. It
  also compares mark by mark: each mark is placed where the layout puts the part that it shows.
* `draw_faithful : Faithful data L (draw data L)` for each layout `L`, and `builder_faithful`,
  its instance for `layout`.

Thus a theorem about a kind is a theorem about the exact marks of the figure. The steps after the
marks are the tested code of plane figures, and no theorem is about them. These steps are the
conversion of rationals to floating point, the fitting of the frame, text, the rasterizer, colors
and style.

## Main definitions

* `QPoint`, `Part`, `Side`, `Shape`, `Ink`, `Mark`, `Diagram`
* `Diagram.edges`, `Diagram.vertices`, `Diagram.cells`, `Diagram.entries`, `Diagram.steps`:
  read-backs
* `Mark.toItem`, `Mark.toItemIn`, `Diagram.toPlane`: the drawing as a plane figure
* `circlesThrough`, `axesThrough`: the incidences that a dot records
* `maxMarks`: the largest number of marks that a diagram is drawn with

## Main results

* `Diagram.toPlane_items`: the items of the plane figure are the items of the marks, in order.
-/

namespace PILean.Diagram

open PILean.Plane

/-- A point with exact rational coordinates, `y` up. -/
abbrev QPoint := Rat × Rat

/-- The part of the object of study a mark depicts. -/
inductive Part where
  /-- Vertex, element or node `i`. -/
  | vertex (i : Nat)
  /-- The edge, cover or parent link from `i` to `j`. -/
  | edge (i j : Nat)
  /-- The cell in row `i` and column `j`. -/
  | cell (i j : Nat)
  /-- The entry written in the cell `(i, j)` (row `i` of a two-line notation, say). -/
  | entry (i j : Nat)
  /-- The strand of the value `i` (a permutation's wire). -/
  | strand (i : Nat)
  /-- Set `k` of a set system. -/
  | set (k : Nat)
  /-- Element `x` drawn in the region of the sets of the bit mask `mask`. -/
  | member (x mask : Nat)
  /-- Step `k` of a path. -/
  | step (k : Nat)
  /-- Arrow `k` of a diagram, from object `i` to object `j`. More than one arrow can join the same
  two objects, and an arrow can be a loop, `i = j`. -/
  | arrow (k i j : Nat)
  /-- The 2-cell `k` of a diagram: a double arrow between two arrows. -/
  | twoCell (k : Nat)
  /-- The heading of row `i` (`axis = 0`) or of column `i` (`axis = 1`) of a table. -/
  | header (axis i : Nat)
  /-- Point `n` of the plotted sequence `k`: the value at `n`. -/
  | datum (k n : Nat)
  /-- The plotted curve `j` (a comparison curve). -/
  | curve (j : Nat)
  /-- Axis `k` of a plot or of the plane (`0` horizontal, `1` vertical). It is a line that shows no
  part of the object. It has a name, so that a point drawn on it can record this incidence
  (`Mark.toItemIn`). -/
  | axis (k : Nat)
  /-- An annotation (a title, an axis name): text that depicts no part of the object. -/
  | note (k : Nat)
  /-- A guide (grid lines, a frame): a drawing that depicts no part of the object. -/
  | guide
  deriving DecidableEq, Repr, Inhabited

/-- Which side of its point a text stands on. -/
inductive Side where
  /-- Centered on the point. -/
  | center
  /-- Above. -/
  | above
  /-- Below. -/
  | below
  /-- To the left. -/
  | left
  /-- To the right. -/
  | right
  /-- Above and to the left. -/
  | aboveLeft
  /-- Above and to the right. -/
  | aboveRight
  /-- Below and to the left. -/
  | belowLeft
  /-- Below and to the right. -/
  | belowRight
  /-- On the side the plane figure's label placement chooses (`Placement.auto`). -/
  | auto
  /-- On the side that the label placement chooses, as for `auto`. A picture
  (`PILean.Panel.Diagram`), which does not choose, has the text on the side in the direction `v`. -/
  | autoToward (v : QPoint)
  deriving DecidableEq, Repr, Inhabited

/-- The plane figure's placement of a side. -/
def Side.toPlacement : Side → Placement
  | .center => .center
  | .above => .above
  | .below => .below
  | .left => .left
  | .right => .right
  | .aboveLeft => .aboveLeft
  | .aboveRight => .aboveRight
  | .belowLeft => .belowLeft
  | .belowRight => .belowRight
  | .auto | .autoToward _ => .auto

/-- How the line of a `Shape.path` is drawn. -/
inductive Stroke where
  /-- A solid line. -/
  | solid
  /-- A dashed line. -/
  | dashed
  /-- Two parallel lines `gap` apart (world length), as for an equality in a diagram. -/
  | double (gap : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- An exact shape. -/
inductive Shape where
  /-- A point, drawn as a marker. -/
  | dot (p : QPoint)
  /-- The segment from `p` to `q`. -/
  | segment (p q : QPoint)
  /-- The segment from `p` to `q` with an arrowhead toward `q`. The drawing stops short of `q` by
  the `headGap` of the diagram, so that the head is not hidden under a marker at `q`. -/
  | arrow (p q : QPoint)
  /-- The open polyline through the points with an arrowhead toward the last point: a sampled
  curve as an arrow. The drawing stops short of the last point by the `headGap` of the diagram. -/
  | curvedArrow (ps : List QPoint)
  /-- The open polyline through the points. -/
  | polyline (ps : List QPoint)
  /-- The closed axis-parallel rectangle with lower-left corner `lo` and upper-right corner
  `hi`. -/
  | rect (lo hi : QPoint)
  /-- The circle with center `c` and radius `r`. -/
  | circle (c : QPoint) (r : Rat)
  /-- The text `s` at `p`, on the side `side` of it. -/
  | text (s : String) (p : QPoint) (side : Side)
  /-- The open polyline through the points, drawn with the stroke `stroke`. It is the body of an
  arrow of a diagram. The tip and the tail of the arrow are other shapes of the same part. -/
  | path (ps : List QPoint) (stroke : Stroke)
  deriving DecidableEq, Repr, Inhabited

/-- How a mark is colored, by the roles of the house style (`Style.plane`). -/
inductive Ink where
  /-- The ink. -/
  | ink
  /-- The faint ink (guides, secondary lines). -/
  | faint
  /-- Accent `k` (0, 1, 2), its outline only. -/
  | accent (k : Nat)
  /-- Accent `k` with a tinted inside (a rectangle or circle). -/
  | tint (k : Nat)
  /-- Color `k` of the twelve series colors (`seriesRole`), with a tinted inside when `tinted`.
  Examples are a color for each element of a group, for each generator, or for each residue. -/
  | series (k : Nat) (tinted : Bool)
  /-- Accent `k` with an opaque inside: a marked cell of a grid without text (a prime of an Ulam
  spiral). -/
  | solid (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- True if an ink is one of the series colors. -/
def Ink.isSeries : Ink → Bool
  | .series .. => true
  | _ => false

/-- A mark: the part it depicts, its exact shape and its ink. -/
structure Mark where
  /-- What the mark depicts. -/
  part : Part
  /-- Its shape, in exact coordinates. -/
  shape : Shape
  /-- Its color role. -/
  ink : Ink := .ink
  deriving DecidableEq, Repr, Inhabited

/-- A diagram: marks drawn in order (later ones on top) with a page width, a style and a title. -/
structure Diagram where
  /-- The marks. -/
  marks : List Mark
  /-- The title (the figure's accessible name). -/
  title : String := ""
  /-- A description of what is drawn. -/
  description : String := ""
  /-- The page width in pixels. -/
  width : Float := 360
  /-- The style. It is light by default, and `Style.dark` gives the dark rendition. -/
  style : Style := {}
  /-- The length in pixels by which an arrow stops short of the point of its head. With `none`, the
  head stops at the edge of the halo of a dot there (`Diagram.headGap`). -/
  arrowGap : Option Float := none
  /-- A second, narrower width for small screens. -/
  narrowWidth : Option Float := none
  /-- The radius in pixels of the markers of its dots, when it is not the radius of the style
  (`markerRadius`). A plot of many points draws them smaller, so that neighbors stay apart. -/
  dotRadius : Option Float := none
  deriving Inhabited

/-- The largest number of marks that a diagram is drawn with. The builders of the kinds refuse
data whose drawing has more marks. Each kind states its own cap on the data, below this one. -/
def maxMarks : Nat := 20000

/-- If every element maps to nothing, the result is nothing (a lemma for the read-backs). -/
@[simp] theorem filterMap_none {α β : Type} (l : List α) :
    l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l <;> simp_all

/-- A filter that keeps each element gives the list (a lemma for `Diagram.marksWhere`). -/
@[simp] theorem filter_const_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp_all

/-- A filter that keeps no element gives the empty list (a lemma for `Diagram.marksWhere`). -/
@[simp] theorem filter_const_false {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all

namespace Diagram

/-- The parts the diagram depicts, in the order of its marks. -/
def parts (d : Diagram) : List Part := d.marks.map (·.part)

/-- The edges the diagram draws, `(i, j)` for each mark of the part `edge i j`, in order. -/
def edges (d : Diagram) : List (Nat × Nat) :=
  d.marks.filterMap fun m => match m.part with
    | .edge i j => some (i, j)
    | _ => none

/-- The vertices the diagram draws, `i` for each mark of the part `vertex i` that is a dot. -/
def vertices (d : Diagram) : List Nat :=
  d.marks.filterMap fun m => match m.part, m.shape with
    | .vertex i, .dot _ => some i
    | _, _ => none

/-- The cells the diagram draws, `(i, j)` for each mark of the part `cell i j`, in order. -/
def cells (d : Diagram) : List (Nat × Nat) :=
  d.marks.filterMap fun m => match m.part with
    | .cell i j => some (i, j)
    | _ => none

/-- The entries the diagram writes: `((i, j), s)` for each mark of the part `entry i j` that is
the text `s`, in order. -/
def entries (d : Diagram) : List ((Nat × Nat) × String) :=
  d.marks.filterMap fun m => match m.part, m.shape with
    | .entry i j, .text s _ _ => some ((i, j), s)
    | _, _ => none

/-- The steps the diagram draws: `(k, p, q)` for each mark of the part `step k` that is the
segment from `p` to `q`, in order. -/
def steps (d : Diagram) : List (Nat × QPoint × QPoint) :=
  d.marks.filterMap fun m => match m.part, m.shape with
    | .step k, .segment p q => some (k, p, q)
    | _, _ => none

/-- The decorations that the diagram draws, in order. These are the pairs `(part, shape)` for
each mark whose part is a `guide`, a `note` or an `axis`. Such a part shows nothing of the
object. The `Faithful` of each kind makes the marks of these parts exactly those of the
builder (`marksWhere Part.isDecoration`). Thus nothing is drawn under the part of a decoration.
-/
def decorations (d : Diagram) : List (Part × Shape) :=
  d.marks.filterMap fun m => match m.part with
    | .guide => some (m.part, m.shape)
    | .axis _ => some (m.part, m.shape)
    | .note _ => some (m.part, m.shape)
    | _ => none

/-- The arrows that the diagram draws, in order. These are the triples `(k, i, j)` for each mark
of the part `arrow k i j` that is a path. The path is the body of the arrow. Its tips, tail and
label are other marks of the same part. -/
def arrows (d : Diagram) : List (Nat × Nat × Nat) :=
  d.marks.filterMap fun m => match m.part, m.shape with
    | .arrow k i j, .path _ _ => some (k, i, j)
    | _, _ => none

/-- The marks of the diagram whose part satisfies `p`, in order. -/
def marksWhere (d : Diagram) (p : Part → Bool) : List Mark := d.marks.filter fun m => p m.part

/-- The texts the diagram writes: `(part, s, p)` for each mark that is the text `s` at `p`, in
order. -/
def texts (d : Diagram) : List (Part × String × QPoint) :=
  d.marks.filterMap fun m => match m.shape with
    | .text s p _ => some (m.part, s, p)
    | _ => none

end Diagram

/-- True if a part is an object (`vertex`). -/
def Part.isVertex : Part → Bool
  | .vertex _ => true
  | _ => false

/-- True if a part is an arrow. -/
def Part.isArrow : Part → Bool
  | .arrow .. => true
  | _ => false

/-- True if a part is a 2-cell. -/
def Part.isTwoCell : Part → Bool
  | .twoCell _ => true
  | _ => false

/-- True if a part is a cell. -/
def Part.isCell : Part → Bool
  | .cell .. => true
  | _ => false

/-- True if a part is an entry. -/
def Part.isEntry : Part → Bool
  | .entry .. => true
  | _ => false

/-- True if a part is a heading. -/
def Part.isHeader : Part → Bool
  | .header .. => true
  | _ => false

/-- True if a part is a set of a set system. -/
def Part.isSet : Part → Bool
  | .set _ => true
  | _ => false

/-- True if a part is an element written in a region. -/
def Part.isMember : Part → Bool
  | .member .. => true
  | _ => false

/-- True if a part is a strand. -/
def Part.isStrand : Part → Bool
  | .strand _ => true
  | _ => false

/-- True if a part is a step of a path. -/
def Part.isStep : Part → Bool
  | .step _ => true
  | _ => false

/-- True if a part is a decoration (a guide, an axis or a note). -/
def Part.isDecoration : Part → Bool
  | .guide => true
  | .axis _ => true
  | .note _ => true
  | _ => false

/-- The title a mark's item carries (its accessible name in SVG): the part in words. -/
def Part.title : Part → String
  | .vertex i => s!"vertex {i}"
  | .edge i j => s!"edge {i} → {j}"
  | .cell i j => s!"cell ({i}, {j})"
  | .entry i j => s!"entry ({i}, {j})"
  | .strand i => s!"strand {i}"
  | .set k => s!"set {k}"
  | .member x m => s!"element {x} in region {m}"
  | .step k => s!"step {k}"
  | .arrow k i j => s!"arrow {k}: {i} → {j}"
  | .twoCell k => s!"2-cell {k}"
  | .header a i => if a = 0 then s!"row {i}" else s!"column {i}"
  | .datum k n => s!"sequence {k} at {n}"
  | .curve j => s!"curve {j}"
  | .axis k => s!"axis {k}"
  | .note _ => ""
  | .guide => ""

/-- The polyline through `ps` moved by `off` (in floating point), for a double stroke. -/
def offsetPolyline (ps : List QPoint) (off : Point) : Item :=
  Plane.polyline ((ps.map fun p => Exact.PlanePoint.toPoint p + off).toArray)

/-- The item of a path. It is a polyline, a dashed polyline, or two polylines `gap` apart. Each
of the two is moved by half the gap across the line from the first point to the last. -/
def Stroke.toItem (ps : List QPoint) : Stroke → Item
  | .solid => Exact.polyline ps
  | .dashed => (Exact.polyline ps).dashed #[6, 4]
  | .double gap =>
    let a := Exact.PlanePoint.toPoint (ps.headD (0, 0))
    let b := Exact.PlanePoint.toPoint (ps.getLastD (0, 0))
    let n := unitOf ⟨a.y - b.y, b.x - a.x⟩
    let h := Exact.toFloat gap / 2
    Plane.group #[offsetPolyline ps (h * n), offsetPolyline ps ((-h) * n)]

/-- The plane item of a shape, before its ink. The builders of `PILean.Exact.Plane` are applied
to the exact points. A rectangle is the polygon of its four corners, counterclockwise from `lo`.
An arrowhead stops `gap` pixels short of its point. -/
def Shape.toItem (gap : Float) : Shape → Item
  | .dot p => Exact.point p
  | .segment p q => Exact.segment p q
  | .arrow p q =>
    (Plane.arrow (Exact.PlanePoint.toPoint p) (Exact.PlanePoint.toPoint q)).headGap gap
  | .curvedArrow ps => (Exact.polyline ps).withArrow.headGap gap
  | .polyline ps => Exact.polyline ps
  | .rect lo hi => Exact.polygon [lo, (hi.1, lo.2), hi, (lo.1, hi.2)]
  | .circle c r => Exact.circle c r
  | .text s p side => Exact.label s p side.toPlacement
  | .path ps st => st.toItem ps

/-- The opacity of the inside of a cell tinted in a series color. It is stronger than the house
tint, so that the colors of a table tell its elements apart. -/
def seriesFillOpacity : Float := 0.3

/-- The item with the color role of the ink. Accents and the faint ink are tones, and a tint is an
accent with a tinted inside. -/
def Ink.apply : Ink → Item → Item
  | .ink, it => it
  | .faint, it => it.faint
  | .accent k, it => it.accent k
  | .tint k, it => (it.accent k).filled
  | .series k false, it => it.role s!"series-{k % 12}"
  | .series k true, it =>
    ((it.role s!"series-{k % 12}").filled).fillOpacity seriesFillOpacity
  | .solid k, it => ((it.accent k).filled).fillOpacity 1

/-- Series color `k` (of twelve): a hue of the OKLCH circle. The twelve hues are `30°` apart and
are taken in steps of `150°`, so that consecutive colors differ most. They are darker on light
surfaces and lighter on dark surfaces. -/
def seriesRole (k : Nat) : PlaneRole :=
  let h := ((k % 12) * 5 % 12).toFloat * 30 + 15
  { name := s!"series-{k % 12}", light := Rgba.ofOkLch ⟨0.5, 0.13, h⟩,
    dark := Rgba.ofOkLch ⟨0.76, 0.12, h⟩ }

/-- The style with the twelve series colors among its plane roles. -/
def withSeriesRoles (st : Style) : Style :=
  { st with plane := { st.plane with roles := st.plane.roles ++ (List.range 12).toArray.map seriesRole } }

/-- The titles of the circles among `marks` that pass exactly through `p`
(`(p - c)² = r²` in rational arithmetic), for the incidences a dot records. -/
def circlesThrough (marks : List Mark) (p : QPoint) : List String :=
  marks.filterMap fun m => match m.shape with
    | .circle c r =>
      if (p.1 - c.1) * (p.1 - c.1) + (p.2 - c.2) * (p.2 - c.2) = r * r && !m.part.title.isEmpty
      then some m.part.title else none
    | _ => none

/-- The titles of the axes among `marks` that go exactly through `p`. These are the segments of a
part `axis k` with `p` on them. That is, `p` is collinear and between the ends, in rational
arithmetic. -/
def axesThrough (marks : List Mark) (p : QPoint) : List String :=
  marks.filterMap fun m => match m.part, m.shape with
    | .axis _, .segment a b =>
      let cross := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)
      let dot := (p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)
      let len := (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)
      if cross = 0 && 0 ≤ dot && dot ≤ len then some m.part.title else none
    | _, _ => none

/-- The plane item of a mark: the item of its shape in its ink, named by its part
(`Part.title`). A dot records that it is on each of the `onCircles` (by title). The layout checks
of plane figures require this of a point drawn on a curve. -/
def Mark.toItem (gap : Float) (m : Mark) (onCircles : List String := []) : Item :=
  let it := m.ink.apply (m.shape.toItem gap)
  let it := onCircles.foldl (fun it t => it.incident .on t) it
  if m.part.title.isEmpty then it else it.named m.part.title

/-- The plane item of the mark `m` of the `marks` of the diagram. A dot records the circles and
the axes of the diagram that it is exactly on (`circlesThrough`, `axesThrough`). -/
def Mark.toItemIn (gap : Float) (marks : List Mark) (m : Mark) : Item :=
  match m.shape with
  | .dot p => m.toItem gap (circlesThrough marks p ++ axesThrough marks p)
  | _ => m.toItem gap

namespace Diagram

/-- The item of a mark at the diagram's `dotRadius`: a dot's marker at that radius, when set. -/
def sized (d : Diagram) (m : Mark) (it : Item) : Item :=
  match d.dotRadius, m.shape with
  | some r, .dot _ => it.size r
  | _, _ => it

/-- The length in pixels by which the arrows stop short of the points of their heads. It is
`arrowGap`, or the radius of a dot with its halo. The halo cuts the tail of an arrow at the same
distance from its point. -/
def headGap (d : Diagram) : Float :=
  d.arrowGap.getD (d.dotRadius.getD d.style.plane.markerRadius + d.style.plane.markerRing)

/-- The diagram as a plane figure: one item per mark, in order (`Mark.toItemIn`, at the
`dotRadius`), with the diagram's width, style and title. -/
def toPlane (d : Diagram) : Plane.Figure where
  items := (d.marks.map fun m => d.sized m (Mark.toItemIn d.headGap d.marks m)).toArray
  width := d.width
  style := if d.marks.any (·.ink.isSeries) then withSeriesRoles d.style else d.style
  info := { title := d.title, description := d.description }
  narrowWidth := d.narrowWidth

/-- The plane figure's items are the marks' items, in order. -/
theorem toPlane_items (d : Diagram) :
    d.toPlane.items =
      (d.marks.map fun m => d.sized m (Mark.toItemIn d.headGap d.marks m)).toArray :=
  rfl

/-- The diagram `d ()` when `ok`, or else a diagram with only the note `what`. This is how a
builder refuses data beyond its caps, so that the work on hostile input stays bounded. The
diagram is a function of `Unit`, so that it is not computed when `ok` is false. -/
def capped (ok : Bool) (what : String) (d : Unit → Diagram) : Diagram :=
  if ok then d () else { marks := [{ part := .note 0, shape := .text what (0, 0) .center }] }

/-- In its caps, a builder draws the diagram itself. -/
theorem capped_of {ok : Bool} (h : ok = true) (what : String) (d : Unit → Diagram) :
    capped ok what d = d () := by
  simp [capped, h]

/-- The diagram in the dark style. -/
def dark (d : Diagram) : Diagram := { d with style := Style.dark }

end Diagram

end PILean.Diagram
