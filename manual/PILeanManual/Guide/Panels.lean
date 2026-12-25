/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Several Figures in One Picture" =>
%%%
tag := "panels"
%%%

```lean -show
namespace PanelGuide
```

A commutative diagram, a graph, a plot, a plane construction and free drawing can be in one
picture. They can refer to each other, for example with an arrow from an object of a diagram to a
point of a curve. The result is a {name}`PILean.Picture`. Thus all that
{ref "pictures"}[Pictures] tells about names, exact positions and problems applies to it.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Exact PILean.Picture
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

These four rules are sufficient to write such a picture:

1. `panel "name" x` makes a panel from `x`. The value `x` is a figure, a list of elements or a
   panel.
2. In a plot, a coordinate is a coordinate of the data. In all other places, a coordinate is a
   coordinate of the picture.
3. The element `a` of the panel `p` has the name `p.a`. You add an arrow between two panels after
   the panels, with {name}`PILean.Picture.Panel.add`.
4. {name}`PILean.Picture.Panel.row`, {name}`PILean.Picture.Panel.column` and
   {name}`PILean.Picture.Panel.inset` put the panels in their positions.
   {name}`PILean.Picture.Panel.picture` makes the picture.

# A Diagram and a Plot
%%%
tag := "panels-first"
%%%

The square is a {name}`PILean.Diagram.CommDiagram`, as in
{ref "algebra-commutative"}[Commutative Diagrams]. The plot has the point `top` at the end of the
curve. The arrow goes from the object with the number 1 to this point.

```lean
/-- A commutative square. -/
def square : Diagram.CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 1), (1, 1), (0, 0), (1, 0)]
  arrows := [{ src := 0, tgt := 1, label := "f" },
    { src := 0, tgt := 2, label := "g", swap := true },
    { src := 1, tgt := 3, label := "h" },
    { src := 2, tgt := 3, label := "k", swap := true }]

/-- The function whose graph is the parabola. -/
def f (x : Rat) : Rat := x ^ 2

/-- The parabola with its axes. -/
def parabola : Panel Rat :=
  Axes.plot { x := .every (-2) 2, y := .every 0 4 }
    [curve "f" (samples f (-2) 2), coord "top" at(2, 4)]

@[figure] def together : Picture Rat :=
  Panel.row [panel "cd" square, panel "plot" parabola]
    |>.add [arrow "cd.v1" "plot.top" |>.bend (3 / 10) |>.label "$F$"]
    |>.picture
```

:::figure PanelGuide.together (alt := "On the left, a square of the objects A, B, C and D with the arrows f, g, h and k. On the right, a parabola from -2 to 2 with its axes. A bent arrow with the label F goes from B to the right end of the parabola.")
A commutative square, a parabola, and an arrow from an object to a point of the curve.
:::

The objects of a commutative diagram have the names `v0`, `v1`, … and its arrows have the names
`a0`, `a1`, …. A graph has the same names for its nodes, and the name `e0-2` for the edge from the
node 0 to the node 2.

The places of the panels are exact. A row puts the boxes of its panels from left to right, with a
gap of one unit of the picture between them. You can give a different gap. All the boxes have the
same middle height. Thus the kernel of Lean can calculate each position, and a theorem can state
it for each measure of the texts.

```lean
theorem together_top : ∀ m,
    (together.resolve m).center? "plot.top" =
      some (.exact { world := (13 / 2, 3) }) :=
  Picture.center?_of_plan (by decide +kernel)
```

A panel with a name also has nine points of its box: `box` is the center, and `box-n`, `box-e`,
`box-s`, `box-w`, `box-ne`, `box-se`, `box-sw` and `box-nw` are on the border. Use one of these
points for an arrow to the full panel. A name of a panel alone is not a position.

A box does not include the texts, because the size of a text is not known before the picture is
drawn. {name}`PILean.Picture.crowded` draws the picture and lists the pairs of panels whose drawings
overlap. It is a calculation in floating point, and it takes some time, because it draws the panels.
A build does not do it for you. Make the gap larger if the list is not empty. For example, a long
label of a horizontal axis goes into the next panel when the gap is one unit:
`Panel.row [first, second] (gap := 2)` gives it more space.

```lean (name := crowdedPanels)
#eval together.crowded
```

```PILeanManual.leanResult crowdedPanels
```

Write a picture with panels from a compiled program. `#eval` and `lean --run` do not compile your
code or PILean: they interpret it, and to draw is slow then. A theorem about a position and the list
`problems` do not draw the picture, so they are for the editor. Put this program after the picture in
the file `Main.lean`:

```lean
def main : IO UInt32 := do
  match together.toSvg with
  | .ok svg => IO.FS.writeFile "together.svg" svg; return 0
  | .error why => IO.eprintln why; return 1
```

Add an executable to the `lakefile.lean` of the project. Then `lake exe panels` compiles the program
and runs it. {ref "scenes-compiled"}[A Compiled Program] tells more.

```leanText
lean_exe panels where
  root := `Main
```

# Plots
%%%
tag := "panels-plots"
%%%

{name}`PILean.Picture.Axes.plot` makes a panel from two axes and a list of elements. A series is an
element: {name}`PILean.Picture.curve`, {name}`PILean.Picture.points`,
{name}`PILean.Picture.bars`, {name}`PILean.Picture.histogram`, {name}`PILean.Picture.area`,
{name}`PILean.Picture.steps`, {name}`PILean.Picture.errorBars` and
{name}`PILean.Picture.valuesAt`. All other elements of the picture core are also permitted, and
their coordinates are those of the data.

```lean
/-- The tangent to the graph of `f` at the point (1, 1). -/
def t (x : Rat) : Rat := 2 * x - 1

@[figure] def tangent : Picture Rat :=
  Axes.plot
    { x := { Axis.every (-2) 2 with
        place := .origin, tip := true, label := "$x$" }
      y := { Axis.every (-1) 4 with
        place := .origin, tip := true, label := "$y$" } }
    [curve "f" (samples f (-2) 2),
      segment at(0, t 0) at(2, t 2) |>.accent 1 |>.named "tangent",
      dot at(1, f 1) |>.named "P",
      node "p" "$(1, 1)$" |>.beside "P" .right 6]
    |>.picture
```

:::figure PanelGuide.tangent (alt := "A parabola with its axes through the origin, and the tangent to the parabola at the point (1, 1).") (width := "70%")
A parabola and its tangent at the point (1, 1), in the coordinates of the data.
:::

{name}`PILean.Picture.Axis.every` makes an axis with equal steps between its ticks. The text of a
tick is an integer or a fraction. For decimal numbers, use {name}`PILean.Picture.decimalText` with
the number of digits after the point:

```lean (name := decimalTicks)
/-- An axis from 0 to 1 with a tick at each tenth. -/
def tenths : Axis Rat :=
  .every 0 1 (1 / 10) (text := decimalText 1)

#eval tenths.ticks.map (·.label)
```

```PILeanManual.leanResult decimalTicks
```

These functions make other axes:

* {name}`PILean.Picture.Axis.names` puts one tick at each text of a list.
* {name}`PILean.Picture.Axis.pi` counts in units of π. The number `1 / 2` is the angle π/2, and it
  is exact.
* {name}`PILean.Picture.Axis.decades` counts in powers of ten. The number `3` is `10 ^ 3`. The
  function {name}`PILean.Picture.decades` gives the logarithm of a datum: it is exact for a power
  of ten, and it is rounded for other numbers.

The next picture has a second vertical axis (`y2`). The elements in `right` have the coordinates of
the second axis. An entry of the legend is a name of an element and a text.
{name}`PILean.Picture.Panel.inset` puts a small plot into a box of the large plot.

```lean
/-- The parabola near 0. -/
def near0 : Panel Rat :=
  Axes.plot { x := .every 0 1, y := .every 0 1 }
    [curve "f" (samples f 0 1)]

@[figure] def twoScales : Picture Rat :=
  Axes.plot
    { x := .every 0 4, y := .every 0 16 4
      y2 := some (.every 0 100 25) }
    [curve "sq" (samples f 0 4)]
    (right := [curve "lin" [(0, 0), (4, 100)] |>.dashed])
    (legend := [("sq", "$x^2$"), ("lin", "$25x$")])
    (legendAt := .southEast)
    |>.inset (panel "zoom" near0) (1 / 2, 9 / 5) (7 / 4, 14 / 5)
    |>.picture
```

:::figure PanelGuide.twoScales (alt := "A plot with one scale on the left, from 0 to 16, and one on the right, from 0 to 100. A solid curve and a dashed line meet at the upper right corner. A legend is at the lower right, and a small plot of the curve near zero is at the upper left.") (width := "80%")
Two vertical scales, a legend, and an inset.
:::

The lines between the samples of a function are lines, and not the graph of the function. A theorem
can state the samples. If a point of the data is outside the axes, the picture has a problem.
{name}`PILean.Picture.Axes.cut` cuts a polyline at the box of the axes, with exact ends.

If you link a theorem to a figure, PILean writes the figure only if each mark is visible.
{name}`PILean.Picture.visibility` lists the marks that are not. These plots do not pass this check:

* A curve or a line goes through an axis at a tick. Then it covers the short line of the tick.
  Remove this tick from the list `ticks`, or put the axis at a different place.
* Bars of the default width are in front of a grid. Then they cover more than half of the grid
  lines. Make the bars narrower, as in the next section, or do not draw the grid.

The message gives a mark without a name by its number and by the element next to it, for example
`#3 (path before x-tick-1)`.

The functions {name}`PILean.Picture.sinPi`, {name}`PILean.Picture.cosPi` and
{name}`PILean.Picture.sampled` make curves of the sine and the cosine. Their values are rounded.
Thus such a curve is an illustration, and the picture tells it.

# Graphs
%%%
tag := "panels-graphs"
%%%

`g.at layout` makes a panel from a {name}`PILean.Graph` and exact positions for its nodes. This
picture has the bars of the degrees next to the graph.

```lean
/-- A triangle with one more edge. -/
def g : Graph := .ofPairs [(0, 1), (1, 2), (2, 0), (2, 3)] false

/-- The degree of each vertex, as bars. -/
def degrees : Panel Rat :=
  Axes.plot
    { x := { Axis.names ["0", "1", "2", "3"] with label := "vertex" }
      y := { Axis.every 0 3 with grid := true }
      size := (3, 2) }
    [bars "deg" [(1, 2), (2, 2), (3, 3), (4, 1)] (1 / 2)]

/-- The places of the four vertices. -/
def places : Array (Rat × Rat) := #[(0, 0), (0, 2), (1, 1), (2, 1)]

@[figure] def graphDegrees : Picture Rat :=
  Panel.row [panel "g" (g.at (.given places)), panel "plot" degrees]
    |>.add [arrow "g.v3" (anchor "plot.x-tick-3" .south)
      |>.dashed |>.bend (-1 / 3)]
    |>.picture
```

:::figure PanelGuide.graphDegrees (alt := "On the left, a graph: a triangle of the nodes 0, 1 and 2, and the node 3, which has an edge to the node 2. On the right, bars with the heights 2, 2, 3 and 1. A dashed arrow goes from the node 3 to the label of the fourth bar.")
A graph and the degrees of its nodes.
:::

An arrow cannot go to a bar, because a bar is a path. It can go to the value of the bar: the bar
`deg.b3` has the named point `deg.v3` in the middle of its upper end. In this picture, that is
`arrow "g.v3" "plot.deg.v3"`.

The positions can come from a calculation:

* {name}`PILean.Graph.stressPlaces` gives positions for each graph, in the arithmetic of integers.
  It moves a node away from an edge that does not end at it. In a crowded graph a node can stay too
  near to such an edge, and {name}`PILean.Graph.nearEdges` lists these nodes.
* {name}`PILean.Graph.planarPlaces?` gives positions without a crossing of two edges, or `none`.
  The theorem {name}`PILean.Graph.noCrossing_planarPlaces?` states that there is no crossing. The
  result `none` is not a proof that the graph is not planar.
* `g.layered` ({name}`PILean.Graph.layered`) uses the layered layout. It is a calculation in
  floating point, thus the panel is an illustration. The list of its edges is exact.

Give one position for each node. A node without a position is at the origin, and two nodes at one
position are a problem of the picture. Thus, do not replace the result `none` with an empty list.
Use a different layout for this case:

```lean
/-- A planar drawing of the graph, if there is one. -/
def layoutOf (g : Graph) : Panel Rat :=
  g.at (.given (g.planarPlaces?.getD g.stressPlaces))
```

# Regular Polygons
%%%
tag := "panels-polygons"
%%%

The vertices of a regular polygon are not rational. {name}`PILean.Exact.PolygonField` is a field
that contains them, and {name}`PILean.Picture.vertex` gives a vertex. `panel.over K` puts a rational
panel into a picture over the field `K`.

```lean
/-- A regular heptagon with two diagonals that meet in `X`. -/
def heptagon : List (Elem (PolygonField 7)) :=
  [polygon ((List.range 7).map fun k => .pt (vertex 7 k)) |>.named "P",
    segment (.pt (vertex 7 0)) (.pt (vertex 7 2)) |>.accent 1 |>.named "d",
    segment (.pt (vertex 7 1)) (.pt (vertex 7 4)) |>.accent 1 |>.named "e",
    coord "X" (.meet "d" "e"), dot "X"]

/-- The number of the vertex as a function of the angle. -/
def turns : Panel Rat :=
  Axes.plot { x := .pi 0 2, y := .every 0 7 }
    [curve "f" [(0, 0), (2, 7)], coord "one" at(2 / 7, 1), dot "one"]

@[figure] def heptagonTurns : Picture (PolygonField 7) :=
  Panel.row [panel "hept" heptagon, panel "plot" (turns.over _)]
    |>.add [arrow "hept.X" "plot.one" |>.bend (3 / 20) |>.dashed]
    |>.picture
```

:::figure PanelGuide.heptagonTurns (alt := "On the left, a regular heptagon with two diagonals and a dot where they meet. On the right, a line in a plot whose horizontal axis counts in units of π, with a dot at the angle 2π/7. A bent, dashed arrow goes from the first dot to the second dot.")
A regular heptagon and the angles of its vertices in units of π.
:::

The dot is exactly at the intersection of the two diagonals. Thus the picture has no part that is
not exact:

```lean
theorem heptagonTurns_exact :
    heptagonTurns.problems = [] ∧ heptagonTurns.inexact = [] := by
  decide +kernel
```

# Other Diagrams and Finished Drawings
%%%
tag := "panels-other"
%%%

Each value of {name}`PILean.Diagram.Diagram` is a panel: a Hasse diagram, a Young diagram, a tree, a
set system and the other kinds of {ref "combinatorics"}[Combinatorics and Order]. Each mark is an
element with an exact position.

The module {PILeanManual.api}`PILean.Panel.Plane` has more elements for plane geometry, for each
field: a line or a ray that is cut at a box ({name}`PILean.Picture.lineIn`,
{name}`PILean.Picture.rayIn`), the regions of two disks ({name}`PILean.Picture.lens`,
{name}`PILean.Picture.diskUnion`, {name}`PILean.Picture.diskDifference`), a tick across a line
({name}`PILean.Picture.tickAt`) and a text at the side of a segment
({name}`PILean.Picture.labelBeside`).

A {name}`PILean.Plot.Figure`, a {name}`PILean.Plane.Figure` and a {name}`PILean.Graph.Layout`
contain numbers in floating point. `panel "name" x` puts the finished drawing of such a figure into
the picture. If you give the picture a unit, give the same number to `perUnit`: then the texts and
the geometry agree.

```lean
/-- A plot of the sine. -/
def wave : Plot.Figure where
  width := 240
  height := 160
  panels := #[{ series := #[.function "sine" Float.sin 0 6] }]

@[figure illustration] def withDrawing : Picture Rat :=
  { Panel.row [panel "cd" square,
        panel "wave" { wave.drawn with perUnit := 40 }]
      |>.picture with unit := some 40 }
```

:::figure PanelGuide.withDrawing (alt := "On the left, the square of the objects A, B, C and D. On the right, a finished drawing of a plot of the sine from 0 to 6.")
A drawing in floating point next to an exact panel.
:::

A picture with such a panel is an illustration. A theorem that you link to it cannot get the
standing *linked*.

# What a Theorem Can State
%%%
tag := "panels-theorems"
%%%

The kernel decides the statements about one picture, as for all pictures: the problems, the parts
that are not exact, and the position of each named element. These theorems apply to all pictures:

* {name}`PILean.Picture.Panel.row_getElem?` and {name}`PILean.Picture.Panel.column_getElem?` state
  the position of each panel in a row and in a column.
* {name}`PILean.Picture.AxisMap.locs_elems` states that the marks of a plot are at the image of
  their data under the map of the axes, for rational numbers.
* {name}`PILean.Diagram.CommDiagram.drawnArrows_panelWith` states that the arrows of the panel are
  the arrows of the diagram.
* {name}`PILean.Graph.drawnEdges_at` states that the edges of the panel are the edges of the graph.
* {name}`PILean.Diagram.Diagram.shapes?_elems` states that the elements of a diagram give its shapes
  back.

A problem of an element is a problem of the picture, with the name of the panel:

```lean (name := panelProblems)
def problemsOf (p : Panel Rat) : List String :=
  p.picture.problems.map (·.text)

#eval problemsOf (Panel.row [panel "a" square, panel "a" parabola])
#eval problemsOf (Panel.row [panel "cd" square, panel "plot" parabola]
  |>.add [arrow "cd.v1" "plot.bottom"])
#eval problemsOf
  (Axes.plot { x := .every 0 2, y := .every 0 2 } [dot at(3, 1)])
```

```PILeanManual.leanResult panelProblems
```

```lean -show
end PanelGuide
```
