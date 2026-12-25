/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Graphs and Layout" =>
%%%
tag := "graphs"
%%%

```lean -show
namespace PILeanManual.Graphs
```

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Trust
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

With the package `pilean-mathlib`, you can draw a `SimpleGraph` or a `Quiver` of Mathlib
({ref "mathlib-objects-graphs"}[Drawing Mathlib Objects]).

# Graphs as Values
%%%
tag := "graph-model"
%%%

A {name}`PILean.Graph` has these parts:

* labeled nodes, with numbers from their positions
* edges between node numbers. Each edge can have a label, and it is directed or not.
* nested clusters, which are optional. A cluster is a named group of nodes, drawn in a box.
* a flag that tells if the graph is directed.

The builders take lists:

* {name}`PILean.Graph.ofLabelled` takes pairs of names.
* {name}`PILean.Graph.ofNames` takes names and pairs of numbers.
* {name}`PILean.Graph.ofPairs` takes pairs of numbers.
* {name}`PILean.Graph.ofRelation` takes a list and a relation on it.

```lean (name := graphEx)
def deps : Graph := Graph.ofLabelled
  [("Main", "Parser"), ("Main", "Eval"), ("Parser", "Lexer"),
    ("Eval", "Parser"), ("Eval", "Values"), ("Values", "Lexer")]

#eval deps.nodes.map (·.label)
#eval deps.edges.map fun e => (e.src, e.dst)
#eval deps.toSvg.length
```

```leanResult graphEx
```

The layouts do these things with unusual input:

* An edge that names a node outside `nodes` is removed. {name}`PILean.Graph.validEdges` keeps the
  other edges, each with its position.
* A self-loop is kept, and it is drawn as a small loop next to its node.
* Parallel edges are kept, and they are drawn side by side.
* A node that is in more than one cluster belongs to the deepest of them.
* The `parent` of a cluster must come before the cluster in `clusters`.

A graph is a figure without change, with the layered layout in the light style. It can also be a
figure through {name}`PILean.Trust.GraphFigure`, which adds layout options, a style and the scale
of the PNG:

```lean
/-- The modules of a small interpreter and their imports. -/
@[figure]
def depsFigure : GraphFigure := { graph := deps }
```

:::figure PILeanManual.Graphs.depsFigure (alt := "Five boxes in layers: Main at the top, Eval below it, Parser and Values below Eval, and Lexer at the bottom. Arrows go from Main to Parser and Eval, from Eval to Parser and Values, and from Parser and Values to Lexer.") (width := "40%")
:::

# The Layered Layout
%%%
tag := "graph-layered"
%%%

{name}`PILean.Graph.layout` draws a graph in layers. It uses the method of Sugiyama, Tagawa and
Toda, with the improvements of Gansner, Koutsofios, North and Vo. The method has these phases,
and the input sets a limit on the work of each phase:

1. *Cycle removal.* A greedy order (Eades, Lin and Smyth) finds the edges that point backward.
   They are reversed for the layout, but drawn in their own direction. Self-loops are put aside.
2. *Layers.* Network simplex moves toward the layers of the least total edge span. It gets
   there if it finishes in its work budget. Then the layers are balanced, and layers wider than
   `maxLayerWidth` are split into rows. Then a repair pass ({name}`PILean.Graph.fixLayers`)
   moves a node down until each edge points to a deeper layer. A graph with clusters gets its
   layers from the inside out, so that each cluster keeps a block of layers for itself. When an
   edge has a label, the number of layers is doubled, so that the label has its own layer.
3. *Crossing reduction.* Long edges become chains of dummy nodes. Weighted-median sweeps with
   transposition run from more than one start order, and each search ends with sifting
   (Matuszewski, Schönfeld and Molitor). A Fenwick tree counts the crossings.
4. *Coordinates.* The four alignments of Brandes and Köpf are balanced and refined. Then network
   simplex improves them on the weighted horizontal length of the edges, in a limit on the work.
5. *Edges.* An edge has one of three forms:
   * The shortest route through the free space next to the nodes of the layers that it crosses.
     It is drawn as one curve that rounds the bends of that route. The curve stays away from the
     boxes and the sides of clusters next to it.
   * Horizontal and vertical segments with rounded corners (`routing := .orthogonal`).
   * Bundled routes (`routing := .bundled`, below).

   A directed edge ends in an arrowhead at the outline of its target. Labels are on plates in
   the color of the page.

The layout is deterministic. Node and edge numbers decide each tie. The starts of the crossing
reduction run at the same time, but they are compared as if they ran one after the other. Thus
the result does not change with the number of processors. The options are the fields of
{name}`PILean.Graph.LayeredOptions` (direction, gaps, routing, the work budgets, node sizes, …):

```lean
/-- A small build graph with edge labels, laid out from left to right. -/
def build : Graph :=
  { nodes := #["source", "parse", "check", "lower", "emit", "report"].map
      fun s => { label := s }
    edges := #[{ src := 0, dst := 1 },
      { src := 1, dst := 2, label := "syntax" }, { src := 1, dst := 3 },
      { src := 2, dst := 3, label := "types" }, { src := 3, dst := 4 },
      { src := 2, dst := 5 }, { src := 4, dst := 5 }] }

/-- The build graph from left to right, its edges as orthogonal segments. -/
@[figure]
def buildFigure : GraphFigure :=
  { graph := build
    options := { direction := .leftToRight, routing := .orthogonal } }
```

:::figure PILeanManual.Graphs.buildFigure (alt := "Six boxes laid out from left to right: source, parse, check, lower, emit and report. Arrows of horizontal and vertical segments with rounded corners join them. The edges from parse to check and from check to lower carry the labels 'syntax' and 'types'.")
:::

## Bundled Routes
%%%
tag := "graph-bundled"
%%%

With `routing := .bundled`, the edges are horizontal and vertical segments in bundles of
parallel lanes ({name}`PILean.Graph.bundleRoutes`). Each node has one exit port, at the middle of
its lower side, and one entry port, at the middle of its upper side. For layers from left to
right, the ports are on the right side and the left side.

The edges that go out of a node share one stem from its exit port. Then each edge goes on its own
track. The edges that go into a node join one stem, which ends in one arrowhead.

There is a channel between two layers, as high as its tracks make necessary. The horizontal runs
get their tracks by the methods of channel routing ({name}`PILean.Graph.placeRuns`):

* vertical constraints
* the nesting of runs that turn the same way, so that two runs cross one time at most
* doglegs
* the left-edge rule.

A long edge runs as vertical lanes next to the nodes of the layers that it crosses
({name}`PILean.Graph.placeLanes`). The lanes are in the free places nearest to the part between
its two ends. Thus the edge goes around the drawing only where no nearer place is free. Lanes
that turn together turn with concentric corners.

An edge against the layers, and a self-loop, stays on the ports. It goes out downward, turns up
a corridor next to its source, and comes down into its target.

The look is `bundle`, a {name}`PILean.Graph.BundleStyle`. It sets these values:

* the distance between lanes
* the radius of the innermost corner
* the length of the stems
* the smallest gap between two runs on one track
* the smallest distance between a lane and a cluster that the lane does not go into.

```lean
/-- The interpreter's modules with bundled routes. -/
@[figure]
def depsBundled : GraphFigure :=
  { graph := deps, options := { routing := .bundled } }
```

:::figure PILeanManual.Graphs.depsBundled (alt := "The same five boxes in layers, joined by edges of horizontal and vertical segments. Each box has one stem below it, from which its edges leave on their own tracks. Each box also has one stem above it, where its edges join and end in one arrowhead.") (width := "40%")
:::

## Clusters
%%%
tag := "graph-clusters"
%%%

The nodes of a cluster are together in each layer, between two borders. Thus its box holds
exactly its nodes. Nested clusters are inside the block of their parent.

An edge can still go through a cluster that does not hold its ends. If this occurs, the layers
are found again, with the two parts kept one above the other. This repeats up to `clusterRounds`
times, and the layout keeps the try with the fewest such edges.

```lean
/-- Two clusters, one inside the other, and a node outside both. -/
def nested : Graph :=
  { nodes := #["app", "ui", "views", "state", "core", "util", "tests"].map
      fun s => { label := s }
    edges := #[{ src := 0, dst := 1 }, { src := 1, dst := 2 },
      { src := 1, dst := 3 }, { src := 2, dst := 4 },
      { src := 3, dst := 4 }, { src := 4, dst := 5 },
      { src := 6, dst := 4 }, { src := 6, dst := 2 }]
    clusters := #[{ name := "front end", members := #[1] },
      { name := "widgets", members := #[2, 3], parent := some 0 },
      { name := "library", members := #[4, 5] }] }

/-- The graph with its clusters. -/
@[figure]
def nestedFigure : GraphFigure := { graph := nested }
```

:::figure PILeanManual.Graphs.nestedFigure (alt := "Seven nodes. app and tests are outside any cluster. A box 'front end' holds ui and, inside it, a box 'widgets' that holds views and state. A box 'library' below holds core and util. Arrows lead down from app through the front end into the library, and from tests to core and views.") (width := "60%")
:::

Two checks on the finished geometry list all violations:

* {name}`PILean.Graph.clusterProblems`: each cluster box holds exactly its nodes and no part of
  the box of another node. Boxes nest, or they are apart.
* {name}`PILean.Graph.clearanceProblems`: no edge comes nearer than two pixels to a node that it
  does not end at. An edge between nodes outside a cluster does not go into the box of the
  cluster.

```lean (name := checksEx)
#eval Graph.clusterProblems nested (nested.layout {} Style.light)
#eval Graph.clearanceProblems nested (nested.layout {} Style.light)
```

```leanResult checksEx
```

## Proved and Tested
%%%
tag := "graph-proved"
%%%

These facts are proved, from only the three standard axioms of Lean:

* After cycle removal, each edge between two different nodes points to a deeper layer
  ({name}`PILean.Graph.assignLayers_lt`). A self-loop is drawn separately. For the layers of
  graphs with clusters and of graphs with split wide layers, the theorems are
  {name}`PILean.Graph.assignNested_lt` and {name}`PILean.Graph.assignWide_lt`. This fact is true
  by construction, because the layering ends with the repair pass. The theorems are about that
  pass.
* The routed edges of {name}`PILean.Graph.layout` are exactly the valid input edges, in order,
  each one time ({name}`PILean.Graph.layout_edges_complete`). Each route has the ends of its own
  edge ({name}`PILean.Graph.layout_edge_endpoints`).

These properties are tested, not proved:

* the positions of the nodes, and how the routes run
* that a route stays in its space and is the shortest
* that the curve of a route stays in its zones
* that no edge turns back across the layers. These checks run on random cases and on all
  measured graphs. Each check has a planted fault that it must report.
* that the repair pass does not change the layers from network simplex and balancing. A test
  checks this on random graphs, the fixtures and the import graphs. Nothing checks that network
  simplex got its least total span.
* the sifting and the seeded starts, the packing of components, mirrored layouts and the SVG for
  web pages.

The coordinates are floating point.

## Limits and Bounds
%%%
tag := "graph-limits"
%%%

These limits apply to the work of the layout:

* the numbers of nodes and edges
* the work budget `layerWork`, for the layering
* the work budget `coordinateWork`, for the coordinates. When this budget is used up, the
  layout keeps the best assignment that it found.
* a cap on dummy nodes. Long edges are broken into dummy nodes only while the real nodes and the
  dummy nodes together stay in `maxLayoutNodes`. If not, no edge gets dummy nodes, and each long
  edge is drawn directly from its source to its target. The real nodes have no cap.

Other parts of the work have their own limits:

* To place the horizontal runs of orthogonal routes, the layout compares each run with the runs
  placed before it in the same gap. Thus `k` runs in one gap cost `k²/2` comparisons, outside
  the two budgets.
* Bundled routes also compare the runs of a channel in pairs, up to `BundleStyle.maxRuns` runs.
  A channel with more runs gives each run its own track, without the constraints between them.
  The placement of their lanes has its own budget.
* The extra starts of the crossing reduction have a budget, so a large graph gets none. Above a
  set number of node pairs, the layout does not do sifting.

Packing of components ({name}`PILean.Graph.layoutPacked`) cannot make a drawing narrower than its
widest component.

## Compared with Graphviz
%%%
tag := "graph-compare"
%%%

`docs/DESIGN.md` ("Graph layout", "Measured") compares the layered layout with the `dot` program
of Graphviz, on the graphs of the repository. It compares these measures:

* crossings, edge length and area
* the turning and the inflections of an edge
* the nearest node to an edge
* edges that go into a foreign cluster
* time.

`lake exe pilean-test --graph-quality` and `--graph-quality-files` calculate the measures from the
finished layouts. The numbers for Graphviz are the recorded numbers of Graphviz 16.1.0
(`PILeanTest/graphs/dot-recorded.tsv`). Each time is from one run, on a machine with other load.
This is the summary of the table in that document, in its own words:

> Without clusters the drawings have about as many crossings as `dot`'s (0.75 to 1.23 times),
> shorter edges on most graphs (0.69 to 1.14 times; the tree 1.21, because the ends are spread
> along the node's side) and a smaller or similar area. \[…\] No edge comes nearer than 3.5 pixels
> to a node it does not end at, where `dot`'s edges touch or cross such nodes on most graphs.
> With clusters, layered from the inside out, the blueprint graphs have fewer crossings and
> shorter edges than `dot`'s (0.60 to 0.98 and 0.88 to 0.90 times) and no edge through a cluster
> it does not end in, at the cost of more turning (75 and 100 degrees an edge against 52 and 66:
> an edge goes round a cluster where `dot`'s goes through it) and of drawings that are about as
> tall as wide where `dot`'s are wide strips.

This is its summary about time:

> PILean takes one to two times as long as `dot` on most graphs without clusters (45 ms against
> 27 on blueprint A, 0.8 s against 0.4 s on the 800-node module graph) and up to seven times on
> the dense neighbourhoods (1.1 s against 0.16 s for 290 nodes), with the starts of the crossing
> reduction on several processors.

That document has the full table, the graphs of the measurements, and the work that can close
the remaining gaps.

# Other Layouts
%%%
tag := "graph-simple"
%%%

{name}`PILean.Graph.circularLayout` puts the nodes on a circle in node order, clockwise, with the
first node at the top. The edges are straight, and parallel edges are bent apart.
{name}`PILean.Graph.treeLayout` draws a rooted tree with one level for each depth. Each parent is
centered over its children.

The two layouts do no search, and their work is linear in the nodes and edges. They use the sizes
and gaps of {name}`PILean.Graph.LayeredOptions`. They give the same {name}`PILean.Graph.Layout`, so
the same drawing code applies.

```lean
/-- The cycle of eight nodes with its four long diagonals, undirected. -/
def ring : Graph :=
  Graph.ofPairs ((List.range 8).map (fun i => (i, (i + 1) % 8)) ++
    (List.range 4).map fun i => (i, i + 4)) (directed := false)

/-- The ring on a circle. -/
def ringLayout (st : Style) : Graph.Layout := ring.circularLayout {} st

/-- A binary tree of depth three. -/
def tree : Graph :=
  Graph.ofPairs ((List.range 14).map fun i => (i / 2, i + 1))

/-- The tree, root at the top. -/
def treeLayout (st : Style) : Graph.Layout := tree.treeLayout 0 {} st

def treeSvg (st : Style) : String := (treeLayout st).toSvg st
```

```lean -show
/-- The layout `ringLayout` in the style of the page. -/
@[figure]
def ringFigure : PILeanManual.LaidOut := ⟨ringLayout⟩

/-- The layout `treeLayout` in the style of the page. -/
@[figure]
def treeFigure : PILeanManual.LaidOut := ⟨treeLayout⟩
```

:::figure PILeanManual.Graphs.ringFigure (alt := "Eight numbered nodes on a circle, 0 at the top, each joined to its neighbors and to the node opposite.") (width := "40%")
:::

:::figure PILeanManual.Graphs.treeFigure (alt := "A binary tree with root 0, children 1 and 2, then 3 to 6, then 7 to 14 on the bottom level.") (width := "70%")
:::

{name}`PILean.Graph.fixedLayout` puts each node at the position that the caller gives, in page
coordinates. {name}`PILean.Graph.fixedLayoutAt` takes world coordinates and a scale, and
{name}`PILean.Graph.fixedLayoutExact` takes exact points. The edges are straight, or bent around
the nodes that they otherwise go through. The result is a normal layout for `toSvg`, `toPng` and
`toWebSvg`. In a plane figure, {name}`PILean.Plane.graph` draws the nodes of a graph as points
among other geometry.

```lean (name := fixedEx)
#eval ((Graph.ofNames #["a", "b", "c"] [(0, 2)]).fixedLayoutAt
  #[⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] 100 .aroundNodes).edges.size
```

```leanResult fixedEx
```

# DOT In and Out
%%%
tag := "graph-dot"
%%%

{name}`PILean.Graph.layoutDot` reads the DOT that a program gives to `dot -Tdot`. It reads graphs
and digraphs, defaults, chains of edges, nested `cluster` subgraphs, labels, shapes, colors and
`rankdir`. It makes the layout of the graph, and writes laid-out DOT in the conventions of
Graphviz.

The input is untrusted, and it has limits ({name}`PILean.Graph.Dot.Limits`): bytes, nodes and
edges, nesting, attributes for each item, and string length. The reader refuses ports, HTML
strings and subgraphs as edge ends, with a message.

```lean (name := dotEx)
#eval (Graph.layoutDot "digraph { a -> b -> c; a -> c }").map fun out =>
  (out.splitOn "\n").take 3
#eval (Graph.layoutDot "digraph { a:p1 -> b }").map (·.length)
```

```leanResult dotEx
```

# Graphs in Web Pages
%%%
tag := "graph-web"
%%%

{name}`PILean.Graph.Layout.toWebSvg` writes a layout as one SVG element. You put the element into
a page and give it a style there. The element has these parts:

* a group with the class `node`, `edge` or `cluster` for each item, with the ids, classes, titles
  and descriptions that the caller gives
* the colors as presentation attributes, which a stylesheet can override
* the text as SVG text in the font of the page. Thus the caller sets the size of the nodes for
  that font, with {name}`PILean.Graph.sansWidth` as the measure.

The output escapes all values from the caller, as text or as attribute values. The output has no
script, link, style attribute or event handler. {name}`PILean.Svg.isInert` refuses
`javascript:` and `data:` in all attribute values. Thus an `id` that contains one of them makes
the check fail, although the escaped text is not dangerous. This function is tested, not proved.
