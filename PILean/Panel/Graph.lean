/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Graph
import PILean.Graph.Layered
import PILean.Graph.Straight
import PILean.Panel.Basic
import PILean.Picture.Theme

/-!
# Graphs as panels

A `Graph` becomes a panel of the nodes and the edges of the picture core. Its nodes then have every
shape, style and anchor of the core, an element beside the graph can refer to them, and a scene can
move them.

* `g.at layout` puts node `i` at the exact point `layout.pos i`:

  ```
  def g : Graph := .ofPairs [(0, 1), (1, 2), (2, 0), (2, 3)] false

  def fig : Picture Rat :=
    panel "g" (g.at (.given #[(0, 0), (0, 2), (1, 1), (2, 1)])) |>.picture
  ```

  Two nodes at one place are a problem of the picture.
  The points can come from `Graph.stressPlaces` (any graph), `Graph.planarPlaces?` (a drawing
  without a crossing), `Diagram.Layout.circular`, `Diagram.Layout.grid`, or the author.
* `g.layered` uses the layered layout of `PILean.Graph.Layered`, with its routes as curves. That
  layout works in floating point, so its places are declared an illustration. The edge list is
  exact.

## Names

| Name | What it is |
|---|---|
| `v3` | node 3 (`Graph.nodeName`) |
| `e0-2` | the edge from node 0 to node 2 (`Graph.edgeName`) |
| `e0-2-1`, `e0-2-2`, … | more edges from node 0 to node 2 |
| `cluster0`, `cluster0-title` | the frame of cluster 0 and its title |
| `e0-2-label` | in `g.layered`, the label of the edge |

As in the other layouts, an edge that names a node outside the graph is not drawn
(`Graph.validEdges`).

## Edges

An edge ends at the measured border of its nodes. A self-loop is a loop of the core. In `g.at`,
edges between the same two nodes, in either direction, are bent apart; a bend for one edge is
`GraphPanel.bends`. The arrowhead is drawn when the graph and the edge are directed. Each look is
data of the options `GraphPanel`, by the number of the node or of the edge in the graph.

## Main definitions

* `GraphPanel`: the options. `Graph.at`, `Graph.layered`: the panels.
* `Graph.nodeName`, `Graph.edgeName`.

-/

namespace PILean

open Picture

/-! ### Names -/

namespace Graph

/-- The name of node `i` in a panel. -/
def nodeName (i : Nat) : String := "v" ++ i.repr

/-- The name of an edge from node `i` to node `j` in a panel: the first of them for `k = 0`, and the
one after `k` others for a greater `k`. -/
def edgeName (i j : Nat) (k : Nat := 0) : String :=
  "e" ++ i.repr ++ "-" ++ j.repr ++ (if k = 0 then "" else "-" ++ k.repr)

end Graph

/-! ### Options -/

/-- The look of a graph as a panel. Nodes and edges are given by their numbers in the graph. -/
structure GraphPanel where
  /-- The outline of a node without one of its own (`Graph.NodeStyle.shape`). -/
  shape : NodeShape := .circle
  /-- The length in the picture of one unit of the layout. -/
  unit : Rat := 1
  /-- The bend between two neighbors among the edges of the same two nodes, as a fraction of their
  length. -/
  spread : Rat := 1 / 5
  /-- The side of a node on which its self-loops are. -/
  loopSide : Side := .above
  /-- The arrow tip of a directed edge. -/
  tip : Tip := {}
  /-- Bends of single edges, to the left of their direction, in place of the computed ones. -/
  bends : List (Nat × Rat) := []
  /-- The sides of single self-loops. -/
  loopSides : List (Nat × Side) := []
  /-- Changes of style of single nodes. -/
  nodeStyles : List (Nat × StyleDelta) := []
  /-- Changes of style of single edges. -/
  edgeStyles : List (Nat × StyleDelta) := []
  deriving DecidableEq, Repr

namespace Graph

/-! ### Elements -/

/-- The outline of the core for an outline of a node of a graph. -/
def Impl.shapeOf : Graph.NodeShape → Picture.NodeShape
  | .box => .rect
  | .round => .rounded
  | .ellipse => .ellipse

/-- The style of a node: the outline and the colors of its own, and the change of the options. -/
def Impl.nodeStyle (o : GraphPanel) (i : Nat) (n : Graph.Node) : StyleDelta :=
  ((o.nodeStyles.lookup i).getD {}).over
    { shape := some ((n.style.shape.map shapeOf).getD o.shape)
      stroke := n.style.stroke.map .rgba
      fill := n.style.fill.map fun c => .flat (.rgba c) true }

/-- Node `i` at the point `p`. -/
def Impl.nodeElem (o : GraphPanel) (i : Nat) (n : Graph.Node) (p : Rat × Rat) : Elem Rat :=
  .leaf (.node (nodeName i) (.pt p) n.label .center (nodeStyle o i n))

/-- The style of an edge: a tip when it is directed, and the change of the options. -/
def Impl.edgeStyle (o : GraphPanel) (directed : Bool) (i : Nat) : StyleDelta :=
  ((o.edgeStyles.lookup i).getD {}).over
    { use := ["every edge"], tips := some { head := if directed then [o.tip] else [] } }

/-- The labels of an edge. -/
def Impl.labels (text : String) : List Label := if text.isEmpty then [] else [{ text }]

/-- An edge between the borders of two nodes, bent by the fraction `bend` of its length. -/
def Impl.edgePath (a b : String) (bend : Rat) : Picture.Path (Coord Rat) :=
  .segs [.move (.border a (.anchor b)),
    if bend = 0 then .line (.border b (.anchor a)) else .bend (.border b (.anchor a)) bend]

/-- The path of a self-loop of the core. -/
def Impl.loopPath (n : String) (side : Side) : Picture.Path (Coord Rat) :=
  let (dx, dy) := (if side = .center ∨ side = .auto then Side.above else side).dir
  let t := side.turn
  let a : Coord Rat := .anchor n (.angle (t + 1 / 24))
  let b : Coord Rat := .anchor n (.angle (t - 1 / 24))
  .segs [.move a, .cubic (.nudge a (28 * dx - 14 * dy, 28 * dy + 14 * dx))
    (.nudge b (28 * dx + 14 * dy, 28 * dy - 14 * dx)) b]

/-- The bend of the edge `e`, with the edges `before` it and `all` edges of the graph: the edges of
the same two nodes are `spread` apart, and one alone is straight. -/
def Impl.bendOf (spread : Rat) (before all : List (Nat × Graph.Edge)) (e : Graph.Edge) : Rat :=
  let same := fun (f : Nat × Graph.Edge) => f.2.ends == e.ends
  let c := all.countP same
  if c ≤ 1 then 0
  else (if e.src < e.dst then 1 else -1) *
    (((before.countP same : Nat) : Rat) - ((c - 1 : Nat) : Rat) / 2) * spread

/-- Edge `i` of the graph, with the edges `before` it. -/
def Impl.edgeElem (o : GraphPanel) (g : Graph) (all before : List (Nat × Graph.Edge)) (i : Nat)
    (e : Graph.Edge) : Elem Rat :=
  let k := before.countP fun f => f.2.src == e.src && f.2.dst == e.dst
  let path := if e.src = e.dst then
      loopPath (nodeName e.src) ((o.loopSides.lookup i).getD o.loopSide)
    else edgePath (nodeName e.src) (nodeName e.dst)
      ((o.bends.lookup i).getD (bendOf o.spread before all e))
  .leaf (.path (edgeName e.src e.dst k) path (edgeStyle o (g.directed && e.directed) i)
    (labels e.label))

/-- The frame of the cluster `c.1` with the number `c.2` and its title, after the elements `acc.1`;
`acc.2` are the numbers of the clusters that have a frame by then. -/
def Impl.clusterStep (g : Graph) (acc : List (Elem Rat) × List Nat) (c : Graph.Cluster × Nat) :
    List (Elem Rat) × List Nat :=
  let name (i : Nat) := "cluster" ++ i.repr
  let inside := (c.1.members.toList.filter (· < g.nodes.size)).map nodeName ++
    (g.clusters.toList.zipIdx.filter fun d => d.1.parent == some c.2 && acc.2.contains d.2).map
      fun d => name d.2
  if inside.isEmpty then acc
  else
    (acc.1 ++ [fit (name c.2) inside 8 |>.shape (.rounded 6) |>.faint,
      node (name c.2 ++ "-title") c.1.name
        |>.pos (.anchor (name c.2) .northWest) .southWest |>.textInk .faint],
      c.2 :: acc.2)

/-- The frames of the clusters, the inner ones first, each around its nodes and the frames inside
it, with its title above its left end. A cluster with nothing inside has no frame. -/
def Impl.clusterElems (g : Graph) : List (Elem Rat) :=
  (g.clusters.toList.zipIdx.reverse.foldl (clusterStep g) ([], [])).1

/-- The edges `es`, after the edges `before`, in order. -/
def Impl.edgeElems (o : GraphPanel) (g : Graph) (all : List (Nat × Graph.Edge)) :
    List (Nat × Graph.Edge) → List (Nat × Graph.Edge) → List (Elem Rat)
  | _, [] => []
  | before, (i, e) :: es => edgeElem o g all before i e :: edgeElems o g all ((i, e) :: before) es

/-- The nodes in order, node `i` at `pos i` times the unit. -/
def Impl.nodeElems (o : GraphPanel) (g : Graph) (pos : Nat → Rat × Rat) : List (Elem Rat) :=
  g.nodes.toList.zipIdx.map fun (n, i) => nodeElem o i n (o.unit * (pos i).1, o.unit * (pos i).2)

/-- The text in the problem `misused` of two nodes at one place. -/
def Impl.samePlaceText (i j : Nat) : String :=
  Leaf.fault s!"the nodes {nodeName i} and {nodeName j} are at one place (a node without a given \
    place is at the origin)"

/-- For each node at the place of a node before it, an element that draws nothing and has the
problem `misused` (`Impl.samePlaceText`). -/
def Impl.samePlaces (o : GraphPanel) (g : Graph) (pos : Nat → Rat × Rat) : List (Elem Rat) :=
  (List.range g.nodes.size).filterMap fun j =>
    ((List.range j).find? fun i => pos i == pos j).map fun i =>
      .leaf (.misused (samePlaceText i j)
        (.coord "" (.pt (o.unit * (pos j).1, o.unit * (pos j).2))))

/-- The graph as a panel, with node `i` at the point `L.pos i`: its nodes, the frames of its
clusters, and its edges. See the module docstring for the names. The box is that of the centers of
the nodes. Two nodes at one place are a problem of the picture. `Diagram.Layout.given` puts a node
without a place at the origin, so an array with two places too few is found; with one too few, the
last node is at the origin, which is no problem when no other node is there. -/
def «at» (g : Graph) (L : Diagram.Layout) (o : GraphPanel := {}) : Panel Rat :=
  let es := g.validEdges.toList
  let ps := (List.range g.nodes.size).map fun i => (o.unit * (L.pos i).1, o.unit * (L.pos i).2)
  let b := Panel.Impl.hull ps
  { name := "", lo := b.1, hi := b.2
    body := Impl.nodeElems o g L.pos ++ Impl.clusterElems g ++ Impl.edgeElems o g es [] es ++
      Impl.samePlaces o g L.pos }

/-! ### The layered layout -/

/-- Why the places of a layered layout are an illustration. -/
def Impl.layeredReason : String := "a layered layout, computed in floating point"

/-- The point of a layout in the picture: `k` units to the pixel, with `y` up. The coordinates in
pixels are rounded to multiples of 1/1024. -/
def Impl.toPicture (k : Rat) (p : Point) : Rat × Rat :=
  (k * Theme.ratOf p.x, -(k * Theme.ratOf p.y))

/-- The segments with their end at `c`: that of the last one when `near` holds, else a line more. -/
def Impl.endAt (segs : List (Seg (Coord Rat))) (near : Bool) (c : Coord Rat) :
    List (Seg (Coord Rat)) :=
  match near, segs.getLast? with
  | true, some (.line _) => segs.dropLast ++ [.line c]
  | true, some (.quad c1 _) => segs.dropLast ++ [.quad c1 c]
  | true, some (.cubic c1 c2 _) => segs.dropLast ++ [.cubic c1 c2 c]
  | _, _ => segs ++ [.line c]

/-- The route of an edge of a layout as a path of the core, from the border of the node `a` to the
border of the node `b`. Its ends are cut toward the ends of the route. -/
def Impl.routePath (k : Rat) (a b : String) (e : RoutedEdge) : Picture.Path (Coord Rat) :=
  let pt (p : Point) : Coord Rat := .pt (toPicture k p)
  let first := (e.points[0]?).getD ⟨0, 0⟩
  let last := (e.points.back?).getD ⟨0, 0⟩
  let start : Coord Rat := .border a (pt first)
  let finish : Coord Rat := .border b (pt last)
  let cmds := e.path.cmds.toList
  let segs : List (Seg (Coord Rat)) := cmds.filterMap fun
    | .move p => if p.dist first ≤ 1 then none else some (.line (pt p))
    | .line p => some (.line (pt p))
    | .quad c p => some (.quad (pt c) (pt p))
    | .cubic c d p => some (.cubic (pt c) (pt d) (pt p))
    | .close => none
  -- the curve stops before its arrowhead, or where it joins a trunk that several edges share
  let near := match (cmds.getLast?.map OutlineCmd.points).bind List.getLast? with
    | some p => decide (p.dist last ≤ 12)
    | none => false
  .segs (.move start :: endAt segs near finish)

/-- The elements of a layout of the graph: the frames of the clusters, the nodes, the edges and
their labels. -/
def Impl.layoutElems (g : Graph) (l : Layout) (k : Rat) (o : GraphPanel) : List (Elem Rat) :=
  let box (b : Box) : (Rat × Rat) × (Rat × Rat) :=
    (toPicture k ⟨b.x0, b.y1⟩, toPicture k ⟨b.x1, b.y0⟩)
  let clusters := l.clusters.toList.flatMap fun c =>
    let (lo, hi) := box c.box
    [rect (.pt lo) (.pt hi) |>.rounded 6 |>.faint |>.named s!"cluster{c.index}",
      node s!"cluster{c.index}-title" c.name |>.pos (.pt (lo.1, hi.2)) .northWest
        |>.textInk .faint]
  let nodes := l.nodes.toList.map fun n =>
    let (lo, hi) := box n.box
    let own := g.nodes.getD n.index default
    let own := { own with style.shape := some n.shape }
    let size : StyleDelta :=
      { minSize := some (Theme.ratOf n.box.width, Theme.ratOf n.box.height), innerSep := some 2 }
    (nodeElem o n.index own ((lo.1 + hi.1) / 2, (lo.2 + hi.2) / 2)).style size
  let edge (before : List (Nat × Nat)) (e : RoutedEdge) : Elem Rat :=
    let directed := g.directed && (g.edges.getD e.index default).directed
    .leaf (.path (edgeName e.src e.dst (before.count (e.src, e.dst)))
      (routePath k (nodeName e.src) (nodeName e.dst) e) (edgeStyle o directed e.index))
  let es := l.edges.toList
  let edges := es.zipIdx.map fun (e, i) => edge ((es.take i).map fun e => (e.src, e.dst)) e
  let labels := es.zipIdx.filterMap fun (e, i) => e.label.map fun t =>
    let (lo, hi) := box t.box
    let k := ((es.take i).map fun e => (e.src, e.dst)).count (e.src, e.dst)
    node (edgeName e.src e.dst k ++ "-label") t.text
      |>.pos (.pt ((lo.1 + hi.1) / 2, (lo.2 + hi.2) / 2))
      |>.shape .rect |>.paint (.flat .page true) |>.noStroke |>.innerSep 2
  clusters ++ nodes ++ edges ++ labels

/-- The graph as a panel with its layered layout (`Graph.layout`) and the routes of that layout as
curves. The places and the routes are computed in floating point, so the panel declares them an
illustration. The edges are those of the graph.

`o` and `st` are the options and the style of the layout: they decide the places and the sizes of
the boxes of the nodes, and not the colors, which are those of the picture. 40 pixels of the layout
are one unit of the picture times `panel.unit`. The sizes of the nodes are in points, so the picture
looks like the drawing of the layout itself when a unit is 40 points:
`{ p.picture with unit := some 40 }`. A bend, a side of a loop and a shape in `panel` have no
part. -/
def layered (g : Graph) (o : LayeredOptions := {}) (st : Style := {}) (panel : GraphPanel := {}) :
    Panel Rat :=
  let l := g.layout o st
  let k := panel.unit / 40
  let boxes := l.nodes.toList.map (·.box) ++ l.clusters.toList.map (·.box)
  let b := Panel.Impl.hull (boxes.flatMap fun b =>
    [Impl.toPicture k ⟨b.x0, b.y1⟩, Impl.toPicture k ⟨b.x1, b.y0⟩])
  { name := "", lo := b.1, hi := b.2
    body := [scope (Impl.layoutElems g l k panel) |>.illustration Impl.layeredReason] }

end Graph

end PILean
