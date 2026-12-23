/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Graph
import PILean.Graph.Straight
import PILean.Panel.Basic
import PILean.Picture.Faithful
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
  The points can come from `Graph.stressPlaces` (any graph), `Graph.planarPlaces?` (a drawing with a
  proof that it has no crossing), `Diagram.Layout.circular`, `Diagram.Layout.grid`, or the author.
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
* `Graph.drawnNodes`, `Graph.drawnEdges`: the nodes and the edges read back from elements.

## Main results

* `Graph.drawnNodes_at`: the nodes of `g.at` are the nodes of the graph, in order, with their
  labels, at the points of the layout.
* `Graph.drawnEdges_at`: its edges are the edges of the graph, in order, each from its source to its
  target, with an arrowhead exactly when it is directed.
* `Graph.center?_at`: in the resolved picture, whatever the options, node `i` is at its point.
* `Diagram.FinGraph.drawnEdges_at`: for the graph of a relation, the edges are the related pairs.
* `Graph.drawnEdges_layered`: the edges of `g.layered` are the edges of the graph, in order.
* `Graph.nodeName_injective`.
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
illustration. The edges are those of the graph (`Graph.drawnEdges_layered`).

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

/-! ### Reading a graph back -/

/-- The nodes among the elements at exact points, in order: the name, the text and the point of
each. A node placed by another element is not among them. -/
def drawnNodes (es : List (Elem Rat)) : List (String × String × (Rat × Rat)) :=
  es.filterMap fun
    | .leaf (.node n (.pt p) t .center _ _ _) => some (n, t, p)
    | _ => none

/-- The node that a coordinate is at the border of, or an anchor of. -/
def Impl.nodeOf : Coord Rat → Option String
  | .border n _ | .anchor n _ => some n
  | _ => none

/-- The edges among the elements, in order: for each path from a node to a node, the names of the
two nodes, and whether it has an arrow tip at its end. -/
def drawnEdges (es : List (Elem Rat)) : List (String × String × Bool) :=
  es.filterMap fun
    | .leaf (.path _ (.segs (.move a :: ss) _) st _) =>
      match Impl.nodeOf a, ((ss.getLast?.map Seg.coords).bind List.getLast?).bind Impl.nodeOf with
      | some a, some b => some (a, b, !((st.tips.getD {}).head.isEmpty))
      | _, _ => none
    | _ => none

/-! ### Theorems -/

private theorem Impl.drawnNodes_append (xs ys : List (Elem Rat)) :
    drawnNodes (xs ++ ys) = drawnNodes xs ++ drawnNodes ys := List.filterMap_append

private theorem Impl.drawnEdges_append (xs ys : List (Elem Rat)) :
    drawnEdges (xs ++ ys) = drawnEdges xs ++ drawnEdges ys := List.filterMap_append

/-- The tip of an edge whose options do not change its tips. -/
theorem Impl.edgeStyle_tips (o : GraphPanel) (directed : Bool) (i : Nat)
    (h : ∀ s ∈ o.edgeStyles, s.2.tips = none) :
    (((edgeStyle o directed i).tips.getD {}).head.isEmpty) = !directed := by
  have : ((o.edgeStyles.lookup i).getD {}).tips = none := by
    cases hl : o.edgeStyles.lookup i with
    | none => rfl
    | some d => exact h (i, d) (List.lookup_eq_some_iff.1 hl |>.elim fun l₁ h => by
        obtain ⟨l₂, h, -⟩ := h; rw [h]; simp)
  simp only [edgeStyle, StyleDelta.over, this]
  cases directed <;> rfl

private theorem Impl.clusterElems_plain (g : Graph) :
    drawnNodes (clusterElems g) = [] ∧ drawnEdges (clusterElems g) = [] := by
  unfold clusterElems
  generalize g.clusters.toList.zipIdx.reverse = l
  suffices h : ∀ acc : List (Elem Rat) × List Nat, drawnNodes acc.1 = [] ∧ drawnEdges acc.1 = [] →
      drawnNodes (l.foldl (clusterStep g) acc).1 = [] ∧
        drawnEdges (l.foldl (clusterStep g) acc).1 = [] from h ([], []) ⟨rfl, rfl⟩
  intro acc hacc
  induction l generalizing acc with
  | nil => exact hacc
  | cons c l ih =>
    refine ih _ ?_
    unfold clusterStep
    dsimp only
    split
    · exact hacc
    · rw [drawnNodes_append, drawnEdges_append, hacc.1, hacc.2]
      exact ⟨rfl, rfl⟩

private theorem Impl.samePlaces_plain (o : GraphPanel) (g : Graph) (pos : Nat → Rat × Rat) :
    drawnNodes (samePlaces o g pos) = [] ∧ drawnEdges (samePlaces o g pos) = [] := by
  constructor <;> refine List.filterMap_eq_nil_iff.2 fun e he => ?_ <;>
    · obtain ⟨j, -, h⟩ := List.mem_filterMap.1 he
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 h
      rfl

private theorem Impl.drawnNodes_edgeElems (o : GraphPanel) (g : Graph)
    (all : List (Nat × Graph.Edge)) :
    ∀ before es, drawnNodes (edgeElems o g all before es) = []
  | _, [] => rfl
  | before, (i, e) :: es => drawnNodes_edgeElems o g all ((i, e) :: before) es

private theorem Impl.drawnEdges_edgeElem (o : GraphPanel) (g : Graph)
    (all before : List (Nat × Graph.Edge)) (i : Nat) (e : Graph.Edge) :
    drawnEdges [edgeElem o g all before i e] = [(nodeName e.src, nodeName e.dst,
      !(((edgeStyle o (g.directed && e.directed) i).tips.getD {}).head.isEmpty))] := by
  by_cases h : e.src = e.dst
  · simp [drawnEdges, edgeElem, h, loopPath, nodeOf, Seg.coords]
  · by_cases hb : (o.bends.lookup i).getD (bendOf o.spread before all e) = 0 <;>
      simp [drawnEdges, edgeElem, h, edgePath, hb, nodeOf, Seg.coords]

private theorem Impl.drawnEdges_edgeElems (o : GraphPanel) (g : Graph)
    (all : List (Nat × Graph.Edge)) :
    ∀ before es, drawnEdges (edgeElems o g all before es) = es.map fun (i, e) =>
      (nodeName e.src, nodeName e.dst,
        !(((edgeStyle o (g.directed && e.directed) i).tips.getD {}).head.isEmpty))
  | _, [] => rfl
  | before, (i, e) :: es => by
    rw [edgeElems, ← List.singleton_append, drawnEdges_append, drawnEdges_edgeElem,
      drawnEdges_edgeElems o g all _ es]
    rfl

/-- The nodes of the panel are the nodes of the graph, in order: node `i` has the name `v` followed
by `i`, its label, and the point `L.pos i` times the unit. Nothing else in the panel is a node at a
point. -/
theorem drawnNodes_at (g : Graph) (L : Diagram.Layout) (o : GraphPanel) :
    drawnNodes (g.at L o).body = g.nodes.toList.zipIdx.map fun (n, i) =>
      (nodeName i, n.label, (o.unit * (L.pos i).1, o.unit * (L.pos i).2)) := by
  simp only [«at», Impl.drawnNodes_append, Impl.drawnNodes_edgeElems,
    (Impl.clusterElems_plain g).1, (Impl.samePlaces_plain o g L.pos).1, List.append_nil]
  simp [drawnNodes, Impl.nodeElems, Impl.nodeElem, List.filterMap_map, Function.comp_def]

/-- The edges of the panel are the edges of the graph between two of its nodes, in order, each from
its source to its target, whatever the options. -/
theorem drawnEdges_at_ends (g : Graph) (L : Diagram.Layout) (o : GraphPanel) :
    (drawnEdges (g.at L o).body).map (fun e => (e.1, e.2.1)) =
      g.validEdges.toList.map fun (_, e) => (nodeName e.src, nodeName e.dst) := by
  have h : drawnEdges (Impl.nodeElems o g L.pos) = [] := by
    simp [drawnEdges, Impl.nodeElems, Impl.nodeElem, List.filterMap_eq_nil_iff]
  simp only [«at», Impl.drawnEdges_append, Impl.drawnEdges_edgeElems,
    (Impl.clusterElems_plain g).2, (Impl.samePlaces_plain o g L.pos).2, h, List.nil_append,
    List.append_nil]
  simp [Function.comp_def]

/-- The edges of the panel are the edges of the graph between two of its nodes, in order, each from
its source to its target. An edge has an arrow tip at its target exactly when the graph and the edge
are directed, unless the options change the tips of an edge. -/
theorem drawnEdges_at (g : Graph) (L : Diagram.Layout) (o : GraphPanel)
    (ho : ∀ s ∈ o.edgeStyles, s.2.tips = none) :
    drawnEdges (g.at L o).body = g.validEdges.toList.map fun (_, e) =>
      (nodeName e.src, nodeName e.dst, g.directed && e.directed) := by
  have h : drawnEdges (Impl.nodeElems o g L.pos) = [] := by
    simp [drawnEdges, Impl.nodeElems, Impl.nodeElem, List.filterMap_eq_nil_iff]
  simp only [«at», Impl.drawnEdges_append, Impl.drawnEdges_edgeElems,
    (Impl.clusterElems_plain g).2, (Impl.samePlaces_plain o g L.pos).2, h, List.nil_append,
    List.append_nil, Impl.edgeStyle_tips o _ _ ho, Bool.not_not]

private theorem Impl.drawnEdges_eq_nil {es : List (Elem Rat)} (h : ∀ e ∈ es, drawnEdges [e] = []) :
    drawnEdges es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [← List.singleton_append, drawnEdges_append, h e (by simp),
      ih fun e he => h e (by simp [he])]
    rfl

private theorem Impl.routePath_ends (k : Rat) (a b : String) (e : RoutedEdge) :
    ∃ p ss q, routePath k a b e = .segs (.move (.border a p) :: ss) ∧
      (ss.getLast?.map Seg.coords).bind List.getLast? = some (.border b q) := by
  have last (segs : List (Seg (Coord Rat))) (near : Bool) (c : Coord Rat) :
      ((endAt segs near c).getLast?.map Seg.coords).bind List.getLast? = some c := by
    unfold endAt
    split <;> simp [Seg.coords]
  exact ⟨_, _, _, rfl, last _ _ _⟩

/-- The edges of `g.layered` are the edges of the graph between two of its nodes, in order, each
from its source to its target. The panel is one scope, declared an illustration, with the elements
`es`. -/
theorem drawnEdges_layered (g : Graph) (o : LayeredOptions) (st : Style) (panel : GraphPanel) :
    ∃ es, (g.layered o st panel).body = [scope es |>.illustration Impl.layeredReason] ∧
      (drawnEdges es).map (fun e => (e.1, e.2.1)) =
        g.validEdges.toList.map fun (_, e) => (nodeName e.src, nodeName e.dst) := by
  refine ⟨_, rfl, ?_⟩
  generalize panel.unit / 40 = k
  have hl := congrArg (fun a => a.toList.map fun e => (nodeName e.2.1, nodeName e.2.2))
    (layout_edge_endpoints g o st)
  simp only [Array.toList_map, List.map_map, Function.comp_def] at hl
  rw [← hl]
  generalize g.layout o st = l
  unfold Impl.layoutElems
  dsimp only
  rw [Impl.drawnEdges_append, Impl.drawnEdges_append, Impl.drawnEdges_append,
    Impl.drawnEdges_eq_nil (es := List.flatMap _ _), Impl.drawnEdges_eq_nil (es := List.map _ _),
    Impl.drawnEdges_eq_nil (es := List.filterMap _ _), List.nil_append, List.nil_append,
    List.append_nil]
  · rw [drawnEdges, List.filterMap_map, List.map_filterMap]
    conv => rhs; rw [← List.zipIdx_map_fst 0 l.edges.toList, List.map_map, ← List.filterMap_eq_map]
    congr 1
    funext ⟨e, i⟩
    obtain ⟨p, ss, q, h1, h2⟩ :=
      Impl.routePath_ends k (nodeName e.src) (nodeName e.dst) e
    simp only [Function.comp_apply, h1, h2, Impl.nodeOf, Option.bind_some, Option.map_some]
  · intro e he
    obtain ⟨⟨r, i⟩, -, he⟩ := List.mem_filterMap.1 he
    cases hr : r.label with
    | none => simp [hr] at he
    | some t =>
      simp only [hr, Option.map_some, Option.some.injEq] at he
      subst he; rfl
  · intro e he
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 he
    rfl
  · intro e he
    obtain ⟨c, -, he⟩ := List.mem_flatMap.1 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

/-! ### The names are names, and different -/

private theorem Impl.nameBytes_append (s t : String) :
    nameBytes (s ++ t) = nameBytes s ++ nameBytes t := by
  simp [nameBytes, String.toByteArray_append, ByteArray.data_append]

private theorem Impl.nameBytes_repr (n : Nat) : ∀ b ∈ nameBytes n.repr, 48 ≤ b ∧ b ≤ 57 := by
  have digit : ∀ d < 10, ∀ b ∈ nameBytes (String.singleton d.digitChar), 48 ≤ b ∧ b ≤ 57 := by
    decide +kernel
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 10
    · rw [Nat.repr_of_lt h]; exact digit n h
    · rw [Nat.repr_of_ge (by omega), nameBytes_append]
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact ih (n / 10) (by omega) b hb
      · exact digit (n % 10) (by omega) b hb

private theorem Impl.segKey?_isSome : ∀ {bs : List Nat}, (∀ b ∈ bs, b ≠ sepByte) →
    (segKey? bs).isSome = true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [segKey?, h b (by simp), ite_false, Option.isSome_map]
    exact segKey?_isSome fun b hb => h b (by simp [hb])

/-- The name of a node is a name that an element can have. -/
theorem validSegment_nodeName (i : Nat) : validSegment (nodeName i) = true := by
  have h : nameBytes (nodeName i) = 118 :: nameBytes i.repr := by
    rw [nodeName, Impl.nameBytes_append]
    have : nameBytes "v" = [118] := by decide +kernel
    rw [this]; rfl
  unfold validSegment nameKey?
  rw [h]
  simp only [posByte, show (118 : Nat) ≠ 35 by decide, ite_false]
  refine Impl.segKey?_isSome fun b hb => ?_
  rcases List.mem_cons.1 hb with rfl | hb
  · decide
  · have := Impl.nameBytes_repr i b hb
    unfold sepByte; omega

private theorem Impl.byteBits_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : byteBits a = byteBits b) : a = b := by
  have e (a : Nat) (h : a < 256) : a = a % 2 + 2 * (a / 2 % 2) + 4 * (a / 4 % 2) +
      8 * (a / 8 % 2) + 16 * (a / 16 % 2) + 32 * (a / 32 % 2) + 64 * (a / 64 % 2) +
      128 * (a / 128 % 2) := by omega
  have bit {x y : Nat} (h : (x % 2 == 1) = (y % 2 == 1)) : x % 2 = y % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy] at h ⊢
  simp only [byteBits, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [e a ha, e b hb, bit h0, bit h1, bit h2, bit h3, bit h4, bit h5, bit h6, bit h7]

private theorem Impl.bytesKey_inj : ∀ {as bs : List Nat}, (∀ a ∈ as, a < 256) →
    (∀ b ∈ bs, b < 256) →
    bytesKey as = bytesKey bs → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [bytesKey, byteBits] at h
  | _ :: _, [], _, _, h => by simp [bytesKey, byteBits] at h
  | a :: as, b :: bs, ha, hb, h => by
    have h := List.append_inj h rfl
    rw [byteBits_inj (ha a (by simp)) (hb b (by simp)) h.1,
      bytesKey_inj (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) h.2]

private theorem Impl.nameBytes_lt (s : String) : ∀ b ∈ nameBytes s, b < 256 := by
  intro b hb
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb
  exact u.toNat_lt

private theorem Impl.nameBytes_inj {s t : String} (h : nameBytes s = nameBytes t) : s = t := by
  have h := List.map_inj_right (fun _ _ h => UInt8.toNat_inj.1 h) |>.1 h
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 h))

/-- Two texts with one key are one text. -/
theorem Impl.keyOf_inj {s t : String} (h : keyOf s = keyOf t) : s = t :=
  nameBytes_inj (bytesKey_inj (nameBytes_lt s) (nameBytes_lt t) h)

/-- Different nodes have different names. -/
theorem nodeName_injective : Function.Injective nodeName := fun i j h => by
  have h := String.append_right_inj "v" |>.1 h
  have h := congrArg (fun s => Nat.ofDigitChars 10 s.toList 0) h
  simpa only [Nat.toList_repr, Nat.ofDigitChars_ten_toDigits] using h

/-! ### The places in the resolved picture -/

private theorem Impl.name_find?_none {st : St Rat} {ctx : Ctx Rat} (hs : ctx.scopes = [])
    {name id : String} {e : PEntry Rat} {k : Key} (hk : keyOf name ≠ k)
    (h : st.names.find? k = none) : (st.name ctx name id e).names.find? k = none := by
  unfold St.name
  split
  · split <;> exact h
  · next k' hk' =>
    simp only [hs, List.head?_nil, Option.map_none, Option.getD_none, Key.join]
    split
    · exact h
    · show (st.names.insert k' e).find? k = none
      rw [Trie.find?_insert_of_ne _ _ (nameKey?_eq hk' ▸ hk)]
      exact h

private theorem Impl.nodeElems_getElem? (o : GraphPanel) (g : Graph) (pos : Nat → Rat × Rat)
    {i : Nat}
    (hi : i < g.nodes.size) : (nodeElems o g pos)[i]? =
      some (nodeElem o i g.nodes[i] (o.unit * (pos i).1, o.unit * (pos i).2)) := by
  simp [nodeElems, hi]

/-- Before node `i` is resolved, the names of the picture are those of the nodes before it. -/
theorem Impl.planUpTo_names (pic : Picture Rat) (o : GraphPanel) (g : Graph) (pos : Nat → Rat × Rat)
    (hp : ∀ i < g.nodes.size, pic.elems[i]? = (nodeElems o g pos)[i]?) :
    ∀ i ≤ g.nodes.size, ∀ j, i ≤ j → (pic.planUpTo i).names.find? (keyOf (nodeName j)) = none
  | 0, _, j, _ => by
    show (({} : St Rat)).names.find? _ = none
    exact Trie.find?_nil _
  | i + 1, hi, j, hj => by
    have he := hp i (by omega)
    rw [nodeElems_getElem? o g pos (by omega)] at he
    rw [planUpTo_succ pic i he]
    simp only [nodeElem, Elem.resolveInto, St.addLeaf]
    refine name_find?_none rfl
      (fun h => absurd (nodeName_injective (keyOf_inj h)) (by omega)) ?_
    exact planUpTo_names pic o g pos hp i (by omega) j (by omega)

/-- In the picture of the panel, node `i` is at the point `L.pos i` times the unit, whatever the
options, the edges and the clusters: the resolved picture has the center of the element `v` followed
by `i` there. -/
theorem center?_at (g : Graph) (L : Diagram.Layout) (o : GraphPanel) (width : Rat) (title : String)
    {i : Nat} (hi : i < g.nodes.size) :
    ((g.at L o).picture width title).plan.center? (nodeName i) =
      some (.exact ⟨(o.unit * (L.pos i).1, o.unit * (L.pos i).2), 0⟩) := by
  have hp : ∀ i < g.nodes.size, ((g.at L o).picture width title).elems[i]? =
      (Impl.nodeElems o g L.pos)[i]? := by
    intro i hi
    show (_ ++ _ ++ _ ++ _)[i]? = _
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left
      (by simpa [Impl.nodeElems] using hi)]
  refine center?_node _ i (nodeName i) _ _ _ _ _
    ((hp i hi).trans (Impl.nodeElems_getElem? o g L.pos hi)) (validSegment_nodeName i)
    (Impl.planUpTo_names _ o g L.pos hp i (by omega) i (Nat.le_refl i)) ?_
  exact Coord.eval_pt _ _ rfl _

end Graph

namespace Diagram.FinGraph

/-- For the graph of a relation, the edges of the panel are the pairs `edgePairs`, in order:
the related pairs, each once (`FinGraph.mem_edgePairs`, `FinGraph.edgePairs_nodup`). -/
theorem drawnEdges_at (g : FinGraph) (L : Layout) (o : GraphPanel) :
    (Graph.drawnEdges (g.toGraph.at L o).body).map (fun e => (e.1, e.2.1)) =
      g.edgePairs.map fun (i, j) => (Graph.nodeName i, Graph.nodeName j) := by
  rw [Graph.drawnEdges_at_ends]
  have hv : g.toGraph.validEdges = g.toGraph.indexedEdges := by
    unfold Graph.validEdges
    refine Array.filter_eq_self.2 fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
    have hi' : i < g.toGraph.edges.size := by simpa [Graph.indexedEdges] using hi
    have := Graph.ofRelation_edges_valid (List.finRange g.n) g.drawn (fun i => g.label i)
      g.directed _ (Array.getElem_mem hi')
    simpa [Graph.indexedEdges, toGraph] using this
  have h := Graph.ofRelation_edge_pairs (List.finRange g.n) g.drawn (fun i => g.label i) g.directed
  rw [hv, edgePairs, ← h, List.map_map]
  refine List.ext_getElem (by simp [Graph.indexedEdges, toGraph]) fun i h1 h2 => ?_
  simp [Graph.indexedEdges, toGraph]

end Diagram.FinGraph

end PILean
