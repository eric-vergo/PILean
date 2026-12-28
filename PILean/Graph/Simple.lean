/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Layered
import PILean.Graph.Check

/-!
# Two simple layouts for small graphs

Layouts that need no search, for small undirected graphs and trees:

* `Graph.circularLayout`: the nodes on a circle in node order, the first at the top, going
  clockwise. The circle is as small as the nodes' sizes and the gap allow, and larger when an edge
  would cover the label of a parallel edge. Edges are straight lines between the nodes' outlines.
* `Graph.treeLayout`: a rooted tree, one level per depth. Each leaf takes the room that its box
  needs, and each parent is centered over its children. The room of a subtree is the larger of its
  box and its children's rooms side by side. Thus subtrees never overlap. But they are not packed
  against each other as in the contour method of Reingold and Tilford. Nodes are reached from the
  root by breadth-first search over the edges taken as undirected. Nodes that are not reached become
  roots of further trees, placed beside the first. The edge to each node's parent is drawn like
  layered edges. An edge that is not of the tree is a straight line when no other node is in its
  way, else a curve round the nodes. When no curve that is tried is free of them, the edge still
  passes a node, and `clearanceProblems` names it.

Both draw the edges between the same two nodes beside each other, bent apart into arcs, with a
distance that keeps their labels apart. The loops at one node lie one inside the other, with their
labels in a row beside them, and the tree keeps room for them. In the circular layout they are on a
side of the node that points out of the circle.

Both use the node sizes, gaps and direction (the tree) of `LayeredOptions` and give the same
`Layout` as `Graph.layout`, so the same drawing code applies.

The work for the places of the nodes is `O(V + E)`. The edges are more work where they have to be
clear of something:

* An edge of a tree or of a fixed layout that goes round the nodes is compared with the boxes of
  all nodes, loops and labels, `O(V + E)`, for each curve that is tried: at most 122 curves for the
  edges between two nodes. The boxes that do not meet the box around the curve are left out first,
  so only a curve near a node is flattened.
* In the circular layout, a node with loops is compared with all nodes and edges, for at most four
  sides. For parallel edges with labels, each label is compared with all edges, on at most twelve
  circles.

## References

* Reingold, Tilford, *Tidier drawings of trees*, IEEE Transactions on Software Engineering 7
  (1981).
-/

namespace PILean.Graph

/-- An edge as a straight line between the outlines of the nodes with boxes `a` and `b`. With
`bend ≠ 0`, it is a quadratic arc bent sideways by `bend` pixels. It has the arrowhead at its end
when the edge is directed. -/
def straightEdge (st : Style) (graphDirected : Bool) (a b : NodeBox) (bend : Float) (i : Nat)
    (e : Graph.Edge) : RoutedEdge :=
  let ca : Point := ⟨(a.box.x0 + a.box.x1) / 2, (a.box.y0 + a.box.y1) / 2⟩
  let cb : Point := ⟨(b.box.x0 + b.box.x1) / 2, (b.box.y0 + b.box.y1) / 2⟩
  let d := unit (cb - ca)
  let ctrl : Point := ca.mid cb + bend * (⟨-d.y, d.x⟩ : Point)
  let curved := bend != 0
  let start := clipToNode a.box a.shape (if curved then ctrl else cb)
  let tip := clipToNode b.box b.shape (if curved then ctrl else ca)
  let dir := unit (tip - (if curved then ctrl else start))
  let arrow := graphDirected && e.directed
  let finish : Point := if arrow then tip - (arrowLength - 1) * dir else tip
  let path := if curved then (Outline.empty.moveTo start).quadTo ctrl finish
    else (Outline.empty.moveTo start).lineTo finish
  let mid : Point :=
    if curved then ⟨(start.x + 2 * ctrl.x + tip.x) / 4, (start.y + 2 * ctrl.y + tip.y) / 4⟩
    else start.mid tip
  let label : Option EdgeLabel :=
    if e.label.isEmpty then none
    else
      let (w, h) := plateSize st e.label
      some { text := e.label, box := plateAt mid w h }
  { index := i, src := e.src, dst := e.dst, reversed := false, path,
    head := if arrow then some (arrowPath tip dir) else none, label,
    points := if curved then #[start, ctrl, tip] else #[start, tip] }

/-- The bend that takes the curve from `a` to `b` `gap` pixels clear of the boxes `obstacles` where
it passes them. The bend is the control point's offset from the middle of the chord, along the
chord's left normal. It is the smaller of the bends to either side, and 0 when nothing is in the
way. -/
def bendAround (a b : Point) (obstacles : Array Box) (gap : Float) : Float := Id.run do
  let v := b - a
  let len := v.norm
  if len == 0 then return 0
  let d := (1 / len) * v
  let n : Point := ⟨-d.y, d.x⟩
  let mut pos : Float := 0
  let mut neg : Float := 0
  let mut hit := false
  for bx in obstacles do
    let c : Point := ⟨(bx.x0 + bx.x1) / 2, (bx.y0 + bx.y1) / 2⟩
    let t := ((c - a).x * d.x + (c - a).y * d.y) / len
    if t ≤ 0.02 || t ≥ 0.98 then continue
    let s := (c - a).x * n.x + (c - a).y * n.y
    let h := n.x.abs * bx.width / 2 + n.y.abs * bx.height / 2
    if s.abs ≥ h + gap then continue
    hit := true
    let k := 2 * t * (1 - t)
    pos := max pos ((s + h + gap) / k)
    neg := min neg ((s - h - gap) / k)
  return if !hit then 0 else if pos ≤ -neg then pos else neg

/-- The self-loop number `j` of the `count` loops at the node with the box `box`, on the high side
of the first coordinate of the layers' frame of `dir` (the right side of the node, or the side below
it). The loops lie one inside the other, and their labels are in a row beside the outermost;
`before` is the room that the labels of the loops before this one take. -/
def loopEdge (dir : Direction) (st : Style) (graphDirected : Bool) (box : Box) (count j : Nat)
    (before : Float) (i : Nat) (e : Graph.Edge) : RoutedEdge :=
  let fb := dir.box box
  let (p, h) := loopGeometry fb (graphDirected && e.directed) (16 + 12 * j.toFloat)
  let cy := (fb.y0 + fb.y1) / 2
  let q := min (fb.height / 4) 8
  let label : Option EdgeLabel :=
    if e.label.isEmpty then none
    else
      let (w, h) := plateSize st e.label
      let (w, h) := if dir == .leftToRight then (h, w) else (w, h)
      let x := fb.x1 + 22 + 13.5 * (count.toFloat - 1) + before + w / 2
      some { text := e.label, box := dir.box (plateAt ⟨x, cy⟩ w h) }
  { index := i, src := e.src, dst := e.dst, reversed := false, path := p.transform dir.frame,
    head := h.map (·.transform dir.frame), label,
    points := #[dir.frame.apply ⟨fb.x1, cy - q⟩, dir.frame.apply ⟨fb.x1, cy + q⟩] }

/-- The self-loop `r` at the node with the box `box` on the opposite side of the node: mirrored in
the middle of the box, across the first coordinate of the layers' frame of `dir`. -/
def oppositeLoop (dir : Direction) (box : Box) (r : RoutedEdge) : RoutedEdge :=
  let flip : Affine := match dir with
    | .topToBottom => { a := -1, e := box.x0 + box.x1 }
    | .leftToRight => { d := -1, f := box.y0 + box.y1 }
  let flipBox := fun (b : Box) =>
    let (p, q) := (flip.apply ⟨b.x0, b.y0⟩, flip.apply ⟨b.x1, b.y1⟩)
    (⟨min p.x q.x, min p.y q.y, max p.x q.x, max p.y q.y⟩ : Box)
  { r with
    path := r.path.transform flip
    head := r.head.map (·.transform flip)
    label := r.label.map fun l => { l with box := flipBox l.box }
    points := r.points.map flip.apply }

/-- True if the edge `r` keeps `margin` from the boxes `obstacles`, and its label meets none of them
and none of the labels `plates`. -/
def edgeIsClear (r : RoutedEdge) (obstacles plates : Array Box) (margin : Float) : Bool :=
  let labelClear := match r.label with
    | none => true
    | some l => obstacles.all (!boxesMeet l.box ·) && plates.all (!boxesMeet l.box ·)
  -- the line is in the box around it, so only the obstacles that meet this box can be in its way
  let near : Array Box := match r.path.bounds with
    | none => #[]
    | some c => obstacles.filterMap fun b =>
      if b.x0 - margin ≤ c.x1 && c.x0 ≤ b.x1 + margin && b.y0 - margin ≤ c.y1 &&
        c.y0 ≤ b.y1 + margin then some (b.inset (-margin) (-margin) (-margin) (-margin)) else none
  labelClear && (near.isEmpty || (r.path.flatten 0.5).all fun pl =>
    (Array.range (pl.points.size - 1)).all fun k =>
      let p := pl.points.getD k ⟨0, 0⟩
      let q := pl.points.getD (k + 1) ⟨0, 0⟩
      let (x0, x1) := (min p.x q.x, max p.x q.x)
      let (y0, y1) := (min p.y q.y, max p.y q.y)
      near.all fun b =>
        x1 < b.x0 || b.x1 < x0 || y1 < b.y0 || b.y1 < y0 || !segmentHitsBox p q b)

/-- The edges of a layout whose nodes have the boxes `nodes`, in the order of `Graph.validEdges`.

* The edge at a position where `routed` has a route takes that route.
* The self-loops at one node are the loops of `loopEdge`, on the side of the node that `loopSides`
  gives for its number: a direction, and true for the opposite side (`oppositeLoop`). Without one
  they are on the side of `dir`.
* The edges between the same two nodes, in either direction, are arcs beside each other, as far
  apart as their labels need. A single edge is straight.
* With `around := some gap`, the edges between two nodes are bent together round the boxes that are
  in their way: the other nodes, and the loops with their labels. The bend is the one of
  `bendAround` if all the edges are then clear of these boxes and their labels are clear of the
  other labels (`edgeIsClear`), else the smallest of a series of bends to both sides for which they
  are. When the series has none, the bend is the one of `bendAround`. -/
def simpleEdges (g : Graph) (st : Style) (nodes : Array NodeBox) (dir : Direction := .topToBottom)
    (around : Option Float := none) (routed : Array (Option RoutedEdge) := #[])
    (loopSides : Array (Direction × Bool) := #[]) : Array RoutedEdge := Id.run do
  let ve := g.validEdges
  let n := g.nodes.size
  let key := fun (e : Graph.Edge) => min e.src e.dst * (n + 1) + max e.src e.dst
  -- the positions of the edges between the same two nodes, in the order of their first edges
  let mut groupOf : Std.HashMap Nat Nat := {}
  let mut groups : Array (Array Nat) := #[]
  for k in [0:ve.size] do
    let e := (ve.getD k (0, default)).2
    match groupOf[key e]? with
    | some c => groups := groups.modify c (·.push k)
    | none =>
      groupOf := groupOf.insert (key e) groups.size
      groups := groups.push #[k]
  let mut out : Array (Option RoutedEdge) := (Array.range ve.size).map (routed.getD · none)
  let mut loops : Array Box := #[]
  for ks in groups do
    let mut before : Float := 0
    for j in [0:ks.size] do
      let k := ks.getD j 0
      let (i, e) := ve.getD k (0, default)
      if e.src == e.dst then
        let box := (nodes.getD e.src default).box
        let (side, opposite) := loopSides.getD e.src (dir, false)
        let r := loopEdge side st g.directed box ks.size j before i e
        let r := if opposite then oppositeLoop side box r else r
        if let some l := r.label then
          before := before + (side.box l.box).width + 4
          loops := loops.push l.box
        if let some b := r.path.bounds then loops := loops.push b
        out := out.setIfInBounds k (some r)
  let mut plates : Array Box := out.filterMap fun r => (r.bind (·.label)).map (·.box)
  for ks in groups do
    let first := (ve.getD (ks.getD 0 0) (0, default)).2
    if first.src == first.dst || ks.all (fun k => (out.getD k none).isSome) then continue
    let a := nodes.getD first.src default
    let b := nodes.getD first.dst default
    let ca : Point := ⟨(a.box.x0 + a.box.x1) / 2, (a.box.y0 + a.box.y1) / 2⟩
    let cb : Point := ⟨(b.box.x0 + b.box.x1) / 2, (b.box.y0 + b.box.y1) / 2⟩
    let d := unit (cb - ca)
    -- two labels side by side are apart in one of the two coordinates of the page
    let step := ks.foldl (init := (26 : Float)) fun s k =>
      let e := (ve.getD k (0, default)).2
      if e.label.isEmpty || ks.size < 2 then s
      else
        let (w, h) := plateSize st e.label
        let room := min (w / max d.y.abs 0.001) (h / max d.x.abs 0.001)
        max s (2 * (room + 3))
    -- the edges with the common bend `base`, on the left of the direction of the first
    let routes := fun (base : Float) => (Array.range ks.size).map fun j =>
      let k := ks.getD j 0
      let (i, e) := ve.getD k (0, default)
      -- the side of the bend flips with the edge's direction, so that opposite edges separate
      let sign : Float := if e.src < e.dst then 1 else -1
      let lane := sign * (j.toFloat - (ks.size.toFloat - 1) / 2) * step
      let bend := if e.src == first.src then lane + base else lane - base
      (k, straightEdge st g.directed (nodes.getD e.src default) (nodes.getD e.dst default) bend i e)
    let mut base : Float := 0
    if let some gap := around then
      let others := (nodes.filter fun nb => nb.index != first.src && nb.index != first.dst).map
        (·.box)
      let obstacles := others ++ loops
      let clear := fun (x : Float) =>
        (routes x).all fun r => edgeIsClear r.2 obstacles plates (min gap 3)
      base := bendAround ca cb others gap
      if !clear base then
        for i in [0:120] do
          let x := (if i % 2 == 0 then 13 else -13) * (i / 2 + 1).toFloat
          if clear x then
            base := x
            break
    for (k, r) in routes base do
      out := out.setIfInBounds k (some r)
      if let some l := r.label then plates := plates.push l.box
  return out.filterMap id

/-- The nodes' boxes at the given centers. -/
def boxesAt (g : Graph) (o : LayeredOptions) (st : Style) (centres : Array Point) :
    Array NodeBox :=
  g.nodes.mapIdx fun i nd =>
    let (w, h) := nodeSize st o nd
    let c := centres.getD i ⟨0, 0⟩
    let x0 := (c.x - w / 2).round
    let y0 := (c.y - h / 2).round
    nodeBoxOf st i nd ⟨x0, y0, x0 + w, y0 + h⟩

/-- The nodes and the edges of the circular layout (`circularLayout`) on a circle of the radius
`radius`, before the layout is moved to its margin. -/
def Impl.onCircle (g : Graph) (o : LayeredOptions) (st : Style) (radius : Float) :
    Array NodeBox × Array RoutedEdge :=
  let n := g.nodes.size
  let centres : Array Point := (Array.range n).map fun i =>
    let a := -1.5707963267948966 + 2 * 3.141592653589793 * i.toFloat / n.toFloat
    ⟨radius * a.cos, radius * a.sin⟩
  let nodes := boxesAt g o st centres
  let ve := g.validEdges
  let center := fun (v : Nat) => centres.getD v ⟨0, 0⟩
  let loopsOf : Array (Array Graph.Edge) := ve.foldl (init := Array.replicate n #[])
    fun acc (_, e) => if e.src == e.dst then acc.modify e.src (·.push e) else acc
  -- the lines between the centers, with the boxes around them
  let lines : Array (Point × Point × Box) := ve.filterMap fun (_, e) =>
    let (p, q) := (center e.src, center e.dst)
    if e.src == e.dst then none
    else some (p, q, ⟨min p.x q.x, min p.y q.y, max p.x q.x, max p.y q.y⟩)
  -- the box around the loops of the node `v` and their labels, on a side
  let loopBox := fun (v : Nat) (side : Direction × Bool) =>
    let loops := { g with edges := loopsOf.getD v #[] }
    (simpleEdges loops st nodes (loopSides := Array.replicate n side)).foldl
      (init := (none : Option Box)) fun acc r =>
        let own := (r.path.bounds.toList ++ (r.label.map (·.box)).toList)
        own.foldl (init := acc) fun acc b => match acc with
          | none => some b
          | some c => some ⟨min c.x0 b.x0, min c.y0 b.y0, max c.x1 b.x1, max c.y1 b.y1⟩
  let loopSides := loopsOf.mapIdx fun v own =>
    let c := center v
    let sides : Array (Float × Direction × Bool) :=
      #[(c.x, .topToBottom, false), (-c.x, .topToBottom, true), (c.y, .leftToRight, false),
        (-c.y, .leftToRight, true)]
    let sides := (sides.insertionSort fun a b => a.1 > b.1).map (·.2)
    let clear := fun (side : Direction × Bool) => match loopBox v side with
      | none => true
      | some b =>
        nodes.all (fun nb => nb.index == v || !boxesMeet nb.box b) &&
          lines.all fun (p, q, c) =>
            c.x1 < b.x0 || b.x1 < c.x0 || c.y1 < b.y0 || b.y1 < c.y0 || !segmentHitsBox p q b
    if own.isEmpty then (.topToBottom, false)
    else (sides.find? clear).getD (sides.getD 0 (.topToBottom, false))
  (nodes, simpleEdges g st nodes (loopSides := loopSides))

/-- The circular layout: the nodes on a circle in node order, the first at the top and the rest
clockwise. Edges are straight, but parallel edges and the two directions of one pair are bent apart.
Self-loops are beside the node, on the side that points farthest out of the circle among those on
which the loops and their labels are clear of the other nodes and of the lines between the
centers.

The circle is the smallest that has room for the nodes. When another edge goes over the label of
one of several edges between two nodes there, the circle is the first larger one, in steps of a
fifth, on which none does. An edge can go over such a label on every circle, as when it crosses the
parallel edges in their middle: after eleven steps the smallest circle stays. A label of a single
edge can be on another edge. -/
def circularLayout (g : Graph) (o : LayeredOptions := {}) (st : Style := {}) : Layout := Id.run do
  let n := g.nodes.size
  let room := g.nodes.foldl (fun s nd =>
    let (w, h) := nodeSize st o nd
    s + (w + h) / 2 + o.nodeGap) 0
  let radius := if n ≤ 1 then 0 else max 48 (room / (2 * 3.141592653589793))
  let key := fun (a b : Nat) => min a b * (n + 1) + max a b
  let counts : Std.HashMap Nat Nat := g.validEdges.foldl (init := {}) fun c (_, e) =>
    if e.src == e.dst then c else c.insert (key e.src e.dst) (c.getD (key e.src e.dst) 0 + 1)
  -- the numbers and the plates of the labels of parallel edges
  let labels := fun (edges : Array RoutedEdge) => edges.filterMap fun r =>
    if counts.getD (key r.src r.dst) 0 < 2 then none else r.label.map fun l => (r.index, l.box)
  let clear := fun (edges : Array RoutedEdge) => (labels edges).all fun (i, b) =>
    edges.all fun r => r.index == i || edgeIsClear { r with label := none } #[b] #[] 1
  let first := Impl.onCircle g o st radius
  let mut placed := first
  if !clear first.2 then
    let mut wider := radius
    for _ in [0:11] do
      wider := 1.2 * wider
      let next := Impl.onCircle g o st wider
      if clear next.2 then
        placed := next
        break
  return ({ nodes := placed.1, edges := placed.2,
            clusters := clusterBoxes g placed.1 } : Layout).fit st.margin

/-- The tree layout (see the module docstring) with the tree rooted at `root` (the first node
by default). -/
def treeLayout (g : Graph) (root : Nat := 0) (o : LayeredOptions := {}) (st : Style := {}) :
    Layout := Id.run do
  let n := g.nodes.size
  let ve := g.validEdges
  let m := ve.size
  let lr := o.direction == .leftToRight
  let dims := g.nodes.map (nodeSize st o)
  let nb := dims.map fun (w, h) => if lr then h else w
  let nt := dims.map fun (w, h) => if lr then w else h
  -- breadth-first search over the undirected edges
  let mut adj : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for k in [0:m] do
    let e := (ve.getD k (0, default)).2
    if e.src != e.dst then
      adj := (adj.modify e.src (·.push (e.dst, k))).modify e.dst (·.push (e.src, k))
  let mut parent : Array Nat := Array.replicate n n
  let mut parentEdge : Array Nat := Array.replicate n m
  let mut depth : Array Nat := Array.replicate n 0
  let mut visited : Array Bool := Array.replicate n false
  let mut bfs : Array Nat := #[]
  let mut roots : Array Nat := #[]
  for r in (if root < n then #[root] else #[]) ++ Array.range n do
    if !visited.getD r true then
      visited := visited.setIfInBounds r true
      roots := roots.push r
      let mut head := bfs.size
      bfs := bfs.push r
      for _ in [0:n] do
        if head ≥ bfs.size then break
        let u := bfs.getD head 0
        head := head + 1
        for (v, k) in adj.getD u #[] do
          if !visited.getD v true then
            visited := visited.setIfInBounds v true
            parent := parent.setIfInBounds v u
            parentEdge := parentEdge.setIfInBounds v k
            depth := depth.setIfInBounds v (depth.getD u 0 + 1)
            bfs := bfs.push v
  -- room of subtrees, children first
  let mut kids : Array (Array Nat) := Array.replicate n #[]
  for v in bfs do
    let p := parent.getD v n
    if p < n then kids := kids.modify p (·.push v)
  -- the self-loops of a node and their labels are beside it, and its room has as much on both sides
  let mut loopRoom : Array Float := Array.replicate n 0
  for (_, e) in ve do
    if e.src == e.dst then
      let (w, h) := plateSize st e.label
      let plate := if e.label.isEmpty then 0 else (if lr then h else w) + 4
      loopRoom := loopRoom.modify e.src fun r => (if r == 0 then 22 else r + 13.5) + plate
  let mut room : Array Float := (Array.range n).map fun v =>
    nb.getD v 0 + 2 * loopRoom.getD v 0
  for v in bfs.reverse do
    let ks := kids.getD v #[]
    if !ks.isEmpty then
      let total := ks.foldl (fun s c => s + room.getD c 0) 0 + o.nodeGap * (ks.size.toFloat - 1)
      room := room.modify v (max · total)
  -- positions across: each subtree's room starts at `left`
  let mut left : Array Float := Array.replicate n 0
  let mut cursor : Float := 0
  for r in roots do
    left := left.setIfInBounds r cursor
    cursor := cursor + room.getD r 0 + 2 * o.nodeGap
  let mut centre : Array Float := Array.replicate n 0
  for v in bfs do
    let ks := kids.getD v #[]
    let total := ks.foldl (fun s c => s + room.getD c 0) 0 + o.nodeGap * (ks.size.toFloat - 1)
    centre := centre.setIfInBounds v (left.getD v 0 + room.getD v 0 / 2)
    let mut run := left.getD v 0 + (room.getD v 0 - total) / 2
    for c in ks do
      left := left.setIfInBounds c run
      run := run + room.getD c 0 + o.nodeGap
  -- levels along
  let depths := bfs.foldl (fun d v => max d (depth.getD v 0 + 1)) 0
  let mut thick : Array Float := Array.replicate depths 0
  for v in [0:n] do thick := thick.modify (depth.getD v 0) (max · (nt.getD v 0))
  let mut levels : Array Float := Array.replicate depths 0
  let mut t : Float := 0
  let mut prev : Float := 0
  for l in [0:depths] do
    let th := thick.getD l 0
    t := if l == 0 then th / 2 else t + prev / 2 + o.layerGap + th / 2
    prev := th
    levels := levels.setIfInBounds l t.round
  let across := centre.map (·.round)
  let along := (Array.range n).map fun v => levels.getD (depth.getD v 0) 0
  let frameBoxes := (Array.range n).map fun v =>
    let cb := across.getD v 0
    let lv := along.getD v 0
    (⟨cb - nb.getD v 0 / 2, lv - nt.getD v 0 / 2, cb + nb.getD v 0 / 2, lv + nt.getD v 0 / 2⟩ :
      Box)
  -- the routes: tree edges as layered edges, the others and all edges beside another by
  -- `simpleEdges`
  let isTree := fun (k : Nat) (e : Graph.Edge) =>
    e.src != e.dst && (parentEdge.getD e.src m == k || parentEdge.getD e.dst m == k)
  let chains : Array (Array Nat) := (Array.range m).map fun k =>
    let e := (ve.getD k (0, default)).2
    if isTree k e then
      if parentEdge.getD e.dst m == k then #[parent.getD e.dst 0, e.dst]
      else #[parent.getD e.src 0, e.src]
    else #[]
  let reversed := (Array.range m).map fun k =>
    let e := (ve.getD k (0, default)).2
    (chains.getD k #[]).getD 0 e.src != e.src
  let plates := (Array.range m).map fun k =>
    let e := (ve.getD k (0, default)).2
    let (w, h) := plateSize st e.label
    if lr then (h, w) else (w, h)
  let pl : Plan :=
    { dir := o.direction, routing := o.routing, directedGraph := g.directed,
      frameBoxes, shapes := g.nodes.map (·.shapeOf), chains, reversed, across, along,
      startOffset := Array.replicate m 0, endOffset := Array.replicate m 0, plates }
  let nodes := (g.nodes.mapIdx fun i nd =>
    nodeBoxOf st i nd (o.direction.box (frameBoxes.getD i ⟨0, 0, 0, 0⟩)))
  let pair := fun (e : Graph.Edge) => min e.src e.dst * (n + 1) + max e.src e.dst
  let counts : Std.HashMap Nat Nat := ve.foldl (fun c (_, e) =>
    c.insert (pair e) (c.getD (pair e) 0 + 1)) {}
  let routed := ve.mapIdx fun k (i, e) =>
    if isTree k e && counts.getD (pair e) 0 == 1 then some (routeOne pl k i e) else none
  let edges := simpleEdges g st nodes o.direction (some 6) routed
  return ({ nodes, edges, clusters := clusterBoxes g nodes } : Layout).fit st.margin

end PILean.Graph
