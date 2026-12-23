/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Straight

/-!
# Planar layout by barycentres

Two layouts put some nodes at the corners of a convex polygon and every other node at a mean of its
neighbors.

* `Graph.barycentres? outer` is Tutte's: each node that is not in `outer` is at the barycentre of
  its neighbors, exactly (`Graph.barycentres?_mean`). For a graph that is planar and connected
  after the removal of any two nodes, with a face as `outer`, it has no crossing. For another graph
  nodes can fall together.
* `Graph.planarPlaces?` draws every planar graph without a crossing. It first finds an embedding:
  the faces of the graph, by adding one path after another to a cycle. A graph with a node whose
  removal disconnects it, or in several parts, gets helping edges first. Then each node is at a mean
  of its neighbors and of the corners of its faces, with positive weights. The helping edges are not
  drawn.

**No crossing is proved, not assumed**: `planarPlaces?` tests its places with
`Graph.straightCrossings`, and gives `none` when the test fails (`Graph.noCrossing_planarPlaces?`).
It also gives `none` for a graph that is not planar. That it gives places for each planar graph is
tested, not proved. So `none` is not a proof that a graph has no planar drawing.

All arithmetic is rational. The places are rounded to a grid of a power of two when the rounded
drawing passes the test, and to a finer grid or not at all when it does not. The kernel can compute
the layout of a small graph. A figure with a linked theorem has the places written as data, as for
the stress layout (`PILean.Graph.Stress`).

Means put the places near the middle of a graph with many faces inside each other, and the nodes
with one or two edges, close to other parts of the drawing. So a node that is nearer than
`clearance` to another node, or to an edge that is not its own, is then moved in small steps while
this gives it more room and makes no crossing. The other nodes keep their means, and the outer
polygon its corners. In a crowded drawing some nodes stay nearer than `clearance`.

## Main definitions

* `Graph.barycentres?`, `Graph.IsMean`.
* `Graph.planarPlaces?`.
* `Graph.faces?`: the faces of an embedding.

## Main results

* `Graph.barycentres?_mean`: a node outside the polygon is at the barycentre of its neighbors.
* `Graph.noCrossing_planarPlaces?`: a planar layout has no crossing.
* `Graph.size_planarPlaces?`: it has one place for each node.

## References

* Tutte, *How to draw a graph*, Proceedings of the London Mathematical Society (3) 13 (1963).
* Demoucron, Malgrange, Pertuiset, *Graphes planaires: reconnaissance et construction de
  représentations planaires topologiques*, Revue Française de Recherche Opérationnelle 8 (1964).
* Floater, *Parametrization and smooth approximation of surface triangulations*, Computer Aided
  Geometric Design 14 (1997).
-/

namespace PILean.Graph

/-! ### Means -/

/-- The nodes of `rows`, each at the mean of the places of all nodes with the weights of its row.
The first node is eliminated: its row is shared out over the rows of the others, whose weights stay
positive, and its place is computed when theirs are known. The weight of a node in its own row has
no part. A node without a weight goes to the origin. The first argument is the number of rows. -/
def Impl.placeMeans : Nat → List (Nat × List Rat) → Array (Rat × Rat) → Array (Rat × Rat)
  | 0, _, P | _, [], P => P
  | k + 1, (v, row) :: rows, P =>
    let row := row.set v 0
    let sum := row.foldl (· + ·) 0
    let row := row.map fun w => if w = 0 then 0 else w / sum
    let P := placeMeans k (rows.map fun (u, r) =>
      let c := r.getD v 0
      (u, if c = 0 then r
        else ((r.zip row).map fun (a, b) => if b = 0 then a else a + c * b).set v 0)) P
    let p := (row.zipIdx).foldl (fun (s : Rat × Rat) (w, u) =>
      if w = 0 then s else (s.1 + w * (placeOf P u).1, s.2 + w * (placeOf P u).2)) (0, 0)
    P.setIfInBounds v p

/-- The places with the nodes of `outer` at the corners of a regular polygon of the radius `radius`,
clockwise, and the others at the origin. The first corner is at the top for an odd number of
corners; for an even number the polygon has a side at the top. -/
def Impl.polygonStart (n : Nat) (outer : List Nat) (radius : Rat) : Array (Rat × Rat) :=
  let k := outer.length
  (outer.zip (polygonPlaces k (k % 2 == 0))).foldl
    (fun P (v, p) => P.setIfInBounds v (radius * p.1, radius * p.2)) (Array.replicate n (0, 0))

/-- The nodes next to node `v`, in order. -/
def nextNodes (g : Graph) (v : Nat) : List Nat :=
  Impl.members g.nodes.size (g.neighbours.getD v 0)

/-- Node `v` is at the barycentre of its neighbors: its place, taken as many times as it has
neighbors, is the sum of their places. -/
def IsMean (g : Graph) (P : Array (Rat × Rat)) (v : Nat) : Prop :=
  (((g.nextNodes v).length : Nat) : Rat) * (placeOf P v).1 =
      ((g.nextNodes v).map fun u => (placeOf P u).1).sum ∧
    (((g.nextNodes v).length : Nat) : Rat) * (placeOf P v).2 =
      ((g.nextNodes v).map fun u => (placeOf P u).2).sum

instance (g : Graph) (P : Array (Rat × Rat)) (v : Nat) : Decidable (g.IsMean P v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Tutte's layout: the nodes `outer` at the corners of a regular polygon of the radius `radius`,
clockwise, and each other node at the barycentre of its neighbors, exactly. It is `none` when a node
has no path to a node of `outer`. Test the drawing with `Graph.straightCrossings`: it has none when
the graph is planar and stays connected after the removal of any two nodes, and `outer` is a face.
-/
def barycentres? (g : Graph) (outer : List Nat) (radius : Rat := 2) : Option (Array (Rat × Rat)) :=
  let n := g.nodes.size
  let nb := g.neighbours
  let inner := (List.range n).filter (!outer.contains ·)
  let P := Impl.placeMeans inner.length (inner.map fun v =>
    (v, (List.range n).map fun u => if (nb.getD v 0).testBit u then 1 else 0))
    (Impl.polygonStart n outer radius)
  if ∀ v ∈ inner, g.nextNodes v ≠ [] ∧ g.IsMean P v then some P else none

/-- Each node that is not at a corner of the polygon has neighbors, and is at their barycentre. -/
theorem barycentres?_mean {g : Graph} {outer : List Nat} {radius : Rat} {P : Array (Rat × Rat)}
    (h : g.barycentres? outer radius = some P) {v : Nat} (hv : v < g.nodes.size)
    (ho : v ∉ outer) : g.nextNodes v ≠ [] ∧ g.IsMean P v := by
  unfold barycentres? at h
  dsimp only at h
  split at h
  · next h' =>
    cases h
    exact h' v (by simp [hv, ho])
  · cases h

/-! ### Making a graph biconnected -/

/-- The neighbors with the edge between `a` and `b` added. -/
def Impl.link (nb : Array Nat) (a b : Nat) : Array Nat :=
  (nb.modify a (· ||| 2 ^ b)).modify b (· ||| 2 ^ a)

/-- The nodes that paths inside `allowed` reach from the set `front`. -/
def Impl.reach (nb : Array Nat) (n allowed : Nat) : Nat → Nat → Nat → Nat
  | 0, _, seen => seen
  | fuel + 1, front, seen =>
    if front = 0 then seen
    else
      let new := without (nextTo nb n front &&& allowed) seen
      reach nb n allowed fuel new (seen ||| new)

/-- The parts of the set `allowed`, as sets, in the order of their first nodes. -/
def Impl.parts (nb : Array Nat) (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, allowed =>
    match members n allowed with
    | [] => []
    | v :: _ =>
      let part := reach nb n allowed n (2 ^ v) (2 ^ v)
      part :: parts nb n fuel (without allowed part)

/-- Edges between the first nodes of the parts, one after another. -/
def Impl.connect (nb : Array Nat) (n : Nat) : Array Nat :=
  let firsts := (parts nb n n (2 ^ n - 1)).filterMap fun s => (members n s).head?
  (firsts.zip firsts.tail).foldl (fun nb (a, b) => link nb a b) nb

/-- Edges between neighbors of the node `v` that are in different parts without it, until the rest
of the graph is connected without `v`. An edge between neighbors of a node that separates them keeps
a graph planar. -/
def Impl.joinAround (n v : Nat) (nb : Array Nat) : Array Nat :=
  let rest := without (2 ^ n - 1) (2 ^ v)
  let ends := (parts nb n n rest).filterMap fun s => (members n (s &&& nb.getD v 0)).head?
  (ends.zip ends.tail).foldl (fun nb (a, b) => link nb a b) nb

/-- The graph with edges added so that it stays connected without any one node. A planar graph
stays planar. -/
def Impl.biconnect (nb : Array Nat) (n : Nat) : Array Nat :=
  (List.range n).foldl (fun nb v => joinAround n v nb) (connect nb n)

/-! ### Faces -/

/-- The nodes of a list, as a set. -/
def Impl.toSet (l : List Nat) : Nat := l.foldl (fun s v => s ||| 2 ^ v) 0

/-- A path from the set `front` through `allowed` to a node of the set `goal`, without the node
before `front`: a shortest one. -/
def Impl.walk (nb : Array Nat) (n allowed goal : Nat) : Nat → Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, front, seen =>
    match (members n front).find? fun v => nb.getD v 0 &&& goal ≠ 0 with
    | some v => ((members n (nb.getD v 0 &&& goal)).head?).map fun w => [v, w]
    | none =>
      if front = 0 then none
      else
        let new := without (nextTo nb n front &&& allowed) seen
        (walk nb n allowed goal fuel new (seen ||| new)).bind fun path =>
          match path with
          | [] => none
          | w :: _ =>
            ((members n front).find? fun v => (nb.getD v 0).testBit w).map (· :: path)

/-- An embedding under construction. -/
structure Impl.Embedding where
  /-- The nodes that are placed. -/
  nodes : Nat
  /-- The neighbors of each node along the edges that are placed. -/
  nb : Array Nat
  /-- The faces, each as the cycle of its nodes. -/
  faces : List (List Nat)

/-- A piece of the graph that is not placed: the placed nodes that it meets, and a path between two
of them through it. -/
structure Impl.Piece where
  /-- The placed nodes that the piece meets. -/
  meets : Nat
  /-- A path through the piece from one placed node to another. -/
  path : List Nat

/-- The pieces of the graph that are not placed: the edges between placed nodes, and the parts of
the other nodes. -/
def Impl.pieces (nb : Array Nat) (n : Nat) (e : Embedding) : List Piece :=
  let chords := (members n e.nodes).flatMap fun u =>
    ((members n (without (nb.getD u 0 &&& e.nodes) (e.nb.getD u 0))).filter (u < ·)).map fun v =>
      { meets := 2 ^ u ||| 2 ^ v, path := [u, v] }
  let rest := without (2 ^ n - 1) e.nodes
  chords ++ (parts nb n n rest).filterMap fun part =>
    let meets := nextTo nb n part &&& e.nodes
    match members n meets with
    | [] => none
    | a :: _ =>
      let front := nb.getD a 0 &&& part
      (walk nb n part (without meets (2 ^ a)) n front front).map fun path =>
        { meets, path := a :: path }

/-- The face cut along the path, which starts and ends at two of its nodes: the two new faces. -/
def Impl.cutFace (face path : List Nat) : List (List Nat) :=
  match path, path.getLast? with
  | a :: _, some b =>
    let i := face.idxOf a
    let face := face.drop i ++ face.take i
    let j := face.idxOf b
    [face.take (j + 1) ++ (path.drop 1).dropLast.reverse, path ++ face.drop (j + 1)]
  | _, _ => [face]

/-- Places the pieces one path after another, first those with the fewest faces that can hold them:
`none` when a piece has no such face, and the graph is then not planar. -/
def Impl.embed (nb : Array Nat) (n : Nat) : Nat → Embedding → Option Embedding
  | 0, _ => none
  | fuel + 1, e =>
    let faces := e.faces.map fun f => (f, toSet f)
    let choices := (pieces nb n e).map fun p =>
      (p, faces.filter fun f => p.meets &&& f.2 == p.meets)
    match choices with
    | [] => some e
    | c :: cs =>
      let (p, fits) := cs.foldl (fun b c => if c.2.length < b.2.length then c else b) c
      match fits with
      | [] => none
      | (face, _) :: _ =>
        embed nb n fuel
          { nodes := e.nodes ||| toSet p.path
            nb := (p.path.zip p.path.tail).foldl (fun nb (a, b) => link nb a b) e.nb
            faces := e.faces.erase face ++ cutFace face p.path }

/-- The edges of a closed cycle of nodes, as links. -/
def Impl.linkCycle (nb : Array Nat) (c : List Nat) : Array Nat :=
  (c.zip (c.tail ++ c.take 1)).foldl (fun nb (a, b) => link nb a b) nb

/-- A cycle through the first edge of a biconnected graph with three nodes or more. -/
def Impl.firstCycle (nb : Array Nat) (n : Nat) : Option (List Nat) :=
  match members n (nb.getD 0 0) with
  | [] => none
  | b :: _ =>
    let front := without (nb.getD 0 0) (2 ^ b)
    (walk nb n (without (2 ^ n - 1) (1 ||| 2 ^ b)) (2 ^ b) n front (front ||| 1)).map (0 :: ·)

/-- The faces of an embedding in the plane of the graph with the neighbors `nb`, made biconnected,
and its neighbors then. With `outer`, the embedding is inside the cycle `outer`, whose edges are
added, and the face outside is not in the list. -/
def Impl.embedding? (nb : Array Nat) (n : Nat) (outer : List Nat) :
    Option (List (List Nat) × Array Nat) := do
  let nb := biconnect (if outer.isEmpty then nb else linkCycle nb outer) n
  let cycle ← if outer.isEmpty then firstCycle nb n else some outer
  let steps := (nb.toList.map fun s => (members n s).length).sum + 1
  let e ← embed nb n steps
    { nodes := toSet cycle, nb := linkCycle (Array.replicate n 0) cycle
      faces := if outer.isEmpty then [cycle, cycle] else [cycle] }
  return (e.faces, nb)

/-- The faces of an embedding of the graph in the plane, each as the cycle of its nodes, or `none`
when the graph is not planar. A graph that a single node separates gets helping edges first, and
the faces are those of the graph with them. A graph with fewer than three nodes has no faces here.
-/
def faces? (g : Graph) : Option (List (List Nat)) :=
  if g.nodes.size < 3 then some []
  else (Impl.embedding? g.neighbours g.nodes.size []).map (·.1)

/-! ### The means of the faces -/

/-- The weights of the means: 1 for each edge, and for two corners of a face with `k > 3` corners
`1 / k`, which is the weight of a node in the middle of the face that is eliminated. -/
def Impl.faceWeights (nb : Array Nat) (n : Nat) (faces : List (List Nat)) (v : Nat) : List Rat :=
  let sets := (faces.filter fun f => decide (3 < f.length) && f.contains v).map fun f =>
    (toSet f, (1 : Rat) / (f.length : Nat))
  (List.range n).map fun u =>
    if u = v then 0
    else sets.foldl (fun w (s, k) => if s.testBit u then w + k else w)
      (if (nb.getD v 0).testBit u then 1 else 0)

/-- The places for the outer face `outer` and the faces inside it. -/
def Impl.placesInside (nb : Array Nat) (n : Nat) (outer : List Nat) (faces : List (List Nat))
    (radius : Rat) : Array (Rat × Rat) :=
  let inner := (List.range n).filter (!outer.contains ·)
  placeMeans inner.length (inner.map fun v => (v, faceWeights nb n faces v))
    (polygonStart n outer radius)

/-- A number rounded to a multiple of `2 ^ -grid`. -/
def Impl.toGrid (grid : Nat) (x : Rat) : Rat :=
  (x * (2 ^ grid : Nat) + 1 / 2).floor / (2 ^ grid : Nat)

/-! ### Room for the nodes -/

/-- The square of the distance from `p` to the segment from `a` to `b`, rounded down. -/
def Impl.segDist2 (a b p : Int × Int) : Int :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let (px, py) := (p.1 - a.1, p.2 - a.2)
  let l := dx * dx + dy * dy
  let t := px * dx + py * dy
  if t ≤ 0 then px * px + py * py
  else if l ≤ t then (p.1 - b.1) * (p.1 - b.1) + (p.2 - b.2) * (p.2 - b.2)
  else let c := dx * py - dy * px; c * c / l

/-- The square of the room of a node at `p`: of the least distance from `p` to the other nodes
`nodes` and to the segments `far`, and from the lines to its neighbors `near` to the nodes that are
not at their ends. It is 0 when such a line crosses a segment of `far`. The nodes have their
numbers, and `near` and `far` their ends. -/
def Impl.room (nodes : List (Nat × Int × Int)) (near : List (Nat × Int × Int))
    (far : List ((Int × Int) × (Int × Int))) (p : Int × Int) : Int :=
  let side (a b c : Int × Int) : Int :=
    ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)).sign
  let cross := near.any fun (_, q) => far.any fun (a, b) =>
    side p q a * side p q b < 0 && side a b p * side a b q < 0
  if cross then 0
  else
    let r := nodes.foldl (fun r (_, q) => min r (segDist2 q q p)) (2 ^ 80)
    let r := far.foldl (fun r (a, b) => min r (segDist2 a b p)) r
    near.foldl (fun r (i, q) =>
      nodes.foldl (fun r (j, u) => if i = j then r else min r (segDist2 p q u)) r) r

/-- The places with the node `v` moved by `step` in the one of eight directions that gives it the
most room, when its room is less than `enough` and becomes greater. -/
def Impl.moveNode (n : Nat) (segs : List (Nat × Nat)) (enough step : Int) (P : Array (Int × Int))
    (v : Nat) : Array (Int × Int) :=
  let at' (i : Nat) := P.getD i (0, 0)
  let p := at' v
  let nodes := ((List.range n).filter (· != v)).map fun i => (i, at' i)
  let near := segs.filterMap fun (a, b) =>
    if a = v then some (b, at' b) else if b = v then some (a, at' a) else none
  let far := segs.filterMap fun (a, b) => if a = v ∨ b = v then none else some (at' a, at' b)
  let r := room nodes near far p
  if enough ≤ r then P
  else
    let best := [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, 1), (-1, -1), (1, -1)].foldl
      (fun (best : Int × (Int × Int)) d =>
        let q := (p.1 + step * d.1, p.2 + step * d.2)
        let r := room nodes near far q
        if best.1 < r then (r, q) else best) (r, p)
    P.setIfInBounds v best.2

/-- The places with the nodes that are not in `outer` moved apart (see the module docstring). A
drawing that has a crossing on the grid of the moves stays as it is. -/
def Impl.spaced (g : Graph) (outer : List Nat) (clearance : Rat) (P : Array (Rat × Rat)) :
    Array (Rat × Rat) :=
  let unit : Nat := 2 ^ 16
  let num (x : Rat) : Int := (x * unit + 1 / 2).floor
  let back (Q : Array (Int × Int)) : Array (Rat × Rat) := Q.map fun p => (p.1 / unit, p.2 / unit)
  let Q := P.map fun p => (num p.1, num p.2)
  if clearance ≤ 0 ∨ g.straightCrossings (back Q) ≠ [] then P
  else
    let n := g.nodes.size
    let inner := (List.range n).filter (!outer.contains ·)
    let segs := g.segments
    let steps := (List.replicate 10 [unit / 4, unit / 8, unit / 16, unit / 32]).flatten
    back (steps.foldl (fun Q (s : Nat) =>
      inner.foldl (moveNode n segs (num clearance * num clearance) s) Q) Q)

/-! ### The layout -/

/-- The first of the places, rounded to finer and finer grids and at last not rounded, that has no
crossing. -/
def Impl.firstClear (g : Graph) (P : Array (Rat × Rat)) : Option (Array (Rat × Rat)) :=
  ([8, 12, 16, 24, 32].map (fun k =>
    (P.toList.map fun p => (toGrid k p.1, toGrid k p.2)).toArray) ++ [P]).find?
    fun Q => Q.size = g.nodes.size ∧ g.straightCrossings Q = []

/-- The places of a straight drawing without a crossing, or `none` when the layout finds none, as
for each graph that is not planar (see the module docstring).

* `outer`: the nodes at the corners of the outer polygon, clockwise; all other nodes are inside.
  Without it, the outer polygon is the longest face of the embedding found, or the next one that
  gives a drawing. Three nodes at least; a graph with no drawing inside this polygon gives `none`.
* `radius`: the radius of the polygon; for 0, the root of the number of nodes, rounded down.
* `clearance`: the room that a node gets when there is some: its distance from the other nodes and
  edges. For 0 the nodes stay at their means. -/
def planarPlaces? (g : Graph) (outer : List Nat := []) (radius : Rat := 0)
    (clearance : Rat := 3 / 4) : Option (Array (Rat × Rat)) :=
  let n := g.nodes.size
  let radius : Rat := if radius = 0 then (Nat.sqrt n : Nat) else radius
  if n < 3 then
    if outer.isEmpty then
      Impl.firstClear g ((List.range n).map fun i => (((i : Nat) : Rat) * radius, 0)).toArray
    else none
  else if !outer.isEmpty && (outer.length < 3 || !outer.all (· < n) || !decide outer.Nodup) then
    none
  else
    match Impl.embedding? g.neighbours n outer with
    | none => none
    | some (faces, nb) =>
      if outer.isEmpty then
        -- the longest faces first
        let faces := (List.range (n + 1)).reverse.flatMap fun k => faces.filter (·.length == k)
        faces.findSome? fun f =>
          Impl.firstClear g (Impl.spaced g f clearance
            (Impl.placesInside nb n f (faces.erase f) radius))
      else
        Impl.firstClear g
          (Impl.spaced g outer clearance (Impl.placesInside nb n outer faces radius))

private theorem Impl.firstClear_spec {g : Graph} {P Q : Array (Rat × Rat)}
    (h : firstClear g P = some Q) : Q.size = g.nodes.size ∧ g.straightCrossings Q = [] := by
  simpa using List.find?_some h

private theorem Impl.planarPlaces?_spec {g : Graph} {outer : List Nat} {radius clearance : Rat}
    {P : Array (Rat × Rat)} (h : g.planarPlaces? outer radius clearance = some P) :
    P.size = g.nodes.size ∧ g.straightCrossings P = [] := by
  unfold planarPlaces? at h
  dsimp only at h
  split at h
  · split at h
    · exact firstClear_spec h
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · obtain ⟨f, -, hf⟩ := List.exists_of_findSome?_eq_some h
          exact firstClear_spec hf
        · exact firstClear_spec h

/-- A planar layout has no crossing. -/
theorem noCrossing_planarPlaces? {g : Graph} {outer : List Nat} {radius clearance : Rat}
    {P : Array (Rat × Rat)} (h : g.planarPlaces? outer radius clearance = some P) : g.NoCrossing P :=
  (straightCrossings_eq_nil_iff g P).1 (Impl.planarPlaces?_spec h).2

/-- A planar layout has one place for each node. -/
theorem size_planarPlaces? {g : Graph} {outer : List Nat} {radius clearance : Rat}
    {P : Array (Rat × Rat)} (h : g.planarPlaces? outer radius clearance = some P) :
    P.size = g.nodes.size := (Impl.planarPlaces?_spec h).1

end PILean.Graph
