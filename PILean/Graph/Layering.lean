/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Simplex
import PILean.Sort

/-!
# Cycle removal and layer assignment

The first two phases of the layered layout (Sugiyama, Tagawa and Toda, and Gansner et al.):

* **Cycle removal** (`elsPositions`): the greedy heuristic of Eades, Lin and Smyth for a small
  feedback arc set. It orders the nodes so that few edges point backwards. An edge that points
  backwards is reversed (for layout only). The work is `O(V + E)`, plus one `O(V)` scan for each
  time that no node is a source or sink. Thus the work is at most `O(V² + E)`. The loop runs at most
  `3 V + 2` times.
* **Layer assignment** (`assignLayers`): these steps give the layers.

  1. Network simplex (`PILean.Graph.Simplex`, Gansner et al.) finds the layers that minimize the
     total span of the edges. It starts from the longest-path layering.
  2. `balanceLayers` does two passes. They move nodes between the layers that their neighbors leave
     free, to even out the layers without lengthening any edge.
  3. `fixLayers` relaxes the edges once more.

  The work is `O(E log V)` for the start of the simplex, and `O(V + E)` per exchange at worst (at
  most `8 V + 50` exchanges). Each balancing pass costs `O(V (log V + L) + E)`.

The edges are first oriented by the order of the nodes (`orient`). A pair `(u, v)` stays when `u`
comes before `v`, else it is turned. Then the edges are sorted by the order of their source
(`acyclicEdges`). Relaxation of the edges in that order (`fixLayers`) gives every edge
`layer src < layer dst`, whatever layers it starts from. Thus the final relaxation makes the
layering valid whatever the simplex returned. `PILean.Graph.Proofs` proves this for the function
that the layout calls.

## References

* Eades, Lin, Smyth, *A fast and effective heuristic for the feedback arc set problem*,
  Information Processing Letters 47 (1993).
* Gansner, Koutsofios, North, Vo, *A technique for drawing directed graphs*, IEEE Transactions
  on Software Engineering 19 (1993).
* Sugiyama, Tagawa, Toda, *Methods for visual understanding of hierarchical system structures*,
  IEEE Transactions on Systems, Man, and Cybernetics 11 (1981).
-/

namespace PILean.Graph

/-- The position of every node in the order of the Eades–Lin–Smyth heuristic for the edges `edges`.
The edges are pairs of node numbers below `n`. Loops and out-of-range pairs are ignored. The order
follows these rules:

* Sinks go to the end, and sources to the front.
* When neither exists, the node with the largest out-degree minus in-degree goes to the front.
* Ties go to the smaller node number, so the result is deterministic.

The result is a permutation of `0, …, n - 1`. -/
def elsPositions (n : Nat) (edges : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut outAdj : Array (Array Nat) := Array.replicate n #[]
  let mut inAdj : Array (Array Nat) := Array.replicate n #[]
  for (u, v) in edges do
    if u < n && v < n && u != v then
      outAdj := outAdj.modify u (·.push v)
      inAdj := inAdj.modify v (·.push u)
  let mut outDeg := outAdj.map (·.size)
  let mut inDeg := inAdj.map (·.size)
  let mut removed : Array Bool := Array.replicate n false
  let mut work : Array Nat :=
    (Array.range n).filter fun v => outDeg.getD v 0 == 0 || inDeg.getD v 0 == 0
  let mut front : Array Nat := #[]
  let mut back : Array Nat := #[]
  let mut left := n
  for _ in [0:3 * n + 2] do
    if left == 0 then break
    let mut pick : Option Nat := none
    let mut toFront := true
    match work.back? with
    | some w =>
      work := work.pop
      if !removed.getD w true then
        pick := some w
        toFront := outDeg.getD w 0 != 0
    | none =>
      let mut best : Option (Nat × Int) := none
      for v in [0:n] do
        if !removed.getD v true then
          let d : Int := (outDeg.getD v 0 : Int) - (inDeg.getD v 0 : Int)
          match best with
          | some (_, bd) => if d > bd then best := some (v, d)
          | none => best := some (v, d)
      pick := best.map (·.1)
    if let some w := pick then
      if toFront then front := front.push w else back := back.push w
      removed := removed.setIfInBounds w true
      left := left - 1
      for x in outAdj.getD w #[] do
        if !removed.getD x true then
          inDeg := inDeg.modify x (· - 1)
          if inDeg.getD x 0 == 0 then work := work.push x
      for x in inAdj.getD w #[] do
        if !removed.getD x true then
          outDeg := outDeg.modify x (· - 1)
          if outDeg.getD x 0 == 0 then work := work.push x
  let rest := (Array.range n).filter fun v => !removed.getD v true
  let seq := front ++ rest ++ back.reverse
  let mut pos : Array Nat := Array.replicate n 0
  for i in [0:seq.size] do
    pos := pos.setIfInBounds (seq.getD i 0) i
  return pos

/-- True if `a` comes before `b`: its position is smaller, or equal with the smaller node number.
This is a strict total order on the nodes whatever `pos` is. -/
def before (pos : Array Nat) (a b : Nat) : Bool :=
  pos.getD a 0 < pos.getD b 0 || (pos.getD a 0 == pos.getD b 0 && a < b)

/-- The edge that points from the node that comes first to the other. -/
def orient (pos : Array Nat) (e : Nat × Nat) : Nat × Nat :=
  if before pos e.1 e.2 then e else (e.2, e.1)

/-- The acyclic edges of `edges`: loops dropped, and the others oriented by `orient`. They are
sorted by the order of their source (the order in which `fixLayers` must relax them). -/
def acyclicEdges (pos : Array Nat) (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  ((edges.filter fun e => e.1 != e.2).map (orient pos)).mergeSort
    fun a b => !before pos b.1 a.1

/-- One relaxation: the target of the edge is at least one layer below its source. -/
def relax (layer : Array Nat) (e : Nat × Nat) : Array Nat :=
  let below := layer.getD e.1 0 + 1
  layer.modify e.2 fun l => max l below

/-- Relaxes the edges in order, from `layer` on. Run on `acyclicEdges`, the result puts
every edge's target below its source, and each node is moved down no further than that
requires. -/
def fixLayers (edges : List (Nat × Nat)) (layer : Array Nat) : Array Nat :=
  edges.foldl relax layer

/-- Balancing: `rounds` passes over the nodes, alternately from the top layer down and from the
bottom up. Each node moves within the layers that its neighbors leave free (below all its
predecessors, above all its successors). It moves to these layers:

* to the lowest one when it has more out-edges than in-edges
* to the highest when it has more in-edges
* otherwise to the freest layer (fewest nodes, the current one on ties).

Edges stay pointing downwards, and the total of the edges' spans never grows. The work is
`O(rounds × (V log V + E + V L))` for `L` layers. -/
def balanceLayers (n : Nat) (es : List (Nat × Nat)) (layer : Array Nat) (rounds : Nat) :
    Array Nat := Id.run do
  let mut outAdj : Array (Array Nat) := Array.replicate n #[]
  let mut inAdj : Array (Array Nat) := Array.replicate n #[]
  for (u, v) in es do
    if u < n && v < n then
      outAdj := outAdj.modify u (·.push v)
      inAdj := inAdj.modify v (·.push u)
  let top := layer.foldl max 0
  let mut l := layer
  let mut cnt : Array Nat := Array.replicate (top + 1) 0
  for v in [0:n] do cnt := cnt.modify (l.getD v 0) (· + 1)
  for r in [0:rounds] do
    let order := (Array.range n).sortStable fun a b =>
      let la := l.getD a 0
      let lb := l.getD b 0
      if r % 2 == 0 then la < lb || (la == lb && a < b) else la > lb || (la == lb && a < b)
    for u in order do
      let outs := outAdj.getD u #[]
      let ins := inAdj.getD u #[]
      let lo := ins.foldl (fun a v => max a (l.getD v 0 + 1)) 0
      let hi := outs.foldl (fun a v => min a (l.getD v 0 - 1)) top
      let cur := l.getD u 0
      if lo ≤ cur && cur ≤ hi then
        let mut target := cur
        if outs.size > ins.size then target := hi
        else if ins.size > outs.size then target := lo
        else
          for t in [lo:hi + 1] do
            if cnt.getD t 0 < cnt.getD target 0 then target := t
        if target != cur then
          l := l.setIfInBounds u target
          cnt := (cnt.modify cur (· - 1)).modify target (· + 1)
  return l

/-- Pulls the nodes of each group together across the layers (without the size guard of
`compactGroups`). This takes `rounds` passes. In each pass, every node with a group (`group v`,
`none` for none) moves within the layers that its neighbors leave free. These are the layers below
all its predecessors and above all its successors. The node moves as near as it can to the median
layer of its group. A cluster then spans fewer layers, as Gansner et al. rank a cluster's nodes
together. Edges stay pointing downwards. A result of the wrong size is replaced by `layer`, which
never occurs. The work is `O(rounds × (V log V + E))`. -/
def compactGroupsRaw (n : Nat) (es : List (Nat × Nat)) (group : Array (Option Nat))
    (layer : Array Nat) (rounds : Nat) : Array Nat := Id.run do
  if group.all (·.isNone) then return layer
  let mut outAdj : Array (Array Nat) := Array.replicate n #[]
  let mut inAdj : Array (Array Nat) := Array.replicate n #[]
  for (u, v) in es do
    if u < n && v < n then
      outAdj := outAdj.modify u (·.push v)
      inAdj := inAdj.modify v (·.push u)
  let k := group.foldl (fun m g => match g with | some c => max m (c + 1) | none => m) 0
  let mut members : Array (Array Nat) := Array.replicate k #[]
  for v in [0:n] do
    if let some c := group.getD v none then members := members.modify c (·.push v)
  let top := layer.foldl max 0
  let mut l := layer
  for _ in [0:rounds] do
    for c in [0:k] do
      let ms := members.getD c #[]
      let ls := (ms.map (l.getD · 0)).sortStable (· < ·)
      let med := ls.getD (ls.size / 2) 0
      for u in ms do
        let lo := (inAdj.getD u #[]).foldl (fun a v => max a (l.getD v 0 + 1)) 0
        let hi := (outAdj.getD u #[]).foldl (fun a v => min a (l.getD v 0 - 1)) top
        let cur := l.getD u 0
        if lo ≤ cur && cur ≤ hi then
          let target := max lo (min hi med)
          if target != cur then l := l.setIfInBounds u target
  return l

/-- `compactGroupsRaw` with its size guard (see there). -/
def compactGroups (n : Nat) (es : List (Nat × Nat)) (group : Array (Option Nat))
    (layer : Array Nat) (rounds : Nat) : Array Nat :=
  let r := compactGroupsRaw n es group layer rounds
  if r.size = layer.size then r else layer

/-- The layers that network simplex and balancing give, before the final repair of `assignLayers`.
These steps give them:

1. Network simplex (`simplexLayers`) finds the layers of `acyclicEdges` of least total span, from
   the longest-path layers (within the work `work`).
2. The layers are balanced (`balanceLayers`).
3. Each group's nodes are pulled together (`compactGroups`, with `group` as there).

A result of the wrong size is replaced by the previous one, which never occurs. It is not proved
that every acyclic edge points to a larger layer here. The tests check it on their graphs
(`fixLayers` leaves these layers unchanged). -/
def layersBeforeRepair (pos : Array Nat) (n : Nat) (edges : List (Nat × Nat))
    (work : Nat := 100000000) (group : Array (Option Nat) := #[]) : Array Nat :=
  let es := acyclicEdges pos edges
  let start := fixLayers es (Array.replicate n 0)
  let l0 := (let s := simplexLayers n es start work; if s.size = n then s else start)
  let l1 := compactGroups n es group (balanceLayers n es l0 2) 4
  if l1.size = n then l1 else l0

/-- The layer of each of the `n` nodes for the edges `edges` (pairs of node numbers below `n`) and
the node order `pos`. It is `layersBeforeRepair`, relaxed once more with `fixLayers`. By proof, the
final relaxation makes every acyclic edge point to a larger layer (`PILean.Graph.assignLayers_lt`).
On the layers that simplex and balancing produce, the relaxation is expected to change nothing. The
tests check this, but do not prove it. -/
def assignLayers (pos : Array Nat) (n : Nat) (edges : List (Nat × Nat))
    (work : Nat := 100000000) (group : Array (Option Nat) := #[]) : Array Nat :=
  fixLayers (acyclicEdges pos edges) (layersBeforeRepair pos n edges work group)

end PILean.Graph
