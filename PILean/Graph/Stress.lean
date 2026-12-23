/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Straight

/-!
# Stress layout: distances on the page near the distances in the graph

`Graph.stressPlaces` puts the nodes of any graph so that the distance of two nodes on the page is
near the number of edges of a shortest path between them. An edge then has a length near 1. It
makes the stress

`Σ (|pᵢ - pⱼ| - dᵢⱼ)² / dᵢⱼ²` over the pairs of nodes

small by majorization, one node after another: each node goes to the weighted mean of the places
that the others want for it.

* **Start.** The two main directions of classical scaling of the distances, and the nodes on a
  circle in their order. The result with the smaller stress is taken, the first when they are
  equal.
* **Graphs in parts.** Two nodes without a path between them count as one step further apart than
  the greatest distance in the graph, so the parts stand side by side.
* **Room for the nodes.** The least stress can put a node on an edge that is not its own, or so near
  to it that the drawing shows two other edges. So a node that is nearer than `clearance` to another
  node, or to an edge that is not its own, is at last moved in small steps while this gives it more
  room and its edges cross no more edges than before. In a crowded drawing some nodes stay nearer:
  `Graph.nearEdges` lists them.
* **Direction of edges.** It has no part in the layout. Self-loops and parallel edges have none
  either.

The arithmetic is of whole numbers with a fixed rounding, and nothing is random. So the places are
the same on every machine, and the kernel can compute them for a small graph. The places are
multiples of `2 ^ -grid`.

A figure with a linked theorem has the places written as data (`#eval g.stressPlaces` gives them):
the check of its standing reduces the value of the picture step by step, and would compute the
layout again at each step.

What is proved is the number of the places and their grid. That the drawing is a good one is tested
and not stated; it can have crossings (`Graph.straightCrossings`), also when the graph has a drawing
without one (`PILean.Graph.Planar`).

The work is of the order `n³` for the distances and `n²` for each round, for `n` nodes.

## Main definitions

* `Graph.distances`: the distances in the graph.
* `Graph.stressPlaces`: the layout.
* `Graph.stressOf`: the stress of given places, to compare layouts.

## Main results

* `Graph.size_stressPlaces`: one place for each node.
* `Graph.stressPlaces_grid`: every place is on the grid.

## References

* Gansner, Koren, North, *Graph drawing by stress majorization*, Graph Drawing (2004).
* Brandes, Pich, *An experimental study on distance-based graph drawing*, Graph Drawing (2008).
-/

namespace PILean.Graph

/-! ### Distances -/

/-- The nodes at each distance from the set `front`, as sets, without the nodes `seen`. -/
def Impl.levels (nb : Array Nat) (n : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, front, seen =>
    if front = 0 then []
    else front :: levels nb n fuel (without (nextTo nb n front) seen) (seen ||| nextTo nb n front)

/-- The distances from the node `s`: entry `j` is the number of edges of a shortest path to `j`, and
0 for `s` and for a node that no path reaches. -/
def Impl.distancesFrom (nb : Array Nat) (n s : Nat) : Array Nat :=
  let ls := (levels nb n (n + 1) (2 ^ s) (2 ^ s)).zipIdx
  ((List.range n).map fun j => ((ls.find? fun l => l.1.testBit j).map (·.2)).getD 0).toArray

/-- The distances in the graph: entry `i`, `j` is the number of edges of a shortest path, whatever
their directions, and 0 when there is none. -/
def distances (g : Graph) : Array (Array Nat) :=
  let nb := g.neighbours
  ((List.range g.nodes.size).map (Impl.distancesFrom nb g.nodes.size)).toArray

/-- The distances with one more than the greatest for two nodes without a path. -/
def Impl.fullDistances (g : Graph) : Array (Array Nat) :=
  let ds := g.distances
  let far := 1 + ds.toList.foldl (fun m row => row.toList.foldl max m) 0
  (ds.toList.zipIdx.map fun (row, i) =>
    (row.toList.zipIdx.map fun (d, j) => if d = 0 ∧ i ≠ j then far else d).toArray).toArray

/-! ### Places in whole numbers -/

/-- The fraction bits of the numbers of the layout: a length of 1 is `2 ^ Impl.bits`. -/
def Impl.bits : Nat := 20

/-- A place in whole numbers, in units of `2 ^ -Impl.bits`. -/
abbrev Impl.IPoint := Int × Int

/-- The weight of a pair of nodes at the distance `d`: `2 ^ 24 / d²`. -/
def Impl.weight (d : Nat) : Int := (2 ^ 24 / (d * d) : Nat)

/-- The distance of two places, rounded down. -/
def Impl.length (v : IPoint) : Nat := Nat.sqrt (v.1 * v.1 + v.2 * v.2).toNat

/-- The stress of places, in units of its own. -/
def Impl.stress (ds : Array (Array Nat)) (ps : Array IPoint) : Nat :=
  (List.range ps.size).foldl (fun s i =>
    let p := ps.getD i (0, 0)
    let row := ds.getD i #[]
    (List.range i).foldl (fun s j =>
      let q := ps.getD j (0, 0)
      let d := row.getD j 1
      let e : Int := (length (p.1 - q.1, p.2 - q.2) : Int) - (d * 2 ^ bits : Nat)
      s + (weight d * (e * e)).toNat) s) 0

/-- The direction in which node `i` goes from node `j` when both are at one place. -/
def Impl.apart (i j : Nat) : IPoint :=
  let v : IPoint := (1 + (3 * (i + j)) % 7, 1 + (5 * (i + j)) % 11)
  if i < j then v else (-v.1, -v.2)

/-- The place that the others want for node `i`: the mean, with the weights, of the points at the
right distance from each other node in the direction of `i`. -/
def Impl.wanted (row : Array Nat) (ps : Array IPoint) (i : Nat) : IPoint :=
  let p := ps.getD i (0, 0)
  let (sx, sy, sw) := (List.range ps.size).foldl (fun (sx, sy, sw) j =>
    if j = i then (sx, sy, sw)
    else
      let q := ps.getD j (0, 0)
      let v : IPoint := (p.1 - q.1, p.2 - q.2)
      let v := if v = (0, 0) then apart i j else v
      -- the direction is taken in more bits, so that near places have one too
      let v : IPoint := (v.1 * 2 ^ 10, v.2 * 2 ^ 10)
      let d := row.getD j 1
      let w := weight d
      let l : Int := max 1 (length v)
      let r : Int := (d * 2 ^ bits : Nat)
      (sx + w * (q.1 + r * v.1 / l), sy + w * (q.2 + r * v.2 / l), sw + w))
    ((0, 0, 0) : Int × Int × Int)
  if sw = 0 then p else (sx / sw, sy / sw)

/-- At most `rounds` rounds of majorization. It stops when no node moves by more than a thousandth
of the length of an edge. -/
def Impl.majorize (ds : Array (Array Nat)) : Nat → Array IPoint → Array IPoint
  | 0, ps => ps
  | rounds + 1, ps =>
    let (ps, moved) := (List.range ps.size).foldl (fun (ps, moved) i =>
      let p := ps.getD i (0, 0)
      let q := wanted (ds.getD i #[]) ps i
      (ps.setIfInBounds i q,
        moved || decide (2 ^ 10 < (p.1 - q.1).natAbs) || decide (2 ^ 10 < (p.2 - q.2).natAbs)))
      (ps, false)
    if moved then majorize ds rounds ps else ps

/-! ### The starts -/

/-- The product of two rows. -/
def Impl.dot (u v : List Int) : Int := (u.zip v).foldl (fun s p => s + p.1 * p.2) 0

/-- A direction scaled to entries of at most 20 bits. -/
def Impl.shrink (v : List Int) : List Int :=
  let m := v.foldl (fun m x => max m x.natAbs) 0
  if m = 0 then v else v.map fun x => x * 2 ^ 20 / (m : Int)

/-- The direction `v` made orthogonal to the direction `u`. -/
def Impl.orthogonal (u v : List Int) : List Int :=
  let uu := dot u u
  if uu = 0 then v
  else
    let uv := dot u v
    (u.zip v).map fun p => p.2 - uv * p.1 / uu

/-- The main direction of the symmetric matrix `B` orthogonal to `u`, by powers of the matrix. -/
def Impl.mainDirection (B : List (List Int)) (u : List Int) : Nat → List Int → List Int
  | 0, v => v
  | k + 1, v => mainDirection B u k (shrink (orthogonal u (B.map (dot · v))))

/-- The places of classical scaling: the two main directions of the matrix of the centered squares
of the distances, each with the length that its share asks for. -/
def Impl.scalingStart (ds : Array (Array Nat)) : Array IPoint :=
  let n := ds.size
  let sq : List (List Int) := ds.toList.map fun row => row.toList.map fun d => ((d * d : Nat) : Int)
  let sums := sq.map fun row => row.foldl (· + ·) 0
  let total := sums.foldl (· + ·) 0
  -- `2 n²` times the matrix of the products of the places
  let B := (sq.zip sums).map fun (row, r) => (row.zip sums).map fun (d, c) =>
    n * r + n * c - total - n * n * d
  let seed (a b : Nat) : List Int :=
    (List.range n).map fun i => ((i * i * a + b * i + 1) % 101 : Nat) - 50
  let u := mainDirection B [] 40 (seed 7 3)
  let v := mainDirection B u 40 (orthogonal u (seed 11 5))
  let axis (v : List Int) : List Int :=
    let vv := dot v v
    if vv = 0 then v.map fun _ => 0
    else
      let vBv := dot v (B.map (dot · v))
      -- the length of the direction, `√(vBv / (2 n² vv))`, in units of the layout
      let l : Int := Nat.sqrt ((vBv.toNat * 2 ^ (2 * bits)) / (2 * n * n * vv.toNat))
      let norm : Int := max 1 (Nat.sqrt vv.toNat)
      v.map fun x => x * l / norm
  ((axis u).zip (axis v)).toArray

/-- The nodes on a circle in their order, the length of an edge apart. -/
def Impl.circleStart (n : Nat) : Array IPoint :=
  let r : Rat := (max n 3 : Nat) * 7 / 44 * (2 ^ bits : Nat)
  ((polygonPlaces n).map fun p => ((r * p.1).floor, (r * p.2).floor)).toArray

/-! ### The layout -/

/-- The multiple of `2 ^ -grid` near a number of the layout, as its number. -/
def Impl.snap (grid : Nat) (x : Int) : Int := (x * 2 ^ (grid + 1) + 2 ^ bits) / 2 ^ (bits + 1)

/-- The number of the segments of `far` that the lines from `p` to the points `near` cross. -/
def Impl.crossed (near : List (Nat × Int × Int)) (far : List ((Int × Int) × (Int × Int)))
    (p : Int × Int) : Nat :=
  let side (a b c : Int × Int) : Int :=
    ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)).sign
  near.foldl (fun n (_, q) => n + far.countP fun (a, b) =>
    side p q a * side p q b < 0 && side a b p * side a b q < 0) 0

/-- The places with the node `v` moved by `step` in the one of eight directions that gives it the
most room, when the square of its room is less than `enough` and becomes greater, and its edges
cross no more edges than before. -/
def Impl.moveApart (n : Nat) (segs : List (Nat × Nat)) (enough step : Int) (P : Array IPoint)
    (v : Nat) : Array IPoint :=
  let at' (i : Nat) := P.getD i (0, 0)
  let p := at' v
  let nodes := ((List.range n).filter (· != v)).map fun i => (i, at' i)
  let near := segs.filterMap fun (a, b) =>
    if a = v then some (b, at' b) else if b = v then some (a, at' a) else none
  let far := segs.filterMap fun (a, b) => if a = v ∨ b = v then none else some (at' a, at' b)
  let r := openRoom nodes near far p
  if enough ≤ r then P
  else
    let before := crossed near far p
    let best := [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, 1), (-1, -1), (1, -1)].foldl
      (fun (best : Int × IPoint) d =>
        let q := (p.1 + step * d.1, p.2 + step * d.2)
        let r := openRoom nodes near far q
        if best.1 < r ∧ crossed near far q ≤ before then (r, q) else best) (r, p)
    P.setIfInBounds v best.2

/-- The places, in units of `2 ^ -grid`, with the nodes that are too near moved apart (see the
module docstring). -/
def Impl.apartFrom (g : Graph) (clearance : Rat) (grid : Nat) (P : Array IPoint) : Array IPoint :=
  if clearance ≤ 0 then P
  else
    let n := g.nodes.size
    let segs := g.segments
    let enough : Int := (clearance * clearance * (2 ^ grid * 2 ^ grid : Nat)).ceil
    let steps := (List.replicate 10 [8, 16, 32]).flatten.map fun k => max 1 (2 ^ grid / k)
    steps.foldl (fun P (s : Nat) =>
      (List.range n).foldl (moveApart n segs enough s) P) P

/-- The places of the stress layout (see the module docstring): place `i` is of node `i`. The mean
of the places is near the origin, an edge has a length near 1, and `y` is up. At most `rounds`
rounds are done for each start. The places are multiples of `2 ^ -grid`. A node gets the room
`clearance` to the other nodes and to the edges that are not its own when small moves give it; for 0
the places are those of the least stress found. -/
def stressPlaces (g : Graph) (rounds : Nat := 200) (grid : Nat := 8) (clearance : Rat := 1 / 4) :
    Array (Rat × Rat) :=
  let n := g.nodes.size
  let ds := Impl.fullDistances g
  let a := Impl.majorize ds rounds (Impl.scalingStart ds)
  let b := Impl.majorize ds rounds (Impl.circleStart n)
  let ps := if Impl.stress ds b < Impl.stress ds a then b else a
  let sum := ps.toList.foldl (fun (s : Impl.IPoint) p => (s.1 + p.1, s.2 + p.2)) (0, 0)
  let c : Impl.IPoint := (sum.1 / max 1 (n : Int), sum.2 / max 1 (n : Int))
  let qs := Impl.apartFrom g clearance grid
    (ps.map fun p => (Impl.snap grid (p.1 - c.1), Impl.snap grid (p.2 - c.2)))
  ((List.range n).map fun i =>
    let p := qs.getD i (0, 0)
    ((p.1 / (2 ^ grid : Nat) : Rat), (p.2 / (2 ^ grid : Nat) : Rat))).toArray

/-- The stress of a drawing of the graph with node `i` at `P[i]`: the sum over the pairs of nodes of
`(|pᵢ - pⱼ| - dᵢⱼ)² / dᵢⱼ²`, in floating point. -/
def stressOf (g : Graph) (P : Array (Rat × Rat)) : Float :=
  let ds := Impl.fullDistances g
  let toFloat (q : Rat) : Float := Float.ofInt q.num / q.den.toFloat
  (List.range g.nodes.size).foldl (fun s i => (List.range i).foldl (fun s j =>
    let p := placeOf P i
    let q := placeOf P j
    let d := ((ds.getD i #[]).getD j 1).toFloat
    let e := (toFloat (p.1 - q.1) ^ 2 + toFloat (p.2 - q.2) ^ 2).sqrt - d
    s + e * e / (d * d)) s) 0

/-- The layout has one place for each node. -/
@[simp] theorem size_stressPlaces (g : Graph) (rounds grid : Nat) (clearance : Rat) :
    (g.stressPlaces rounds grid clearance).size = g.nodes.size := by
  simp [stressPlaces]

/-- The places are on the grid: their coordinates are whole multiples of `2 ^ -grid`. -/
theorem stressPlaces_grid (g : Graph) (rounds grid : Nat) (clearance : Rat) :
    ∀ p ∈ g.stressPlaces rounds grid clearance,
      ∃ x y : Int, p = ((x / (2 ^ grid : Nat) : Rat), (y / (2 ^ grid : Nat) : Rat)) := by
  intro p hp
  simp only [stressPlaces, List.mem_toArray, List.mem_map] at hp
  obtain ⟨i, -, rfl⟩ := hp
  exact ⟨_, _, rfl⟩

end PILean.Graph
