/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Model

/-!
# Straight drawings of graphs: exact places and crossings

A straight drawing of a graph puts each node at a rational point and draws each edge as the segment
between its two places. This module tests in exact arithmetic if such a drawing has a crossing. The
layouts `Graph.stressPlaces` (`PILean.Graph.Stress`) and `Graph.planarPlaces?`
(`PILean.Graph.Planar`) give the places; an author can write them too.

The places are an array of points, `y` up. A node without a point is at the origin
(`Graph.placeOf`), as in `Diagram.Layout.given`.

The test is about the segments: a self-loop is no segment, and edges between the same two
nodes are one segment (`Graph.segments`). A panel bends such edges apart (`PILean.Panel.Graph`).

## Main definitions

* `Graph.segments`: the pairs of different nodes with an edge between them, each once.
* `Graph.onSegment`: the test of a point on a segment.
* `Graph.straightCrossings`: the list of the faults of a drawing (`Graph.Crossing`): two nodes at
  one place, a node on an edge that is not its own, and two edges that cross. It is empty when the
  drawing has no crossing.
* `Graph.nearEdges`: the nodes that are too near to an edge that is not theirs.

-/

namespace PILean.Graph

/-! ### Places and segments -/

/-- The place of node `i`: its point, or the origin for a node without one. -/
def placeOf (P : Array (Rat × Rat)) (i : Nat) : Rat × Rat := P.getD i (0, 0)

/-- The ends of an edge, the lesser first. -/
def Edge.ends (e : Graph.Edge) : Nat × Nat := (min e.src e.dst, max e.src e.dst)

/-- The members of a list, each once, the last occurrence of each. -/
def Impl.once : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: es => if es.contains e then once es else e :: once es

/-- The pairs of different nodes with an edge between them, the lesser node first, each once: the
segments of a straight drawing. Self-loops, and edges without two nodes, have none. -/
def segments (g : Graph) : List (Nat × Nat) :=
  Impl.once (((g.edges.toList.filter fun e =>
    decide (e.src < g.nodes.size) && decide (e.dst < g.nodes.size)).map Edge.ends).filter
      fun e => decide (e.1 < e.2))

/-! ### Points of a segment -/

/-- Twice the signed area of the triangle `a b c`: positive when `c` is on the left of the line
from `a` to `b`, zero when the three points are on a line. -/
def area (a b c : Rat × Rat) : Rat :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The number `z` is between `x` and `y`, in either order. -/
def Impl.between (x y z : Rat) : Bool :=
  (decide (x ≤ z) && decide (z ≤ y)) || (decide (y ≤ z) && decide (z ≤ x))

/-- The test of a point on a segment: on the line, and in the box of the two ends. -/
def onSegment (a b p : Rat × Rat) : Bool :=
  area a b p == 0 && Impl.between a.1 b.1 p.1 && Impl.between a.2 b.2 p.2

/-- The square of the distance from `p` to the segment from `a` to `b`, rounded down. -/
def Impl.segDist2 (a b p : Int × Int) : Int :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let (px, py) := (p.1 - a.1, p.2 - a.2)
  let l := dx * dx + dy * dy
  let t := px * dx + py * dy
  if t ≤ 0 then px * px + py * py
  else if l ≤ t then (p.1 - b.1) * (p.1 - b.1) + (p.2 - b.2) * (p.2 - b.2)
  else let c := dx * py - dy * px; c * c / l

/-- The square of the room of a node at `p`, whatever lines cross: of the least distance from `p` to
the other nodes `nodes` and to the segments `far`, and from the lines to its neighbors `near` to the
nodes that are not at their ends. The nodes have their numbers, and `near` and `far` their ends. -/
def Impl.openRoom (nodes : List (Nat × Int × Int)) (near : List (Nat × Int × Int))
    (far : List ((Int × Int) × (Int × Int))) (p : Int × Int) : Int :=
  let r := nodes.foldl (fun r (_, q) => min r (segDist2 q q p)) (2 ^ 80)
  let r := far.foldl (fun r (a, b) => min r (segDist2 a b p)) r
  near.foldl (fun r (i, q) =>
    nodes.foldl (fun r (j, u) => if i = j then r else min r (segDist2 p q u)) r) r

/-- The square of the distance from `p` to the segment from `a` to `b`. -/
def distanceSq (a b p : Rat × Rat) : Rat :=
  let d : Rat × Rat := (b.1 - a.1, b.2 - a.2)
  let v : Rat × Rat := (p.1 - a.1, p.2 - a.2)
  let l := d.1 * d.1 + d.2 * d.2
  let t := if l = 0 then 0 else max 0 (min 1 ((v.1 * d.1 + v.2 * d.2) / l))
  let w : Rat × Rat := (v.1 - t * d.1, v.2 - t * d.2)
  w.1 * w.1 + w.2 * w.2

/-- The nodes of a straight drawing that are nearer than `clearance` to an edge that is not theirs,
each with the two ends of the edge. A drawn node has a size, so an edge can go through its outline
and be read as two edges, although no node is on an edge (`Graph.straightCrossings`). -/
def nearEdges (g : Graph) (P : Array (Rat × Rat)) (clearance : Rat := 1 / 4) :
    List (Nat × (Nat × Nat)) :=
  g.segments.flatMap fun (a, b) => (List.range g.nodes.size).filterMap fun v =>
    if v = a ∨ v = b then none
    else if distanceSq (placeOf P a) (placeOf P b) (placeOf P v) < clearance * clearance then
      some (v, (a, b))
    else none

/-- Two segments cross inside: the ends of each are on different sides of the other. -/
def crossInside (a b c d : Rat × Rat) : Bool :=
  decide (area a b c * area a b d < 0) && decide (area c d a * area c d b < 0)

/-! ### Crossings -/

/-- A fault of a straight drawing. -/
inductive Crossing where
  /-- The nodes `i` and `j` have one place. -/
  | places (i j : Nat)
  /-- The node `k` is on the edge between the nodes `e.1` and `e.2`, and is not an end of it. -/
  | node (k : Nat) (e : Nat × Nat)
  /-- The edges `e` and `f` cross inside, or have an end in common and one is along the other. -/
  | edges (e f : Nat × Nat)
  deriving DecidableEq, Repr

/-- The faults that `f` finds in the pairs of members of a list, the first before the second. -/
def Impl.pairFaults {α : Type} (f : α → α → Option Crossing) : List α → List Crossing
  | [] => []
  | x :: xs => xs.filterMap (f x) ++ pairFaults f xs

/-- The faults of the straight drawing of the graph with node `i` at `P[i]`: first the nodes with
one place, then the nodes on edges, then the edges that cross. The work grows with the square of the
number of edges. -/
def straightCrossings (g : Graph) (P : Array (Rat × Rat)) : List Crossing :=
  let ps := (List.range g.nodes.size).map fun i => (i, placeOf P i)
  let es := g.segments.map fun e => (e, placeOf P e.1, placeOf P e.2)
  Impl.pairFaults (fun a b => if a.2 = b.2 then some (.places a.1 b.1) else none) ps ++
    es.flatMap (fun e => ps.filterMap fun k =>
      if k.1 ≠ e.1.1 ∧ k.1 ≠ e.1.2 ∧ onSegment e.2.1 e.2.2 k.2 = true then some (.node k.1 e.1)
      else none) ++
    Impl.pairFaults (fun e f =>
      if crossInside e.2.1 e.2.2 f.2.1 f.2.2 = true then some (.edges e.1 f.1) else none) es

/-! ### What the layouts share -/

/-- The neighbors of each node as the bits of a number: bit `j` of entry `i` is set when the
different nodes `i` and `j` have an edge between them. -/
def neighbours (g : Graph) : Array Nat :=
  g.segments.foldl (fun nb (a, b) => (nb.modify a (· ||| 2 ^ b)).modify b (· ||| 2 ^ a))
    (Array.replicate g.nodes.size 0)

/-- The members of the set of numbers below `n` whose bits `s` has, in order. -/
def Impl.members (n s : Nat) : List Nat := (List.range n).filter s.testBit

/-- The bits of `s` without those of `t`. -/
def Impl.without (s t : Nat) : Nat := s ^^^ (s &&& t)

/-- The nodes next to a node of the set `s`. -/
def Impl.nextTo (nb : Array Nat) (n s : Nat) : Nat :=
  (members n s).foldl (fun t v => t ||| nb.getD v 0) 0

/-- A sine or a cosine of the angle `x`, by its series, in units of `2 ^ -48`: the terms from `term`
on, whose number is `k`. -/
def Impl.series (x : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, sum => sum
  | fuel + 1, k, term, sum =>
    let t := -(term * x / 2 ^ 48 * x / 2 ^ 48) / ((k + 1) * (k + 2) : Nat)
    series x fuel (k + 2) t (sum + t)

/-- The point of the unit circle at the turn `t` from the top, clockwise, for `t` from 0 to 1,
rounded to multiples of `2 ^ -20`. -/
def Impl.circlePoint (t : Rat) : Rat × Rat :=
  let tau : Rat := 7074237752028440 / 1125899906842624
  let x : Int := (t * tau * 2 ^ 48).floor
  let round (y : Int) : Rat := ((y + 2 ^ 27) / 2 ^ 28 : Int) / (2 ^ 20 : Nat)
  (round (series x 24 1 x x), round (series x 24 0 (2 ^ 48) (2 ^ 48)))

/-- The corners of a regular polygon with `k` corners on the unit circle, clockwise, rounded to
multiples of `2 ^ -20`. The first is at the top, or half a step after it when `half` holds. -/
def polygonPlaces (k : Nat) (half : Bool := false) : List (Rat × Rat) :=
  (List.range k).map fun i =>
    Impl.circlePoint (((2 * i + (if half then 1 else 0) : Nat) : Rat) / (2 * k : Nat))

end PILean.Graph
