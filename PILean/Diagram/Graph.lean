/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.CommDiagram
import PILean.Graph.Relation

/-!
# Finite graphs and digraphs

A `FinGraph` is an adjacency relation on `Fin n`, directed or not, with names for the vertices.
It is drawn at exact positions (`Layout`: on a circle, on a grid, or given) as a `Diagram`. It
can also be drawn with the layered layout of `PILean.Graph` (`FinGraph.toGraph`).

The drawn edges are `edgePairs`:

* For a directed graph, these are all pairs `(i, j)` with `adj i j`, with a loop `(i, i)`
  included.
* For an undirected graph, these are all pairs `(i, j)` with `i ≤ j` and `adj i j` or `adj j i`.
  Thus each edge of a symmetric relation occurs one time.

A loop is drawn as a narrow curve from its vertex back to it (`loopPoints`), with an arrowhead when
the graph is directed and has arrowheads. It is on the free side of the vertex: away from the center
of a circular layout, or else where the edges and the vertices near it leave the most room
(`FinGraph.loopDir`). The name of a vertex with a loop is on a side that the loop and the edges
leave free (`FinGraph.nameSide`).

## Main definitions

* `FinGraph`, `FinGraph.drawn`, `FinGraph.edgePairs`, `FinGraph.label`
* `circlePoint`, `Layout.circular`, `Layout.pair`, `Layout.grid`: exact layouts
* `clockwise`, `EvenlySpaced`: where a point of the unit circle is, and what `Layout.circular` keeps
* `loopPoints`, `FinGraph.loopDir`, `FinGraph.nameSide`: the curve of a loop, its side, and the
  side of the name beside it
* `FinGraph.draw`, `FinGraph.figure`, `FinGraph.toGraph`
* `FinGraph.maxVertices`: the cap on the vertices that a figure draws
-/

namespace PILean.Diagram

/-- A finite graph on the vertices `0, …, n - 1`. It has an adjacency relation, a flag that tells
if it is directed, and the names of the vertices. Vertex `i` is named `names[i]`, or its number
when there is no name. -/
structure FinGraph where
  /-- The number of vertices. -/
  n : Nat
  /-- The adjacency relation. -/
  adj : Fin n → Fin n → Bool
  /-- True if the graph is directed. -/
  directed : Bool := false
  /-- True if a directed edge is drawn with an arrowhead (a Hasse diagram's covers are not: their
  direction is up the page). -/
  arrowheads : Bool := true
  /-- The vertices' names. -/
  names : Array String := #[]
  /-- The marked vertices (`marked[i]`, none when empty). The dot of a marked vertex is drawn in
  accent 1. Thus a picture can show the elements with a property, for example the normal
  subgroups among the subgroups. -/
  marked : Array Bool := #[]

/-- The exact positions of the vertices: vertex `i` at `pos i`. -/
structure Layout where
  /-- The position of vertex `i`. -/
  pos : Nat → QPoint
  /-- Half the length of a loop. -/
  loop : Rat := 1 / 8
  /-- The direction of a loop at vertex `i`, a vector of length 1. With `none`, the loop is on the
  side that the edges and the vertices near `i` leave free (`FinGraph.loopDir`). -/
  loopDir : Nat → Option QPoint := fun _ => none

/-- The vectors from a vertex to the two control points of its loop, in the direction `u` (a vector
of length 1), of length `2 r`. The first is on the left of `u`. -/
def loopControls (u : QPoint) (r : Rat) : QPoint × QPoint :=
  let along := qscale (8 / 3 * r) u
  let across := qscale (3 / 2 * r) (qperp u)
  (qadd along across, qsub along across)

/-- The points of a loop at `p` in the direction `u` (a vector of length 1), of length `2 r`: a
cubic Bézier curve from `p` to `p`, sampled at `curvePieces + 1` points. For a loop above its
vertex, it is clockwise. -/
def loopPoints (p u : QPoint) (r : Rat) : List QPoint :=
  let c := loopControls u r
  (List.range (curvePieces + 1)).map fun (k : Nat) =>
    cubicPoint p (qadd p c.1) (qadd p c.2) p ((k : Rat) / curvePieces)

/-- The vector from `p` to the nearest point of the segment from `a` to `b`. -/
def toSegment (p a b : QPoint) : QPoint :=
  let v := qsub b a
  let w := qsub p a
  let t := (w.1 * v.1 + w.2 * v.2) / (v.1 * v.1 + v.2 * v.2)
  qsub (qalong a v (max 0 (min 1 t))) p

/-- How near two directions are: the square of the cosine of their angle, with the sign of the
cosine. It is `1` for equal directions and `-1` for opposite ones. -/
def nearness (u v : QPoint) : Rat :=
  let d := u.1 * v.1 + u.2 * v.2
  let s := d * d / ((u.1 * u.1 + u.2 * u.2) * (v.1 * v.1 + v.2 * v.2))
  if d < 0 then -s else s

/-- The first of the directions, `first` and then `more`, that is farthest, by the angle, from
the nearest of the directions `taken`. -/
def freest (taken : List QPoint) (first : QPoint) (more : List QPoint) : QPoint :=
  let worst := fun (u : QPoint) => taken.foldl (fun m v => max m (nearness u v)) (-1)
  (more.foldl (fun best c =>
    let w := worst c
    if w < best.1 then (w, c) else best) (worst first, first)).2

/-- The directions of a loop that are tried after up, vectors of length 1 near the multiples of a
sixteenth of a turn, in turn to the two sides of up. -/
def loopCompass : List QPoint :=
  [(5 / 13, 12 / 13), (-5 / 13, 12 / 13), (20 / 29, 21 / 29), (-20 / 29, 21 / 29),
    (12 / 13, 5 / 13), (-12 / 13, 5 / 13), (1, 0), (-1, 0), (12 / 13, -5 / 13),
    (-12 / 13, -5 / 13), (20 / 29, -21 / 29), (-20 / 29, -21 / 29), (5 / 13, -12 / 13),
    (-5 / 13, -12 / 13), (0, -1)]

/-- The directions of the sides of a name beside a loop, after above right. -/
def nameCompass : List QPoint :=
  [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0)]

/-- A point of the unit circle with rational coordinates near the angle `θ` (radians,
counterclockwise from the `x` axis). It uses the rational parametrization
`((1 - t²) / (1 + t²), 2t / (1 + t²))` at `t`. Here `t` is the tangent of a quarter of the
remainder of the angle by quarter turns, rounded to a multiple of `10⁻⁶`. The point is then
turned exactly by those quarter turns. The point is exactly on the unit circle. Its angle is `θ`
up to the rounding, which is computed in floating point. -/
def circlePoint (θ : Float) : QPoint :=
  let quarter := 1.5707963267948966
  let k := (θ / quarter).round
  let φ := θ - k * quarter
  let tF := (Float.tan (φ / 2) * 1000000).round
  let t : Rat := (if tF < 0 then -((-tF).toUInt64.toNat : Rat) else (tF.toUInt64.toNat : Rat)) /
    1000000
  let p : QPoint := ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
  let turns := (if k < 0 then 4 - ((-k).toUInt64.toNat % 4) else k.toUInt64.toNat) % 4
  match turns with
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | 3 => (p.2, -p.1)
  | _ => p

/-- Where the point `p` of the unit circle is, clockwise from the top: 0 at the top, 1 at the right,
2 at the bottom, 3 at the left, and less than 4 elsewhere on the way back to the top. Between two of
these points, it is the tangent of half the angle from the first one. -/
def clockwise (p : QPoint) : Rat :=
  if 0 ≤ p.1 ∧ 0 < p.2 then p.1 / (1 + p.2)
  else if 0 < p.1 ∧ p.2 ≤ 0 then 1 + -p.2 / (1 + p.1)
  else if p.1 ≤ 0 ∧ p.2 < 0 then 2 + -p.1 / (1 - p.2)
  else 3 + p.2 / (1 - p.1)

/-- True if the `n` points `place 0, …, place (n - 1)` of the unit circle are in clockwise order
from the top at nearly equal distances. The first is at the top. From each to the next, and from the
last back to the top, the value of `clockwise` grows by `3 / n` to `7 / n`. For exactly equal
angles, it grows by `π / n` to `2 π / n`. -/
def EvenlySpaced (n : Nat) (place : Nat → QPoint) : Prop :=
  clockwise (place 0) = 0 ∧ ∀ i < n,
    let next := if i + 1 < n then clockwise (place (i + 1)) else 4
    3 ≤ n * (next - clockwise (place i)) ∧ n * (next - clockwise (place i)) ≤ 7

instance (n : Nat) (place : Nat → QPoint) : Decidable (EvenlySpaced n place) :=
  inferInstanceAs (Decidable (_ ∧ ∀ i < n, _ ∧ _))

/-- The point of the unit circle where `clockwise` is `4 i / n`, for `i < n`. -/
def evenPoint (n i : Nat) : QPoint :=
  let t : Rat := ((4 * i % n : Nat) : Rat) / n
  let a := (1 - t * t) / (1 + t * t)
  let b := 2 * t / (1 + t * t)
  match 4 * i / n with
  | 0 => (b, a)
  | 1 => (a, -b)
  | 2 => (-b, -a)
  | _ => (-a, b)

namespace Layout

/-- The `n` vertices on a circle of radius `radius`, with vertex 0 at the top. The other vertices
are clockwise at nearly equal angles (`EvenlySpaced`). Each point is exactly on the circle. A loop
points away from the center.

The directions of the vertices from the center are the points `circlePoint` at equal angles, which
floating-point numbers choose. When these are not `EvenlySpaced`, they are the points `evenPoint`.
So the vertices are evenly spaced also where the floating-point functions of the platform are not
accurate. -/
def circular (n : Nat) (radius : Rat := 1) : Layout :=
  let near := ((List.range n).map (direction n)).toArray
  let found := if EvenlySpaced n (fun i => near.getD i (0, 0)) then near
    else ((List.range n).map (evenPoint n)).toArray
  let direction := fun (i : Nat) => found.getD i (direction n i)
  { pos := fun i => let p := direction i; (radius * p.1, radius * p.2)
    loopDir := fun i => some (direction i) }
where
  /-- The point of the unit circle near the direction of vertex `i` from the center. -/
  direction (n i : Nat) : QPoint :=
    circlePoint (3.141592653589793 / 2 - 2 * 3.141592653589793 * i.toFloat / n.toFloat)

/-- The vertices on a grid of `cols` columns, `gap` apart, row by row from the top left. -/
def grid (cols : Nat) (gap : Rat := 1) : Layout where
  pos i := (gap * ((i % max cols 1 : Nat) : Rat), -gap * ((i / max cols 1 : Nat) : Rat))

/-- Two vertices side by side, vertex 0 on the left, at a distance of 2. Loops point outward. -/
def pair : Layout where
  pos i := if i = 0 then (-1, 0) else (1, 0)
  loopDir i := some (if i = 0 then (-1, 0) else (1, 0))

/-- The vertices at the given positions (the origin for a vertex without one). -/
def given (ps : Array QPoint) : Layout where
  pos i := ps.getD i (0, 0)

end Layout

namespace FinGraph

/-- The largest number of vertices that `figure` draws. A larger graph is drawn as only a note.
The work of `edgePairs` is the square of the number of vertices. -/
def maxVertices : Nat := 256

/-- The name of vertex `i`: `names[i]`, or the number `i` when there is none. -/
def label (g : FinGraph) (i : Nat) : String := g.names.getD i (toString i)

/-- The ink of vertex `i`'s dot: accent 1 when it is marked, the ink otherwise. -/
def dotInk (g : FinGraph) (i : Nat) : Ink := if g.marked.getD i false then .accent 1 else .ink

/-- True if the pair `(i, j)` is drawn as an edge. For a directed graph, this is `adj i j`. For
an undirected graph, this is `i ≤ j` and `adj i j` or `adj j i`. -/
def drawn (g : FinGraph) (i j : Fin g.n) : Bool :=
  if g.directed then g.adj i j else decide (i ≤ j) && (g.adj i j || g.adj j i)

/-- The pairs drawn as edges, in the order of the first vertex and then the second
(`Graph.relationPairs` of `drawn` on `0, …, n - 1`). -/
def edgePairs (g : FinGraph) : List (Nat × Nat) :=
  Graph.relationPairs (List.finRange g.n) g.drawn

/-- True if vertex `i` exists and a loop is drawn there. -/
def hasLoop (g : FinGraph) (i : Nat) : Bool :=
  if h : i < g.n then g.drawn ⟨i, h⟩ ⟨i, h⟩ else false

/-- The directions from vertex `i` that the edges `pairs` and the vertices take. These are the
directions of the edges at `i`. They are also those of the nearest points of the other edges and of
the other vertices, when these are not farther than two lengths of a loop. An edge through the place
of `i` takes its two directions. When the layout gives the direction of the loop, the other edges
are left out, so that the work for a graph with many edges on a circle stays small. -/
def taken (g : FinGraph) (pairs : List (Nat × Nat)) (L : Layout) (i : Nat) : List QPoint :=
  let pos := (Array.range g.n).map L.pos
  let at_ := fun (j : Nat) => pos.getD j (0, 0)
  let p := L.pos i
  let reach := 4 * L.loop
  let near := fun (v : QPoint) => decide (v.1 * v.1 + v.2 * v.2 ≤ reach * reach)
  let others := (L.loopDir i).isNone
  let apart := fun (x a b : Rat) => max a b < x - reach || x + reach < min a b
  pairs.flatMap (fun (a, b) =>
    if a = b then []
    else if a = i then [qsub (at_ b) p]
    else if b = i then [qsub (at_ a) p]
    else if !others || apart p.1 (at_ a).1 (at_ b).1 || apart p.2 (at_ a).2 (at_ b).2 then []
    else
      let v := toSegment p (at_ a) (at_ b)
      if v = (0, 0) then [qsub (at_ a) p, qsub (at_ b) p]
      else if near v then [v] else []) ++
    (List.range g.n).filterMap fun j =>
      let v := qsub (at_ j) p
      if j ≠ i && near v then some v else none

/-- The direction of the loop at vertex `i` among the edges `pairs`. It is that of the layout, or
the first direction of up and `loopCompass` that is farthest from those that are `taken`. -/
def loopDir (g : FinGraph) (pairs : List (Nat × Nat)) (L : Layout) (i : Nat) : QPoint :=
  (L.loopDir i).getD (freest (g.taken pairs L i) (0, 1) loopCompass)

/-- The side of the name of vertex `i`. The label placement of plane figures chooses it. A picture
has the name above a vertex without a loop. At a vertex with a loop, it has the name on the side
that is farthest from the loop and from the directions that are `taken`. -/
def nameSide (g : FinGraph) (pairs : List (Nat × Nat)) (L : Layout) (i : Nat) : Side :=
  if g.hasLoop i then
    let u := g.loopDir pairs L i
    let c := loopControls u L.loop
    .autoToward (freest (u :: c.1 :: c.2 :: g.taken pairs L i) (1, 1) nameCompass)
  else .auto

/-- The mark of an edge among the edges `pairs`. For a loop, it is the curve `loopPoints`, as an
arrow in a directed graph with arrowheads. For another edge, it is an arrow in such a graph, and a
segment otherwise. -/
def edgeMarkAmong (g : FinGraph) (pairs : List (Nat × Nat)) (L : Layout) (e : Nat × Nat) : Mark :=
  { part := .edge e.1 e.2, ink := .faint,
    shape :=
      if e.1 = e.2 then
        let ps := loopPoints (L.pos e.1) (g.loopDir pairs L e.1) L.loop
        if g.directed && g.arrowheads then .curvedArrow ps else .polyline ps
      else if g.directed && g.arrowheads then .arrow (L.pos e.1) (L.pos e.2)
      else .segment (L.pos e.1) (L.pos e.2) }

/-- The diagram of the graph at the layout `L`. It has the edges first (`edgeMarkAmong`, in the
order of `edgePairs`). Then it has a dot for each vertex (in accent 1 when marked), then the name of
each vertex beside it (`nameSide`). -/
def draw (g : FinGraph) (L : Layout) : Diagram where
  marks :=
    let pairs := g.edgePairs
    pairs.map (g.edgeMarkAmong pairs L) ++
    (List.range g.n).map (fun i =>
      { part := .vertex i, shape := .dot (L.pos i), ink := g.dotInk i }) ++
    (List.range g.n).map (fun i =>
      { part := .vertex i, shape := .text (g.label i) (L.pos i) (g.nameSide pairs L i) })

/-- The layout of `figure`: the vertices on the unit circle. Two vertices with a loop are side by
side, because one above the other would make a picture of the width of a loop. -/
def layout (g : FinGraph) : Layout :=
  if g.n = 2 && (g.hasLoop 0 || g.hasLoop 1) then Layout.pair else Layout.circular g.n

/-- The figure of a graph: its diagram on the circle (`layout`), or, for more than `maxVertices`
vertices, a diagram with a note only. -/
def figure (g : FinGraph) : Diagram :=
  if g.n ≤ maxVertices then g.draw g.layout
  else
    let note := s!"{g.n} vertices: too many to draw"
    { marks := [{ part := .note 0, shape := .text note (0, 0) .center }] }

/-- The graph for the layered layout of `PILean.Graph`: node `i` named `label i`, an edge for
every pair of `edgePairs`. -/
def toGraph (g : FinGraph) : Graph :=
  Graph.ofRelation (List.finRange g.n) g.drawn (fun i => g.label i) g.directed

end FinGraph

end PILean.Diagram
