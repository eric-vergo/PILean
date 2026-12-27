/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Convex

/-!
# Delaunay triangulations over the rationals

A triangulation of a finite set of points is a Delaunay triangulation when the circle through the
vertices of each triangle has no point of the set inside. The test needs the sign of one polynomial
(`inCircle`) and no square root, so it is exact.

Four or more points on one empty circle give a cell of the Delaunay subdivision that is not a
triangle. `delaunayCells` gives the cells, which depend only on the set of points. `delaunay` cuts
each cell into triangles from its lowest leftmost vertex, so its result does not depend on the order
of the points.

`IsDelaunay ps ts` is a decidable condition that tests an answer of the algorithm for the data at
hand. It also compares the area of the triangles with the area of the hull.

## Main definitions

* `Triangle`: three points.
* `inCircle`: positive when a point is inside the circle through three points.
* `delaunayCells`, `delaunay`, `IsDelaunay`.
-/

namespace PILean.CompGeom

/-- A triangle. -/
structure Triangle where
  /-- The first vertex. -/
  a : Pt
  /-- The second vertex. -/
  b : Pt
  /-- The third vertex. -/
  c : Pt
  deriving DecidableEq, Repr, Inhabited

namespace Triangle

/-- The three vertices. -/
def toList (t : Triangle) : List Pt := [t.a, t.b, t.c]

/-- Two times the signed area. -/
def area (t : Triangle) : Rat := area2 t.a t.b t.c

/-- The three sides. -/
def sides (t : Triangle) : List (Pt × Pt) := [(t.a, t.b), (t.b, t.c), (t.c, t.a)]

end Triangle

/-- For a counterclockwise triangle: positive when `p` is inside the circle through its vertices,
zero when `p` is on the circle, and negative when `p` is outside. -/
def inCircle (t : Triangle) (p : Pt) : Rat :=
  let ax := t.a.1 - p.1
  let ay := t.a.2 - p.2
  let bx := t.b.1 - p.1
  let bY := t.b.2 - p.2
  let cx := t.c.1 - p.1
  let cy := t.c.2 - p.2
  (ax * ax + ay * ay) * (bx * cy - cx * bY) - (bx * bx + bY * bY) * (ax * cy - cx * ay) +
    (cx * cx + cy * cy) * (ax * bY - bx * ay)

/-- The test that two triangles are on two sides of a line: the vertices of `t` are not on
the left of some side of `s`. -/
def Separated (s t : Triangle) : Prop :=
  ∃ e ∈ s.sides, ∀ v ∈ t.toList, area2 e.1 e.2 v ≤ 0

instance (s t : Triangle) : Decidable (Separated s t) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The test of a Delaunay triangulation `ts` of the points `ps`.

* Each triangle is counterclockwise, its vertices are points of the set, and no point is inside the
  circle through them.
* Two triangles on one circle are on two sides of a line.
* The corners `hull ps` are those of the convex hull of the points (`IsHull`).
* The areas of the triangles have the sum of the area of the convex hull. -/
def IsDelaunay (ps : List Pt) (ts : List Triangle) : Prop :=
  (∀ t ∈ ts, 0 < t.area ∧ (∀ v ∈ t.toList, v ∈ ps) ∧ ∀ p ∈ ps, inCircle t p ≤ 0) ∧
    ts.Pairwise (fun s t => (∀ v ∈ t.toList, inCircle s v = 0) → Separated s t) ∧
    IsHull ps (hull ps) ∧
    (ts.map Triangle.area).foldl (· + ·) 0 = polygonArea2 (hull ps)

instance (ps : List Pt) (ts : List Triangle) : Decidable (IsDelaunay ps ts) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### The algorithm -/

/-- The point of `ps` on the left of the segment from `a` to `b` whose circle through `a` and `b`
has no other such point inside; the result `best` when no point improves it. -/
def bestPoint (a b : Pt) (ps : List Pt) : Option Pt :=
  ps.foldl (fun best p =>
    if 0 < area2 a b p then
      match best with
      | none => some p
      | some c => if 0 < inCircle ⟨a, b, c⟩ p then some p else some c
    else best) none

/-- One step of the search. `queue` has sides whose left side is not yet searched, and `done` has
the sides whose left side is a cell. -/
def cellSteps (ps : List Pt) : Nat → List (Pt × Pt) → List (Pt × Pt) → List (List Pt) →
    List (List Pt)
  | 0, _, _, cells => cells.reverse
  | _, [], _, cells => cells.reverse
  | n + 1, (a, b) :: queue, done, cells =>
    if done.contains (a, b) then cellSteps ps n queue done cells
    else match bestPoint a b ps with
      | none => cellSteps ps n queue done cells
      | some c =>
        let cell := hull (ps.filter fun p => inCircle ⟨a, b, c⟩ p == 0)
        let es := edges cell
        cellSteps ps n (queue ++ es.map fun e => (e.2, e.1)) (es ++ done) (cell :: cells)

/-- The cells of the Delaunay subdivision: the convex polygons whose vertices are the points on one
circle that has no point inside. There is none for points on one line. -/
def delaunayCells (ps : List Pt) : List (List Pt) :=
  match hull ps with
  | a :: b :: _ :: _ =>
    -- the first side goes from `a` to the next point of the set on a side of the hull
    let next := ps.foldl (fun c p =>
      if area2 a b p == 0 && p != a && distSq a p < distSq a c then p else c) b
    cellSteps ps (6 * ps.length + 6) [(a, next)] [] []
  | _ => []

/-- The Delaunay triangulation: each cell of the subdivision, cut from its lowest leftmost
vertex. -/
def delaunay (ps : List Pt) : List Triangle :=
  (delaunayCells ps).flatMap fun c => (fan c).map fun t => ⟨t.1, t.2.1, t.2.2⟩

/-- The sides of the triangles, each once. -/
def triangulationEdges (ts : List Triangle) : List (Pt × Pt) :=
  ts.foldl (fun acc t => t.sides.foldl (fun acc e =>
    if acc.contains e || acc.contains (e.2, e.1) then acc else e :: acc) acc) [] |>.reverse

end PILean.CompGeom
