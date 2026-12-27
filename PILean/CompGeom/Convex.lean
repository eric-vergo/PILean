/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Geometry

/-!
# Convex polygons over the rationals

The convex hull of a finite set of rational points, and the Minkowski sum of two sets. An algorithm
finds the vertices, and `IsHull ps vs`, a decidable condition, tests the answer for the data at
hand.

A convex polygon is the list of its vertices, counterclockwise, without its repeated first vertex
and without a vertex inside a side.

## Main definitions

* `Pt`, `area2`: a rational point, and two times the signed area of a triangle.
* `HalfPlane`: an inequality `0 ≤ a x + b y + c`.
* `IsConvex`, `InPolygon`: a list of vertices is a convex polygon; a point is in it.
* `hull`, `IsHull`: the vertices of the convex hull, and the test of an answer.
* `minkowski`: the vertices of the Minkowski sum.
-/

namespace PILean.CompGeom

/-- A point with rational coordinates, as in a picture over the rationals. -/
abbrev Pt := Rat × Rat

/-- Two times the signed area of the triangle `a`, `b`, `c`: positive when it is counterclockwise,
and zero when the points are on one line. -/
def area2 (a b c : Pt) : Rat := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The square of the distance of two points. -/
def distSq (a b : Pt) : Rat := (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2)

/-! ### Half-planes -/

/-- The half-plane `0 ≤ a x + b y + c`. -/
structure HalfPlane where
  /-- The coefficient of `x`. -/
  a : Rat
  /-- The coefficient of `y`. -/
  b : Rat
  /-- The constant. -/
  c : Rat
  deriving DecidableEq, Repr, Inhabited

namespace HalfPlane

/-- The value of the inequality at a point. -/
def eval (h : HalfPlane) (x : Pt) : Rat := h.a * x.1 + h.b * x.2 + h.c

/-- The point `x` is in the half-plane or on its border. -/
def Contains (h : HalfPlane) (x : Pt) : Prop := 0 ≤ h.eval x

instance (h : HalfPlane) (x : Pt) : Decidable (h.Contains x) := inferInstanceAs (Decidable (_ ≤ _))

end HalfPlane

/-! ### Convex polygons -/

/-- The sides from `prev` through the points of the list and back to `first`. -/
def edgesFrom (first : Pt) : Pt → List Pt → List (Pt × Pt)
  | prev, [] => [(prev, first)]
  | prev, w :: ws => (prev, w) :: edgesFrom first w ws

/-- The sides of the polygon with the vertices `vs`, in order. -/
def edges : List Pt → List (Pt × Pt)
  | [] => []
  | v :: vs => edgesFrom v v vs

/-- The triangles from `apex` to the steps of the list that starts at `prev`. -/
def fanFrom (apex : Pt) : Pt → List Pt → List (Pt × Pt × Pt)
  | _, [] => []
  | prev, w :: ws => (apex, prev, w) :: fanFrom apex w ws

/-- The triangles from the first vertex of a polygon to its sides that do not have that vertex. -/
def fan : List Pt → List (Pt × Pt × Pt)
  | v :: w :: vs => fanFrom v w vs
  | _ => []

/-- The point `x` is on the left of each side of the polygon, or on it. For a convex polygon
(`IsConvex`) this says that `x` is in the closed polygon. -/
def InPolygon (vs : List Pt) (x : Pt) : Prop := ∀ e ∈ edges vs, 0 ≤ area2 e.1 e.2 x

instance (vs : List Pt) (x : Pt) : Decidable (InPolygon vs x) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The list is a convex polygon, counterclockwise: it has at least three vertices, the triangles
from its first vertex are positive, and every vertex that is not on a side is strictly on its
left. -/
def IsConvex (vs : List Pt) : Prop :=
  3 ≤ vs.length ∧ (∀ t ∈ fan vs, 0 < area2 t.1 t.2.1 t.2.2) ∧
    ∀ e ∈ edges vs, ∀ u ∈ vs, u = e.1 ∨ u = e.2 ∨ 0 < area2 e.1 e.2 u

instance (vs : List Pt) : Decidable (IsConvex vs) := inferInstanceAs (Decidable (_ ∧ _))

/-! ### The convex hull -/

/-- The test of a hull: `vs` are the vertices of the convex hull of `ps`. The hull can be a
polygon, a segment, a point, or empty. -/
def IsHull (ps vs : List Pt) : Prop :=
  match vs with
  | [] => ps = []
  | [v] => v ∈ ps ∧ ∀ p ∈ ps, p = v
  | [v, w] => (v ∈ ps ∧ w ∈ ps ∧ 0 < distSq w v) ∧ ∀ p ∈ ps, area2 v w p = 0 ∧
      0 ≤ (p.1 - v.1) * (w.1 - v.1) + (p.2 - v.2) * (w.2 - v.2) ∧
      0 ≤ (p.1 - w.1) * (v.1 - w.1) + (p.2 - w.2) * (v.2 - w.2)
  | vs => IsConvex vs ∧ (∀ v ∈ vs, v ∈ ps) ∧ ∀ p ∈ ps, InPolygon vs p

instance : (ps vs : List Pt) → Decidable (IsHull ps vs)
  | _, [] => inferInstanceAs (Decidable (_ = _))
  | _, [_] => inferInstanceAs (Decidable (_ ∧ _))
  | _, [_, _] => inferInstanceAs (Decidable (_ ∧ _))
  | _, _ :: _ :: _ :: _ => inferInstanceAs (Decidable (_ ∧ _))

/-! ### The algorithm -/

/-- True if `p` comes before `q` in the order by `x`, then by `y`. -/
def lexLe (p q : Pt) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)

/-- Puts `p` in its place in a sorted list, unless the list has it. -/
def insertPt (p : Pt) : List Pt → List Pt
  | [] => [p]
  | q :: qs => if p == q then q :: qs else if lexLe p q then p :: q :: qs else q :: insertPt p qs

/-- The points in the order of `lexLe`, each once. -/
def sortPts (ps : List Pt) : List Pt := ps.foldr insertPt []

/-- Adds the point `p` to a chain that turns to the left, whose last point is the head of the list:
first removes the last points at which the chain would not turn to the left. -/
def chainPush (p : Pt) : List Pt → List Pt
  | b :: a :: s => if 0 < area2 a b p then p :: b :: a :: s else chainPush p (a :: s)
  | s => p :: s

/-- The chain that turns to the left through some of the points, its last point first. -/
def chain (ps : List Pt) : List Pt := ps.foldl (fun s p => chainPush p s) []

/-- The vertices of the convex hull, counterclockwise from the lowest leftmost point: the chain
below the points, then the chain above them. -/
def hull (ps : List Pt) : List Pt :=
  let s := sortPts ps
  match s with
  | [] => []
  | [p] => [p]
  | _ => (chain s).tail.reverse ++ (chain s.reverse).tail.reverse

/-! ### The Minkowski sum -/

/-- All sums of a point of `ps` and a point of `qs`. -/
def sums (ps qs : List Pt) : List Pt :=
  ps.flatMap fun p => qs.map fun q => (p.1 + q.1, p.2 + q.2)

/-- The vertices of the Minkowski sum of the convex hulls of `ps` and `qs`: the hull of the sums.
It is tested by `IsHull (sums ps qs) (minkowski ps qs)`. -/
def minkowski (ps qs : List Pt) : List Pt := hull (sums ps qs)

/-- Two times the area of the polygon with the vertices `vs`: the sum over its fan. -/
def polygonArea2 (vs : List Pt) : Rat :=
  ((fan vs).map fun t => area2 t.1 t.2.1 t.2.2).foldl (· + ·) 0

end PILean.CompGeom
