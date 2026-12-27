/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Convex

/-!
# Voronoi cells over the rationals

The Voronoi cell of a point `p` of a finite set is the set of the points of the plane that are at
least as near to `p` as to each other point of the set. In a box it is a convex polygon with
rational vertices, the intersection of the box with the half-planes of the perpendicular bisectors.

`voronoiCell` cuts the box by the half-planes, one after another. `IsVoronoiCell` is a decidable
condition that tests the answer for the data at hand.

## Main definitions

* `IsIntersection`: the test that a polygon is the intersection of half-planes.
* `clip`: a polygon cut by a half-plane.
* `nearer`, `boxPlanes`, `voronoiPlanes`: the half-planes of a cell.
* `voronoiCell`, `IsVoronoiCell`, `voronoi`.
-/

namespace PILean.CompGeom

/-! ### A polygon as an intersection of half-planes -/

/-- The test that the convex polygon `vs` is the intersection of the half-planes `hs`: its
vertices are in each half-plane, and each of its sides is on the border of a half-plane that has
some vertex inside. -/
def IsIntersection (hs : List HalfPlane) (vs : List Pt) : Prop :=
  IsConvex vs ∧ (∀ h ∈ hs, ∀ v ∈ vs, h.Contains v) ∧
    ∀ e ∈ edges vs, ∃ h ∈ hs, h.eval e.1 = 0 ∧ h.eval e.2 = 0 ∧ ∃ u ∈ vs, 0 < h.eval u

instance (hs : List HalfPlane) (vs : List Pt) : Decidable (IsIntersection hs vs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The part of a convex polygon in a half-plane: the vertices in it, and the points where its
border crosses a side. -/
def clip (h : HalfPlane) (vs : List Pt) : List Pt :=
  (edges vs).flatMap fun e =>
    let s := h.eval e.1
    let t := h.eval e.2
    let cut : Pt := (e.1.1 + s / (s - t) * (e.2.1 - e.1.1), e.1.2 + s / (s - t) * (e.2.2 - e.1.2))
    if 0 ≤ s then if 0 < s && t < 0 then [e.1, cut] else [e.1]
    else if 0 < t then [cut] else []

/-! ### Voronoi cells -/

/-- The half-plane of the points that are at least as near to `p` as to `q`. -/
def nearer (p q : Pt) : HalfPlane :=
  ⟨2 * (p.1 - q.1), 2 * (p.2 - q.2), q.1 * q.1 + q.2 * q.2 - (p.1 * p.1 + p.2 * p.2)⟩

/-- The four half-planes of the box with the corners `lo` and `hi`. -/
def boxPlanes (lo hi : Pt) : List HalfPlane :=
  [⟨1, 0, -lo.1⟩, ⟨-1, 0, hi.1⟩, ⟨0, 1, -lo.2⟩, ⟨0, -1, hi.2⟩]

/-- The half-planes of the Voronoi cell of `p` in the box: those of the box, and one for each other
point of the set. -/
def voronoiPlanes (lo hi : Pt) (ps : List Pt) (p : Pt) : List HalfPlane :=
  boxPlanes lo hi ++ (ps.filter (· ≠ p)).map (nearer p)

/-- The Voronoi cell of `p` in the box with the corners `lo` and `hi`: its vertices,
counterclockwise. -/
def voronoiCell (lo hi : Pt) (ps : List Pt) (p : Pt) : List Pt :=
  (ps.filter (· ≠ p)).foldl (fun vs q => clip (nearer p q) vs) [lo, (hi.1, lo.2), hi, (lo.1, hi.2)]

/-- The test of a Voronoi cell in a box. -/
def IsVoronoiCell (lo hi : Pt) (ps : List Pt) (p : Pt) (vs : List Pt) : Prop :=
  IsIntersection (voronoiPlanes lo hi ps p) vs

instance (lo hi : Pt) (ps : List Pt) (p : Pt) (vs : List Pt) :
    Decidable (IsVoronoiCell lo hi ps p vs) := inferInstanceAs (Decidable (IsIntersection _ _))

/-- The Voronoi diagram in a box: each point of the set with the vertices of its cell. -/
def voronoi (lo hi : Pt) (ps : List Pt) : List (Pt × List Pt) :=
  ps.map fun p => (p, voronoiCell lo hi ps p)

/-- The test of a Voronoi diagram in a box: each cell passes its own. -/
def IsVoronoi (lo hi : Pt) (ps : List Pt) (cells : List (Pt × List Pt)) : Prop :=
  cells.map (·.1) = ps ∧ ∀ c ∈ cells, IsVoronoiCell lo hi ps c.1 c.2

instance (lo hi : Pt) (ps : List Pt) (cells : List (Pt × List Pt)) :
    Decidable (IsVoronoi lo hi ps cells) := inferInstanceAs (Decidable (_ ∧ _))

end PILean.CompGeom
