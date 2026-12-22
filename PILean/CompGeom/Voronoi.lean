/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Convex

/-!
# Voronoi cells over the rationals, with certificates

The Voronoi cell of a point `p` of a finite set is the set of the points of the plane that are at
least as near to `p` as to each other point of the set. In a box it is a convex polygon with
    rational
vertices, the intersection of the box with the half-planes of the perpendicular bisectors.

`voronoiCell` cuts the box by the half-planes,
    one after another. `IsVoronoiCell` is the certificate,
a decidable proposition,
    and `IsVoronoiCell.mem_iff` says what it means: a point is in the polygon if
and only if it is in the box and `p` is a nearest point of the set. The algorithm is not verified
    for
all inputs; the kernel checks its answer for the data at hand.

## Main definitions

* `IsIntersection`: the certificate that a polygon is the intersection of half-planes.
* `clip`: a polygon cut by a half-plane.
* `nearer`, `boxPlanes`, `voronoiPlanes`: the half-planes of a cell.
* `voronoiCell`, `IsVoronoiCell`, `voronoi`.

## Main results

* `IsIntersection.mem_iff`: a point is in the polygon if and only if it is in each half-plane.
* `IsVoronoiCell.mem_iff`: the polygon is the Voronoi cell in the box.
* `exists_nearest`: each point has a nearest point of the set, so the cells cover the box.
-/

namespace PILean.CompGeom

/-! ### A polygon as an intersection of half-planes -/

/-- The certificate that the convex polygon `vs` is the intersection of the half-planes `hs`: its
vertices are in each half-plane, and each of its sides is on the border of a half-plane that has
some vertex inside. -/
def IsIntersection (hs : List HalfPlane) (vs : List Pt) : Prop :=
  IsConvex vs ∧ (∀ h ∈ hs, ∀ v ∈ vs, h.Contains v) ∧
    ∀ e ∈ edges vs, ∃ h ∈ hs, h.eval e.1 = 0 ∧ h.eval e.2 = 0 ∧ ∃ u ∈ vs, 0 < h.eval u

instance (hs : List HalfPlane) (vs : List Pt) : Decidable (IsIntersection hs vs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A point is in the polygon if and only if it is in each of the half-planes. -/
theorem IsIntersection.mem_iff {hs : List HalfPlane} {vs : List Pt} (h : IsIntersection hs vs)
    (x : Pt) : InPolygon vs x ↔ ∀ H ∈ hs, H.Contains x := by
  refine ⟨fun hx H hH => hx.eval_nonneg h.1 H (h.2.1 H hH), fun hx e he => ?_⟩
  obtain ⟨H, hH, h1, h2, u, hu, hpos⟩ := h.2.2 e he
  have hA : 0 < area2 e.1 e.2 u := by
    rcases h.1.2.2 e he u hu with h' | h' | h'
    · rw [h', h1] at hpos; grind
    · rw [h', h2] at hpos; grind
    · exact h'
  -- the inequality is a positive multiple of the one of the side
  have key : H.eval x * area2 e.1 e.2 u = area2 e.1 e.2 x * H.eval u := by
    have a := H.eval_mul_area2 e.1 e.2 u x
    rw [h1, h2] at a; grind
  refine nonneg_of_mul hpos ?_
  rw [← key]
  exact Rat.mul_nonneg (hx H hH) (Std.le_of_lt hA)

/-- The part of a convex polygon in a half-plane: the vertices in it,
    and the points where its border
crosses a side. -/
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

/-- What `nearer` is: a comparison of the squares of two distances. -/
theorem nearer_contains (p q x : Pt) : (nearer p q).Contains x ↔ distSq x p ≤ distSq x q := by
  have : (nearer p q).eval x = distSq x q - distSq x p := by
    simp only [nearer, HalfPlane.eval, distSq]; grind
  simp only [HalfPlane.Contains, this]
  constructor <;> intro h <;> grind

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

/-- The certificate of a Voronoi cell in a box. -/
def IsVoronoiCell (lo hi : Pt) (ps : List Pt) (p : Pt) (vs : List Pt) : Prop :=
  IsIntersection (voronoiPlanes lo hi ps p) vs

instance (lo hi : Pt) (ps : List Pt) (p : Pt) (vs : List Pt) :
    Decidable (IsVoronoiCell lo hi ps p vs) := inferInstanceAs (Decidable (IsIntersection _ _))

/-- A point is in a certified cell if and only if it is in the box and no point of the set is nearer
    to
it than `p`. -/
theorem IsVoronoiCell.mem_iff {lo hi : Pt} {ps : List Pt} {p : Pt} {vs : List Pt}
    (h : IsVoronoiCell lo hi ps p vs) (x : Pt) :
    InPolygon vs x ↔ (lo.1 ≤ x.1 ∧ x.1 ≤ hi.1 ∧ lo.2 ≤ x.2 ∧ x.2 ≤ hi.2) ∧
      ∀ q ∈ ps, distSq x p ≤ distSq x q := by
  rw [IsIntersection.mem_iff h]
  simp only [voronoiPlanes, boxPlanes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro H
    have h1 := H _ (.inl (.inl rfl))
    have h2 := H _ (.inl (.inr (.inl rfl)))
    have h3 := H _ (.inl (.inr (.inr (.inl rfl))))
    have h4 := H _ (.inl (.inr (.inr (.inr rfl))))
    simp only [HalfPlane.Contains, HalfPlane.eval] at h1 h2 h3 h4
    refine ⟨⟨by grind, by grind, by grind, by grind⟩, fun q hq => ?_⟩
    by_cases e : q = p
    · rw [e]; exact Std.le_refl _
    · exact (nearer_contains p q x).mp (H _ (.inr ⟨q, ⟨hq, e⟩, rfl⟩))
  · rintro ⟨⟨h1, h2, h3, h4⟩, hq⟩ H (h | ⟨q, ⟨hm, -⟩, rfl⟩)
    · rcases h with h | h | h | h <;> subst h <;>
        simp only [HalfPlane.Contains, HalfPlane.eval] <;> grind
    · exact (nearer_contains p q x).mpr (hq q hm)

/-- Each point of the plane has a nearest point in a set that is not empty. So the cells of the
    points of
the set cover the box. -/
theorem exists_nearest (x : Pt) : ∀ ps : List Pt, ps ≠ [] →
    ∃ p ∈ ps, ∀ q ∈ ps, distSq x p ≤ distSq x q
  | [], h => absurd rfl h
  | [p], _ => ⟨p, by simp, by simp [Std.le_refl]⟩
  | p :: q :: ps, _ => by
    obtain ⟨r, hr, h⟩ := exists_nearest x (q :: ps) (by simp)
    by_cases hp : distSq x p ≤ distSq x r
    · refine ⟨p, by simp, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with hs | hs
      · rw [hs]; exact Std.le_refl _
      · have := h s hs; grind
    · refine ⟨r, List.mem_cons_of_mem _ hr, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with hs | hs
      · rw [hs]; grind
      · exact h s hs

/-- The Voronoi diagram in a box: each point of the set with the vertices of its cell. -/
def voronoi (lo hi : Pt) (ps : List Pt) : List (Pt × List Pt) :=
  ps.map fun p => (p, voronoiCell lo hi ps p)

/-- The certificate of a Voronoi diagram in a box: each cell is one. -/
def IsVoronoi (lo hi : Pt) (ps : List Pt) (cells : List (Pt × List Pt)) : Prop :=
  cells.map (·.1) = ps ∧ ∀ c ∈ cells, IsVoronoiCell lo hi ps c.1 c.2

instance (lo hi : Pt) (ps : List Pt) (cells : List (Pt × List Pt)) :
    Decidable (IsVoronoi lo hi ps cells) := inferInstanceAs (Decidable (_ ∧ _))

end PILean.CompGeom
