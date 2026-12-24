/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Interval.Set.Defs
import PILeanMathlib.ConvexHull
import PILeanMathlib.Triangle

/-!
# Voronoi diagrams and Delaunay triangulations of finite sets of Mathlib

A finite set of rational points draws its Voronoi diagram in a box, and a Delaunay triangulation:

```
def sites : Finset (ℚ × ℚ) := {(1, 1), (6, 2), (3, 5), (7, 6)}

def picture : Picture ℚ where
  elems := [sites.drawVoronoi (0, 0) (8, 7), sites.drawDelaunay, sites.drawSites]
```

Mathlib has no Voronoi diagram and no Delaunay triangulation. The theorems say with Mathlib's
Euclidean distance and Mathlib's circumsphere what the pictures show:

* the cell of a site `p` is the set of the points of the box for which `p` is a nearest site
  (`region_voronoi`), and the cells cover the box (`iUnion_voronoi`);
* a triangle of the triangulation has its vertices in the set, and no site is inside its
  circumsphere (`IsDelaunay.empty_circumsphere`)
  two different triangles have no common point
  inside (`IsDelaunay.disjoint` of PILean, for rational points).

No theorem here says that the triangles fill the convex hull of the sites.

## Main definitions

* `Triangle.toMathlib`: a triangle with positive area as an `Affine.Triangle ℝ Plane`.
* `Finset.drawVoronoi`, `Finset.drawVoronoiCell`, `Finset.drawDelaunay`, `Finset.drawEmptyCircles`.

## Main results

* `IsIntersection.region_eq`: a certified intersection of half-planes.
* `IsVoronoiCell.region_eq`, `Finset.region_voronoi`, `Finset.iUnion_voronoi`: Voronoi cells.
* `IsDelaunay.empty_circumsphere`, `Finset.empty_circumsphere`: the empty circle property.
-/

namespace PILean.CompGeom

open PILean.Picture RealScalar

/-! ### Half-planes -/

/-- A half-plane in the real plane. -/
def HalfPlane.evalR (h : HalfPlane) (x : ℝ × ℝ) : ℝ := h.a * x.1 + h.b * x.2 + h.c

theorem HalfPlane.evalR_toReal (h : HalfPlane) (x : Pt) : h.evalR (toReal x) = h.eval x := by
  simp [evalR, eval]

theorem HalfPlane.convexR (h : HalfPlane) : Convex ℝ {x | 0 ≤ h.evalR x} := by
  intro x hx y hy s t hs ht e
  simp only [Set.mem_ofPred_eq] at *
  have : h.evalR (s • x + t • y) = s * h.evalR x + t * h.evalR y := by
    simp only [evalR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (h.c : ℝ) * e.symm
  rw [this]
  positivity

/-- A certified intersection of half-planes is their intersection in the real plane. -/
theorem IsIntersection.region_eq {hs : List HalfPlane} {vs : List Pt} (h : IsIntersection hs vs) :
    region vs = {x | ∀ H ∈ hs, 0 ≤ H.evalR x} := by
  ext x
  constructor
  · intro hx H hH
    refine convexHull_min ?_ H.convexR hx
    rintro _ ⟨u, hu, rfl⟩
    change 0 ≤ H.evalR _
    rw [H.evalR_toReal]
    exact_mod_cast h.2.1 H hH u hu
  · intro hx
    refine (IsConvex.mem_region h.1 x).2 fun e he => ?_
    obtain ⟨H, hH, h1, h2, u, hu, hpos⟩ := h.2.2 e he
    have hA : 0 < area2 e.1 e.2 u := by
      rcases h.1.2.2 e he u hu with h' | h' | h'
      · rw [h', h1] at hpos
        exact absurd hpos (lt_irrefl _)
      · rw [h', h2] at hpos
        exact absurd hpos (lt_irrefl _)
      · exact h'
    have hA' : 0 < area2R (toReal e.1) (toReal e.2) (toReal u) := by
      rw [area2R_toReal]
      exact_mod_cast hA
    have hpos' : 0 < H.evalR (toReal u) := by rw [H.evalR_toReal]; exact_mod_cast hpos
    have h1' : H.evalR (toReal e.1) = 0 := by rw [H.evalR_toReal, h1]; simp
    have h2' : H.evalR (toReal e.2) = 0 := by rw [H.evalR_toReal, h2]; simp
    have key : area2R (toReal e.1) (toReal e.2) x * H.evalR (toReal u) =
        H.evalR x * area2R (toReal e.1) (toReal e.2) (toReal u) := by
      have : H.evalR x * area2R (toReal e.1) (toReal e.2) (toReal u) =
          H.evalR (toReal e.1) * area2R (toReal e.2) (toReal u) x +
          H.evalR (toReal e.2) * area2R (toReal u) (toReal e.1) x +
          H.evalR (toReal u) * area2R (toReal e.1) (toReal e.2) x := by
        simp only [HalfPlane.evalR, area2R]
        ring
      rw [this, h1', h2']
      ring
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hpos'
    rw [key] at this
    exact absurd (mul_nonneg (hx H hH) hA'.le) (not_le.2 this)

/-! ### Voronoi cells -/

/-- A point of `ℝ × ℝ` in the Euclidean plane, whose distance is the usual one. The distance of
`ℝ × ℝ` is that of the maximum of the coordinates. -/
noncomputable def toPlane (x : ℝ × ℝ) : Plane := !₂[x.1, x.2]

/-- A rational point goes to the Euclidean plane in one way. -/
theorem toPlane_toReal (p : Pt) : toPlane (toReal p) = realPoint p := rfl

/-- A certified cell is the Voronoi cell of `p` in the box: the points of the box for which `p` is a
nearest point of the set, in Mathlib's Euclidean distance. -/
theorem IsVoronoiCell.region_eq {lo hi : Pt} {ps : List Pt} {p : Pt} {vs : List Pt}
    (h : IsVoronoiCell lo hi ps p vs) :
    region vs = Set.Icc (toReal lo) (toReal hi) ∩
      {x | ∀ q ∈ ps,
        dist (toPlane x) (toPlane (toReal p)) ≤ dist (toPlane x) (toPlane (toReal q))} := by
  have near : ∀ (q : Pt) (x : ℝ × ℝ), 0 ≤ (nearer p q).evalR x ↔
      dist (toPlane x) (toPlane (toReal p)) ≤ dist (toPlane x) (toPlane (toReal q)) := by
    intro q x
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
    have d : ∀ r : Pt, dist (toPlane x) (toPlane (toReal r)) ^ 2 =
        (x.1 - r.1) ^ 2 + (x.2 - r.2) ^ 2 := by
      intro r
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two, toPlane, Real.dist_eq, sq_abs]
    rw [d, d]
    have : (nearer p q).evalR x =
        (x.1 - q.1) ^ 2 + (x.2 - q.2) ^ 2 - ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) := by
      simp only [nearer, HalfPlane.evalR]
      push_cast
      ring
    rw [this, sub_nonneg]
  rw [IsIntersection.region_eq h]
  ext x
  simp only [voronoiPlanes, boxPlanes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_Icc, Prod.le_def, toReal_fst, toReal_snd]
  constructor
  · intro H
    have h1 : (lo.1 : ℝ) ≤ x.1 := by simpa [HalfPlane.evalR] using H _ (.inl (.inl rfl))
    have h2 : x.1 ≤ (hi.1 : ℝ) := by simpa [HalfPlane.evalR] using H _ (.inl (.inr (.inl rfl)))
    have h3 : (lo.2 : ℝ) ≤ x.2 := by
      simpa [HalfPlane.evalR] using H _ (.inl (.inr (.inr (.inl rfl))))
    have h4 : x.2 ≤ (hi.2 : ℝ) := by
      simpa [HalfPlane.evalR] using H _ (.inl (.inr (.inr (.inr rfl))))
    refine ⟨⟨⟨h1, h3⟩, h2, h4⟩, fun q hq => ?_⟩
    by_cases e : q = p
    · rw [e]
    · exact (near q x).1 (H _ (.inr ⟨q, ⟨hq, e⟩, rfl⟩))
  · rintro ⟨⟨⟨h1, h3⟩, h2, h4⟩, hq⟩ H (h | ⟨q, ⟨hm, -⟩, rfl⟩)
    · rcases h with h | h | h | h <;> subst h <;> simpa [HalfPlane.evalR]
    · exact (near q x).2 (hq q hm)

/-- The Voronoi diagram of the set in the box with the corners `lo` and `hi`, drawn: a polygon for
each site, in the lexicographic order of the sites. `cellTint` gives the color of the cell with each
number. -/
def _root_.Finset.drawVoronoi (s : Finset (ℚ × ℚ)) (lo hi : Pt)
    (cellTint : ℕ → Option Ink := fun _ => none) : Elem ℚ :=
  CompGeom.drawVoronoi lo hi s.toPoints cellTint

/-- The Voronoi cell of the site `p` in the box with the corners `lo` and `hi`, drawn. A point that
is not in the set is a problem of the picture. -/
def _root_.Finset.drawVoronoiCell (s : Finset (ℚ × ℚ)) (lo hi p : Pt) : Elem ℚ :=
  let vs := voronoiCell lo hi s.toPoints p
  Impl.certified (decide (p ∈ s.toPoints) && decide (IsVoronoiCell lo hi s.toPoints p vs))
    "a Voronoi cell" (polygonPath vs)

/-- The cells of the diagram are those of the sites: each polygon is the set of the points of the
box for which its site is a nearest one. -/
theorem _root_.Finset.region_voronoi {s : Finset (ℚ × ℚ)} {lo hi : Pt}
    (h : IsVoronoi lo hi s.toPoints (voronoi lo hi s.toPoints)) :
    ∀ c ∈ voronoi lo hi s.toPoints, c.1 ∈ s ∧ region c.2 = Set.Icc (toReal lo) (toReal hi) ∩
      {x | ∀ q ∈ s, dist (toPlane x) (realPoint c.1) ≤ dist (toPlane x) (realPoint q)} := by
  intro c hc
  constructor
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact (s.mem_toPoints p).1 hp
  · rw [(h.2 c hc).region_eq]
    simp only [Finset.mem_toPoints, toPlane_toReal]

/-- The cells cover the box. -/
theorem _root_.Finset.iUnion_voronoi {s : Finset (ℚ × ℚ)} {lo hi : Pt} (hs : s.Nonempty)
    (h : IsVoronoi lo hi s.toPoints (voronoi lo hi s.toPoints)) :
    ⋃ c ∈ voronoi lo hi s.toPoints, region c.2 = Set.Icc (toReal lo) (toReal hi) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc, hx⟩
    rw [(Finset.region_voronoi h c hc).2] at hx
    exact hx.1
  · intro hx
    obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun q => dist (toPlane x) (realPoint q)) hs
    have hc : (p, voronoiCell lo hi s.toPoints p) ∈ voronoi lo hi s.toPoints :=
      List.mem_map.2 ⟨p, (s.mem_toPoints p).2 hp, rfl⟩
    refine ⟨_, hc, ?_⟩
    rw [(Finset.region_voronoi h _ hc).2]
    exact ⟨hx, hmin⟩

/-! ### Delaunay triangulations -/

/-- A triangle with positive area, as a triangle of Mathlib in the Euclidean plane. -/
noncomputable def Triangle.toMathlib (t : Triangle) (h : 0 < t.area) : Affine.Triangle ℝ Plane :=
  Geo.Tri.toAffine (⟨t.a, t.b, t.c⟩ : Geo.Tri ℚ) (by
    rw [Geo.Tri.ok_iff]
    have : ((t.area : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simpa [Geo.collinear, Vec.vsub, Triangle.area, area2] using this)

/-- The empty circle property: a triangle of a certified Delaunay triangulation has its vertices in
the set, and no point of the set is inside its circumsphere. -/
theorem IsDelaunay.empty_circumsphere {ps : List Pt} {ts : List Triangle} (h : IsDelaunay ps ts)
    {t : Triangle} (ht : t ∈ ts) :
    (∀ i, ∃ p ∈ ps, (t.toMathlib (h.1 t ht).1).points i = realPoint p) ∧
      ∀ p ∈ ps, (t.toMathlib (h.1 t ht).1).circumradius ≤
        dist (realPoint p) (t.toMathlib (h.1 t ht).1).circumcenter := by
  obtain ⟨ha, hv, -⟩ := h.1 t ht
  simp only [Triangle.toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hv
  constructor
  · intro i
    fin_cases i
    · exact ⟨_, hv.1, rfl⟩
    · exact ⟨_, hv.2.1, rfl⟩
    · exact ⟨_, hv.2.2, rfl⟩
  intro p hp
  set T := t.toMathlib ha with hT
  let o : Pt := Geo.circumcenter t.a t.b t.c
  have ho : realPoint o = T.circumcenter := Geo.Tri.circumcenter_eq (K := ℚ) ⟨t.a, t.b, t.c⟩ _
  have hd (q r : Pt) : dist (realPoint q) (realPoint r) ^ 2 = (distSq r q : ℚ) := by
    rw [dist_realPoint_sq]
    simp [Geo.radiusSq, val_vnormSq, Vec.vsub, distSq]
    ring
  have hr (i : Fin 3) : dist (T.points i) (realPoint o) = T.circumradius := by
    rw [ho]
    exact T.dist_circumcenter_eq_circumradius i
  have ra : dist (realPoint t.a) (realPoint o) = T.circumradius := hr 0
  have rb : dist (realPoint t.b) (realPoint o) = T.circumradius := hr 1
  have rc : dist (realPoint t.c) (realPoint o) = T.circumradius := hr 2
  have hb : distSq o t.b = distSq o t.a := by
    have := (hd t.b o).symm.trans ((congrArg (· ^ 2) (rb.trans ra.symm)).trans (hd t.a o))
    exact_mod_cast this
  have hc : distSq o t.c = distSq o t.a := by
    have := (hd t.c o).symm.trans ((congrArg (· ^ 2) (rc.trans ra.symm)).trans (hd t.a o))
    exact_mod_cast this
  have key := h.empty ht hp hb hc
  rw [← ho, ← ra, ← sq_le_sq₀ dist_nonneg dist_nonneg, hd, hd]
  exact_mod_cast key

/-- The empty circle property for a finite set: no point of the set is inside the circumsphere of a
triangle of its certified Delaunay triangulation. -/
theorem _root_.Finset.empty_circumsphere {s : Finset (ℚ × ℚ)}
    (h : IsDelaunay s.toPoints (delaunay s.toPoints)) :
    ∀ t ∈ delaunay s.toPoints, ∃ h : 0 < t.area, ∀ p ∈ s,
      (t.toMathlib h).circumradius ≤ dist (realPoint p) (t.toMathlib h).circumcenter :=
  fun t ht => ⟨(h.1 t ht).1, fun p hp =>
    (h.empty_circumsphere ht).2 p ((s.mem_toPoints p).2 hp)⟩

/-- The Delaunay triangulation of the set, drawn: its sides as one path. -/
def _root_.Finset.drawDelaunay (s : Finset (ℚ × ℚ)) : Elem ℚ := CompGeom.drawDelaunay s.toPoints

/-- The circumcircles of the triangles of the Delaunay triangulation, drawn: no site is inside
one. -/
def _root_.Finset.drawEmptyCircles (s : Finset (ℚ × ℚ)) : Elem ℚ :=
  CompGeom.drawEmptyCircles s.toPoints

end PILean.CompGeom
