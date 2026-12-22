/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Convex

/-!
# Delaunay triangulations over the rationals, with certificates

A triangulation of a finite set of points is a Delaunay triangulation when the circle through the
vertices of each triangle has no point of the set inside. The test needs the sign of one polynomial
(`inCircle`) and no square root, so it is exact.

Four or more points on one empty circle give a cell of the Delaunay subdivision that is not a
triangle. `delaunayCells` gives the cells, which depend only on the set of points. `delaunay` cuts
each cell into triangles from its lowest leftmost vertex, so its result does not depend on the order
of the points.

`IsDelaunay ps ts` is the certificate, a decidable proposition. The algorithm is not verified for
all inputs; the kernel checks its answer for the data at hand.

## Main definitions

* `Triangle`: three points. `Triangle.StrictlyContains`: a point inside.
* `inCircle`: positive when a point is inside the circle through three points.
* `delaunayCells`, `delaunay`, `IsDelaunay`.

## Main results

* `inCircle_eq`: `inCircle` is the difference of the square of the radius and the square of the
  distance from the center, times the area.
* `IsDelaunay.empty`: no point is inside the circle through the vertices of a triangle.
* `cocircular_of_overlap`: two triangles with empty circles that have a common point inside have one
  circle. This is the step from the empty circles to a triangulation.
* `IsDelaunay.disjoint`: two different triangles of the list have no common point inside.

The certificate also compares the area of the triangles with the area of the hull. With
`IsDelaunay.disjoint` this says that the triangles cover the hull; that last step, on measures, is
not a theorem of this module.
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

/-- The point `x` is inside a counterclockwise triangle, not on its border. -/
def StrictlyContains (t : Triangle) (x : Pt) : Prop :=
  0 < area2 t.a t.b x ∧ 0 < area2 t.b t.c x ∧ 0 < area2 t.c t.a x

instance (t : Triangle) (x : Pt) : Decidable (t.StrictlyContains x) :=
  inferInstanceAs (Decidable (_ ∧ _))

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

/-- For the point `o` at equal distances from the three vertices, `inCircle` is the area times the
difference of the square of the radius and the square of the distance from `o`. -/
theorem inCircle_eq (t : Triangle) (o p : Pt) (hb : distSq o t.b = distSq o t.a)
    (hc : distSq o t.c = distSq o t.a) :
    inCircle t p = t.area * (distSq o t.a - distSq o p) := by
  simp only [inCircle, Triangle.area, area2, distSq] at *
  grind

/-- The certificate that two triangles are on two sides of a line: the vertices of `t` are not on
the left of some side of `s`. -/
def Separated (s t : Triangle) : Prop :=
  ∃ e ∈ s.sides, ∀ v ∈ t.toList, area2 e.1 e.2 v ≤ 0

instance (s t : Triangle) : Decidable (Separated s t) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The certificate of a Delaunay triangulation `ts` of the points `ps`.

* Each triangle is counterclockwise, its vertices are points of the set, and no point is inside the
  circle through them.
* Two triangles on one circle are on two sides of a line.
* The areas of the triangles have the sum of the area of the convex hull. -/
def IsDelaunay (ps : List Pt) (ts : List Triangle) : Prop :=
  (∀ t ∈ ts, 0 < t.area ∧ (∀ v ∈ t.toList, v ∈ ps) ∧ ∀ p ∈ ps, inCircle t p ≤ 0) ∧
    ts.Pairwise (fun s t => (∀ v ∈ t.toList, inCircle s v = 0) → Separated s t) ∧
    (ts.map Triangle.area).foldl (· + ·) 0 = polygonArea2 (hull ps)

instance (ps : List Pt) (ts : List Triangle) : Decidable (IsDelaunay ps ts) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- No point of the set is inside the circle through the vertices of a triangle: a point `o` at
equal distances from the vertices is not nearer to a point of the set. -/
theorem IsDelaunay.empty {ps : List Pt} {ts : List Triangle} (h : IsDelaunay ps ts) {t : Triangle}
    (ht : t ∈ ts) {o p : Pt} (hp : p ∈ ps) (hb : distSq o t.b = distSq o t.a)
    (hc : distSq o t.c = distSq o t.a) : distSq o t.a ≤ distSq o p := by
  have h1 := (h.1 t ht).2.2 p hp
  rw [inCircle_eq t o p hb hc] at h1
  have := nonneg_of_mul (h.1 t ht).1 (x := distSq o p - distSq o t.a) (by grind)
  grind

/-- The test is an affine function, less the area times the square of the distance from the
origin. -/
private theorem exists_affine (t : Triangle) : ∃ H : HalfPlane, ∀ x,
    inCircle t x = H.eval x - t.area * (x.1 * x.1 + x.2 * x.2) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := t
  -- the determinants of the squares of the distances from the origin with the coordinates
  let a := a1 * a1 + a2 * a2
  let b := b1 * b1 + b2 * b2
  let c := c1 * c1 + c2 * c2
  refine ⟨⟨a * (b2 - c2) + b * (c2 - a2) + c * (a2 - b2),
    -(a * (b1 - c1) + b * (c1 - a1) + c * (a1 - b1)),
    a * (b1 * c2 - c1 * b2) + b * (c1 * a2 - a1 * c2) + c * (a1 * b2 - b1 * a2)⟩, fun x => ?_⟩
  obtain ⟨x, y⟩ := x
  simp only [HalfPlane.eval, a, b, c, inCircle, Triangle.area, area2]
  grind

/-- The difference of the two tests, each times the area of the other triangle: the squares cancel,
so it is the value of a half-plane. -/
private theorem exists_radical (s t : Triangle) : ∃ H : HalfPlane, ∀ x,
    H.eval x = inCircle t x * s.area - inCircle s x * t.area := by
  obtain ⟨S, hS⟩ := exists_affine s
  obtain ⟨T, hT⟩ := exists_affine t
  refine ⟨⟨T.a * s.area - S.a * t.area, T.b * s.area - S.b * t.area,
    T.c * s.area - S.c * t.area⟩, fun x => ?_⟩
  rw [hS, hT]
  simp only [HalfPlane.eval]
  grind

private theorem eq_zero_of_mul {x d : Rat} (hd : 0 < d) (h : x * d = 0) : x = 0 := by grind

private theorem neg_of_mul {x d : Rat} (hd : 0 < d) (h : x ≤ 0) : 0 ≤ -x * d :=
  Rat.mul_nonneg (by grind) (by grind)

/-- Two triangles with a common point inside, of which each has no vertex of the other inside its
circle, have one circle. -/
theorem cocircular_of_overlap {s t : Triangle} (hs : 0 < s.area) (ht : 0 < t.area)
    (hst : ∀ v ∈ t.toList, inCircle s v ≤ 0) (hts : ∀ v ∈ s.toList, inCircle t v ≤ 0) {x : Pt}
    (hxs : s.StrictlyContains x) (hxt : t.StrictlyContains x) :
    ∀ v ∈ t.toList, inCircle s v = 0 := by
  obtain ⟨H, hH⟩ := exists_radical s t
  have on : ∀ u : Triangle, inCircle u u.a = 0 ∧ inCircle u u.b = 0 ∧ inCircle u u.c = 0 := by
    intro u; simp only [inCircle]; refine ⟨?_, ?_, ?_⟩ <;> grind
  simp only [Triangle.toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hst hts ⊢
  -- `H` is not positive at the vertices of `s`, and not negative at the vertices of `t`
  have sa := neg_of_mul hs hts.1
  have sb := neg_of_mul hs hts.2.1
  have sc := neg_of_mul hs hts.2.2
  have ta := neg_of_mul ht hst.1
  have tb := neg_of_mul ht hst.2.1
  have tc := neg_of_mul ht hst.2.2
  have hsa := hH s.a; have hsb := hH s.b; have hsc := hH s.c
  have hta := hH t.a; have htb := hH t.b; have htc := hH t.c
  rw [(on s).1] at hsa; rw [(on s).2.1] at hsb; rw [(on s).2.2] at hsc
  rw [(on t).1] at hta; rw [(on t).2.1] at htb; rw [(on t).2.2] at htc
  -- so it is zero at `x`, and then at the vertices of `t`
  have e1 := H.eval_mul_area2 s.a s.b s.c x
  have e2 := H.eval_mul_area2 t.a t.b t.c x
  obtain ⟨s1, s2, s3⟩ := hxs
  obtain ⟨t1, t2, t3⟩ := hxt
  have p1 := Rat.mul_nonneg (show 0 ≤ -H.eval s.a by grind) (Std.le_of_lt s2)
  have p2 := Rat.mul_nonneg (show 0 ≤ -H.eval s.b by grind) (Std.le_of_lt s3)
  have p3 := Rat.mul_nonneg (show 0 ≤ -H.eval s.c by grind) (Std.le_of_lt s1)
  have q1 := Rat.mul_nonneg (show 0 ≤ H.eval t.a by grind) (Std.le_of_lt t2)
  have q2 := Rat.mul_nonneg (show 0 ≤ H.eval t.b by grind) (Std.le_of_lt t3)
  have q3 := Rat.mul_nonneg (show 0 ≤ H.eval t.c by grind) (Std.le_of_lt t1)
  have hx1 : 0 ≤ -H.eval x := nonneg_of_mul hs (by simp only [Triangle.area]; grind)
  have hx2 : 0 ≤ H.eval x := nonneg_of_mul ht (by simp only [Triangle.area]; grind)
  have hx : H.eval x = 0 := by grind
  rw [hx] at e2
  refine ⟨eq_zero_of_mul ht ?_, eq_zero_of_mul ht ?_, eq_zero_of_mul ht ?_⟩
  · have := eq_zero_of_mul t2 (x := H.eval t.a) (by grind); grind
  · have := eq_zero_of_mul t3 (x := H.eval t.b) (by grind); grind
  · have := eq_zero_of_mul t1 (x := H.eval t.c) (by grind); grind

/-- Two triangles on two sides of a line have no common point inside. -/
theorem Separated.disjoint {s t : Triangle} (h : Separated s t) (ht : 0 < t.area) (x : Pt) :
    ¬ (s.StrictlyContains x ∧ t.StrictlyContains x) := by
  rintro ⟨hs, ⟨t1, t2, t3⟩⟩
  obtain ⟨e, he, hv⟩ := h
  have hx : 0 < area2 e.1 e.2 x := by
    simp only [Triangle.sides, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h <;> subst h
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  simp only [Triangle.toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hv
  have e1 := (HalfPlane.leftOf e.1 e.2).eval_mul_area2 t.a t.b t.c x
  simp only [HalfPlane.eval_leftOf] at e1
  have p1 := neg_of_mul t2 hv.1
  have p2 := neg_of_mul t3 hv.2.1
  have p3 := neg_of_mul t1 hv.2.2
  have := Rat.mul_pos hx ht
  simp only [Triangle.area] at this
  grind

/-- Two different triangles of a Delaunay triangulation have no common point inside. -/
theorem IsDelaunay.disjoint {ps : List Pt} {ts : List Triangle} (h : IsDelaunay ps ts) :
    ts.Pairwise fun s t => ∀ x, ¬ (s.StrictlyContains x ∧ t.StrictlyContains x) := by
  refine h.2.1.imp_of_mem fun {s t} hs ht hsep x hx => ?_
  obtain ⟨as, vs, es⟩ := h.1 s hs
  obtain ⟨a, vt, et⟩ := h.1 t ht
  exact (hsep (cocircular_of_overlap as a (fun v hv => es v (vt v hv))
    (fun v hv => et v (vs v hv)) hx.1 hx.2)).disjoint a x hx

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
