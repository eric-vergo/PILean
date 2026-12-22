/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Geometry

/-!
# Convex polygons over the rationals, with certificates

The convex hull of a finite set of rational points, and the Minkowski sum of two sets. An algorithm
finds the vertices,
    and a decidable proposition says what a correct answer is: `IsHull ps vs` for the
hull. The algorithm is not verified for all inputs; the kernel checks its answer for the data at
    hand
(`decide +kernel`), and the theorems say what a checked answer means.

A convex polygon is the list of its vertices, counterclockwise,
    without its repeated first vertex and
without a vertex inside a side.

## Main definitions

* `Pt`, `area2`: a rational point, and two times the signed area of a triangle.
* `HalfPlane`: an inequality `0 ≤ a x + b y + c`.
* `IsConvex`, `InPolygon`: a list of vertices is a convex polygon; a point is in it.
* `hull`, `IsHull`: the vertices of the convex hull, and the certificate.
* `minkowski`: the vertices of the Minkowski sum.

## Main results

* `InPolygon.eval_nonneg`: a half-plane that contains the vertices of a convex polygon contains the
  polygon.
* `IsHull.halfPlane_iff`: a half-plane contains the points if and only if it contains the vertices.
  So the points and the vertices have one convex hull.
* `IsHull.halfPlane_minkowski`: a half-plane contains the sum if and only if it contains each sum of
  two points.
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

/-- The half-plane on the left of the line from `v` to `w`. -/
def leftOf (v w : Pt) : HalfPlane :=
  ⟨-(w.2 - v.2), w.1 - v.1, (w.2 - v.2) * v.1 - (w.1 - v.1) * v.2⟩

/-- The value of `leftOf v w` is two times the area of the triangle on `v` and `w`. -/
theorem eval_leftOf (v w x : Pt) : (leftOf v w).eval x = area2 v w x := by
  simp only [leftOf, eval, area2]; grind

/-- The value of an inequality in a triangle, from its values at the three vertices. -/
theorem eval_mul_area2 (h : HalfPlane) (a b c x : Pt) :
    h.eval x * area2 a b c =
      h.eval a * area2 b c x + h.eval b * area2 c a x + h.eval c * area2 a b x := by
  simp only [eval, area2]; grind

end HalfPlane

/-- A factor of a product that is not negative is not negative, when the other factor is
positive. -/
theorem nonneg_of_mul {x d : Rat} (hd : 0 < d) (h : 0 ≤ x * d) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have : 0 < -x * d := Rat.mul_pos (by grind) hd
    grind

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

/-- The list is a convex polygon, counterclockwise: it has at least three vertices,
    the triangles from
its first vertex are positive, and every vertex that is not on a side is strictly on its left. -/
def IsConvex (vs : List Pt) : Prop :=
  3 ≤ vs.length ∧ (∀ t ∈ fan vs, 0 < area2 t.1 t.2.1 t.2.2) ∧
    ∀ e ∈ edges vs, ∀ u ∈ vs, u = e.1 ∨ u = e.2 ∨ 0 < area2 e.1 e.2 u

instance (vs : List Pt) : Decidable (IsConvex vs) := inferInstanceAs (Decidable (_ ∧ _))

private theorem exists_fanFrom (v x : Pt) : ∀ (prev : Pt) (ws : List Pt), ws ≠ [] →
    0 ≤ area2 v prev x → (∀ e ∈ edgesFrom v prev ws, 0 ≤ area2 e.1 e.2 x) →
    ∃ t ∈ fanFrom v prev ws, 0 ≤ area2 t.1 t.2.1 x ∧ 0 ≤ area2 t.2.1 t.2.2 x ∧
      0 ≤ area2 t.2.2 t.1 x
  | _, [], h, _, _ => absurd rfl h
  | prev, w :: ws, _, h0, he => by
    have h1 := he (prev, w) (by simp [edgesFrom])
    by_cases hw : 0 ≤ area2 w v x
    · exact ⟨(v, prev, w), by simp [fanFrom], h0, h1, hw⟩
    · have hw' : 0 ≤ area2 v w x := by
        have : area2 v w x = -area2 w v x := by simp only [area2]; grind
        grind
      cases ws with
      | nil => exact absurd (he (w, v) (by simp [edgesFrom])) hw
      | cons y ys =>
        obtain ⟨t, ht, h⟩ := exists_fanFrom v x w (y :: ys) (by simp) hw'
          fun e h => he e (by simp only [edgesFrom, List.mem_cons] at h ⊢; exact .inr h)
        exact ⟨t, by simp only [fanFrom, List.mem_cons] at ht ⊢; exact .inr ht, h⟩

private theorem mem_of_fanFrom {v prev : Pt} {ws : List Pt} {t : Pt × Pt × Pt}
    (h : t ∈ fanFrom v prev ws) : t.1 = v ∧ t.2.1 ∈ prev :: ws ∧ t.2.2 ∈ ws := by
  induction ws generalizing prev with
  | nil => simp [fanFrom] at h
  | cons w ws ih =>
    simp only [fanFrom, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · have := ih h
      refine ⟨this.1, ?_, by simp [this.2.2]⟩
      have := this.2.1
      simp only [List.mem_cons] at this ⊢
      exact .inr this

/-- The vertices of a triangle of the fan are vertices of the polygon. -/
theorem mem_of_fan {vs : List Pt} {t : Pt × Pt × Pt} (h : t ∈ fan vs) :
    t.1 ∈ vs ∧ t.2.1 ∈ vs ∧ t.2.2 ∈ vs := by
  match vs with
  | [] | [_] => simp [fan] at h
  | v :: w :: vs =>
    have := mem_of_fanFrom h
    refine ⟨by simp [this.1], List.mem_cons_of_mem _ this.2.1, ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.2.2)

/-- A point of a convex polygon is in a triangle from the first vertex to a side. -/
theorem InPolygon.exists_fan {vs : List Pt} {x : Pt} (hc : IsConvex vs) (hx : InPolygon vs x) :
    ∃ t ∈ fan vs, 0 ≤ area2 t.1 t.2.1 x ∧ 0 ≤ area2 t.2.1 t.2.2 x ∧ 0 ≤ area2 t.2.2 t.1 x := by
  match vs with
  | [] | [_] | [_, _] => simp [IsConvex] at hc
  | v :: w :: y :: ys =>
    exact exists_fanFrom v x w (y :: ys) (by simp) (hx (v, w) (by simp [edges, edgesFrom]))
      fun e h => hx e (by
        simp only [edges]
        rw [edgesFrom]
        exact List.mem_cons_of_mem _ h)

/-- A half-plane that contains the vertices of a convex polygon contains each point of it. -/
theorem InPolygon.eval_nonneg {vs : List Pt} {x : Pt} (hc : IsConvex vs) (hx : InPolygon vs x)
    (h : HalfPlane) (hv : ∀ v ∈ vs, h.Contains v) : h.Contains x := by
  obtain ⟨t, ht, h1, h2, h3⟩ := hx.exists_fan hc
  have hm := mem_of_fan ht
  refine nonneg_of_mul (hc.2.1 t ht) ?_
  rw [h.eval_mul_area2 t.1 t.2.1 t.2.2 x]
  have a := Rat.mul_nonneg (hv _ hm.1) h2
  have b := Rat.mul_nonneg (hv _ hm.2.1) h3
  have c := Rat.mul_nonneg (hv _ hm.2.2) h1
  grind

/-! ### The convex hull -/

/-- The certificate of a hull: `vs` are the vertices of the convex hull of `ps`. The hull can be a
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

/-- The vertices of a hull are points of the set. -/
theorem IsHull.subset {ps vs : List Pt} (h : IsHull ps vs) : ∀ v ∈ vs, v ∈ ps := by
  match vs with
  | [] => simp
  | [v] => simpa using h.1
  | [v, w] => simpa using ⟨h.1.1, h.1.2.1⟩
  | _ :: _ :: _ :: _ => exact h.2.1

/-- A half-plane contains the points if and only if it contains the vertices of their hull: the
    points
and the vertices have one convex hull. -/
theorem IsHull.halfPlane_iff {ps vs : List Pt} (h : IsHull ps vs) (H : HalfPlane) :
    (∀ p ∈ ps, H.Contains p) ↔ ∀ v ∈ vs, H.Contains v := by
  refine ⟨fun hp v hv => hp v (h.subset v hv), fun hv p hp => ?_⟩
  match vs with
  | [] => rw [show ps = [] from h] at hp; simp at hp
  | [v] => rw [h.2 p hp]; exact hv v (by simp)
  | [v, w] =>
    obtain ⟨h0, h1, h2⟩ := h.2 p hp
    refine nonneg_of_mul h.1.2.2 ?_
    have a := Rat.mul_nonneg (hv v (by simp)) h2
    have b := Rat.mul_nonneg (hv w (by simp)) h1
    have e : H.eval p * distSq w v =
        H.eval v * ((p.1 - w.1) * (v.1 - w.1) + (p.2 - w.2) * (v.2 - w.2)) +
          H.eval w * ((p.1 - v.1) * (w.1 - v.1) + (p.2 - v.2) * (w.2 - v.2)) := by
      simp only [HalfPlane.eval, distSq, area2] at h0 ⊢; grind
    grind
  | _ :: _ :: _ :: _ => exact (h.2.2 p hp).eval_nonneg h.1 H hv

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

/-- The vertices of the convex hull,
    counterclockwise from the lowest leftmost point: the chain below
the points, then the chain above them. -/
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
    Its
certificate is `IsHull (sums ps qs) (minkowski ps qs)`. -/
def minkowski (ps qs : List Pt) : List Pt := hull (sums ps qs)

/-- A half-plane contains the vertices of the Minkowski sum if and only if it contains each sum of a
point of the one set and a point of the other. -/
theorem IsHull.halfPlane_minkowski {ps qs vs : List Pt} (h : IsHull (sums ps qs) vs)
    (H : HalfPlane) :
    (∀ v ∈ vs, H.Contains v) ↔ ∀ p ∈ ps, ∀ q ∈ qs, H.Contains (p.1 + q.1, p.2 + q.2) := by
  rw [← h.halfPlane_iff]
  simp only [sums, List.mem_flatMap, List.mem_map]
  exact ⟨fun h p hp q hq => h _ ⟨p, hp, q, hq, rfl⟩, by
    rintro h _ ⟨p, hp, q, hq, rfl⟩; exact h p hp q hq⟩

/-- Two times the area of the polygon with the vertices `vs`: the sum over its fan. -/
def polygonArea2 (vs : List Pt) : Rat :=
  ((fan vs).map fun t => area2 t.1 t.2.1 t.2.2).foldl (· + ·) 0

end PILean.CompGeom
