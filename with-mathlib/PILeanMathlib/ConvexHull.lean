/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import PILean.CompGeom.Draw

/-!
# Convex hulls and Minkowski sums of Mathlib, drawn

A finite set of rational points, `s : Finset (ℚ × ℚ)`, draws its convex hull:

```
def sites : Finset (ℚ × ℚ) := {(0, 0), (4, 1), (2, 2), (1, 4)}

def picture : Picture ℚ where
  elems := [sites.drawHull, sites.drawSites]
```

The picture computes the vertices of the hull and tests a certificate, `IsHull`. The theorems say
what the certificate shows: the polygon, in the real plane, is Mathlib's `convexHull ℝ` of the set.
In the same way `s.drawMinkowski t` draws the sum of the hulls, which is the pointwise sum `+` of
sets. The picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole
library.

`region vs` is the convex set with the corners `vs`. A drawn polygon is its border, with its
interior when it is filled.

## Main definitions

* `toReal`, `region`: a rational point in `ℝ × ℝ`, and the convex set that a list of points spans.
* `Finset.toPoints`: the points of a finite set in lexicographic order.
* `Finset.drawSites`, `Finset.drawHull`, `Finset.drawMinkowski`.

## Main results

* `IsConvex.mem_region`: the region of a convex polygon is the set of the points on the left of its
  sides.
* `IsHull.region_eq`, `IsHull.region_minkowski`: the certificates in terms of Mathlib.
* `Finset.drawHull_spec`, `Finset.drawMinkowski_spec`: when the element draws a polygon, the region
  of the polygon is the hull, or the sum of the hulls.
-/

namespace PILean.CompGeom

open PILean.Picture

/-! ### Rational points in the real plane -/

/-- A rational point in the real plane `ℝ × ℝ`, as a `ℚ`-linear map. -/
def toReal : Pt →ₗ[ℚ] ℝ × ℝ where
  toFun p := (p.1, p.2)
  map_add' p q := by simp
  map_smul' c p := by simp [Rat.smul_def]

@[simp] theorem toReal_fst (p : Pt) : (toReal p).1 = p.1 := rfl
@[simp] theorem toReal_snd (p : Pt) : (toReal p).2 = p.2 := rfl

/-- Two times the signed area, in the real plane. -/
def area2R (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `area2R` of rational points is `area2`. -/
theorem area2R_toReal (a b c : Pt) : area2R (toReal a) (toReal b) (toReal c) = area2 a b c := by
  simp [area2R, area2]

/-- The points on the left of a line are a convex set. -/
theorem convex_area2R (a b : ℝ × ℝ) : Convex ℝ {x | 0 ≤ area2R a b x} := by
  intro x hx y hy s t hs ht e
  simp only [Set.mem_ofPred_eq] at *
  have : area2R a b (s • x + t • y) = s * area2R a b x + t * area2R a b y := by
    simp only [area2R, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (-(b.1 - a.1) * a.2 + (b.2 - a.2) * a.1) * (e.symm)
  rw [this]
  positivity

/-- A point on the left of the three sides of a positive triangle is in it. -/
theorem mem_triangle {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b c x : ℝ × ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : 0 < area2R a b c)
    (h1 : 0 ≤ area2R a b x) (h2 : 0 ≤ area2R b c x) (h3 : 0 ≤ area2R c a x) : x ∈ S := by
  have hsum : area2R b c x + area2R c a x + area2R a b x = area2R a b c := by
    simp only [area2R]
    ring
  have : x = (area2R b c x / area2R a b c) • a + (area2R c a x / area2R a b c) • b +
      (area2R a b x / area2R a b c) • c := by
    apply Prod.ext <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [area2R]
      ring
  rw [this]
  have := hS.sum_mem (t := Finset.univ)
    (w := ![area2R b c x / area2R a b c, area2R c a x / area2R a b c, area2R a b x / area2R a b c])
    (z := ![a, b, c])
    (by
      intro i _
      fin_cases i <;> [exact div_nonneg h2 hd.le; exact div_nonneg h3 hd.le;
        exact div_nonneg h1 hd.le])
    (by simp only [Fin.sum_univ_three]; simp; field_simp; exact hsum)
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

/-- A convex set with the corners of a fan of positive triangles has each point on the left of the
border of the fan. -/
theorem fanFrom_real {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (v : Pt) (x : ℝ × ℝ)
    (hv : toReal v ∈ S) : ∀ (prev : Pt) (ws : List Pt), ws ≠ [] → toReal prev ∈ S →
    (∀ w ∈ ws, toReal w ∈ S) → (∀ t ∈ fanFrom v prev ws, 0 < area2 t.1 t.2.1 t.2.2) →
    0 ≤ area2R (toReal v) (toReal prev) x →
    (∀ e ∈ edgesFrom v prev ws, 0 ≤ area2R (toReal e.1) (toReal e.2) x) → x ∈ S
  | _, [], h, _, _, _, _, _ => absurd rfl h
  | prev, w :: ws, _, hp, hw, hf, h0, he => by
    have h1 := he (prev, w) (by simp [edgesFrom])
    have hd : 0 < area2R (toReal v) (toReal prev) (toReal w) := by
      rw [area2R_toReal]
      exact_mod_cast hf (v, prev, w) (by simp [fanFrom])
    by_cases h2 : 0 ≤ area2R (toReal w) (toReal v) x
    · exact mem_triangle hS hv hp (hw w (by simp)) hd h0 h1 h2
    · have h2' : 0 ≤ area2R (toReal v) (toReal w) x := by
        have : area2R (toReal v) (toReal w) x = -area2R (toReal w) (toReal v) x := by
          simp only [area2R]
          ring
        linarith
      cases ws with
      | nil => exact absurd (he (w, v) (by simp [edgesFrom])) h2
      | cons y ys =>
        exact fanFrom_real hS v x hv w (y :: ys) (by simp) (hw w (by simp))
          (fun u hu => hw u (List.mem_cons_of_mem _ hu))
          (fun t ht => hf t (by rw [fanFrom]; exact List.mem_cons_of_mem _ ht)) h2'
          fun e h => he e (by rw [edgesFrom]; exact List.mem_cons_of_mem _ h)

/-- The convex set that a list of rational points spans in the real plane. -/
def region (vs : List Pt) : Set (ℝ × ℝ) := convexHull ℝ (toReal '' {p | p ∈ vs})

/-- The ends of a side are vertices. -/
theorem mem_edges {vs : List Pt} {e : Pt × Pt} (h : e ∈ edges vs) : e.1 ∈ vs ∧ e.2 ∈ vs := by
  have key : ∀ (f p : Pt) (ws : List Pt), e ∈ edgesFrom f p ws →
      (e.1 ∈ p :: ws) ∧ (e.2 ∈ ws ∨ e.2 = f) := by
    intro f p ws
    induction ws generalizing p with
    | nil =>
      intro h
      simp [edgesFrom] at h
      simp [h]
    | cons w ws ih =>
      intro h
      rw [edgesFrom, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := ih _ h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2.imp (List.mem_cons_of_mem _) id⟩
  match vs with
  | [] => simp [edges] at h
  | v :: vs =>
    have := key v v vs h
    exact ⟨this.1, this.2.elim (List.mem_cons_of_mem _) fun e => by simp [e]⟩

/-- The convex hull of the vertices of a convex polygon is the set of the points on the left of
its sides: the polygon drawn is Mathlib's `convexHull`. -/
theorem IsConvex.mem_region {vs : List Pt} (h : IsConvex vs) (x : ℝ × ℝ) :
    x ∈ region vs ↔ ∀ e ∈ edges vs, 0 ≤ area2R (toReal e.1) (toReal e.2) x := by
  constructor
  · intro hx e he
    refine convexHull_min ?_ (convex_area2R (toReal e.1) (toReal e.2)) hx
    rintro _ ⟨u, hu, rfl⟩
    change 0 ≤ area2R _ _ _
    rw [area2R_toReal]
    rcases h.2.2 e he u hu with h' | h' | h'
    · rw [h']
      simp [area2]
    · rw [h']
      simp [area2]
      ring_nf
      rfl
    · exact_mod_cast h'.le
  · intro hx
    have hm : ∀ u ∈ vs, toReal u ∈ region vs := fun u hu => subset_convexHull ℝ _ ⟨u, hu, rfl⟩
    match vs with
    | [] | [_] | [_, _] => simp [IsConvex] at h
    | v :: w :: y :: ys =>
      refine fanFrom_real (convex_convexHull ℝ _) v x (hm v (by simp)) w (y :: ys) (by simp)
        (hm w (by simp)) (fun u hu => hm u (by simp at hu ⊢; tauto)) h.2.1
        (hx (v, w) (by simp [edges, edgesFrom])) fun e he => hx e ?_
      simp only [edges]
      rw [edgesFrom]
      exact List.mem_cons_of_mem _ he

/-- The certified hull of a list of points is Mathlib's convex hull of the points. -/
theorem IsHull.region_eq {ps vs : List Pt} (h : IsHull ps vs) : region vs = region ps := by
  refine (convexHull_mono (Set.image_mono fun v hv => h.subset v hv)).antisymm
    (convexHull_min ?_ (convex_convexHull ℝ _))
  rintro _ ⟨p, hp, rfl⟩
  match vs with
  | [] =>
    rw [show ps = [] from h] at hp
    simp at hp
  | [v] =>
    rw [h.2 p hp]
    exact subset_convexHull ℝ _ ⟨v, by simp, rfl⟩
  | [v, w] =>
    obtain ⟨h0, h1, h2⟩ := h.2 p hp
    have hd := h.1.2.2
    have cv := convex_convexHull ℝ (toReal '' {p | p ∈ [v, w]})
    have mv : toReal v ∈ region [v, w] := subset_convexHull ℝ _ ⟨v, by simp, rfl⟩
    have mw : toReal w ∈ region [v, w] := subset_convexHull ℝ _ ⟨w, by simp, rfl⟩
    set A : ℚ := (p.1 - w.1) * (v.1 - w.1) + (p.2 - w.2) * (v.2 - w.2) with hA
    set B : ℚ := (p.1 - v.1) * (w.1 - v.1) + (p.2 - v.2) * (w.2 - v.2) with hB
    have hAB : A + B = distSq w v := by rw [hA, hB]; simp only [distSq]; ring
    have e : p = (A / distSq w v) • v + (B / distSq w v) • w := by
      simp only [area2] at h0
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        rw [hA, hB]
        simp only [distSq]
        linear_combination -(w.2 - v.2) * h0
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        rw [hA, hB]
        simp only [distSq]
        linear_combination (w.1 - v.1) * h0
    have e' : toReal p = ((A / distSq w v : ℚ) : ℝ) • toReal v +
        ((B / distSq w v : ℚ) : ℝ) • toReal w := by
      conv_lhs => rw [e, map_add, map_smul, map_smul]
      simp only [Rat.cast_smul_eq_qsmul]
    rw [e']
    refine cv mv mw ?_ ?_ ?_
    · exact_mod_cast div_nonneg h2 hd.le
    · exact_mod_cast div_nonneg h1 hd.le
    · rw [← Rat.cast_add, ← add_div, hAB, div_self hd.ne', Rat.cast_one]
  | _ :: _ :: _ :: _ =>
    refine (IsConvex.mem_region h.1 _).2 fun e he => ?_
    rw [area2R_toReal]
    exact_mod_cast h.2.2 p hp e he

open scoped Pointwise in
/-- The certified hull of the sums is the pointwise sum of the two convex hulls. -/
theorem IsHull.region_minkowski {ps qs vs : List Pt} (h : IsHull (sums ps qs) vs) :
    region vs = region ps + region qs := by
  rw [h.region_eq, region, region, region, ← convexHull_add]
  congr 1
  ext x
  simp only [sums, Set.mem_image, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, (toReal.map_add p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, q, hq, rfl⟩, toReal.map_add p q⟩

/-! ### Finite sets of points -/

/-- The order of the hull algorithm is the lexicographic order. -/
theorem lexLe_iff (p q : Pt) : lexLe p q = true ↔ toLex p ≤ toLex q := by
  simp only [lexLe, Prod.Lex.le_iff]
  simp [Rat.lt_iff_le_and_ne]

/-- The points of a finite set, in lexicographic order. The kernel can evaluate the list. -/
def _root_.Finset.toPoints (s : Finset (ℚ × ℚ)) : List Pt :=
  Quotient.liftOn s.val (fun l => l.insertionSort fun p q => lexLe p q = true) fun l l' h => by
    have tr : IsTrans Pt fun p q => lexLe p q = true :=
      ⟨fun a b c => by simp only [lexLe_iff]; exact le_trans⟩
    have tot : Std.Total fun p q : Pt => lexLe p q = true :=
      ⟨fun a b => by simp only [lexLe_iff]; exact le_total _ _⟩
    have anti : Std.Antisymm fun p q : Pt => lexLe p q = true :=
      ⟨fun a b => by simp only [lexLe_iff]; intro h h'; exact toLex.injective (le_antisymm h h')⟩
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => anti.antisymm _ _)
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      (((List.perm_insertionSort _ l).trans h).trans (List.perm_insertionSort _ l').symm)

/-- The list has the points of the set. -/
theorem _root_.Finset.mem_toPoints (s : Finset (ℚ × ℚ)) (p : Pt) : p ∈ s.toPoints ↔ p ∈ s := by
  rcases s with ⟨⟨l⟩, h⟩
  exact (List.perm_insertionSort _ l).mem_iff

/-- A dot at each point of the set. -/
def _root_.Finset.drawSites (s : Finset (ℚ × ℚ)) : Elem ℚ := CompGeom.drawSites s.toPoints

/-- The convex hull of the set, drawn. -/
def _root_.Finset.drawHull (s : Finset (ℚ × ℚ)) : Elem ℚ := CompGeom.drawHull s.toPoints

/-- The Minkowski sum of the convex hulls of two sets, drawn. -/
def _root_.Finset.drawMinkowski (s t : Finset (ℚ × ℚ)) : Elem ℚ :=
  CompGeom.drawMinkowski s.toPoints t.toPoints

/-- The region of the points of the set is Mathlib's convex hull. -/
theorem _root_.Finset.region_toPoints (s : Finset (ℚ × ℚ)) :
    region s.toPoints = convexHull ℝ (toReal '' (s : Set (ℚ × ℚ))) := by
  rw [region]
  congr 2
  ext p
  exact s.mem_toPoints p

/-- The certified hull of a finite set is Mathlib's convex hull. -/
theorem _root_.Finset.region_hull {s : Finset (ℚ × ℚ)} {vs : List Pt} (h : IsHull s.toPoints vs) :
    region vs = convexHull ℝ (toReal '' (s : Set (ℚ × ℚ))) := by
  rw [h.region_eq, s.region_toPoints]

open scoped Pointwise in
/-- The certified Minkowski sum of two finite sets is the sum of Mathlib's convex hulls. -/
theorem _root_.Finset.region_minkowski {s t : Finset (ℚ × ℚ)} {vs : List Pt}
    (h : IsHull (sums s.toPoints t.toPoints) vs) :
    region vs = convexHull ℝ (toReal '' (s : Set (ℚ × ℚ))) +
      convexHull ℝ (toReal '' (t : Set (ℚ × ℚ))) := by
  rw [h.region_minkowski, s.region_toPoints, t.region_toPoints]

/-- `drawHull` of the core draws a certified hull, or it is a problem of the picture. -/
theorem drawHull_cases (ps : List Pt) :
    (drawHull ps = .leaf (.path "" (polygonPath (hull ps)) {}) ∧ IsHull ps (hull ps)) ∨
      ∃ what e, drawHull ps = .leaf (.misused what e) := by
  unfold drawHull Impl.certified
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inl ⟨rfl, h.2⟩
  · exact .inr ⟨_, _, rfl⟩

/-- What `drawHull` draws: the closed path through the vertices `hull s.toPoints`, whose region is
Mathlib's convex hull of the set. The other case is a problem of the picture, which then has no
output. -/
theorem _root_.Finset.drawHull_spec (s : Finset (ℚ × ℚ)) :
    (s.drawHull = .leaf (.path "" (polygonPath (hull s.toPoints)) {}) ∧
      region (hull s.toPoints) = convexHull ℝ (toReal '' (s : Set (ℚ × ℚ)))) ∨
      ∃ what e, s.drawHull = .leaf (.misused what e) :=
  (drawHull_cases s.toPoints).imp_left fun h => ⟨h.1, Finset.region_hull h.2⟩

open scoped Pointwise in
/-- What `drawMinkowski` draws: the closed path through the vertices of a polygon whose region is
the sum of the two hulls. The other case is a problem of the picture, which then has no output. -/
theorem _root_.Finset.drawMinkowski_spec (s t : Finset (ℚ × ℚ)) :
    (s.drawMinkowski t =
        .leaf (.path "" (polygonPath (minkowski s.toPoints t.toPoints)) {}) ∧
      region (minkowski s.toPoints t.toPoints) = convexHull ℝ (toReal '' (s : Set (ℚ × ℚ))) +
        convexHull ℝ (toReal '' (t : Set (ℚ × ℚ)))) ∨
      ∃ what e, s.drawMinkowski t = .leaf (.misused what e) :=
  (drawHull_cases _).imp_left fun h => ⟨h.1, Finset.region_minkowski h.2⟩

end PILean.CompGeom
