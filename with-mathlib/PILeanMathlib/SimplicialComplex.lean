/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import PILean.Topology.Complex
import PILeanMathlib.ConvexHull
import PILeanMathlib.Enumeration
import PILeanMathlib.Triangle

/-!
# Simplicial complexes of Mathlib, drawn

Mathlib has abstract simplicial complexes and geometric ones, and a picture meets them in two ways.

**An abstract complex** on a finite type is drawn from a point for each vertex:

```
def picture : Picture ℚ where
  elems := [K.draw position]
```

`K : PreAbstractSimplicialComplex α` has decidable faces, and `α` is numbered by `FinEnum`. The
facets of `K` are listed by a test of all sets of elements, so this is for a type with few elements.
A picture shows vertices, edges and triangles. So `K.draw` is a problem of the picture when a face
has more than three vertices, when two vertices have one position, or when the corners of a triangle
are on one line. In all other cases it draws a complex whose faces are the faces of `K`, and each of
them is a vertex, an edge or a triangle (`draw_spec`). It is a picture of the abstract complex: two triangles of it can cross or cover each
other.

`K.toComplex position` is the complex of PILean with all faces of `K`, of each dimension
(`toComplex_faces`). Its own `draw` tests nothing: of a face with more than three vertices it shows
only the edges and triangles, so the picture of a full tetrahedron is that of its border.

The picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole library.

**A geometric complex** of Mathlib is a set of simplices in a real vector space, and a function
cannot list it. So here the picture comes first. A complex `K` of PILean with exact points is tested
by `K.IsGeometric`, which the kernel decides. Then `K.toGeometry h` is a
`Geometry.SimplicialComplex ℝ (ℝ × ℝ)`, whose faces are the faces drawn (`toGeometry_faces`), and
whose space is the region that the facets cover (`toGeometry_space`).

## Main definitions

* `PreAbstractSimplicialComplex.toComplex`: an abstract complex with a point for each vertex.
* `PreAbstractSimplicialComplex.draw`: an abstract complex with faces of at most three vertices,
  drawn.
* `numbersOf`: a set of vertices as the list of their numbers.
* `SimplicialComplex.IsGeometric`: the certificate that the simplices meet in common faces only.
* `SimplicialComplex.toGeometry`: the geometric complex of Mathlib.

## Main results

* `toComplex_faces`: the faces of `K.toComplex position` are those of the abstract complex.
* `draw_spec`: what `K.draw` draws.
* `SimplicialComplex.separates_spec`: a line that separates two simplices shows that they meet in
  the hull of their common vertices.
* `SimplicialComplex.toGeometry_faces`, `SimplicialComplex.toGeometry_space`.
-/

namespace PILean.Topology

open PILean.Diagram

/-! ### Abstract complexes -/

section Abstract

variable {α : Type*} [FinEnum α]

/-- The number of an element in the enumeration of its type. -/
def numberOf (a : α) : ℕ := (FinEnum.equiv a : ℕ)

/-- Two elements with the same number are equal. -/
theorem numberOf_inj {a b : α} : numberOf a = numberOf b ↔ a = b := by
  simp [numberOf, Fin.val_inj]

/-- The set of the elements whose numbers are in a list. -/
def elementsOf (l : List ℕ) : Finset α := Finset.univ.filter fun a => numberOf a ∈ l

/-- An element is in the set when its number is in the list. -/
@[simp] theorem mem_elementsOf {l : List ℕ} {a : α} : a ∈ elementsOf l ↔ numberOf a ∈ l := by
  simp [elementsOf]

/-- The increasing list of the numbers of the elements of a finite set. -/
def numbersOf (s : Finset α) : List ℕ :=
  (List.range (FinEnum.card α)).filter fun k => ∃ a ∈ s, numberOf a = k

/-- A number is in the list when its element is in the set. -/
@[simp] theorem mem_numbersOf {s : Finset α} {a : α} : numberOf a ∈ numbersOf s ↔ a ∈ s := by
  have : numberOf a < FinEnum.card α := (FinEnum.equiv a).2
  simp [numbersOf, numberOf_inj, this]

/-- The set of the numbers of a set is the set. -/
theorem elementsOf_numbersOf (s : Finset α) : elementsOf (numbersOf s) = s := by
  ext a
  simp

/-- A subset has a part of the list of numbers. -/
theorem numbersOf_sublist {s t : Finset α} (h : s ⊆ t) :
    (numbersOf s).Sublist (numbersOf t) := by
  refine List.monotone_filter_right _ fun k hk => ?_
  simp only [decide_eq_true_eq] at hk ⊢
  obtain ⟨a, ha, e⟩ := hk
  exact ⟨a, h ha, e⟩

variable (K : PreAbstractSimplicialComplex α) [DecidablePred (· ∈ K.faces)]

/-- An abstract simplicial complex of Mathlib as a complex of a picture, with a point for each
vertex. Its facets are the faces that are in no larger face. `names` are the names of the elements
in the order of their numbers; `(enumNames α).toList` has those of the type. An element that is no
vertex of the complex has no name in the picture. -/
def _root_.PreAbstractSimplicialComplex.toComplex (position : α → ℚ × ℚ)
    (names : List String := []) : SimplicialComplex where
  points := List.ofFn fun i => position (nth α i)
  facets := (parts (List.range (FinEnum.card α))).filter fun l =>
    (elementsOf l : Finset α) ∈ K.faces ∧
      ∀ a : α, numberOf a ∉ l → insert a (elementsOf l) ∉ K.faces
  names := names.mapIdx fun i name => if (elementsOf [i] : Finset α) ∈ K.faces then name else ""

/-- The faces of `K.toComplex position` are the faces of the abstract complex, of each dimension. -/
theorem toComplex_faces (position : α → ℚ × ℚ) (names : List String) (s : Finset α) :
    numbersOf s ∈ (K.toComplex position names).faces ↔ s ∈ K.faces := by
  rw [SimplicialComplex.mem_faces]
  simp only [PreAbstractSimplicialComplex.toComplex, List.mem_filter, mem_parts,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hs, l, ⟨-, hK, -⟩, hsl⟩
    refine (K.isRelLowerSet_faces hK).2 (fun a ha => ?_) ?_
    · exact mem_elementsOf.2 (hsl.subset (mem_numbersOf.2 ha))
    · rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [numbersOf] at hs
  · intro hs
    obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
    refine ⟨List.ne_nil_of_mem (mem_numbersOf.2 ha), ?_⟩
    obtain ⟨t, hst, ht⟩ := (Set.toFinite K.faces).exists_le_maximal hs
    refine ⟨numbersOf t, ⟨List.filter_sublist, ?_, ?_⟩, numbersOf_sublist hst⟩
    · rw [elementsOf_numbersOf]
      exact ht.1
    · intro b hb hK
      rw [elementsOf_numbersOf] at hK
      exact hb (mem_numbersOf.2
        (ht.2 hK (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)))

/-- The point with the number of `a` is the position of `a`. -/
theorem toComplex_points (position : α → ℚ × ℚ) (names : List String) (a : α) :
    (K.toComplex position names).points[numberOf a]? = some (position a) := by
  have : numberOf a < FinEnum.card α := (FinEnum.equiv a).2
  simp [PreAbstractSimplicialComplex.toComplex, numberOf, nth]

end Abstract

/-! ### Geometric complexes -/

namespace SimplicialComplex

open PILean.Picture Vec PILean.CompGeom

/-- The points of a list, in the real plane. -/
def realSet (s : List QPoint) : Set (ℝ × ℝ) := toReal '' {p | p ∈ s}

private theorem foldl_min_le (xs : List ℚ) (a : ℚ) :
    xs.foldl min a ≤ a ∧ ∀ y ∈ xs, xs.foldl min a ≤ y := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (min a x)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _), h2⟩

private theorem le_foldl_max (xs : List ℚ) (a : ℚ) :
    a ≤ xs.foldl max a ∧ ∀ y ∈ xs, y ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (max a x)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

private theorem foldl_min_mem (xs : List ℚ) (a : ℚ) : xs.foldl min a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have := ih (min a x)
    simp only [List.foldl_cons, List.mem_cons] at this ⊢
    rcases this with h | h
    · rcases min_choice a x with e | e <;> rw [h, e] <;> simp
    · exact .inr (.inr h)

private theorem foldl_max_mem (xs : List ℚ) (a : ℚ) : xs.foldl max a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have := ih (max a x)
    simp only [List.foldl_cons, List.mem_cons] at this ⊢
    rcases this with h | h
    · rcases max_choice a x with e | e <;> rw [h, e] <;> simp
    · exact .inr (.inr h)

/-- The two coordinates of `separates`, over the real numbers. -/
noncomputable def coord (u : QPoint) (p : QPoint) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  { toFun := fun x => u.1 * (x.1 - p.1) + u.2 * (x.2 - p.2)
    linear := (u.1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (u.2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
    map_vadd' := fun x v => by simp; ring }

/-- The value of `coord`. -/
theorem coord_apply (u p : QPoint) (x : ℝ × ℝ) :
    coord u p x = u.1 * (x.1 - p.1) + u.2 * (x.2 - p.2) := rfl

/-- The part of a hull on a supporting line is the hull of the points on the line. -/
theorem mem_face {S : Set (ℝ × ℝ)} (g : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ S) (h0 : g x = 0) : x ∈ convexHull ℝ {p ∈ S | g p = 0} := by
  have key : convexHull ℝ S ⊆ {x | 0 ≤ g x ∧ (g x = 0 → x ∈ convexHull ℝ {p ∈ S | g p = 0})} := by
    refine convexHull_min (fun p hp => ⟨hg p hp, fun h => subset_convexHull ℝ _ ⟨hp, h⟩⟩) ?_
    intro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
    have e : g (a • y + b • z) = a * g y + b * g z := by
      have := Convex.combo_affine_apply (f := g) (x := y) (y := z) hab
      simpa using this
    refine ⟨by rw [e]; positivity, fun h => ?_⟩
    rw [e] at h
    have h1 : a * g y = 0 := by nlinarith [mul_nonneg ha hy, mul_nonneg hb hz]
    have h2 : b * g z = 0 := by nlinarith [mul_nonneg ha hy, mul_nonneg hb hz]
    rcases mul_eq_zero.1 h1 with rfl | h1
    · obtain rfl : b = 1 := by linarith
      simpa using hz' (by simpa using h2)
    · rcases mul_eq_zero.1 h2 with rfl | h2
      · obtain rfl : a = 1 := by linarith
        simpa using hy' (by simpa using h1)
      · exact convex_convexHull ℝ _ (hy' h1) (hz' h2) ha hb hab
  exact (key hx).2 h0

/-- A bound of an affine function on points holds on their hull. -/
theorem le_of_hull {S : Set (ℝ × ℝ)} (g : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (a b : ℝ)
    (h : ∀ p ∈ S, a ≤ g p ∧ g p ≤ b) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    a ≤ g x ∧ g x ≤ b :=
  convexHull_min (s := S) (t := g ⁻¹' Set.Icc a b) h ((convex_Icc a b).affine_preimage g) hx

/-- What `separates` shows: the two hulls meet in the hull of the common points. -/
theorem separates_spec {p q : QPoint} (hpq : p ≠ q) {s t : List QPoint}
    (h : separates p q s t = true) :
    convexHull ℝ (realSet s) ∩ convexHull ℝ (realSet t) ⊆
      convexHull ℝ (realSet s ∩ realSet t) := by
  rintro x ⟨hs, ht⟩
  set d : QPoint := vsub q p with hd
  have hd0 : (0 : ℝ) < d.1 * d.1 + d.2 * d.2 := by
    have : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hpq
      have h1 : q.1 - p.1 = 0 := hc.1
      have h2 : q.2 - p.2 = 0 := hc.2
      exact Prod.ext (by linarith) (by linarith)
    have : (0 : ℚ) < d.1 * d.1 + d.2 * d.2 := by
      rcases this with h | h
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg d.2]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg d.1]
    exact_mod_cast this
  let H := coord (-d.2, d.1) p
  let A := coord d p
  have hH : ∀ y : QPoint, H (toReal y) = (vcross d (vsub y p) : ℚ) := by
    intro y
    simp only [H, coord_apply, vcross, vsub, toReal_fst, toReal_snd]
    push_cast
    ring
  have hA : ∀ y : QPoint, A (toReal y) = (vdot d (vsub y p) : ℚ) := by
    intro y
    simp only [A, coord_apply, vdot, vsub, toReal_fst, toReal_snd]
    push_cast
    ring
  unfold separates at h
  simp only [← hd, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hside, hr⟩ := h
  -- `x` is on the line
  have on_line : H x = 0 ∧ x ∈ convexHull ℝ {y ∈ realSet s | H y = 0} ∧
      x ∈ convexHull ℝ {y ∈ realSet t | H y = 0} := by
    have pos : ∀ {s : List QPoint}, (∀ y ∈ s, 0 ≤ vcross d (vsub y p)) →
        ∀ y ∈ realSet s, 0 ≤ H y := by
      rintro s hs _ ⟨y, hy, rfl⟩
      rw [hH]
      exact_mod_cast hs y hy
    have neg : ∀ {s : List QPoint}, (∀ y ∈ s, vcross d (vsub y p) ≤ 0) →
        ∀ y ∈ realSet s, 0 ≤ (-H) y := by
      rintro s hs _ ⟨y, hy, rfl⟩
      change 0 ≤ -(H (toReal y))
      rw [hH, neg_nonneg]
      exact_mod_cast hs y hy
    have ge {S} (g : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) (hx : x ∈ convexHull ℝ S) :
        0 ≤ g x := convexHull_min (t := g ⁻¹' Set.Ici 0) hg ((convex_Ici 0).affine_preimage g) hx
    have conv {S : Set (ℝ × ℝ)} (h : x ∈ convexHull ℝ {y ∈ S | (-H) y = 0}) :
        x ∈ convexHull ℝ {y ∈ S | H y = 0} := by
      have : ∀ y, (-H) y = 0 ↔ H y = 0 := fun y => neg_eq_zero
      simpa only [this] using h
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 := ge H (pos h1) hs
      have a2 : 0 ≤ -(H x) := ge (-H) (neg h2) ht
      have e : H x = 0 := by linarith
      exact ⟨e, mem_face H (pos h1) hs e, conv (mem_face (-H) (neg h2) ht (neg_eq_zero.2 e))⟩
    · have a1 : 0 ≤ -(H x) := ge (-H) (neg h1) hs
      have a2 := ge H (pos h2) ht
      have e : H x = 0 := by linarith
      exact ⟨e, conv (mem_face (-H) (neg h1) hs (neg_eq_zero.2 e)), mem_face H (pos h2) ht e⟩
  obtain ⟨h0, hs', ht'⟩ := on_line
  -- the numbers along the line
  let on := fun xs : List QPoint =>
    (xs.filter fun y => decide (vcross d (vsub y p) = 0)).map fun y => vdot d (vsub y p)
  have mem_on : ∀ (xs : List QPoint) (r : ℚ), r ∈ on xs ↔
      ∃ y ∈ xs, vcross d (vsub y p) = 0 ∧ vdot d (vsub y p) = r := by
    intro xs r
    simp [on, and_assoc]
  have bound : ∀ xs : List QPoint, x ∈ convexHull ℝ {y ∈ realSet xs | H y = 0} →
      ∃ r rs, on xs = r :: rs ∧ ((rs.foldl min r : ℚ) : ℝ) ≤ A x ∧ A x ≤ (rs.foldl max r : ℚ) := by
    intro xs hx
    have hne : on xs ≠ [] := by
      obtain ⟨_, ⟨y, hy, rfl⟩, hy0⟩ := (convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨x, hx⟩
      rw [hH] at hy0
      exact List.ne_nil_of_mem ((mem_on xs _).2 ⟨y, hy, by exact_mod_cast hy0, rfl⟩)
    obtain ⟨r, rs, e⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨r, rs, e, le_of_hull A _ _ ?_ hx⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hy0⟩
    rw [hH] at hy0
    rw [hA]
    have hm : vdot d (vsub y p) ∈ on xs := (mem_on xs _).2 ⟨y, hy, by exact_mod_cast hy0, rfl⟩
    rw [e, List.mem_cons] at hm
    constructor
    · refine Rat.cast_le.2 ?_
      rcases hm with h | h
      · rw [h]
        exact (foldl_min_le rs r).1
      · exact (foldl_min_le rs r).2 _ h
    · refine Rat.cast_le.2 ?_
      rcases hm with h | h
      · rw [h]
        exact (le_foldl_max rs r).1
      · exact (le_foldl_max rs r).2 _ h
  obtain ⟨r1, rs1, e1, l1, u1⟩ := bound s hs'
  obtain ⟨r2, rs2, e2, l2, u2⟩ := bound t ht'
  change (match (match on s with | [] => none | x :: xs => some (xs.foldl min x, xs.foldl max x)),
    (match on t with | [] => none | x :: xs => some (xs.foldl min x, xs.foldl max x)) with
    | some (a, b), some (c, e) => decide (min b e < max a c) ||
        ((match on (s.filter t.contains) with
          | [] =>
            none | x :: xs => some (xs.foldl min x, xs.foldl max x)) ==
            some (max a c, min b e))
    | _, _ => true) = true at hr
  rw [e1, e2] at hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
  have lo : ((max (rs1.foldl min r1) (rs2.foldl min r2) : ℚ) : ℝ) ≤ A x := by
    rw [Rat.cast_max]
    exact max_le l1 l2
  have hi : A x ≤ ((min (rs1.foldl max r1) (rs2.foldl max r2) : ℚ) : ℝ) := by
    rw [Rat.cast_min]
    exact le_min u1 u2
  rcases hr with hr | hr
  · exact absurd (Rat.cast_lt (K := ℝ).2 hr) (not_lt.2 (lo.trans hi))
  generalize max (rs1.foldl min r1) (rs2.foldl min r2) = a at *
  generalize min (rs1.foldl max r1) (rs2.foldl max r2) = b at *
  cases e3 : on (s.filter t.contains) with
  | nil =>
    rw [e3] at hr
    simp at hr
  | cons r rs =>
    rw [e3] at hr
    simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at hr
    have ma : a ∈ on (s.filter t.contains) := by rw [e3, ← hr.1]; exact foldl_min_mem rs r
    have mb : b ∈ on (s.filter t.contains) := by rw [e3, ← hr.2]; exact foldl_max_mem rs r
    obtain ⟨u, hu, hu0, hua⟩ := (mem_on _ _).1 ma
    obtain ⟨v, hv, hv0, hvb⟩ := (mem_on _ _).1 mb
    simp only [List.mem_filter, List.contains_iff_mem] at hu hv
    have mu : toReal u ∈ convexHull ℝ (realSet s ∩ realSet t) :=
      subset_convexHull ℝ _ ⟨⟨u, hu.1, rfl⟩, ⟨u, hu.2, rfl⟩⟩
    have mv : toReal v ∈ convexHull ℝ (realSet s ∩ realSet t) :=
      subset_convexHull ℝ _ ⟨⟨v, hv.1, rfl⟩, ⟨v, hv.2, rfl⟩⟩
    -- a point is given by its two numbers
    have inj : ∀ y : ℝ × ℝ, H y = 0 → A y = A x → y = x := by
      intro y h1 h2
      have h0 := h0
      simp only [H, A, coord_apply, Rat.cast_neg] at h0 h1 h2
      have e1 : (d.1 * d.1 + d.2 * d.2 : ℝ) * (y.1 - x.1) = 0 := by
        linear_combination (d.1 : ℝ) * h2 - d.2 * (h1 - h0)
      have e2 : (d.1 * d.1 + d.2 * d.2 : ℝ) * (y.2 - x.2) = 0 := by
        linear_combination (d.2 : ℝ) * h2 + d.1 * (h1 - h0)
      have e1 := (mul_eq_zero.1 e1).resolve_left hd0.ne'
      have e2 := (mul_eq_zero.1 e2).resolve_left hd0.ne'
      exact Prod.ext (by linarith) (by linarith)
    have Hu : H (toReal u) = 0 := by rw [hH, hu0]; simp
    have Hv : H (toReal v) = 0 := by rw [hH, hv0]; simp
    have Au : A (toReal u) = a := by rw [hA, hua]
    have Av : A (toReal v) = b := by rw [hA, hvb]
    rcases (lo.trans hi).eq_or_lt with hab | hab
    · rw [← inj _ Hu (by rw [Au]; linarith)]
      exact mu
    · have hba : (0 : ℝ) < b - a := by linarith
      have hsum : ((b - A x) / (b - a) + (A x - a) / (b - a) : ℝ) = 1 := by field_simp; ring
      have comb : ∀ g : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
          g (((b - A x) / (b - a) : ℝ) • toReal u + ((A x - a) / (b - a) : ℝ) • toReal v) =
          (b - A x) / (b - a) * g (toReal u) + (A x - a) / (b - a) * g (toReal v) := fun g => by
        simpa using Convex.combo_affine_apply (f := g) (x := toReal u) (y := toReal v) hsum
      rw [← inj _ (by rw [comb, Hu, Hv]; ring) (by rw [comb, Au, Av]; field_simp; ring)]
      exact convex_convexHull ℝ _ mu mv (div_nonneg (by linarith) hba.le)
        (div_nonneg (by linarith) hba.le) hsum

/-- The points of a facet. -/
def corners (K : SimplicialComplex) (f : List ℕ) : List QPoint := f.map (K.points.getD · (0, 0))

/-- The points of a facet with one, two or three vertices are a simplex. -/
def General : List QPoint → Prop
  | [_] => True
  | [a, b] => a ≠ b
  | [a, b, c] => vcross (vsub b a) (vsub c a) ≠ 0
  | _ => False

instance : (l : List QPoint) → Decidable (General l)
  | [] => .isFalse id
  | [_] => .isTrue trivial
  | [a, b] => inferInstanceAs (Decidable (a ≠ b))
  | [a, b, c] => inferInstanceAs (Decidable (vcross (vsub b a) (vsub c a) ≠ 0))
  | _ :: _ :: _ :: _ :: _ => .isFalse id

/-- The certificate that the picture of a complex with facets of at most three vertices is a
geometric complex. -/
def IsGeometric (K : SimplicialComplex) : Prop :=
  (∀ f ∈ K.facets, General (K.corners f)) ∧
    ∀ f ∈ K.facets, ∀ g ∈ K.facets, f ≠ g →
      ∃ p ∈ K.corners f ++ K.corners g, ∃ q ∈ K.corners f ++ K.corners g,
        p ≠ q ∧ separates p q (K.corners f) (K.corners g) = true

instance (K : SimplicialComplex) : Decidable K.IsGeometric := inferInstanceAs (Decidable (_ ∧ _))

/-- The points of a simplex are affinely independent in the real plane. -/
theorem General.indep {l : List QPoint} (h : General l) :
    AffineIndependent ℝ ((↑) : realSet l → ℝ × ℝ) := by
  match l with
  | [] => exact h.elim
  | [a] =>
    have : Subsingleton (realSet [a]) := ⟨by
      rintro ⟨_, y, hy, rfl⟩ ⟨_, z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq, List.mem_singleton] at hy hz
      subst hy
      subst hz
      rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  | [a, b] =>
    have hab : toReal a ≠ toReal b := fun e => h (by
      have h1 := congrArg Prod.fst e
      have h2 := congrArg Prod.snd e
      simp only [toReal_fst, toReal_snd, Rat.cast_inj] at h1 h2
      exact Prod.ext h1 h2)
    refine (affineIndependent_of_ne ℝ hab).range.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  | [a, b, c] =>
    have ind : AffineIndependent ℝ ![toReal a, toReal b, toReal c] := by
      have h : ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) : ℝ) ≠ 0 := by
        have : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := h
        exact_mod_cast this
      exact affineIndependent_iff_cross_ne_zero.2 h
    refine ind.range.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  | _ :: _ :: _ :: _ :: _ => exact h.elim

/-- The picture of a certified complex as a geometric simplicial complex of Mathlib. -/
noncomputable def toGeometry (K : SimplicialComplex) (h : K.IsGeometric) :
    Geometry.SimplicialComplex ℝ (ℝ × ℝ) where
  faces := {s | s.Nonempty ∧ ∃ f ∈ K.facets, (s : Set (ℝ × ℝ)) ⊆ realSet (K.corners f)}
  isRelLowerSet_faces := fun _ ⟨h, f, hf, hs⟩ =>
    ⟨h, fun _ hts ht => ⟨ht, f, hf, (Finset.coe_subset.2 hts).trans hs⟩⟩
  indep := fun ⟨_, f, hf, hs⟩ => (h.1 f hf).indep.mono hs
  inter_subset_convexHull := by
    classical
    rintro s t ⟨-, f, hf, hs⟩ ⟨-, g, hg, ht⟩ x ⟨xs, xt⟩
    have fin (l : List QPoint) : ((l.map toReal).toFinset : Set (ℝ × ℝ)) = realSet l := by
      ext y
      simp [realSet]
    have sub {l : List QPoint} (hl : General l) (a b : Finset (ℝ × ℝ))
        (ha : (a : Set _) ⊆ realSet l) (hb : (b : Set _) ⊆ realSet l) :
        convexHull ℝ (a ∩ b : Set (ℝ × ℝ)) = convexHull ℝ a ∩ convexHull ℝ b := by
      refine AffineIndependent.convexHull_inter (s := (l.map toReal).toFinset) ?_ ?_ ?_
      · have := hl.indep
        rw [← fin] at this
        exact this
      · rw [← Finset.coe_subset, fin]
        exact ha
      · rw [← Finset.coe_subset, fin]
        exact hb
    by_cases e : f = g
    · subst e
      rw [sub (h.1 f hf) s t hs ht]
      exact ⟨xs, xt⟩
    · obtain ⟨p, -, q, -, hpq, hsep⟩ := h.2 f hf g hg e
      have hx := separates_spec hpq hsep ⟨convexHull_mono hs xs, convexHull_mono ht xt⟩
      let F := ((K.corners f).map toReal).toFinset
      let G := ((K.corners g).map toReal).toFinset
      have hF : (F : Set _) = realSet (K.corners f) := fin _
      have hG : (G : Set _) = realSet (K.corners g) := fin _
      rw [← hF, ← hG, ← Finset.coe_inter] at hx
      have h1 : x ∈ convexHull ℝ (s ∩ (F ∩ G : Finset _) : Set (ℝ × ℝ)) := by
        rw [sub (h.1 f hf) s (F ∩ G) hs (by rw [Finset.coe_inter, hF]; exact Set.inter_subset_left)]
        exact ⟨xs, hx⟩
      rw [← Finset.coe_inter] at h1
      have h2 : x ∈ convexHull ℝ ((s ∩ (F ∩ G) : Finset _) ∩ t : Set (ℝ × ℝ)) := by
        rw [sub (h.1 g hg) _ t (by
          rw [Finset.coe_inter, Finset.coe_inter, hG]
          exact fun y hy => hy.2.2) ht]
        exact ⟨h1, xt⟩
      refine convexHull_mono ?_ h2
      intro y hy
      simp only [Finset.coe_inter] at hy
      exact ⟨hy.1.1, hy.2⟩

/-- The faces of the geometric complex are those that the picture draws. A certified complex has
faces with at most three vertices, so the picture draws all of them. -/
theorem toGeometry_faces (K : SimplicialComplex) (h : K.IsGeometric) (s : Finset (ℝ × ℝ)) :
    s ∈ (K.toGeometry h).faces ↔ ∃ l ∈ K.faces, (s : Set (ℝ × ℝ)) = realSet (K.corners l) := by
  classical
  change (s.Nonempty ∧ ∃ f ∈ K.facets, (s : Set (ℝ × ℝ)) ⊆ realSet (K.corners f)) ↔ _
  constructor
  · rintro ⟨⟨y, hy⟩, f, hf, hs⟩
    have e : (s : Set (ℝ × ℝ)) = realSet (K.corners
        (f.filter fun i => toReal (K.points.getD i (0, 0)) ∈ s)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨q, hq, rfl⟩ := hs hz
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        exact ⟨_, List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simpa using hz⟩, rfl⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        simpa using (List.mem_filter.1 hi).2
    refine ⟨_, (mem_faces K _).2 ⟨fun h0 => ?_, f, hf, List.filter_sublist⟩, e⟩
    rw [h0] at e
    have : y ∈ (s : Set (ℝ × ℝ)) := hy
    rw [e] at this
    simp [realSet, corners] at this
  · rintro ⟨l, hl, e⟩
    obtain ⟨hne, f, hf, hlf⟩ := (mem_faces K l).1 hl
    refine ⟨?_, f, hf, ?_⟩
    · obtain ⟨i, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      have : toReal (K.points.getD i (0, 0)) ∈ (s : Set (ℝ × ℝ)) := by
        rw [e]
        exact ⟨_, List.mem_map.2 ⟨i, by simp, rfl⟩, rfl⟩
      exact ⟨_, this⟩
    · rw [e]
      exact Set.image_mono fun q hq => (hlf.map _).subset hq

/-- The space of the geometric complex, the union of its simplices, is the region that the facets of
the picture cover. -/
theorem toGeometry_space (K : SimplicialComplex) (h : K.IsGeometric) :
    (K.toGeometry h).space = ⋃ f ∈ K.facets, region (K.corners f) := by
  classical
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s, ⟨-, f, hf, hs⟩, hx⟩
    exact ⟨f, hf, convexHull_mono hs hx⟩
  · rintro ⟨f, hf, hx⟩
    have e : (((K.corners f).map toReal).toFinset : Set (ℝ × ℝ)) = realSet (K.corners f) := by
      ext y
      simp [realSet]
    refine ⟨((K.corners f).map toReal).toFinset, ⟨?_, f, hf, e.le⟩, by rw [e]; exact hx⟩
    rw [← Finset.coe_nonempty, e, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨x, hx⟩

end SimplicialComplex

/-! ### Abstract complexes, drawn -/

section Abstract

open PILean.Picture PILean.CompGeom SimplicialComplex

variable {α : Type*} [FinEnum α] (K : PreAbstractSimplicialComplex α)
  [DecidablePred (· ∈ K.faces)]

/-- An abstract simplicial complex of Mathlib, drawn with its vertices at the points `position`: a
dot for each vertex, an edge for each face with two vertices, and a tinted triangle for each face
with three. `names` are the names of the elements in the order of their numbers;
`(enumNames α).toList` has those of the type. A face with more than three vertices, two vertices at
one point, and a triangle with its corners on one line are problems of the picture. -/
def _root_.PreAbstractSimplicialComplex.draw (position : α → ℚ × ℚ) (names : List String := []) :
    Elem ℚ :=
  let C := K.toComplex position names
  let bad := fun what => .leaf (.misused (Leaf.fault what) (.path "" (.segs []) {}))
  if ∃ f ∈ C.facets, 3 < f.length then
    bad "a face of the complex has more than three vertices, and a picture shows no such face"
  else if ∃ a b : α, {a} ∈ K.faces ∧ {b} ∈ K.faces ∧ position a = position b ∧ a ≠ b then
    bad "two vertices of the complex are at one point"
  else if ∃ f ∈ C.facets, ¬ General (C.corners f) then
    bad "the corners of a triangle of the complex are on one line"
  else C.draw

/-- The list of the numbers of a set has the length of the set. -/
theorem length_numbersOf (s : Finset α) : (numbersOf s).length = s.card := by
  have hn : (numbersOf s).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hn,
    ← Finset.card_image_of_injective s fun _ _ h => numberOf_inj.1 h]
  congr 1
  ext k
  simp only [List.mem_toFinset, numbersOf, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_image, and_iff_right_iff_imp]
  rintro ⟨a, -, rfl⟩
  exact (FinEnum.equiv a).2

/-- The points of the numbers of a set are the positions of its elements. -/
theorem realSet_corners_numbersOf (position : α → ℚ × ℚ) (names : List String) (s : Finset α) :
    realSet ((K.toComplex position names).corners (numbersOf s)) =
      (fun a => toReal (position a)) '' s := by
  have hp (a : α) : (K.toComplex position names).points.getD (numberOf a) (0, 0) = position a := by
    rw [List.getD_eq_getElem?_getD, toComplex_points, Option.getD_some]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ s, numberOf a = k := by
      simpa [numbersOf] using (List.mem_filter.1 hk).2
    exact ⟨a, ha, by rw [hp]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨_, mem_numbersOf.2 ha, rfl⟩, by rw [hp]⟩

/-- What `K.draw` draws: the complex `K.toComplex position names`, whose faces are the faces of `K`
and whose points are the positions. Each face has one, two or three vertices, so it is a vertex, an
edge or a triangle of the picture. The vertices are at different points, and the points of each face
are affinely independent. The other case is a problem of the picture, which then has no output. -/
theorem draw_spec (position : α → ℚ × ℚ) (names : List String) :
    (K.draw position names = (K.toComplex position names).draw ∧
      (∀ s, numbersOf s ∈ (K.toComplex position names).faces ↔ s ∈ K.faces) ∧
      (∀ a, (K.toComplex position names).points[numberOf a]? = some (position a)) ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      (∀ a b, {a} ∈ K.faces → {b} ∈ K.faces → position a = position b → a = b) ∧
      ∀ s ∈ K.faces, AffineIndependent ℝ
        ((↑) : (fun a => toReal (position a)) '' (s : Set α) → ℝ × ℝ)) ∨
      ∃ what e, K.draw position names = .leaf (.misused what e) := by
  unfold PreAbstractSimplicialComplex.draw
  dsimp only
  split_ifs with h1 h2 h3
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  push Not at h1 h2 h3
  refine .inl ⟨rfl, toComplex_faces K _ _, toComplex_points K _ _, fun s hs => ?_, h2,
    fun s hs => ?_⟩
  · obtain ⟨-, f, hf, hsf⟩ := (mem_faces _ _).1 ((toComplex_faces K position names s).2 hs)
    rw [← length_numbersOf]
    exact hsf.length_le.trans (h1 f hf)
  · obtain ⟨-, f, hf, hsf⟩ := (mem_faces _ _).1 ((toComplex_faces K position names s).2 hs)
    rw [← realSet_corners_numbersOf K position names]
    exact (h3 f hf).indep.mono (Set.image_mono fun q hq => (hsf.map _).subset hq)

end Abstract

end PILean.Topology
