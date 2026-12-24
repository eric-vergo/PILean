/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Geometry.Euclidean.Incenter.Basic
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.MongePoint
import Mathlib.Geometry.Euclidean.NinePointCircle
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import PILean.Euclid.Draw
import PILeanMathlib.ExactField

/-!
# Triangles of Mathlib, drawn with their centers and circles

A triangle of Mathlib with exact coordinates, `T : Affine.Triangle K (K × K)`, draws itself:

```
def heron : Affine.Triangle ℚ (ℚ × ℚ) := .ofPoints (0, 0) (14, 0) (5, 12)

def picture : Picture ℚ where
  elems := [heron.draw, heron.toTri.incircle.draw, heron.toTri.circumcircle.draw]
```

`K` is `ℚ`, or `QSqrt d` with `open scoped PILean.Picture.ExactField`. `T.toTri` is the triangle of
the picture, a `Tri K` with three exact points, and its centers and circles are exact in `K`.
`T.toReal` is the same triangle in the Euclidean plane, `EuclideanSpace ℝ (Fin 2)`. The theorems say
that each center and each circle of `T.toTri` is the one that Mathlib defines for `T.toReal`.
The picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole library.

The incenter and the excenters need the ratios of the lengths of the sides. The field does not hold
them for every triangle. Then the center is `none`, and a picture that draws the circle has a
problem.

## Main definitions

* `Plane`, `realPoint`: the Euclidean plane, and a point of a picture in it.
* `Geo.Tri.toAffine`: a triangle of a picture as an `Affine.Triangle ℝ Plane`.
* `Affine.Triangle.ofPoints`, `toTri`, `toReal`, `draw`: a triangle of Mathlib from three points, as
  one of a picture, in the Euclidean plane, and drawn.
* `Geo.Tri.circumcenter`, `centroid`, `orthocenter`, `ninePointCenter`, `incenter?`, `excenter?`,
  `altitudeFoot`; `circumcircle`, `incircle`, `excircle`, `ninePointCircle`.
* `Geo.Circ.toSphere`: a circle of a picture as a sphere of Mathlib.

## Main results

* `Affine.Triangle.toReal_points`: `T.toReal` has the vertices of `T`.
* `Geo.Tri.circumcenter_eq`, `centroid_eq`, `orthocenter_eq`, `ninePointCenter_eq`, `incenter?_eq`,
  `excenter?_eq`, `altitudeFoot_eq`: the points.
* `Geo.Tri.circumcircle_eq`, `incircle_eq`, `excircle_eq`, `ninePointCircle_eq`: the circles.
* `Geo.foot_eq`: the foot of a perpendicular is Mathlib's orthogonal projection.
* `Geo.midpoint_eq`, `Geo.invert_eq`, `Geo.Line.contains_iff`, `Geo.Circ.contains_iff`,
  `Geo.Circ.power_eq`: middles, inversions, lines, circles and powers of points.
-/

namespace PILean.Picture

open PILean.Exact Vec Geo RealScalar

variable {K : Type} [Scalar K] [RealScalar K]

/-! ### The Euclidean plane -/

/-- The Euclidean plane of Mathlib. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A point of a picture as a point of the Euclidean plane. -/
noncomputable def realPoint (p : K × K) : Plane := !₂[val p.1, val p.2]

/-- The first coordinate. -/
@[simp] theorem realPoint_zero (p : K × K) : realPoint p 0 = val p.1 := rfl

/-- The second coordinate. -/
@[simp] theorem realPoint_one (p : K × K) : realPoint p 1 = val p.2 := rfl

/-- Two points of the plane with the same two coordinates are equal. -/
theorem Plane.ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> assumption

/-- Three points of the plane are affinely independent when their cross product is not zero. -/
theorem Plane.affineIndependent {a b c : Plane}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  have : (fun i : {x : Fin 3 // x ≠ 0} => (![a, b, c] i -ᵥ ![a, b, c] 0 : Plane)) ∘
      (finSuccAboveEquiv (0 : Fin 3)) = ![b - a, c - a] := by
    ext i j
    fin_cases i <;> rfl
  rw [this, LinearIndependent.pair_iff]
  intro s t e
  have e0 := congrFun (congrArg WithLp.ofLp e) 0
  have e1 := congrFun (congrArg WithLp.ofLp e) 1
  simp only [Fin.isValue, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at e0 e1
  constructor
  · refine (mul_eq_zero.1 (?_ : s * _ = 0)).resolve_right h
    linear_combination (c 1 - a 1) * e0 - (c 0 - a 0) * e1
  · refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_right h
    linear_combination (b 0 - a 0) * e1 - (b 1 - a 1) * e0

variable [AllNormal K]

/-- The square of the distance of two points of a picture. -/
theorem dist_realPoint_sq (p q : K × K) :
    dist (realPoint p) (realPoint q) ^ 2 = val (radiusSq q p) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-! ### Triangles -/

/-- The cross product of two sides of a triangle is not zero. -/
theorem Geo.Tri.cross_ne_zero {t : Tri K} (h : t.ok = true) :
    (val t.b.1 - val t.a.1) * (val t.c.2 - val t.a.2) -
      (val t.b.2 - val t.a.2) * (val t.c.1 - val t.a.1) ≠ 0 := by
  simpa [Tri.ok, collinear, vsub] using h

/-- A triangle of a picture, whose vertices are not on one line, as a triangle of Mathlib in the
Euclidean plane. -/
noncomputable def Geo.Tri.toAffine (t : Tri K) (h : t.ok = true) : Affine.Triangle ℝ Plane :=
  ⟨![realPoint t.a, realPoint t.b, realPoint t.c], Plane.affineIndependent (Tri.cross_ne_zero h)⟩

namespace Geo

/-- Writes the values of the operations of a picture as real numbers. -/
local macro "vals" : tactic => `(tactic|
  simp only [realPoint_zero, realPoint_one, val_add, val_sub, val_mul, val_neg, val_div, val_ofRat,
    vdot, vsub, vadd, vsmul, vcross, vperp, vnormSq, radiusSq, vlerp])

omit [RealScalar K] [AllNormal K] in
/-- The triangle is one when its three points are not collinear. -/
theorem Tri.ok_iff (t : Tri K) : t.ok = true ↔ collinear t.a t.b t.c = false := by
  simp [Tri.ok]

/-- The triangle with the vertices numbered from the vertex `i` on, in the same order around. -/
def Tri.from (t : Tri K) : Fin 3 → Tri K
  | 0 => t
  | 1 => ⟨t.b, t.c, t.a⟩
  | 2 => ⟨t.c, t.a, t.b⟩

/-- The renumbered vertices are not on one line either. -/
theorem Tri.ok_from {t : Tri K} (h : t.ok = true) (i : Fin 3) : (t.from i).ok = true := by
  have := cross_ne_zero h
  fin_cases i
  · exact h
  all_goals
    simp only [Tri.from, Tri.ok, collinear, Bool.not_eq_true', isZero_eq_false_iff, val_vcross,
      vsub, val_sub]
    contrapose this
    linear_combination this

/-- The renumbering of the vertices, for `Affine.Simplex.reindex`. -/
theorem Tri.toAffine_from {t : Tri K} (h : t.ok = true) (i : Fin 3) :
    (t.from i).toAffine (Tri.ok_from h i) = (t.toAffine h).reindex (Equiv.subRight i) := by
  ext j : 2
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Centers in every field -/

/-- The center of the circle through the three vertices. -/
def Tri.circumcenter (t : Tri K) : K × K := Geo.circumcenter t.a t.b t.c

/-- The point where the medians meet. -/
def Tri.centroid (t : Tri K) : K × K := Geo.centroid t.a t.b t.c

/-- The point where the altitudes meet. -/
def Tri.orthocenter (t : Tri K) : K × K := Geo.orthocenter t.a t.b t.c

/-- The center of the nine-point circle. -/
def Tri.ninePointCenter (t : Tri K) : K × K := Geo.ninePointCenter t.a t.b t.c

/-- The foot of the altitude from the vertex `i`. -/
def Tri.altitudeFoot (t : Tri K) (i : Fin 3) : K × K :=
  foot (t.from i).a (t.from i).b (t.from i).c

private theorem mem_span (T : Affine.Triangle ℝ Plane) (p : Plane) :
    p ∈ affineSpan ℝ (Set.range T.points) := by
  rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]
  trivial

private theorem circumcenter_aux (a1 a2 b1 b2 c1 c2 d : ℝ)
    (hd : d = 2 * (a1 * (b2 - c2) + b1 * (c2 - a2) + c1 * (a2 - b2))) (h0 : d ≠ 0) :
    let x := ((a1 * a1 + a2 * a2) * (b2 - c2) + (b1 * b1 + b2 * b2) * (c2 - a2) +
      (c1 * c1 + c2 * c2) * (a2 - b2)) / d
    let y := ((a1 * a1 + a2 * a2) * (c1 - b1) + (b1 * b1 + b2 * b2) * (a1 - c1) +
      (c1 * c1 + c2 * c2) * (b1 - a1)) / d
    (b1 - x) * (b1 - x) + (b2 - y) * (b2 - y) = (a1 - x) * (a1 - x) + (a2 - y) * (a2 - y) ∧
    (c1 - x) * (c1 - x) + (c2 - y) * (c2 - y) = (a1 - x) * (a1 - x) + (a2 - y) * (a2 - y) := by
  constructor <;>
  · field_simp
    subst hd
    ring

/-- The circumcenter is Mathlib's. -/
theorem Tri.circumcenter_eq (t : Tri K) (h : t.ok = true) :
    realPoint t.circumcenter = (t.toAffine h).circumcenter := by
  have hd := cross_ne_zero h
  have hd' : (2 : ℝ) * (val t.a.1 * (val t.b.2 - val t.c.2) + val t.b.1 * (val t.c.2 - val t.a.2) +
      val t.c.1 * (val t.a.2 - val t.b.2)) ≠ 0 := by
    contrapose hd
    linarith
  have k := circumcenter_aux _ _ _ _ _ _ _ rfl hd'
  have key : ∀ p ∈ [t.b, t.c], dist (realPoint p) (realPoint t.circumcenter) =
      dist (realPoint t.a) (realPoint t.circumcenter) := by
    intro p hp
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_realPoint_sq, dist_realPoint_sq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Tri.circumcenter, Geo.circumcenter]
      vals
      exact_mod_cast k.1
    · simp only [Tri.circumcenter, Geo.circumcenter]
      vals
      exact_mod_cast k.2
  refine (t.toAffine h).eq_circumcenter_of_dist_eq (mem_span _ _)
    (r := dist (realPoint t.a) (realPoint t.circumcenter)) fun i => ?_
  fin_cases i
  · rfl
  · exact key t.b (by simp)
  · exact key t.c (by simp)

/-- The centroid is Mathlib's. -/
theorem Tri.centroid_eq (t : Tri K) (h : t.ok = true) :
    realPoint t.centroid = (t.toAffine h).centroid := by
  rw [Affine.Simplex.centroid, Finset.centroid_def, Finset.affineCombination_eq_linear_combination
    _ _ _ (by simp [Finset.sum_const])]
  apply Plane.ext <;>
  · simp [Fin.sum_univ_three, Tri.toAffine, Tri.centroid, Geo.centroid, Finset.centroidWeights]
    ring

/-- The orthocenter is Mathlib's. -/
theorem Tri.orthocenter_eq (t : Tri K) (h : t.ok = true) :
    realPoint t.orthocenter = (t.toAffine h).orthocenter := by
  rw [Affine.Triangle.orthocenter_eq_smul_vsub_vadd_circumcenter]
  have hG := t.centroid_eq h
  rw [Affine.Simplex.centroid] at hG
  rw [← t.circumcenter_eq, ← hG]
  apply Plane.ext <;>
  · simp [Tri.orthocenter, Geo.orthocenter, Tri.centroid, Tri.circumcenter, Geo.centroid]
    ring

/-- The center of the nine-point circle is Mathlib's. -/
theorem Tri.ninePointCenter_eq (t : Tri K) (h : t.ok = true) :
    realPoint t.ninePointCenter = (t.toAffine h).ninePointCircle.center := by
  rw [Affine.Simplex.ninePointCircle_center, ← t.circumcenter_eq, ← t.centroid_eq]
  apply Plane.ext <;>
  · simp [Tri.ninePointCenter, Geo.ninePointCenter, Geo.orthocenter, Tri.centroid,
      Tri.circumcenter, Geo.centroid, Geo.midpoint, vlerp]
    ring

/-! ### Feet of perpendiculars -/

/-- The middle of a segment is Mathlib's. -/
theorem midpoint_eq (p q : K × K) :
    realPoint (Geo.midpoint p q) = _root_.midpoint ℝ (realPoint p) (realPoint q) := by
  rw [midpoint_eq_smul_add]
  apply Plane.ext <;>
  · simp [Geo.midpoint, vlerp]
    ring

/-- The foot of the perpendicular from `p` to the line through `a` and `b` is Mathlib's orthogonal
projection of `p` on that line. -/
theorem foot_eq (p a b : K × K) (h : realPoint a ≠ realPoint b) :
    realPoint (foot p a b) =
      EuclideanGeometry.orthogonalProjection line[ℝ, realPoint a, realPoint b] (realPoint p) := by
  symm
  have hD : (val b.1 - val a.1) * (val b.1 - val a.1) +
      (val b.2 - val a.2) * (val b.2 - val a.2) ≠ 0 := by
    intro e
    refine h (Plane.ext ?_ ?_)
    · simp only [realPoint_zero]
      nlinarith [mul_self_nonneg (val b.1 - val a.1), mul_self_nonneg (val b.2 - val a.2)]
    · simp only [realPoint_one]
      nlinarith [mul_self_nonneg (val b.1 - val a.1), mul_self_nonneg (val b.2 - val a.2)]
  rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  refine ⟨?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨val (vdot (vsub p a) (vsub b a) / vdot (vsub b a) (vsub b a)), ?_⟩
    apply Plane.ext <;>
    · simp [AffineMap.lineMap_apply, foot, vsub]
      ring
  · rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, vsub_eq_sub, PiLp.sub_apply, foot, RCLike.inner_apply,
      conj_trivial]
    vals
    linear_combination -div_mul_cancel₀ ((val p.1 - val a.1) * (val b.1 - val a.1) +
      (val p.2 - val a.2) * (val b.2 - val a.2)) hD

/-- The vertices of a triangle of a picture are three different points of the plane. -/
theorem Tri.realPoint_ne {t : Tri K} (h : t.ok = true) : realPoint t.b ≠ realPoint t.c :=
  (t.toAffine h).independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)

private theorem orthogonalProjectionSpan_faceOpposite_zero (T : Affine.Triangle ℝ Plane)
    (p : Plane) : ((T.faceOpposite 0).orthogonalProjectionSpan p : Plane) =
      EuclideanGeometry.orthogonalProjection line[ℝ, T.points 1, T.points 2] p := by
  refine EuclideanGeometry.eq_orthogonalProjection_of_eq_subspace ?_ p
  rw [Affine.Simplex.range_faceOpposite_points]
  congr 1
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- The foot of an altitude is Mathlib's. -/
theorem Tri.altitudeFoot_eq (t : Tri K) (h : t.ok = true) (i : Fin 3) :
    realPoint (t.altitudeFoot i) = (t.toAffine h).altitudeFoot i := by
  have h0 := Tri.ok_from h i
  trans ((t.from i).toAffine h0).altitudeFoot 0
  · rw [Affine.Simplex.altitudeFoot, orthogonalProjectionSpan_faceOpposite_zero]
    exact foot_eq _ _ _ (Tri.realPoint_ne h0)
  · rw [Tri.toAffine_from h, Affine.Simplex.altitudeFoot_reindex]
    simp

/-! ### Centers from the lengths of the sides -/

/-- The center of the circle inside the triangle that touches its three sides, when the field holds
the ratios of the lengths of the sides. -/
def Tri.incenter? (t : Tri K) : Option (K × K) := Geo.incenter? t.a t.b t.c

/-- The center of the circle that touches the side opposite to the vertex `i` from the outside, when
the field holds the ratios of the lengths of the sides. -/
def Tri.excenter? (t : Tri K) (i : Fin 3) : Option (K × K) :=
  Geo.excenter? (t.from i).a (t.from i).b (t.from i).c

/-- The incenter of a triangle whose field holds it. -/
def Tri.incenter (t : Tri K) (h : t.incenter?.isSome = true := by geo_exists) : K × K :=
  t.incenter?.get h

/-- The excenter opposite to the vertex `i` of a triangle whose field holds it. -/
def Tri.excenter (t : Tri K) (i : Fin 3) (h : (t.excenter? i).isSome = true := by geo_exists) :
    K × K := (t.excenter? i).get h

private theorem sum_three {M : Type} [AddCommMonoid M] (f : Fin (2 + 1) → M) :
    ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- The heights of a triangle are in the inverse ratio of its sides. So the center of a circle that
touches the lines of the sides has the lengths of the sides as weights, each with a sign. -/
private theorem excenter_eq_smul (T : Affine.Triangle ℝ Plane) (signs : Finset (Fin 3)) :
    let w (i : Fin 3) : ℝ :=
      (if i ∈ signs then -1 else 1) * dist (T.points (i + 1)) (T.points (i + 2))
    T.excenter signs =
      (w 0 + w 1 + w 2)⁻¹ • (w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2) := by
  intro w
  have hv : 0 < T.volume := by
    have := T.height_pos 0
    have p0 : 0 < dist (T.points 1) (T.points 2) :=
      dist_pos.2 (T.independent.injective.ne (by decide))
    rw [T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)]
    positivity
  have hh (i : Fin 3) : (T.height i)⁻¹ =
      (2 * T.volume)⁻¹ * dist (T.points (i + 1)) (T.points (i + 2)) := by
    have := T.height_pos i
    have hd : 0 < dist (T.points (i + 1)) (T.points (i + 2)) :=
      dist_pos.2 (T.independent.injective.ne (by fin_cases i <;> decide))
    rw [T.volume_eq_height_mul (i₁ := i) (i₂ := i + 1) (i₃ := i + 2) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)]
    field_simp
  have hw (i : Fin 3) : T.excenterWeightsUnnorm signs i = (2 * T.volume)⁻¹ * w i := by
    simp only [Affine.Simplex.excenterWeightsUnnorm, hh, w]
    ring
  rw [T.excenter_eq_affineCombination, Finset.affineCombination_eq_linear_combination _ _ _
    (by simpa using T.excenterExists signs)]
  simp only [sum_three, Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hw]
  have : ((2 * T.volume)⁻¹ * w 0 + (2 * T.volume)⁻¹ * w 1 + (2 * T.volume)⁻¹ * w 2)⁻¹ *
      (2 * T.volume)⁻¹ = (w 0 + w 1 + w 2)⁻¹ := by
    rw [← mul_add, ← mul_add, mul_inv, inv_inv]
    field_simp
  simp only [smul_add, smul_smul, ← mul_assoc, this]

private theorem dist_mul_dist {p q r s : K × K} {m : K}
    (h : Scalar.sqrt? (radiusSq p q * radiusSq r s) = some m) :
    val m = dist (realPoint p) (realPoint q) * dist (realPoint r) (realPoint s) := by
  rw [val_sqrt? h, val_mul, ← dist_realPoint_sq, ← dist_realPoint_sq, ← mul_pow,
    Real.sqrt_sq (by positivity), dist_comm (realPoint q), dist_comm (realPoint s)]

private theorem ofRatios?_eq {t : Tri K} (h : t.ok = true) (signs : Finset (Fin 3))
    {f : K → K → K → K × K × K} {o : K × K}
    (hf : ∀ x y z, val (f x y z).1 = (if 0 ∈ signs then -1 else 1) * val x ∧
      val (f x y z).2.1 = (if 1 ∈ signs then -1 else 1) * val y ∧
      val (f x y z).2.2 = (if 2 ∈ signs then -1 else 1) * val z)
    (ho : ofRatios? f t.a t.b t.c = some o) :
    realPoint o = (t.toAffine h).excenter signs := by
  rw [excenter_eq_smul]
  have p0 : 0 < dist (realPoint t.b) (realPoint t.c) := dist_pos.2 (Tri.realPoint_ne h)
  simp only [ofRatios?, sideRatios?, Option.bind_eq_bind] at ho
  rw [ite_eq_right (by simpa [Tri.ok] using h)] at ho
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ho
  obtain ⟨⟨x, y, z⟩, ⟨ab, hab, ac, hac, he⟩, ho⟩ := ho
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only at ho
  split_ifs at ho
  cases ho
  obtain ⟨f0, f1, f2⟩ := hf (radiusSq t.b t.c) ab ac
  have q0 : val (radiusSq t.b t.c) =
      dist (realPoint t.b) (realPoint t.c) * dist (realPoint t.b) (realPoint t.c) := by
    rw [← dist_realPoint_sq, dist_comm, sq]
  rw [q0] at f0
  rw [dist_mul_dist hab] at f1
  rw [dist_mul_dist hac] at f2
  have pt : (t.toAffine h).points 0 = realPoint t.a ∧ (t.toAffine h).points 1 = realPoint t.b ∧
      (t.toAffine h).points 2 = realPoint t.c := ⟨rfl, rfl, rfl⟩
  simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, pt]
  generalize dist (realPoint t.b) (realPoint t.c) = A at *
  generalize dist (realPoint t.c) (realPoint t.a) = B at *
  generalize dist (realPoint t.a) (realPoint t.b) = C at *
  generalize (if (0 : Fin 3) ∈ signs then (-1 : ℝ) else 1) = e0 at *
  generalize (if (1 : Fin 3) ∈ signs then (-1 : ℝ) else 1) = e1 at *
  generalize (if (2 : Fin 3) ∈ signs then (-1 : ℝ) else 1) = e2 at *
  have scale (u v w : ℝ) : (e0 * (A * A) * u + e1 * (A * B) * v + e2 * (A * C) * w) /
      (e0 * (A * A) + e1 * (A * B) + e2 * (A * C)) =
      (e0 * A + e1 * B + e2 * C)⁻¹ * (e0 * A * u + e1 * B * v + e2 * C * w) := by
    rw [show e0 * (A * A) * u + e1 * (A * B) * v + e2 * (A * C) * w =
      A * (e0 * A * u + e1 * B * v + e2 * C * w) by ring, show e0 * (A * A) + e1 * (A * B) +
      e2 * (A * C) = A * (e0 * A + e1 * B + e2 * C) by ring, mul_div_mul_left _ _ p0.ne',
      div_eq_inv_mul]
  apply Plane.ext <;>
  · simp only [barycentric, realPoint_zero, realPoint_one, val_div, val_mul, val_add, f0, f1, f2,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    exact scale _ _ _

/-- The incenter, when the field holds it, is Mathlib's. -/
theorem Tri.incenter?_eq {t : Tri K} (h : t.ok = true) {o : K × K} (ho : t.incenter? = some o) :
    realPoint o = (t.toAffine h).incenter := by
  rw [← Affine.Simplex.excenter_empty]
  exact ofRatios?_eq h ∅ (f := fun x y z => (x, y, z)) (fun x y z => by simp) ho

/-- The excenter opposite to the vertex `i`, when the field holds it, is Mathlib's. -/
theorem Tri.excenter?_eq {t : Tri K} (h : t.ok = true) {i : Fin 3} {o : K × K}
    (ho : t.excenter? i = some o) : realPoint o = (t.toAffine h).excenter {i} := by
  have := ofRatios?_eq (Tri.ok_from h i) {0} (f := fun x y z => (-x, y, z))
    (fun x y z => by simp) ho
  rw [this, Tri.toAffine_from h, Affine.Simplex.excenter_reindex]
  congr 1
  simp

/-- The incenter is Mathlib's. -/
theorem Tri.incenter_eq (t : Tri K) (h : t.ok = true) (ho : t.incenter?.isSome = true) :
    realPoint (t.incenter ho) = (t.toAffine h).incenter :=
  Tri.incenter?_eq h (Option.some_get _).symm

/-- The excenter opposite to the vertex `i` is Mathlib's. -/
theorem Tri.excenter_eq (t : Tri K) (h : t.ok = true) (i : Fin 3)
    (ho : (t.excenter? i).isSome = true) :
    realPoint (t.excenter i ho) = (t.toAffine h).excenter {i} :=
  Tri.excenter?_eq h (Option.some_get _).symm

/-! ### Circles -/

/-- The circle of a picture as a sphere of Mathlib. -/
noncomputable def Circ.toSphere (c : Circ K) : EuclideanGeometry.Sphere Plane :=
  ⟨realPoint c.center, dist (realPoint c.through) (realPoint c.center)⟩

/-- `Circ.contains` is membership in the sphere. -/
theorem Circ.contains_iff (c : Circ K) (p : K × K) :
    c.contains p = true ↔ realPoint p ∈ c.toSphere := by
  rw [EuclideanGeometry.mem_sphere]
  change _ ↔ dist (realPoint p) (realPoint c.center) =
    dist (realPoint c.through) (realPoint c.center)
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_realPoint_sq, dist_realPoint_sq,
    ← sub_eq_zero (a := val _), ← val_sub, ← isZero_iff]
  rfl

/-- The power of a point is Mathlib's. -/
theorem Circ.power_eq (c : Circ K) (p : K × K) :
    val (c.power p) = c.toSphere.power (realPoint p) := by
  change _ = dist (realPoint p) (realPoint c.center) ^ 2 -
    dist (realPoint c.through) (realPoint c.center) ^ 2
  rw [dist_realPoint_sq, dist_realPoint_sq, ← val_sub]
  rfl

/-- The inversion of a picture is Mathlib's. -/
theorem invert_eq (c : Circ K) (x : K × K) :
    realPoint (invert c x) = EuclideanGeometry.inversion (realPoint c.center)
      (dist (realPoint c.through) (realPoint c.center)) (realPoint x) := by
  rw [EuclideanGeometry.inversion, div_pow, dist_realPoint_sq, dist_realPoint_sq]
  apply Plane.ext <;>
  · simp [invert, Circ.sq, vsmul, vsub, vadd]
    ring

/-- The circle through the three vertices. -/
def Tri.circumcircle (t : Tri K) : Circ K := Geo.circumcircle t.a t.b t.c

/-- The circle inside the triangle that touches its three sides. -/
def Tri.incircle (t : Tri K) : Circ K := Geo.incircle t.a t.b t.c

/-- The circle that touches the side opposite to the vertex `i` from the outside, and the lines of
the two other sides. -/
def Tri.excircle (t : Tri K) (i : Fin 3) : Circ K :=
  Geo.excircle (t.from i).a (t.from i).b (t.from i).c

/-- The nine-point circle: it goes through the middles of the sides and the feet of the
altitudes. -/
def Tri.ninePointCircle (t : Tri K) : Circ K := Geo.ninePointCircle t.a t.b t.c

/-- The circumcircle drawn is Mathlib's circumsphere. -/
theorem Tri.circumcircle_eq (t : Tri K) (h : t.ok = true) :
    t.circumcircle.toSphere = (t.toAffine h).circumsphere := by
  have hc : ¬ collinear t.a t.b t.c = true := by simpa [Tri.ok] using h
  have e := t.circumcenter_eq h
  rw [Tri.circumcircle, Geo.circumcircle, ite_eq_right hc]
  ext1
  · exact e
  · change dist (realPoint t.a) (realPoint t.circumcenter) = (t.toAffine h).circumradius
    rw [e]
    exact (t.toAffine h).dist_circumcenter_eq_circumradius 0

private theorem touching_eq {t : Tri K} (h : t.ok = true) {signs : Finset (Fin 3)} {o : K × K}
    (ho : realPoint o = (t.toAffine h).excenter signs) :
    (Impl.touching (some o) t.b t.c).toSphere = (t.toAffine h).exsphere signs := by
  ext1
  · exact ho
  · change dist (realPoint (foot o t.b t.c)) (realPoint o) = (t.toAffine h).exradius signs
    rw [← ((t.toAffine h).excenterExists signs).dist_excenter 0, dist_comm, ho,
      Affine.Simplex.touchpoint, orthogonalProjectionSpan_faceOpposite_zero, ← ho,
      foot_eq _ _ _ (Tri.realPoint_ne h)]
    rfl

/-- The incircle drawn is Mathlib's insphere. The field must hold the incenter. -/
theorem Tri.incircle_eq (t : Tri K) (h : t.ok = true) (ho : t.incenter?.isSome = true) :
    t.incircle.toSphere = (t.toAffine h).insphere := by
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 ho
  have := touching_eq h (signs := ∅) ((Tri.incenter?_eq h e).trans
    (Affine.Simplex.excenter_empty _).symm)
  rw [Affine.Simplex.exsphere_empty] at this
  rw [← this, Tri.incircle, Geo.incircle, ← e]
  rfl

/-- The excircle drawn opposite to the vertex `i` is Mathlib's exsphere. The field must hold the
excenter. -/
theorem Tri.excircle_eq (t : Tri K) (h : t.ok = true) (i : Fin 3)
    (ho : (t.excenter? i).isSome = true) :
    (t.excircle i).toSphere = (t.toAffine h).exsphere {i} := by
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 ho
  have h0 := Tri.ok_from h i
  have := touching_eq h0 (signs := {0}) (ofRatios?_eq h0 {0} (f := fun x y z => (-x, y, z))
    (fun x y z => by simp) e)
  rw [Tri.toAffine_from h, Affine.Simplex.exsphere_reindex] at this
  rw [Tri.excircle, Geo.excircle]
  convert this using 2
  · rw [← e]
    rfl
  · simp

/-- The nine-point circle drawn is Mathlib's. -/
theorem Tri.ninePointCircle_eq (t : Tri K) (h : t.ok = true) :
    t.ninePointCircle.toSphere = (t.toAffine h).ninePointCircle := by
  let m : Tri K := medialTriangle t.a t.b t.c
  have hm : m.ok = true := by
    have := cross_ne_zero h
    simp only [Tri.ok, collinear, Bool.not_eq_true', isZero_eq_false_iff, val_vcross, vsub,
      val_sub, m, medialTriangle, Geo.midpoint, vlerp, val_add, val_mul, val_ofRat]
    contrapose this
    push_cast at this
    linear_combination 4 * this
  rw [Affine.Simplex.ninePointCircle_eq_circumsphere_medial]
  refine (m.circumcircle_eq hm).trans ?_
  congr 1
  ext i : 1
  rw [Affine.Simplex.medial_points, Affine.Simplex.faceOppositeCentroid_eq_sum_vsub_vadd,
    sum_three]
  fin_cases i <;> apply Plane.ext <;>
  · simp [Tri.toAffine, m, medialTriangle, Geo.midpoint, vlerp]
    ring

/-! ### Lines -/

private theorem line_aux {u v X Y : ℝ} (hD : u * u + v * v ≠ 0) (h : u * Y - v * X = 0) :
    (X * u + Y * v) / (u * u + v * v) * u = X ∧ (X * u + Y * v) / (u * u + v * v) * v = Y := by
  constructor
  · rw [div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination v * h
  · rw [div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination -u * h

/-- A line of a picture is Mathlib's line through its two points. -/
theorem Line.contains_iff (l : Line K) (h : l.ok = true) (x : K × K) :
    l.contains x = true ↔ realPoint x ∈ line[ℝ, realPoint l.p, realPoint l.q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have e : l.contains x = true ↔ (val l.q.1 - val l.p.1) * (val x.2 - val l.p.2) -
      (val l.q.2 - val l.p.2) * (val x.1 - val l.p.1) = 0 := by
    simp [Line.contains, collinear, vsub]
  rw [e]
  have hd : (val l.q.1 - val l.p.1) * (val l.q.1 - val l.p.1) +
      (val l.q.2 - val l.p.2) * (val l.q.2 - val l.p.2) ≠ 0 := by
    simpa [Line.ok, Line.dir, vsub, sq] using h
  constructor
  · intro h
    refine ⟨((val x.1 - val l.p.1) * (val l.q.1 - val l.p.1) + (val x.2 - val l.p.2) *
      (val l.q.2 - val l.p.2)) / ((val l.q.1 - val l.p.1) * (val l.q.1 - val l.p.1) +
      (val l.q.2 - val l.p.2) * (val l.q.2 - val l.p.2)), ?_⟩
    apply Plane.ext
    · simp [AffineMap.lineMap_apply, (line_aux hd h).1]
    · simp [AffineMap.lineMap_apply, (line_aux hd h).2]
  · rintro ⟨r, hr⟩
    have h0 := congrFun (congrArg WithLp.ofLp hr) 0
    have h1 := congrFun (congrArg WithLp.ofLp hr) 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, realPoint_zero, realPoint_one, smul_eq_mul] at h0 h1
    rw [← h0, ← h1]
    ring

end Geo

/-! ### Triangles of Mathlib with exact coordinates -/

section Triangle

variable {F : Type} [Field F]

/-- Three points of `F × F` are affinely independent when their cross product is not zero. -/
theorem affineIndependent_iff_cross_ne_zero {a b c : F × F} : AffineIndependent F ![a, b, c] ↔
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub F _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  have e : (fun i : {x : Fin 3 // x ≠ 0} => (![a, b, c] i -ᵥ ![a, b, c] 0 : F × F)) ∘
      (finSuccAboveEquiv (0 : Fin 3)) = ![b - a, c - a] := by
    funext i
    fin_cases i <;> simp [finSuccAboveEquiv]
  rw [e, LinearIndependent.pair_iff]
  set u := b - a
  set v := c - a
  change _ ↔ u.1 * v.2 - u.2 * v.1 ≠ 0
  constructor
  · intro ind h0
    have h1 := ind v.2 (-u.2) (Prod.ext (by simp; linear_combination h0) (by simp; ring))
    have h2 := ind v.1 (-u.1) (Prod.ext (by simp; ring) (by simp; linear_combination -h0))
    exact one_ne_zero (ind 1 0 (Prod.ext (by simp; linear_combination -h2.2)
      (by simp; linear_combination -h1.2))).1
  · intro h s t e
    have e0 : s * u.1 + t * v.1 = 0 := congrArg Prod.fst e
    have e1 : s * u.2 + t * v.2 = 0 := congrArg Prod.snd e
    constructor
    · refine (mul_eq_zero.1 (?_ : s * _ = 0)).resolve_right h
      linear_combination v.2 * e0 - v.1 * e1
    · refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_right h
      linear_combination u.1 * e1 - u.2 * e0

/-- The triangle of Mathlib with three given vertices whose cross product is not zero. The kernel
finds the proof for points that are written out. -/
def _root_.Affine.Triangle.ofPoints (a b c : F × F)
    (h : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by decide +kernel) :
    Affine.Triangle F (F × F) :=
  ⟨![a, b, c], affineIndependent_iff_cross_ne_zero.2 h⟩

-- `F` has the operations of Mathlib and those of the picture; `FieldScalar F` relates the two
set_option linter.overlappingInstances false

/-- The triangle of a picture with the vertices of a triangle of Mathlib. -/
def _root_.Affine.Triangle.toTri (T : Affine.Triangle F (F × F)) : Tri F :=
  ⟨T.points 0, T.points 1, T.points 2⟩

variable [Scalar F] [RealScalar F] [FieldScalar F] [AllNormal F]

/-- The three points of a triangle of a picture are affinely independent in Mathlib exactly when the
picture accepts the triangle. -/
theorem Geo.Tri.ok_iff_affineIndependent (t : Tri F) :
    t.ok = true ↔ AffineIndependent F ![t.a, t.b, t.c] := by
  obtain ⟨φ, hφ⟩ := FieldScalar.exists_ringHom (K := F)
  rw [affineIndependent_iff_cross_ne_zero, ← map_ne_zero φ]
  simp only [map_sub, map_mul]
  simp only [hφ]
  simp [Tri.ok, collinear, vsub]

/-- Each triangle of Mathlib is accepted by a picture. -/
theorem _root_.Affine.Triangle.toTri_ok (T : Affine.Triangle F (F × F)) : T.toTri.ok = true := by
  rw [Geo.Tri.ok_iff_affineIndependent]
  convert T.independent
  ext i : 1
  fin_cases i <;> rfl

/-- A triangle of Mathlib with exact coordinates, in the Euclidean plane. -/
noncomputable abbrev _root_.Affine.Triangle.toReal (T : Affine.Triangle F (F × F)) :
    Affine.Triangle ℝ Plane := T.toTri.toAffine T.toTri_ok

/-- The triangle in the Euclidean plane has the vertices of the triangle. -/
theorem _root_.Affine.Triangle.toReal_points (T : Affine.Triangle F (F × F)) (i : Fin 3) :
    T.toReal.points i = realPoint (T.points i) := by
  fin_cases i <;> rfl

omit [RealScalar F] [FieldScalar F] [AllNormal F] in
/-- A triangle of Mathlib, drawn: its three sides as a closed path. -/
def _root_.Affine.Triangle.draw (T : Affine.Triangle F (F × F)) : Elem F := T.toTri.draw

end Triangle

end PILean.Picture
