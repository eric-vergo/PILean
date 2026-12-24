/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import PILeanMathlib.HyperbolicSides

/-!
# The hyperbolic plane of a picture and that of Mathlib

The constructions of `PILean.Hyperbolic.UHP` draw points, segments, circles, perpendicular bisectors
and images under matrices in the upper half-plane. The theorems of this module say that these are
the points, the metric, the spheres and the action of Mathlib's `UpperHalfPlane`. They speak about
every point of `ℍ`, not only about those with coordinates in the field of the picture, and about the
points that the line of an element consists of (`PathTrace.elem`).

The points of a picture are pairs of numbers of a field `K` with real values (`RealScalar`), such as
`ℚ` or `QSqrt d`. The point `(x, y)` with `0 < y` is the point `x + i y` of `ℍ`
(`UHP.toHalfPlane`).

## Main results

* `UHP.val_cosh`: `UHP.cosh p q` is the hyperbolic cosine of the distance of `p` and `q`.
* `UHP.mem_segment_iff`: the drawn segment from `p` to `q` consists of the points `z` with
  `dist p z + dist z q = dist p q`.
* `UHP.elem_circle`: the drawn circle about `o` through `p` is the sphere about `o` through `p`.
* `UHP.mem_geodesic_bisector_iff`: the drawn perpendicular bisector of `p` and `q` consists of the
  points at equal distances from `p` and `q`.
* `UHP.mem_geodesic_bisector_vertical_iff`: the same for two points at the same height, up to the
  height at which the line is cut.
* `UHP.coe_smul_eq_act`: the image of a point under a matrix of positive determinant is its image
  under the action of `GL(2, ℝ)` on `ℍ`.
-/

namespace PILean.Hyperbolic.UHP

open PILean.Picture Vec RealScalar PathTrace

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

/-- A drawn point above the axis as a point of Mathlib's `ℍ`. -/
noncomputable def toHalfPlane (p : K × K) (h : 0 < val p.2) : UpperHalfPlane := ⟨point p, h⟩

omit [AllNormal K] in
@[simp] theorem coe_toHalfPlane (p : K × K) (h : 0 < val p.2) :
    (toHalfPlane p h : ℂ) = point p := rfl

/-! ### The distance -/

/-- The hyperbolic cosine of the distance, in coordinates. -/
theorem cosh_dist_eq (z w : UpperHalfPlane) : Real.cosh (dist z w) =
    ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

/-- **The distance**: the number `UHP.cosh p q` is the hyperbolic cosine of Mathlib's distance. -/
theorem val_cosh (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2) :
    val (UHP.cosh p q) = Real.cosh (dist (toHalfPlane p hp) (toHalfPlane q hq)) := by
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [UHP.cosh, val_add, val_one, val_div, val_radiusSq, val_mul, val_ofRat, Complex.sub_re,
    Complex.sub_im, coe_toHalfPlane, point_re, point_im, ← UpperHalfPlane.coe_im]
  push_cast
  ring

theorem dist_eq_iff_cosh {a b c d : UpperHalfPlane} :
    dist a b = dist c d ↔ Real.cosh (dist a b) = Real.cosh (dist c d) := by
  refine ⟨congrArg _, fun h => ?_⟩
  apply le_antisymm <;> rw [← abs_of_nonneg (dist_nonneg (x := a) (y := b)),
    ← abs_of_nonneg (dist_nonneg (x := c) (y := d)), ← Real.cosh_le_cosh]
  exacts [h.le, h.ge]

/-- Two drawn pairs of points are at the same distance exactly when `UHP.cosh` has the same value
for them. -/
theorem dist_eq_dist_iff (p q r s : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2) (hr : 0 < val r.2)
    (hs : 0 < val s.2) : dist (toHalfPlane p hp) (toHalfPlane q hq) =
      dist (toHalfPlane r hr) (toHalfPlane s hs) ↔ UHP.cosh p q = UHP.cosh r s := by
  rw [dist_eq_iff_cosh, ← val_cosh, ← val_cosh, val_inj]

/-! ### The segment -/

/-- The equality in the triangle inequality, by the hyperbolic cosines. -/
theorem dist_add_dist_eq_iff {p q z : UpperHalfPlane} : dist p z + dist z q = dist p q ↔
    Real.cosh (dist p z) * Real.cosh (dist z q) ≤ Real.cosh (dist p q) ∧
      (Real.cosh (dist p q) - Real.cosh (dist p z) * Real.cosh (dist z q)) ^ 2 =
        (Real.cosh (dist p z) ^ 2 - 1) * (Real.cosh (dist z q) ^ 2 - 1) := by
  set a := dist p z
  set b := dist z q
  set c := dist p q
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hc : 0 ≤ c := dist_nonneg
  have sa : Real.cosh a ^ 2 - 1 = Real.sinh a ^ 2 := by rw [Real.cosh_sq]; ring
  have sb : Real.cosh b ^ 2 - 1 = Real.sinh b ^ 2 := by rw [Real.cosh_sq]; ring
  have pos : 0 ≤ Real.sinh a * Real.sinh b :=
    mul_nonneg (Real.sinh_nonneg_iff.2 ha) (Real.sinh_nonneg_iff.2 hb)
  have h1 : a + b = c ↔ Real.cosh c - Real.cosh a * Real.cosh b = Real.sinh a * Real.sinh b := by
    rw [sub_eq_iff_eq_add', ← Real.cosh_add]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    apply le_antisymm <;> rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_of_nonneg hc,
      ← Real.cosh_le_cosh]
    exacts [h.ge, h.le]
  rw [h1, sa, sb, ← mul_pow]
  constructor
  · intro h
    exact ⟨by linarith, by rw [h]⟩
  · rintro ⟨h2, h3⟩
    exact (sq_eq_sq₀ (by linarith) pos).1 h3

/-- **The segment.** The drawn segment from `p` to `q` consists of the points of `ℍ` at which the
triangle inequality is an equality. -/
theorem mem_sideTrace_iff_dist (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2)
    (z : UpperHalfPlane) : (z : ℂ) ∈ sideTrace p q ↔
      dist (toHalfPlane p hp) z + dist z (toHalfPlane q hq) =
        dist (toHalfPlane p hp) (toHalfPlane q hq) := by
  rw [mem_sideTrace hp.le hq.le z.im_pos, dist_add_dist_eq_iff, cosh_dist_eq, cosh_dist_eq,
    cosh_dist_eq]
  simp only [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, coe_toHalfPlane, point_re, point_im,
    Geodesic.form, Geodesic.through, val_mul, val_neg, val_sub, val_add]
  have hz := z.im_pos
  rw [← UpperHalfPlane.coe_im] at hz
  generalize val p.1 = p1 at *
  generalize val p.2 = p2 at *
  generalize val q.1 = q1 at *
  generalize val q.2 = q2 at *
  generalize (z : ℂ).re = x at *
  generalize (z : ℂ).im = y at *
  -- the two conditions, without denominators
  have gram : (((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) / (2 * p2 * q2) -
      ((p1 - x) ^ 2 + p2 ^ 2 + y ^ 2) / (2 * p2 * y) *
        (((x - q1) ^ 2 + y ^ 2 + q2 ^ 2) / (2 * y * q2))) ^ 2 =
      ((((p1 - x) ^ 2 + p2 ^ 2 + y ^ 2) / (2 * p2 * y)) ^ 2 - 1) *
        ((((x - q1) ^ 2 + y ^ 2 + q2 ^ 2) / (2 * y * q2)) ^ 2 - 1) ↔
      (q1 - p1) * (x ^ 2 + y ^ 2) + (p1 * p1 + p2 * p2 - (q1 * q1 + q2 * q2)) * x +
        -((q1 - p1) * (p1 * p1 + p2 * p2) + (p1 * p1 + p2 * p2 - (q1 * q1 + q2 * q2)) * p1) =
          0 := by
    rw [← sub_eq_zero, ← pow_eq_zero_iff (n := 2) (a := (q1 - p1) * (x ^ 2 + y ^ 2) + _ + _)
      two_ne_zero, ← mul_eq_zero_iff_left (a := -(2 * p2 * q2 * y) ^ 2)
        (neg_ne_zero.2 (by positivity))]
    refine Eq.congr ?_ rfl
    field_simp
    ring
  have le : ((p1 - x) ^ 2 + p2 ^ 2 + y ^ 2) / (2 * p2 * y) *
      (((x - q1) ^ 2 + y ^ 2 + q2 ^ 2) / (2 * y * q2)) ≤
        ((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) / (2 * p2 * q2) ↔
      0 ≤ 2 * y ^ 2 * ((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) -
        ((p1 - x) ^ 2 + p2 ^ 2 + y ^ 2) * ((x - q1) ^ 2 + y ^ 2 + q2 ^ 2) := by
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (c := 4 * p2 * q2 * y ^ 2) (by positivity)]
    refine iff_of_eq (congrArg _ ?_)
    field_simp
    ring
  rw [gram, le]
  split_ifs with h
  · subst h
    have eL : 2 * y ^ 2 * ((p1 - p1) ^ 2 + p2 ^ 2 + q2 ^ 2) -
        ((p1 - x) ^ 2 + p2 ^ 2 + y ^ 2) * ((x - p1) ^ 2 + y ^ 2 + q2 ^ 2) =
        (y ^ 2 - p2 ^ 2) * (q2 ^ 2 - y ^ 2) -
          ((x - p1) ^ 2 * (2 * y ^ 2 + p2 ^ 2 + q2 ^ 2) + ((x - p1) ^ 2) ^ 2) := by
      ring
    rw [eL]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨?_, by ring⟩
      have : 0 ≤ (y ^ 2 - p2 ^ 2) * (q2 ^ 2 - y ^ 2) := by
        rcases Set.mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hp.le h1 2))
            (sub_nonneg.2 (pow_le_pow_left₀ hz.le h2 2))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hz.le h2 2))
            (sub_nonpos.2 (pow_le_pow_left₀ hq.le h1 2))
      simpa using this
    · rintro ⟨h1, h2⟩
      have h3 : (p2 ^ 2 - q2 ^ 2) * (x - p1) = 0 := by linear_combination h2
      have hx : x = p1 := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · by_contra hne
          have h5 : 0 < (x - p1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
          have h6 : (y ^ 2 - p2 ^ 2) * (q2 ^ 2 - y ^ 2) = -(y ^ 2 - p2 ^ 2) ^ 2 := by
            linear_combination -(y ^ 2 - p2 ^ 2) * h4
          have h7 : 0 < (x - p1) ^ 2 * (2 * y ^ 2 + p2 ^ 2 + q2 ^ 2) := by positivity
          linarith [sq_nonneg (y ^ 2 - p2 ^ 2), sq_nonneg ((x - p1) ^ 2)]
        · linarith
      subst hx
      refine ⟨rfl, Set.mem_uIcc.2 ?_⟩
      have h8 : 0 ≤ (y ^ 2 - p2 ^ 2) * (q2 ^ 2 - y ^ 2) := by simpa using h1
      rcases mul_nonneg_iff.1 h8 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact .inl ⟨(pow_le_pow_iff_left₀ hp.le hz.le two_ne_zero).1 (sub_nonneg.1 h4),
          (pow_le_pow_iff_left₀ hz.le hq.le two_ne_zero).1 (sub_nonneg.1 h5)⟩
      · exact .inr ⟨(pow_le_pow_iff_left₀ hq.le hz.le two_ne_zero).1 (sub_nonpos.1 h5),
          (pow_le_pow_iff_left₀ hz.le hp.le two_ne_zero).1 (sub_nonpos.1 h4)⟩
  · rw [and_comm]
    refine and_congr_left fun e => ?_
    have hD : 0 < (q1 - p1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h))
    have hC : 0 < ((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) ^ 2 - 4 * p2 ^ 2 * q2 ^ 2 := by
      have h1 : ((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) ^ 2 - 4 * p2 ^ 2 * q2 ^ 2 =
          ((q1 - p1) ^ 2 + (p2 - q2) ^ 2) * ((q1 - p1) ^ 2 + (p2 + q2) ^ 2) := by
        ring
      rw [h1]
      positivity
    have eL : (q1 - p1) ^ 2 * (2 * y ^ 2 * ((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) -
        ((p1 - x) ^ 2 + p2 ^ 2 + y ^ 2) * ((x - q1) ^ 2 + y ^ 2 + q2 ^ 2)) =
        (q1 - x) * (x - p1) *
          (((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) ^ 2 - 4 * p2 ^ 2 * q2 ^ 2) := by
      linear_combination ((q1 - p1) * ((p1 - q1) ^ 2 + p2 ^ 2 + q2 ^ 2) -
        2 * p2 ^ 2 * (q1 - x) - 2 * q2 ^ 2 * (x - p1) -
        ((q1 - p1) * (x ^ 2 + y ^ 2) + (p1 * p1 + p2 * p2 - (q1 * q1 + q2 * q2)) * x +
          -((q1 - p1) * (p1 * p1 + p2 * p2) +
            (p1 * p1 + p2 * p2 - (q1 * q1 + q2 * q2)) * p1))) * e
    rw [← mul_nonneg_iff_of_pos_left hD, eL, mul_nonneg_iff_of_pos_right hC, Set.mem_uIcc,
      mul_nonneg_iff, sub_nonneg, sub_nonneg, sub_nonpos, sub_nonpos]
    tauto

/-- **The segment**, as `UHP.segment` draws it: its points are those of `ℍ` at which the triangle
inequality is an equality. -/
theorem mem_segment_iff (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2)
    (z : UpperHalfPlane) : (z : ℂ) ∈ elem (UHP.segment p q) ↔
      dist (toHalfPlane p hp) z + dist z (toHalfPlane q hq) =
        dist (toHalfPlane p hp) (toHalfPlane q hq) := by
  have e : UHP.segment p q = Picture.draw (.segs (.move (.pt p) :: segsTo p q)) := by
    have h : ([p, q].all fun p => !Scalar.pos (-p.2)) = true := by
      simp [hp.le, hq.le]
    rw [UHP.segment, h]
    rfl
  have e' : path (.segs (.move (.pt p) :: segsTo p q)) = sideTrace p q := by
    have := segs_segsTo_append p q [] (point p)
    simp only [List.append_nil] at this
    rw [path, segs, this]
    simp [segs]
  rw [e, elem_draw, e', mem_sideTrace_iff_dist p q hp hq]

/-! ### The circle -/

/-- The drawn center is Mathlib's Euclidean center of the hyperbolic circle. -/
theorem point_center_circleOf (o p : K × K) (ho : 0 < val o.2) (hp : 0 < val p.2) :
    point (circleOf o p).center = ((toHalfPlane o ho).center
      (dist (toHalfPlane p hp) (toHalfPlane o ho)) : UpperHalfPlane) := by
  apply Complex.ext
  · rfl
  · simp only [circleOf, point_im, val_mul, UpperHalfPlane.coe_im, UpperHalfPlane.center_im]
    rw [val_cosh o p ho hp, dist_comm]
    rfl

/-- **The circle.** The drawn circle about `o` through `p` is the sphere of Mathlib's metric about
`o` through `p`. -/
theorem path_circleOf (o p : K × K) (ho : 0 < val o.2) (hp : 0 < val p.2) :
    path (circleOf o p).path = ((↑) : UpperHalfPlane → ℂ) ''
      Metric.sphere (toHalfPlane o ho) (dist (toHalfPlane p hp) (toHalfPlane o ho)) := by
  rw [UpperHalfPlane.image_coe_sphere]
  have e : path (circleOf o p).path = Metric.sphere (point (circleOf o p).center)
      (dist (point p) (point (circleOf o p).center)) := by
    simp [Geo.Circ.path, Picture.Path.circle, path, segs, circleOf]
  rw [e, point_center_circleOf o p ho hp, show point p = (toHalfPlane p hp : ℂ) from rfl,
    UpperHalfPlane.dist_center_dist]

/-- **The circle**, as `UHP.circle` draws it. -/
theorem elem_circle (o p : K × K) (ho : 0 < val o.2) (hp : 0 < val p.2) (h : o ≠ p) :
    elem (UHP.circle o p) = ((↑) : UpperHalfPlane → ℂ) ''
      Metric.sphere (toHalfPlane o ho) (dist (toHalfPlane p hp) (toHalfPlane o ho)) := by
  rw [← path_circleOf o p ho hp]
  have h1 : Impl.above [o, p] = true := by simp [Impl.above, ho, hp]
  have h2 : (circleOf o p).ok = true := by
    rw [Geo.Circ.ok, Geo.Circ.sq, Bool.not_eq_true', isZero_eq_false_iff, val_radiusSq]
    intro h0
    apply h
    have hc : dist (point p) (point (circleOf o p).center) = 0 := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_zero']
      simp only [Complex.sub_re, Complex.sub_im, point_re, point_im]
      simp only [circleOf] at h0 ⊢
      linarith
    rw [point_center_circleOf o p ho hp, show point p = (toHalfPlane p hp : ℂ) from rfl,
      UpperHalfPlane.dist_center_dist, mul_eq_zero, or_iff_right (UpperHalfPlane.im_ne_zero _),
      Real.sinh_eq_zero, dist_eq_zero] at hc
    have e := congrArg ((↑) : UpperHalfPlane → ℂ) hc
    exact Prod.ext (val_injective (congrArg Complex.re e)).symm
      (val_injective (congrArg Complex.im e)).symm
  rw [UHP.circle, h1, h2]
  rfl

/-! ### The perpendicular bisector -/

/-- The form of the perpendicular bisector is zero at the points at equal distances. -/
theorem form_bisector (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2) (z : UpperHalfPlane) :
    (Geodesic.bisector p q).form z = 0 ↔
      dist z (toHalfPlane p hp) = dist z (toHalfPlane q hq) := by
  have hz := z.im_pos
  rw [dist_eq_iff_cosh, cosh_dist_eq, cosh_dist_eq, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') (toHalfPlane p hp).im_ne_zero)
    (mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') (toHalfPlane q hq).im_ne_zero)]
  simp only [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, coe_toHalfPlane, point_re, point_im,
    Geodesic.form, Geodesic.bisector, val_mul, val_sub, val_add, val_ofRat]
  push_cast
  have h2 : 2 * (z : ℂ).im ≠ 0 := mul_ne_zero two_ne_zero hz.ne'
  constructor
  · intro h
    linear_combination 2 * (z : ℂ).im * h
  · intro h
    apply mul_left_cancel₀ h2
    linear_combination h

/-- The drawn half circle of a geodesic that is not vertical has all points of the geodesic. -/
theorem mem_path_geodesic {g : Geodesic K} {a b : K} (hv : g.vertical = false)
    (hd : 0 < val g.disc) (he : g.ends? = some (a, b)) (z : UpperHalfPlane) :
    (z : ℂ) ∈ path (.segs [.move (.pt (a, zero)), .arc (.pt (g.center, zero)) (.pt (b, zero))
      false]) ↔ g.form z = 0 := by
  have ha : val g.a ≠ 0 := by simpa [Geodesic.vertical] using hv
  rw [Geodesic.ends?, hv] at he
  simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff, Prod.mk.injEq] at he
  obtain ⟨r, hr, rfl, rfl⟩ := he
  have r2 := val_sqrt? hr
  have hd' : 0 < val g.disc / (2 * val g.a * (2 * val g.a)) :=
    div_pos hd (mul_self_pos.2 (mul_ne_zero two_ne_zero ha))
  simp only [val_div, val_mul, val_ofRat, Rat.cast_ofNat] at r2
  have r0 : 0 < val r := by rw [r2]; exact Real.sqrt_pos.2 hd'
  have rr : val r ^ 2 = val g.disc / (2 * val g.a * (2 * val g.a)) := by
    rw [r2, Real.sq_sqrt hd'.le]
  have hc : 2 * val g.a * val g.center = -val g.b := by
    rw [Geodesic.center, hv]
    simp only [Bool.false_eq_true, ite_false, val_div, val_neg, val_mul, val_ofRat]
    push_cast
    field_simp
  rw [eq_div_iff (mul_self_ne_zero.2 (mul_ne_zero two_ne_zero ha))] at rr
  simp only [Geodesic.disc, val_sub, val_mul, val_ofRat, Rat.cast_ofNat] at rr
  have rc : ‖point (g.center - r, zero) - point (g.center, zero)‖ =
      ‖point (g.center + r, zero) - point (g.center, zero)‖ := by
    rw [norm_sub_eq_iff]
    simp
  simp only [path, segs, Set.union_empty]
  rw [arc_false, mem_arc_iff_re rc (by simp; linarith) (by simp) (by simp), norm_sub_eq_iff]
  have hz := z.im_pos
  simp only [point_re, point_im, val_zero, val_add, val_sub, Geodesic.form, sub_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at *
  constructor
  · rintro ⟨h, -, -, -⟩
    apply mul_left_cancel₀ (mul_ne_zero four_ne_zero ha)
    linear_combination 4 * val g.a ^ 2 * h + rr + (4 * val g.a * z.re - 2 * val g.a * val g.center +
      val g.b) * hc
  · intro h
    have h1 : (z.re - val g.center) ^ 2 + z.im ^ 2 = val r ^ 2 := by
      apply mul_left_cancel₀ (mul_ne_zero four_ne_zero (mul_self_ne_zero.2 ha))
      linear_combination 4 * val g.a * h - rr - (4 * val g.a * z.re -
        2 * val g.a * val g.center + val g.b) * hc
    have h2 := abs_le_of_sq_le_sq' (a := z.re - val g.center) (b := val r)
      (by linarith [sq_nonneg z.im]) r0.le
    exact ⟨by linear_combination h1, hz.le, by linarith [h2.1], by linarith [h2.2]⟩

/-- **The perpendicular bisector**, as `UHP.geodesic` draws it. For points at different heights
whose bisector has its ends in the field, the drawn half circle consists of the points at equal distances
from `p` and `q`. -/
theorem mem_geodesic_bisector_iff (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2)
    (hv : val p.2 ≠ val q.2) (he : (Geodesic.bisector p q).ends?.isSome = true) (top : K)
    (z : UpperHalfPlane) : (z : ℂ) ∈ elem (UHP.geodesic (.bisector p q) top) ↔
      dist z (toHalfPlane p hp) = dist z (toHalfPlane q hq) := by
  obtain ⟨⟨a, b⟩, he⟩ := Option.isSome_iff_exists.1 he
  have h : (Geodesic.bisector p q).vertical = false := by
    rw [Geodesic.vertical, Geodesic.bisector, isZero_eq_false_iff, val_sub]
    exact sub_ne_zero.2 hv.symm
  have hd : 0 < val (Geodesic.bisector p q).disc := by
    have e : val (Geodesic.bisector p q).disc =
        4 * val p.2 * val q.2 * ((val q.1 - val p.1) ^ 2 + (val q.2 - val p.2) ^ 2) := by
      simp only [Geodesic.disc, Geodesic.bisector, val_sub, val_mul, val_add, val_ofRat]
      push_cast
      ring
    rw [e]
    have : 0 < (val q.2 - val p.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hv.symm)
    positivity
  have hok : (Geodesic.bisector p q).ok = true := by rwa [Geodesic.ok, pos_iff]
  have e : UHP.geodesic (.bisector p q) top = Picture.draw (.segs [.move (.pt (a, zero)),
      .arc (.pt ((Geodesic.bisector p q).center, zero)) (.pt (b, zero)) false]) := by
    rw [UHP.geodesic, hok, he, h]
    rfl
  rw [e, elem_draw, mem_path_geodesic h hd he z, form_bisector p q hp hq z]

/-- **The perpendicular bisector of two points at the same height**, as `UHP.geodesic` draws it: a
vertical line up to the height `top`, which consists of the points up to this height at equal
distances from `p` and `q`. -/
theorem mem_geodesic_bisector_vertical_iff (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2)
    (hv : val p.2 = val q.2) (hne : val p.1 ≠ val q.1) {top : K} (ht : 0 < val top)
    (z : UpperHalfPlane) : (z : ℂ) ∈ elem (UHP.geodesic (.bisector p q) top) ↔
      dist z (toHalfPlane p hp) = dist z (toHalfPlane q hq) ∧ z.im ≤ val top := by
  have h : (Geodesic.bisector p q).vertical = true := by
    rw [Geodesic.vertical, Geodesic.bisector, isZero_iff, val_sub, hv, sub_self]
  have hb : val (Geodesic.bisector p q).b ≠ 0 := by
    simp only [Geodesic.bisector, val_mul, val_sub, val_ofRat, hv, ← mul_sub]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hq.ne' (sub_ne_zero.2 hne.symm))
  have ha : val (Geodesic.bisector p q).a = 0 := by
    simp [Geodesic.bisector, hv]
  have e : UHP.geodesic (.bisector p q) top = Picture.draw
      (.segment (.pt ((Geodesic.bisector p q).center, zero))
        (.pt ((Geodesic.bisector p q).center, top))) := by
    have hok : (Geodesic.bisector p q).ok = true := by
      rw [Geodesic.ok, pos_iff]
      simp only [Geodesic.disc, val_sub, val_mul, ha, mul_zero, zero_mul, sub_zero]
      exact mul_self_pos.2 hb
    have hs : Scalar.pos top = true := by rwa [pos_iff]
    rw [UHP.geodesic, hok, h, Geodesic.ends?, h, hs]
    rfl
  · have hz := z.im_pos
    have hc : val (Geodesic.bisector p q).b * val (Geodesic.bisector p q).center =
        -val (Geodesic.bisector p q).c := by
      rw [Geodesic.center, ite_eq_left h, val_div, val_neg]
      field_simp
    rw [e, elem_draw, ← form_bisector p q hp hq z]
    simp only [Picture.Path.segment, path, segs, Set.union_empty]
    rw [mem_vertical_segment (p := point ((Geodesic.bisector p q).center, zero))
      (q := point ((Geodesic.bisector p q).center, top)) rfl]
    simp only [point_re, point_im, val_zero, Set.uIcc_of_le ht.le, Set.mem_Icc, Geodesic.form, ha,
      zero_mul, zero_add, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hz.le, true_and]
    refine and_congr_left fun _ => ⟨fun e => by rw [e]; linarith, fun e => ?_⟩
    apply mul_left_cancel₀ hb
    linarith

/-! ### The action -/

/-- The matrix of a picture as an element of `GL(2, ℝ)`. -/
noncomputable def toGL (m : Mob K) (h : 0 < val m.det) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![val m.a, val m.b; val m.c, val m.d] (by
    rw [Matrix.det_fin_two_of]
    simpa [Mob.det] using h.ne')

/-- **The action.** The image of a point of the half-plane under a matrix of positive determinant is
its image under Mathlib's action of `GL(2, ℝ)`. -/
theorem coe_smul_eq_act (m : Mob K) (h : 0 < val m.det) (p : K × K) (hp : 0 < val p.2) :
    ((toGL m h • toHalfPlane p hp : UpperHalfPlane) : ℂ) = point (m.act p) := by
  have hdet : 0 < (toGL m h).det.val := by
    change 0 < Matrix.det !![val m.a, val m.b; val m.c, val m.d]
    rw [Matrix.det_fin_two_of]
    simpa [Mob.det] using h
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  have hn : UpperHalfPlane.num (toGL m h) (toHalfPlane p hp) = val m.a * point p + val m.b := rfl
  have hd : UpperHalfPlane.denom (toGL m h) (toHalfPlane p hp) = val m.c * point p + val m.d := rfl
  rw [hn, hd]
  apply Complex.ext <;>
  simp only [point_re, point_im, Mob.act, Mob.denom, Mob.det, val_add, val_sub, val_mul, val_div,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  · rw [← add_div]
    congr 1 <;> ring
  · rw [← sub_div]
    congr 1 <;> ring

end PILean.Hyperbolic.UHP
