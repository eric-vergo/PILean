/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Hyperbolic.Disk
import PILeanMathlib.PathTrace

/-!
# The points of a drawn geodesic side

A side of a hyperbolic polygon is drawn as one arc or one straight segment. This module describes
the points that it draws by the geodesics on which the sides of the polygon lie. A geodesic is the
zero set of a form (`PILean.Hyperbolic.UHP.Geodesic`), and the form has a sign on each of its two
sides.

## Main definitions

* `UHP.Geodesic.form`: the form of a geodesic of the half-plane at a point of `ℂ`.
* `UHP.sideTrace`: the points that a side draws in the half-plane.
* `Disk.Geodesic.form`, `Disk.sideTrace`: the same for the disk.

## Main results

* `UHP.mem_sideTrace`: a side in coordinates.
* `UHP.mem_sideTrace_iff`: a side of a triangle is the part of its geodesic on which the forms of
  the other two sides are not negative.
* `Disk.mem_sideTrace_iff`: the same for the disk.
-/

namespace PILean.Hyperbolic.UHP

open PILean.Picture Vec RealScalar PathTrace

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

/-- The value of the form of a geodesic at a point of `ℂ`. -/
noncomputable def Geodesic.form (s : Geodesic K) (z : ℂ) : ℝ :=
  val s.a * (z.re ^ 2 + z.im ^ 2) + val s.b * z.re + val s.c

/-- The points of the drawn side from `p` to `q`. -/
noncomputable def sideTrace (p q : K × K) : Set ℂ := segs (segsTo p q) (point p) 0

omit [AllNormal K] in
/-- A path along the side from `p` to `q` draws the side, then the rest. -/
theorem segs_segsTo_append (p q : K × K) (l : List (Seg (Coord K))) (start : ℂ) :
    segs (segsTo p q ++ l) (point p) start = sideTrace p q ∪ segs l (point q) start := by
  unfold sideTrace segsTo
  dsimp only
  split <;> simp [segs]

/-- The points of a vertical segment. -/
theorem mem_vertical_segment {p q z : ℂ} (h : p.re = q.re) :
    z ∈ _root_.segment ℝ p q ↔ z.re = p.re ∧ z.im ∈ Set.uIcc p.im q.im := by
  rw [← segment_eq_uIcc]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, a, b, ha, hb, hab, by simp⟩
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, ← h]
    rw [← add_mul, hab, one_mul]
  · rintro ⟨h1, a, b, ha, hb, hab, e⟩
    refine ⟨a, b, ha, hb, hab, Complex.ext ?_ (by simpa using e)⟩
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, ← h, h1]
    rw [← add_mul, hab, one_mul]

/-- Two points at the same distance from a third, in coordinates. -/
theorem norm_sub_eq_iff {z p c : ℂ} : ‖z - c‖ = ‖p - c‖ ↔
    (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = (p.re - c.re) ^ 2 + (p.im - c.im) ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, ← sq]

/-- The points above the axis of a drawn side: those of its half circle between the first
coordinates of its ends, or of its vertical line between the heights. -/
theorem mem_sideTrace {p q : K × K} (hp : 0 ≤ val p.2) (hq : 0 ≤ val q.2) {z : ℂ}
    (hz : 0 < z.im) : z ∈ sideTrace p q ↔
      if val p.1 = val q.1 then z.re = val p.1 ∧ z.im ∈ Set.uIcc (val p.2) (val q.2)
      else (Geodesic.through p q).form z = 0 ∧ z.re ∈ Set.uIcc (val p.1) (val q.1) := by
  unfold sideTrace segsTo
  have hv : (Geodesic.through p q).vertical = true ↔ val p.1 = val q.1 := by
    rw [Geodesic.vertical, Geodesic.through, isZero_iff, val_sub, sub_eq_zero, eq_comm]
  dsimp only
  by_cases h : val p.1 = val q.1
  · rw [ite_eq_left (hv.2 h), ite_eq_left h]
    simp only [segs, Set.union_empty]
    exact mem_vertical_segment h
  · rw [ite_eq_right (mt hv.1 h), ite_eq_right h]
    simp only [segs, Set.union_empty]
    have ha : val q.1 - val p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    set c : ℂ := point ((Geodesic.through p q).center, zero) with hc
    have c0 : c.im = 0 := by simp [hc]
    have c1 : 2 * (val q.1 - val p.1) * c.re =
        val q.1 ^ 2 + val q.2 ^ 2 - (val p.1 ^ 2 + val p.2 ^ 2) := by
      have : c.re = val (Geodesic.through p q).center := rfl
      rw [this, Geodesic.center, ite_eq_right (mt hv.1 h)]
      simp only [Geodesic.through, val_div, val_mul, val_neg, val_sub, val_add, val_ofRat]
      push_cast
      field_simp
      ring
    have on : ∀ w : ℂ, ‖w - c‖ = ‖point p - c‖ ↔ (Geodesic.through p q).form w = 0 := by
      intro w
      rw [norm_sub_eq_iff, c0]
      simp only [point_re, point_im, Geodesic.form, Geodesic.through, val_mul, val_neg, val_sub,
        val_add]
      constructor
      · intro e
        linear_combination (val q.1 - val p.1) * e + (w.re - val p.1) * c1
      · intro e
        apply mul_left_cancel₀ ha
        linear_combination e - (w.re - val p.1) * c1
    have hqc : ‖point q - c‖ = ‖point p - c‖ := by
      rw [on]
      simp only [point_re, point_im, Geodesic.form, Geodesic.through, val_mul, val_neg, val_sub,
        val_add]
      ring
    have hs : Scalar.pos (p.1 - q.1) = true ↔ val q.1 < val p.1 := by simp
    rcases lt_or_gt_of_ne h with hlt | hlt
    · rw [Bool.eq_false_iff.2 (mt hs.1 hlt.not_gt), arc_false,
        mem_arc_iff_re hqc.symm hlt (by simpa [c0]) (by simpa [c0]), hqc, on, c0,
        Set.uIcc_of_le hlt.le]
      simp [hz.le, Set.mem_Icc]
    · rw [hs.2 hlt, mem_arc_iff_re hqc hlt (by simpa [c0]) (by simpa [c0]), on, c0,
        Set.uIcc_of_ge hlt.le]
      simp [hz.le, Set.mem_Icc]

/-- **A drawn side of a triangle.** Let `p` and `q` be the ends of the side on the geodesic `m`,
and `s` and `t` the other two sides: `s` goes through `p` and `t` through `q`, and each is positive
at the other end. Then the drawn side has exactly the points of the geodesic at which neither `s`
nor `t` is negative. -/
theorem mem_sideTrace_iff {m s t : Geodesic ℚ} {p q : K × K} (hp : 0 ≤ val p.2)
    (hq : 0 ≤ val q.2) (hm : m.a ≠ 0 ∨ m.b ≠ 0) (mp : m.form (point p) = 0)
    (mq : m.form (point q) = 0) (sp : s.form (point p) = 0) (sq : 0 < s.form (point q))
    (tq : t.form (point q) = 0) (tp : 0 < t.form (point p)) {z : ℂ} (hz : 0 < z.im) :
    z ∈ sideTrace p q ↔ m.form z = 0 ∧ 0 ≤ s.form z ∧ 0 ≤ t.form z := by
  rw [mem_sideTrace hp hq hz]
  simp only [Geodesic.form, val_rat, point_re, point_im, Geodesic.through, val_mul, val_neg,
    val_sub, val_add] at *
  have hm' : (m.a : ℝ) ≠ 0 ∨ (m.b : ℝ) ≠ 0 := by exact_mod_cast hm
  generalize (m.a : ℝ) = ma at *
  generalize (m.b : ℝ) = mb at *
  generalize (m.c : ℝ) = mc at *
  generalize (s.a : ℝ) = sa at *
  generalize (s.b : ℝ) = sb at *
  generalize (s.c : ℝ) = sc at *
  generalize (t.a : ℝ) = ta at *
  generalize (t.b : ℝ) = tb at *
  generalize (t.c : ℝ) = tc at *
  generalize val p.1 = p1 at *
  generalize val p.2 = p2 at *
  generalize val q.1 = q1 at *
  generalize val q.2 = q2 at *
  generalize z.re = x at *
  generalize z.im = y at *
  split_ifs with h
  · subst h
    have hne : q2 ^ 2 - p2 ^ 2 ≠ 0 := by
      intro h0
      have : q2 ^ 2 = p2 ^ 2 := by linarith
      rw [this] at sq
      linarith
    have a0 : ma = 0 := (mul_eq_zero.1 (show ma * (q2 ^ 2 - p2 ^ 2) = 0 by linarith)).resolve_right
      hne
    subst a0
    have hb : mb ≠ 0 := by simpa using hm'
    have hx : (0 * (x ^ 2 + y ^ 2) + mb * x + mc = 0) ↔ x = p1 := by
      constructor
      · intro e
        exact mul_left_cancel₀ hb (by linarith)
      · rintro rfl
        linarith
    rw [hx]
    refine and_congr_right fun e => ?_
    subst e
    have S : (sa * (x ^ 2 + y ^ 2) + sb * x + sc) = sa * (y ^ 2 - p2 ^ 2) := by linarith
    have T : (ta * (x ^ 2 + y ^ 2) + tb * x + tc) = ta * (y ^ 2 - q2 ^ 2) := by linarith
    have S' : 0 < sa * (q2 ^ 2 - p2 ^ 2) := by linarith
    have T' : 0 < ta * (p2 ^ 2 - q2 ^ 2) := by linarith
    rw [S, T, Set.mem_uIcc]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have sn : sa < 0 := by nlinarith
      have tn : 0 < ta := by nlinarith
      have h12 : q2 < p2 := by nlinarith
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg hz.le hq),
            mul_nonneg (sub_nonneg.2 h2) (add_nonneg hz.le hp)]
      · rintro ⟨h1, h2⟩
        have h1' : y ^ 2 ≤ p2 ^ 2 := by nlinarith
        have h2' : q2 ^ 2 ≤ y ^ 2 := by nlinarith
        exact .inr ⟨abs_le_of_sq_le_sq' h2' hz.le |>.2, abs_le_of_sq_le_sq' h1' hp |>.2⟩
    · have sn : 0 < sa := by nlinarith
      have tn : ta < 0 := by nlinarith
      have h12 : p2 < q2 := by nlinarith
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg hz.le hp),
            mul_nonneg (sub_nonneg.2 h2) (add_nonneg hz.le hq)]
        · linarith
      · rintro ⟨h1, h2⟩
        have h1' : p2 ^ 2 ≤ y ^ 2 := by nlinarith
        have h2' : y ^ 2 ≤ q2 ^ 2 := by nlinarith
        exact .inl ⟨abs_le_of_sq_le_sq' h1' hz.le |>.2, abs_le_of_sq_le_sq' h2' hq |>.2⟩
  · have a0 : ma ≠ 0 := by
      rintro rfl
      have hb : mb ≠ 0 := by simpa using hm'
      exact h (mul_left_cancel₀ hb (by linarith))
    have d0 : q1 - p1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have on : ((q1 - p1) * (x ^ 2 + y ^ 2) + (p1 * p1 + p2 * p2 - (q1 * q1 + q2 * q2)) * x +
        -((q1 - p1) * (p1 * p1 + p2 * p2) + (p1 * p1 + p2 * p2 - (q1 * q1 + q2 * q2)) * p1) = 0) ↔
        ma * (x ^ 2 + y ^ 2) + mb * x + mc = 0 := by
      constructor
      · intro e
        apply mul_left_cancel₀ d0
        linear_combination ma * e + (q1 - x) * mp + (x - p1) * mq
      · intro e
        apply mul_left_cancel₀ a0
        linear_combination (q1 - p1) * e - (q1 - x) * mp - (x - p1) * mq
    rw [on]
    refine and_congr_right fun e => ?_
    have S : ma * (q1 - p1) * (sa * (x ^ 2 + y ^ 2) + sb * x + sc) =
        ma * (x - p1) * (sa * (q1 ^ 2 + q2 ^ 2) + sb * q1 + sc) := by
      linear_combination ma * (q1 - x) * sp + sa * ((q1 - p1) * e - (q1 - x) * mp - (x - p1) * mq)
    have T : ma * (q1 - p1) * (ta * (x ^ 2 + y ^ 2) + tb * x + tc) =
        ma * (q1 - x) * (ta * (p1 ^ 2 + p2 ^ 2) + tb * p1 + tc) := by
      linear_combination ma * (x - p1) * tq + ta * ((q1 - p1) * e - (q1 - x) * mp - (x - p1) * mq)
    rw [mul_assoc, mul_assoc] at S T
    replace S := mul_left_cancel₀ a0 S
    replace T := mul_left_cancel₀ a0 T
    generalize sa * (x ^ 2 + y ^ 2) + sb * x + sc = s1 at *
    generalize ta * (x ^ 2 + y ^ 2) + tb * x + tc = t1 at *
    generalize sa * (q1 ^ 2 + q2 ^ 2) + sb * q1 + sc = s2 at *
    generalize ta * (p1 ^ 2 + p2 ^ 2) + tb * p1 + tc = t2 at *
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne h with hlt | hlt
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨nonneg_of_mul_nonneg_right (S ▸ mul_nonneg (sub_nonneg.2 h1) sq.le)
              (sub_pos.2 hlt), nonneg_of_mul_nonneg_right
              (T ▸ mul_nonneg (sub_nonneg.2 h2) tp.le) (sub_pos.2 hlt)⟩
        · linarith
      · rintro ⟨h1, h2⟩
        exact .inl ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_left
          (S ▸ mul_nonneg (sub_pos.2 hlt).le h1) sq), sub_nonneg.1 (nonneg_of_mul_nonneg_left
          (T ▸ mul_nonneg (sub_pos.2 hlt).le h2) tp)⟩
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
      · rintro ⟨h1, h2⟩
        exact .inr (by constructor <;> by_contra hc <;> push Not at hc <;> nlinarith)

end PILean.Hyperbolic.UHP

namespace PILean.Hyperbolic.Disk

open PILean.Picture Vec RealScalar PathTrace

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

/-- The value of the form of a geodesic of the disk at a point of `ℂ`. -/
noncomputable def Geodesic.form (s : Geodesic K) (w : ℂ) : ℝ :=
  val s.a * (w.re ^ 2 + w.im ^ 2 + 1) + val s.b * w.re + val s.c * w.im

/-- The points of the drawn side from `p` to `q`. -/
noncomputable def sideTrace (p q : K × K) : Set ℂ := segs (segsTo p q) (point p) 0

omit [AllNormal K] in
/-- A path along the side from `p` to `q` draws the side, then the rest. -/
theorem segs_segsTo_append (p q : K × K) (l : List (Seg (Coord K))) (start : ℂ) :
    segs (segsTo p q ++ l) (point p) start = sideTrace p q ∪ segs l (point q) start := by
  unfold sideTrace segsTo
  dsimp only
  split <;> simp [segs]

/-! ### The order of the points of an arc

Let `c` be the center of the circle of a geodesic of the disk, and let `x` and `y` be the inner and
the cross product of `c` with a point of the arc, so that `x² + y² = N (2 x - 1)` for `N = |c|²`.
Then the points are in the order of `y`, seen from the center of the disk and from `c`. -/

theorem order_aux {N x y x' y' : ℝ} (hN : 1 < N) (hx : 0 < x) (hx1 : x ≤ 1) (hx' : 0 < x')
    (hx1' : x' ≤ 1) (h : x ^ 2 + y ^ 2 = N * (2 * x - 1)) (h' : x' ^ 2 + y' ^ 2 = N * (2 * x' - 1))
    (hy : 0 ≤ y) (hlt : y < y') : y * x' < x * y' ∧ y * (N - x') < (N - x) * y' := by
  have hy' : 0 < y' := hy.trans_lt hlt
  have sqlt : y ^ 2 < y' ^ 2 := by nlinarith
  have hxx : x < x' := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ 2 * N - x - x' by linarith)]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have : 0 < N * ((x' - x) * (x * (1 - x') + x' * (1 - x))) := by
      have := mul_pos hx' (show 0 < 1 - x by linarith)
      have := mul_nonneg hx.le (show 0 ≤ 1 - x' by linarith)
      have : 0 < x' - x := by linarith
      positivity
    linear_combination this + x' ^ 2 * h - x ^ 2 * h'
  · refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) hy'.le) ?_
    have : 0 < (N ^ 2 - N) * ((N - x) ^ 2 - (N - x') ^ 2) := by
      apply mul_pos <;> nlinarith
    linear_combination this + (N - x') ^ 2 * h - (N - x) ^ 2 * h'

theorem order_aux' {N x y x' y' : ℝ} (hN : 1 < N) (hx : 0 < x) (hx1 : x ≤ 1) (hx' : 0 < x')
    (hx1' : x' ≤ 1) (h : x ^ 2 + y ^ 2 = N * (2 * x - 1)) (h' : x' ^ 2 + y' ^ 2 = N * (2 * x' - 1))
    (hlt : y < y') : y * x' < x * y' ∧ y * (N - x') < (N - x) * y' := by
  rcases le_or_gt 0 y with hy | hy
  · exact order_aux hN hx hx1 hx' hx1' h h' hy hlt
  rcases le_or_gt y' 0 with hy' | hy'
  · have := order_aux hN hx' hx1' hx hx1 (y := -y') (y' := -y) (by linarith) (by linarith)
      (by linarith) (by linarith)
    constructor <;> linarith [this.1, this.2]
  · have h1 := mul_pos hx hy'
    have h2 := mul_neg_of_neg_of_pos hy hx'
    have h3 := mul_pos (show 0 < N - x by linarith) hy'
    have h4 := mul_neg_of_neg_of_pos hy (show 0 < N - x' by linarith)
    constructor <;> linarith


/-- Two points of the disk on a circle that meets the unit circle at right angles, with the center
`c`, have opposite orders seen from the center of the disk and from `c`. -/
theorem cross_pos_iff {c u v : ℂ} (hN : 1 < c.re ^ 2 + c.im ^ 2)
    (hu : u.re ^ 2 + u.im ^ 2 ≤ 1) (hv : v.re ^ 2 + v.im ^ 2 ≤ 1)
    (cu : 2 * (c.re * u.re + c.im * u.im) = u.re ^ 2 + u.im ^ 2 + 1)
    (cv : 2 * (c.re * v.re + c.im * v.im) = v.re ^ 2 + v.im ^ 2 + 1) :
    0 < cross u v ↔ cross (u - c) (v - c) < 0 := by
  have main : ∀ {u v : ℂ}, u.re ^ 2 + u.im ^ 2 ≤ 1 → v.re ^ 2 + v.im ^ 2 ≤ 1 →
      2 * (c.re * u.re + c.im * u.im) = u.re ^ 2 + u.im ^ 2 + 1 →
      2 * (c.re * v.re + c.im * v.im) = v.re ^ 2 + v.im ^ 2 + 1 →
      c.re * u.im - c.im * u.re < c.re * v.im - c.im * v.re →
      0 < cross u v ∧ cross (u - c) (v - c) < 0 := by
    intro u v hu hv cu cv hlt
    obtain ⟨h1, h2⟩ := order_aux' (N := c.re ^ 2 + c.im ^ 2) (x := c.re * u.re + c.im * u.im)
      (y := c.re * u.im - c.im * u.re) (x' := c.re * v.re + c.im * v.im)
      (y' := c.re * v.im - c.im * v.re) hN (by nlinarith) (by linarith) (by nlinarith)
      (by linarith) (by linear_combination -(c.re ^ 2 + c.im ^ 2) * cu)
      (by linear_combination -(c.re ^ 2 + c.im ^ 2) * cv) hlt
    have hN0 : 0 < c.re ^ 2 + c.im ^ 2 := by linarith
    constructor
    · refine pos_of_mul_pos_right (a := c.re ^ 2 + c.im ^ 2) ?_ hN0.le
      unfold cross
      linear_combination h1
    · refine neg_of_mul_neg_right (a := c.re ^ 2 + c.im ^ 2) ?_ hN0.le
      simp only [cross, Complex.sub_re, Complex.sub_im]
      linear_combination h2
  rcases lt_trichotomy (c.re * u.im - c.im * u.re) (c.re * v.im - c.im * v.re) with h | h | h
  · obtain ⟨h1, h2⟩ := main hu hv cu cv h
    exact iff_of_true h1 h2
  · have hx : c.re * u.re + c.im * u.im = c.re * v.re + c.im * v.im := by
      have : (c.re * u.re + c.im * u.im - (c.re * v.re + c.im * v.im)) *
          (c.re * u.re + c.im * u.im + (c.re * v.re + c.im * v.im) - 2 * (c.re ^ 2 + c.im ^ 2)) =
          0 := by
        linear_combination -(c.re ^ 2 + c.im ^ 2) * cu + (c.re ^ 2 + c.im ^ 2) * cv -
          (c.re * u.im - c.im * u.re + (c.re * v.im - c.im * v.re)) * h
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith
    have hN0 : c.re ^ 2 + c.im ^ 2 ≠ 0 := by linarith
    have e : u = v := by
      apply Complex.ext <;> apply mul_left_cancel₀ hN0
      · linear_combination c.re * hx - c.im * h
      · linear_combination c.im * hx + c.re * h
    subst e
    simp [cross, mul_comm]
  · obtain ⟨h1, h2⟩ := main hv hu cv cu h
    rw [cross_swap] at h1 h2
    exact iff_of_false (by linarith) (by linarith)

/-- The points of the segment of two points of a line through the center. -/
theorem mem_segment_line {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) {s t : ℝ} {z : ℂ} :
    z ∈ _root_.segment ℝ ((s : ℂ) * e) (t * e) ↔
      e.re * z.im - e.im * z.re = 0 ∧ e.re * z.re + e.im * z.im ∈ Set.uIcc s t := by
  rw [← segment_eq_uIcc]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp; ring, a, b, ha, hb, hab, ?_⟩
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination -(a * s + b * t) * he
  · rintro ⟨h1, a, b, ha, hb, hab, h2⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    simp only [smul_eq_mul] at h2
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    · linear_combination e.re * h2 + z.re * he + e.im * h1
    · linear_combination e.im * h2 + z.im * he - e.re * h1

/-- The center of the circle of a geodesic of the disk is outside the unit circle. -/
theorem one_lt_center {c u v : ℂ} (h : u.re * v.im - u.im * v.re ≠ 0)
    (cu : 2 * (c.re * u.re + c.im * u.im) = u.re ^ 2 + u.im ^ 2 + 1)
    (cv : 2 * (c.re * v.re + c.im * v.im) = v.re ^ 2 + v.im ^ 2 + 1) :
    1 < c.re ^ 2 + c.im ^ 2 := by
  by_contra hle
  push Not at hle
  have zero : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 ≤ 0 → a = 0 ∧ b = 0 := by
    intro a b h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg a, sq_nonneg b]),
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg a, sq_nonneg b])⟩
  obtain ⟨a1, a2⟩ := zero (a := u.re - c.re) (b := u.im - c.im) (by linarith)
  obtain ⟨a3, a4⟩ := zero (a := v.re - c.re) (b := v.im - c.im) (by linarith)
  apply h
  rw [sub_eq_zero.1 a1, sub_eq_zero.1 a2, sub_eq_zero.1 a3, sub_eq_zero.1 a4]
  ring

/-- Two points of a line through the center, on the scale of a unit vector of the line. -/
theorem exists_unit {p q : ℂ} (h : p.re * q.im - p.im * q.re = 0) (h0 : p ≠ 0 ∨ q ≠ 0) :
    ∃ (e : ℂ) (s t : ℝ), e.re ^ 2 + e.im ^ 2 = 1 ∧ p = s * e ∧ q = t * e := by
  have unit : ∀ {u v : ℂ}, u.re * v.im - u.im * v.re = 0 → u ≠ 0 →
      ∃ (e : ℂ) (s t : ℝ), e.re ^ 2 + e.im ^ 2 = 1 ∧ u = s * e ∧ v = t * e := by
    intro u v h hu
    have hn : (‖u‖ : ℂ) ≠ 0 := by simpa using hu
    have hn' : ‖u‖ ≠ 0 := by simpa using hu
    have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    refine ⟨u / ‖u‖, ‖u‖, (u.re * v.re + u.im * v.im) / ‖u‖, ?_, by field_simp, ?_⟩
    · rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
      field_simp
      exact hsq
    · apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.div_ofReal_re]
        field_simp
        linear_combination -v.re * hsq - u.im * h
      · rw [Complex.im_ofReal_mul, Complex.div_ofReal_im]
        field_simp
        linear_combination -v.im * hsq + u.re * h
  rcases eq_or_ne p 0 with hp | hp
  · obtain ⟨e, s, t, he, h1, h2⟩ := unit (u := q) (v := p) (by linarith)
      (h0.resolve_left (not_not.2 hp))
    exact ⟨e, t, s, he, h2, h1⟩
  · exact unit h hp

/-- A side on a diameter, in coordinates: `e` is a unit vector of the diameter, and the ends are
`a e` and `b e`. -/
theorem diameter_aux {e₁ e₂ a b x y sa sb sc ta tb tc : ℝ} (he : e₁ ^ 2 + e₂ ^ 2 = 1)
    (ha : (a * e₁) ^ 2 + (a * e₂) ^ 2 ≤ 1) (hb : (b * e₁) ^ 2 + (b * e₂) ^ 2 ≤ 1)
    (hz : x ^ 2 + y ^ 2 < 1)
    (sp : sa * ((a * e₁) ^ 2 + (a * e₂) ^ 2 + 1) + sb * (a * e₁) + sc * (a * e₂) = 0)
    (sq : 0 < sa * ((b * e₁) ^ 2 + (b * e₂) ^ 2 + 1) + sb * (b * e₁) + sc * (b * e₂))
    (tq : ta * ((b * e₁) ^ 2 + (b * e₂) ^ 2 + 1) + tb * (b * e₁) + tc * (b * e₂) = 0)
    (tp : 0 < ta * ((a * e₁) ^ 2 + (a * e₂) ^ 2 + 1) + tb * (a * e₁) + tc * (a * e₂)) :
    e₁ * y - e₂ * x = 0 ∧ e₁ * x + e₂ * y ∈ Set.uIcc a b ↔
      (a * e₁ * (b * e₂) - a * e₂ * (b * e₁)) * (x ^ 2 + y ^ 2 + 1) +
          (a * e₂ * ((b * e₁) ^ 2 + (b * e₂) ^ 2 + 1) -
            ((a * e₁) ^ 2 + (a * e₂) ^ 2 + 1) * (b * e₂)) * x +
          (((a * e₁) ^ 2 + (a * e₂) ^ 2 + 1) * (b * e₁) -
            a * e₁ * ((b * e₁) ^ 2 + (b * e₂) ^ 2 + 1)) * y = 0 ∧
        0 ≤ sa * (x ^ 2 + y ^ 2 + 1) + sb * x + sc * y ∧
        0 ≤ ta * (x ^ 2 + y ^ 2 + 1) + tb * x + tc * y := by
  have norm : ∀ t : ℝ, (t * e₁) ^ 2 + (t * e₂) ^ 2 = t ^ 2 := by
    intro t
    linear_combination t ^ 2 * he
  rw [norm] at ha hb sp sq tq tp
  rw [norm, norm]
  have hne : a ≠ b := by
    rintro rfl
    exact sq.ne' sp
  have hab : 0 < 1 - a * b := by
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [sq_nonneg (a - b), sq_pos_of_ne_zero
      (sub_ne_zero.2 hne)]
  have hD : (b - a) * (1 - a * b) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne.symm) hab.ne'
  have eW : (a * e₁ * (b * e₂) - a * e₂ * (b * e₁)) * (x ^ 2 + y ^ 2 + 1) +
      (a * e₂ * (b ^ 2 + 1) - (a ^ 2 + 1) * (b * e₂)) * x +
      ((a ^ 2 + 1) * (b * e₁) - a * e₁ * (b ^ 2 + 1)) * y =
      (b - a) * (1 - a * b) * (e₁ * y - e₂ * x) := by
    ring
  rw [eW, mul_eq_zero, or_iff_right hD]
  refine and_congr_right fun h => ?_
  set r := e₁ * x + e₂ * y with hr
  have hx : x = r * e₁ := by linear_combination -x * he - e₂ * h
  have hy : y = r * e₂ := by linear_combination -y * he + e₁ * h
  clear_value r
  subst hx hy
  rw [norm] at hz ⊢
  have har : 0 < 1 - a * r := by nlinarith [sq_nonneg (a - r)]
  have hbr : 0 < 1 - b * r := by nlinarith [sq_nonneg (b - r)]
  have S : (b - a) * (1 - a * b) * (sa * (r ^ 2 + 1) + sb * (r * e₁) + sc * (r * e₂)) =
      (r - a) * (1 - a * r) * (sa * (b ^ 2 + 1) + sb * (b * e₁) + sc * (b * e₂)) := by
    linear_combination -(r - b) * (1 - b * r) * sp
  have T : (b - a) * (1 - a * b) * (ta * (r ^ 2 + 1) + tb * (r * e₁) + tc * (r * e₂)) =
      (b - r) * (1 - b * r) * (ta * (a ^ 2 + 1) + tb * (a * e₁) + tc * (a * e₂)) := by
    linear_combination (r - a) * (1 - a * r) * tq
  generalize sa * (r ^ 2 + 1) + sb * (r * e₁) + sc * (r * e₂) = s1 at *
  generalize ta * (r ^ 2 + 1) + tb * (r * e₁) + tc * (r * e₂) = t1 at *
  generalize sa * (b ^ 2 + 1) + sb * (b * e₁) + sc * (b * e₂) = s2 at *
  generalize ta * (a ^ 2 + 1) + tb * (a * e₁) + tc * (a * e₂) = t2 at *
  have hs := mul_pos har sq
  have ht := mul_pos hbr tp
  rw [mul_assoc, mul_assoc (r - a)] at S
  rw [mul_assoc, mul_assoc (b - r)] at T
  rw [Set.mem_uIcc]
  generalize (1 - a * r) * s2 = u at *
  generalize (1 - b * r) * t2 = v at *
  have es : 0 ≤ s1 ↔ 0 ≤ (1 - a * b) * s1 := by rw [mul_nonneg_iff_of_pos_left hab]
  have et : 0 ≤ t1 ↔ 0 ≤ (1 - a * b) * t1 := by rw [mul_nonneg_iff_of_pos_left hab]
  rw [es, et]
  generalize (1 - a * b) * s1 = s3 at *
  generalize (1 - a * b) * t1 = t3 at *
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have es : 0 ≤ s3 ↔ a ≤ r := by
      rw [← mul_nonneg_iff_of_pos_left (sub_pos.2 hlt), S, mul_nonneg_iff_of_pos_right hs,
        sub_nonneg]
    have et : 0 ≤ t3 ↔ r ≤ b := by
      rw [← mul_nonneg_iff_of_pos_left (sub_pos.2 hlt), T, mul_nonneg_iff_of_pos_right ht,
        sub_nonneg]
    rw [es, et]
    exact or_iff_left fun h => by linarith [h.1, h.2]
  · have es : 0 ≤ s3 ↔ r ≤ a := by
      rw [← mul_nonneg_iff_of_pos_left (sub_pos.2 hlt), ← neg_sub b a, neg_mul, S, ← neg_mul,
        mul_nonneg_iff_of_pos_right hs, neg_sub, sub_nonneg]
    have et : 0 ≤ t3 ↔ b ≤ r := by
      rw [← mul_nonneg_iff_of_pos_left (sub_pos.2 hlt), ← neg_sub b a, neg_mul, T, ← neg_mul,
        mul_nonneg_iff_of_pos_right ht, neg_sub, sub_nonneg]
    rw [es, et, and_comm (a := r ≤ a)]
    exact or_iff_right fun h => by linarith [h.1, h.2]

/-- **A drawn side of a triangle of the disk.** Let `p` and `q` be the ends of the side on the
geodesic `m`, and `s` and `t` the other two sides: `s` goes through `p` and `t` through `q`, and
each is positive at the other end. Then the drawn side has exactly the points of the geodesic at
which neither `s` nor `t` is negative. An end can be on the unit circle. -/
theorem mem_sideTrace_iff {m s t : Geodesic ℚ} {p q : K × K} (hp : ‖point p‖ ≤ 1)
    (hq : ‖point q‖ ≤ 1) (hm : m.a ≠ 0 ∨ m.b ≠ 0 ∨ m.c ≠ 0) (mp : m.form (point p) = 0)
    (mq : m.form (point q) = 0) (sp : s.form (point p) = 0) (sq : 0 < s.form (point q))
    (tq : t.form (point q) = 0) (tp : 0 < t.form (point p)) {z : ℂ} (hz : ‖z‖ < 1) :
    z ∈ sideTrace p q ↔ m.form z = 0 ∧ 0 ≤ s.form z ∧ 0 ≤ t.form z := by
  have nsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hp' : (point p).re ^ 2 + (point p).im ^ 2 ≤ 1 := by
    rw [← nsq]
    exact pow_le_one₀ (norm_nonneg _) hp
  have hq' : (point q).re ^ 2 + (point q).im ^ 2 ≤ 1 := by
    rw [← nsq]
    exact pow_le_one₀ (norm_nonneg _) hq
  have hz' : z.re ^ 2 + z.im ^ 2 < 1 := by
    rw [← nsq]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  -- the form of the geodesic through `p` and `q`
  have W : ∀ w : ℂ, (Geodesic.through p q).form w =
      ((point p).re * (point q).im - (point p).im * (point q).re) * (w.re ^ 2 + w.im ^ 2 + 1) +
      ((point p).im * ((point q).re ^ 2 + (point q).im ^ 2 + 1) -
        ((point p).re ^ 2 + (point p).im ^ 2 + 1) * (point q).im) * w.re +
      (((point p).re ^ 2 + (point p).im ^ 2 + 1) * (point q).re -
        (point p).re * ((point q).re ^ 2 + (point q).im ^ 2 + 1)) * w.im := by
    intro w
    simp [Geodesic.form, Geodesic.through]
  have hm' : (m.a : ℝ) ≠ 0 ∨ (m.b : ℝ) ≠ 0 ∨ (m.c : ℝ) ≠ 0 := by exact_mod_cast hm
  have on : (Geodesic.through p q).form z = 0 ↔ m.form z = 0 := by
    rw [W]
    unfold Geodesic.form at mp mq sp sq ⊢
    simp only [val_rat] at mp mq sp sq ⊢
    generalize (m.a : ℝ) = ma at *
    generalize (m.b : ℝ) = mb at *
    generalize (m.c : ℝ) = mc at *
    generalize (s.a : ℝ) = sa at *
    generalize (s.b : ℝ) = sb at *
    generalize (s.c : ℝ) = sc at *
    generalize (point p).re = p1 at *
    generalize (point p).im = p2 at *
    generalize (point q).re = q1 at *
    generalize (point q).im = q2 at *
    generalize z.re = x at *
    generalize z.im = y at *
    have e1 : mb * (p1 * q2 - p2 * q1) =
        ma * (p2 * (q1 ^ 2 + q2 ^ 2 + 1) - (p1 ^ 2 + p2 ^ 2 + 1) * q2) := by
      linear_combination q2 * mp - p2 * mq
    have e2 : mc * (p1 * q2 - p2 * q1) =
        ma * ((p1 ^ 2 + p2 ^ 2 + 1) * q1 - p1 * (q1 ^ 2 + q2 ^ 2 + 1)) := by
      linear_combination p1 * mq - q1 * mp
    have e3 : mb * ((p1 ^ 2 + p2 ^ 2 + 1) * q1 - p1 * (q1 ^ 2 + q2 ^ 2 + 1)) =
        mc * (p2 * (q1 ^ 2 + q2 ^ 2 + 1) - (p1 ^ 2 + p2 ^ 2 + 1) * q2) := by
      linear_combination (p1 ^ 2 + p2 ^ 2 + 1) * mq - (q1 ^ 2 + q2 ^ 2 + 1) * mp
    have ne : sb * ((p1 ^ 2 + p2 ^ 2 + 1) * q1 - p1 * (q1 ^ 2 + q2 ^ 2 + 1)) -
        sc * (p2 * (q1 ^ 2 + q2 ^ 2 + 1) - (p1 ^ 2 + p2 ^ 2 + 1) * q2) ≠ 0 := by
      have : 0 < (p1 ^ 2 + p2 ^ 2 + 1) * (sa * (q1 ^ 2 + q2 ^ 2 + 1) + sb * q1 + sc * q2) := by
        positivity
      intro h0
      apply this.ne'
      linear_combination h0 + (q1 ^ 2 + q2 ^ 2 + 1) * sp
    generalize p1 * q2 - p2 * q1 = w1 at *
    generalize p2 * (q1 ^ 2 + q2 ^ 2 + 1) - (p1 ^ 2 + p2 ^ 2 + 1) * q2 = w2 at *
    generalize (p1 ^ 2 + p2 ^ 2 + 1) * q1 - p1 * (q1 ^ 2 + q2 ^ 2 + 1) = w3 at *
    constructor <;> intro h
    · by_cases h3 : w3 = 0
      · have h2 : w2 ≠ 0 := by
          rintro rfl
          simp [h3] at ne
        apply mul_left_cancel₀ h2
        linear_combination mb * h - (x ^ 2 + y ^ 2 + 1) * e1 - y * e3
      · apply mul_left_cancel₀ h3
        linear_combination mc * h - (x ^ 2 + y ^ 2 + 1) * e2 + x * e3
    · rcases hm' with h0 | h0 | h0 <;> apply mul_left_cancel₀ h0
      · linear_combination w1 * h - x * e1 - y * e2
      · linear_combination w2 * h + (x ^ 2 + y ^ 2 + 1) * e1 + y * e3
      · linear_combination w3 * h + (x ^ 2 + y ^ 2 + 1) * e2 - x * e3
  rw [← on]
  by_cases h1 : (point p).re * (point q).im - (point p).im * (point q).re = 0
  · -- a side on a diameter
    have hd : (Geodesic.through p q).diameter = true := by
      rw [Geodesic.diameter, Geodesic.through, isZero_iff, val_sub, val_mul, val_mul]
      exact h1
    have trace : sideTrace p q = _root_.segment ℝ (point p) (point q) := by
      unfold sideTrace segsTo
      dsimp only
      rw [ite_eq_left hd]
      simp [segs]
    have h0 : point p ≠ 0 ∨ point q ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.2] at sq
      rw [hc.1] at sp
      exact sq.ne' sp
    obtain ⟨e, a, b, he, ep, eq⟩ := exists_unit h1 h0
    rw [trace, W]
    rw [ep] at hp' sp tp ⊢
    rw [eq] at hq' sq tq ⊢
    rw [mem_segment_line he]
    unfold Geodesic.form at sp sq tp tq ⊢
    simp only [val_rat, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hp' hq' sp sq tp tq ⊢
    exact diameter_aux he hp' hq' hz' sp sq tq tp
  · -- a side on an arc
    have hd : (Geodesic.through p q).diameter = false := by
      rw [Geodesic.diameter, Geodesic.through, isZero_eq_false_iff, val_sub, val_mul, val_mul]
      exact h1
    set c : ℂ := point (Geodesic.through p q).center with hc
    have trace : sideTrace p q = arc c (point p) (point q)
        (Scalar.pos (vcross (vsub p (Geodesic.through p q).center)
          (vsub q (Geodesic.through p q).center))) := by
      unfold sideTrace segsTo
      dsimp only
      rw [ite_eq_right (by simp [hd])]
      simp [segs, hc]
    have hccw : Scalar.pos (vcross (vsub p (Geodesic.through p q).center)
        (vsub q (Geodesic.through p q).center)) = true ↔
          0 < cross (point p - c) (point q - c) := by
      rw [pos_iff, val_vcross]
      simp [cross, hc, vsub]
    have c1 : -2 * ((point p).re * (point q).im - (point p).im * (point q).re) * c.re =
        (point p).im * ((point q).re ^ 2 + (point q).im ^ 2 + 1) -
          ((point p).re ^ 2 + (point p).im ^ 2 + 1) * (point q).im := by
      simp only [hc, Geodesic.center, Geodesic.through, vsmul, val_mul, val_div, val_neg, val_one,
        val_ofRat, val_sub, val_add, val_vnormSq, point_re, point_im] at h1 ⊢
      push_cast
      field_simp
    have c2 : -2 * ((point p).re * (point q).im - (point p).im * (point q).re) * c.im =
        ((point p).re ^ 2 + (point p).im ^ 2 + 1) * (point q).re -
          (point p).re * ((point q).re ^ 2 + (point q).im ^ 2 + 1) := by
      simp only [hc, Geodesic.center, Geodesic.through, vsmul, val_mul, val_div, val_neg, val_one,
        val_ofRat, val_sub, val_add, val_vnormSq, point_re, point_im] at h1 ⊢
      push_cast
      field_simp
    clear_value c
    have circ : ∀ w : ℂ, (Geodesic.through p q).form w = 0 ↔
        2 * (c.re * w.re + c.im * w.im) = w.re ^ 2 + w.im ^ 2 + 1 := by
      intro w
      rw [W, ← c1, ← c2]
      constructor
      · intro h
        apply mul_left_cancel₀ h1
        linear_combination -h
      · intro h
        linear_combination -((point p).re * (point q).im - (point p).im * (point q).re) * h
    have cp := (circ (point p)).1 (by rw [W]; ring)
    have cq := (circ (point q)).1 (by rw [W]; ring)
    have hN : 1 < c.re ^ 2 + c.im ^ 2 := by
      exact one_lt_center h1 cp cq
    have onc : ∀ w u : ℂ, 2 * (c.re * u.re + c.im * u.im) = u.re ^ 2 + u.im ^ 2 + 1 →
        (‖w - c‖ = ‖u - c‖ ↔ (Geodesic.through p q).form w = 0) := by
      intro w u hu
      rw [UHP.norm_sub_eq_iff, circ]
      constructor <;> intro h <;> linear_combination -h + hu
    have key : (Geodesic.through p q).form z = 0 →
        (0 ≤ s.form z ↔ 0 ≤ cross (point p) (point q) * cross (point p) z) ∧
        (0 ≤ t.form z ↔ 0 ≤ cross (point p) (point q) * cross z (point q)) := by
      intro h
      rw [W] at h
      have h1' : 0 < cross (point p) (point q) ^ 2 := sq_pos_of_ne_zero h1
      have S : cross (point p) (point q) * s.form z = s.form (point q) * cross (point p) z := by
        unfold Geodesic.form at sp ⊢
        unfold cross
        linear_combination val s.a * h - ((point q).re * z.im - (point q).im * z.re) * sp
      have T : cross (point p) (point q) * t.form z = t.form (point p) * cross z (point q) := by
        unfold Geodesic.form at tq ⊢
        unfold cross
        linear_combination val t.a * h - (z.re * (point p).im - z.im * (point p).re) * tq
      have S' : cross (point p) (point q) ^ 2 * s.form z =
          s.form (point q) * (cross (point p) (point q) * cross (point p) z) := by
        linear_combination cross (point p) (point q) * S
      have T' : cross (point p) (point q) ^ 2 * t.form z =
          t.form (point p) * (cross (point p) (point q) * cross z (point q)) := by
        linear_combination cross (point p) (point q) * T
      constructor
      · rw [← mul_nonneg_iff_of_pos_left h1', S', mul_nonneg_iff_of_pos_left sq]
      · rw [← mul_nonneg_iff_of_pos_left h1', T', mul_nonneg_iff_of_pos_left tp]
    rw [trace]
    have nonneg_iff : ∀ {u v : ℂ}, u.re ^ 2 + u.im ^ 2 ≤ 1 → v.re ^ 2 + v.im ^ 2 ≤ 1 →
        2 * (c.re * u.re + c.im * u.im) = u.re ^ 2 + u.im ^ 2 + 1 →
        2 * (c.re * v.re + c.im * v.im) = v.re ^ 2 + v.im ^ 2 + 1 →
        (0 ≤ cross (u - c) (v - c) ↔ 0 ≤ cross v u) := by
      intro u v hu hv cu cv
      rw [← not_lt, ← not_lt, ← cross_pos_iff hN hu hv cu cv, cross_swap v u, neg_lt_zero]
    rcases lt_or_gt_of_ne h1 with hlt | hlt
    · have h2 : 0 < cross (point p - c) (point q - c) := by
        rw [cross_swap, neg_pos, ← cross_pos_iff hN hq' hp' cq cp, cross_swap]
        exact neg_pos.2 hlt
      rw [hccw.2 h2, mem_arc_iff_cross ((onc _ _ cp).2 ((circ _).2 cq)) h2, onc _ _ cp]
      refine and_congr_right fun h => ?_
      have cz := (circ z).1 h
      rw [(key h).1, (key h).2, nonneg_iff hp' hz'.le cp cz, nonneg_iff hz'.le hq' cz cq]
      have hlt' : cross (point p) (point q) < 0 := hlt
      have neg : ∀ x : ℝ, 0 ≤ cross (point p) (point q) * x ↔ x ≤ 0 := fun x =>
        ⟨fun h => nonpos_of_mul_nonneg_right h hlt', mul_nonneg_of_nonpos_of_nonpos hlt'.le⟩
      rw [neg, neg, cross_swap z (point p), cross_swap (point q) z, neg_nonneg, neg_nonneg]
    · have h2 : 0 < cross (point q - c) (point p - c) := by
        rw [cross_swap, neg_pos, ← cross_pos_iff hN hp' hq' cp cq]
        exact hlt
      rw [Bool.eq_false_iff.2 (mt hccw.1 (by rw [cross_swap]; linarith)), arc_false,
        mem_arc_iff_cross ((onc _ _ cq).2 ((circ _).2 cp)) h2, onc _ _ cq]
      refine and_congr_right fun h => ?_
      have cz := (circ z).1 h
      have hlt' : 0 < cross (point p) (point q) := hlt
      rw [(key h).1, (key h).2, nonneg_iff hq' hz'.le cq cz, nonneg_iff hz'.le hp' cz cp,
        mul_nonneg_iff_of_pos_left hlt', mul_nonneg_iff_of_pos_left hlt', and_comm]

end PILean.Hyperbolic.Disk
