/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Segment
import PILeanMathlib.RealValue

/-!
# The points of a drawn line

A path of a picture is a list of segments and arcs with exact ends. `PathTrace.path p` is the set of
the points of `ℂ` that a pen meets when it draws the path `p`: this is the set that a theorem about
a drawn curve compares with a set of Mathlib.

The definition covers lines between given points, arcs and circles about given points, and closed
paths of these. A path with another part, such as a Bézier curve or an end at a named node, has no
trace here, and `PathTrace.path` is then the whole plane. So a theorem that a trace is some other
set also says that the path consists of the parts above.

An arc from `p` to `q` about `c` is `PathTrace.arc c p q ccw`: the points `c + exp (i t) (p - c)`
for `0 ≤ t ≤ α`, where `α` is the angle in `[0, 2π)` that turns `p` to `q`, and with `-t` for a
clockwise arc. Two theorems describe it without angles. An arc with an end that is not on the circle
about `c` through `p` has no trace here either: `PathTrace.arc` is then the whole plane.

## Main definitions

* `PathTrace.point`: a point of a picture as a complex number.
* `PathTrace.arc`: the points of an arc of a circle.
* `PathTrace.segs`, `PathTrace.path`: the points of a path.
* `PathTrace.elem`: the points of an element of a picture that is one path.

## Main results

* `PathTrace.mem_arc_iff_re`: an arc above the horizontal line through its center consists of the
  points of the circle above this line between the two abscissas.
* `PathTrace.mem_arc_iff_cross`: an arc of less than half a turn consists of the points of the
  circle between the two rays to its ends.
-/

namespace PILean.Picture.PathTrace

open Complex RealScalar

/-! ### Arcs -/

/-- The points of the arc about `c` from `p` to `q`, counterclockwise when `ccw`. It is the whole
plane when `q` is not on the circle about `c` through `p`. -/
def arc (c p q : ℂ) (ccw : Bool) : Set ℂ :=
  let s : ℝ := if ccw then 1 else -1
  {z | ‖q - c‖ = ‖p - c‖ → ∃ α ∈ Set.Ico 0 (2 * Real.pi), q - c = exp (↑(s * α) * I) * (p - c) ∧
    ∃ t ∈ Set.Icc 0 α, z - c = exp (↑(s * t) * I) * (p - c)}

/-- The arc is the whole plane when its end is not on the circle of its start. -/
theorem arc_eq_univ {c p q : ℂ} (h : ‖q - c‖ ≠ ‖p - c‖) (ccw : Bool) : arc c p q ccw = Set.univ :=
  Set.eq_univ_of_forall fun _ h' => absurd h' h

/-- The points of a counterclockwise arc. -/
theorem mem_arc_true {c p q z : ℂ} (hq : ‖q - c‖ = ‖p - c‖) : z ∈ arc c p q true ↔
    ∃ α ∈ Set.Ico 0 (2 * Real.pi), q - c = exp (α * I) * (p - c) ∧
      ∃ t ∈ Set.Icc 0 α, z - c = exp (t * I) * (p - c) := by
  change (_ → ∃ α ∈ _, _ ∧ ∃ t ∈ _, _) ↔ _
  simp [hq]

/-- A clockwise arc is the counterclockwise arc from its end to its start. -/
theorem arc_false (c p q : ℂ) : arc c p q false = arc c q p true := by
  have key : ∀ {t : ℝ} {u v : ℂ}, v = exp (t * I) * u ↔ u = exp (-(t * I)) * v := by
    intro t u v
    rw [exp_neg, eq_inv_mul_iff_mul_eq₀ (exp_ne_zero _), eq_comm]
  by_cases hpq : ‖q - c‖ = ‖p - c‖
  swap
  · rw [arc_eq_univ hpq, arc_eq_univ (Ne.symm hpq)]
  ext z
  rw [mem_arc_true hpq.symm]
  change (_ → ∃ α ∈ _, _ ∧ ∃ t ∈ _, _) ↔ _
  rw [forall_prop_of_true hpq]
  simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, ofReal_neg]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  rw [key (t := α), and_congr_right_iff]
  intro hq
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, hz⟩
    refine ⟨α - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hz, key.2 hq, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  · rintro ⟨t, ⟨h0, h1⟩, hz⟩
    refine ⟨α - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hz, hq, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring

/-- A point of a circle is the start `p` turned by an angle of `[0, 2π)`. -/
theorem exists_angle {u v : ℂ} (h : ‖v‖ = ‖u‖) (hu : u ≠ 0) :
    ∃ t ∈ Set.Ico 0 (2 * Real.pi), v = exp ((t : ℝ) * I) * u := by
  have hw : ‖v / u‖ = 1 := by rw [norm_div, h, div_self (norm_ne_zero_iff.2 hu)]
  have e : exp (arg (v / u) * I) = v / u := by
    have := norm_mul_exp_arg_mul_I (v / u)
    rwa [hw, ofReal_one, one_mul] at this
  have hpi := Real.pi_pos
  rcases lt_or_ge (arg (v / u)) 0 with h0 | h0
  · refine ⟨arg (v / u) + 2 * Real.pi, ⟨by linarith [neg_pi_lt_arg (v / u)], by linarith⟩, ?_⟩
    rw [ofReal_add, add_mul, exp_add, e]
    push_cast
    rw [exp_two_pi_mul_I, mul_one, div_mul_cancel₀ _ hu]
  · exact ⟨arg (v / u), ⟨h0, by linarith [arg_le_pi (v / u)]⟩, by rw [e, div_mul_cancel₀ _ hu]⟩

/-- The cross product of two vectors of the plane. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem cross_exp_mul (u : ℂ) (s t : ℝ) :
    cross (exp (s * I) * u) (exp (t * I) * u) = Real.sin (t - s) * ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, Real.sin_sub, cross]
  simp only [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  ring

theorem cross_swap (u v : ℂ) : cross u v = -cross v u := by
  unfold cross
  ring

/-- **An arc of less than half a turn** from `p` to `q` consists of the points of the circle between
the rays from the center to `p` and to `q`. -/
theorem mem_arc_iff_cross {c p q z : ℂ} (hq : ‖q - c‖ = ‖p - c‖)
    (h : 0 < cross (p - c) (q - c)) : z ∈ arc c p q true ↔
      ‖z - c‖ = ‖p - c‖ ∧ 0 ≤ cross (p - c) (z - c) ∧ 0 ≤ cross (z - c) (q - c) := by
  have hu : p - c ≠ 0 := by
    intro h0
    simp [cross, h0] at h
  have hn : 0 < ‖p - c‖ ^ 2 := by positivity
  obtain ⟨α, ⟨a0, a1⟩, ha⟩ := exists_angle hq hu
  have c1 : ∀ t : ℝ, cross (p - c) (exp (t * I) * (p - c)) = Real.sin t * ‖p - c‖ ^ 2 := by
    intro t
    simpa using cross_exp_mul (p - c) 0 t
  rw [ha, c1] at h
  have hs : 0 < Real.sin α := pos_of_mul_pos_left h hn.le
  have ap : α < Real.pi := by
    by_contra hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := α - 2 * Real.pi) (by linarith)
      (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  have uniq : ∀ {s t : ℝ}, s ∈ Set.Ico 0 (2 * Real.pi) → t ∈ Set.Ico 0 (2 * Real.pi) →
      exp (s * I) * (p - c) = exp (t * I) * (p - c) → s = t := by
    intro s t hs ht e
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ hu e)
    have hn' : s = t + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have hpi := Real.pi_pos
    have h1 : (n : ℝ) < 1 := by
      by_contra hc
      have : 2 * Real.pi ≤ n * (2 * Real.pi) := by nlinarith
      linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) < n := by
      by_contra hc
      have : n * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
      linarith [hs.1, ht.2]
    have : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    simpa [this] using hn'
  rw [mem_arc_true hq]
  constructor
  · rintro ⟨β, hβ, hb, t, ⟨t0, t1⟩, hz⟩
    obtain rfl : β = α := uniq hβ ⟨a0, a1⟩ (hb.symm.trans ha)
    refine ⟨by rw [hz, norm_mul, norm_exp_ofReal_mul_I, one_mul], ?_, ?_⟩
    · rw [hz, c1]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith)) hn.le
    · rw [hz, hb, cross_exp_mul]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hn.le
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ⟨t0, t1⟩, hz⟩ := exists_angle h1 hu
    rw [hz, c1] at h2
    rw [hz, ha, cross_exp_mul] at h3
    replace h2 := nonneg_of_mul_nonneg_left h2 hn
    replace h3 := nonneg_of_mul_nonneg_left h3 hn
    refine ⟨α, ⟨a0, a1⟩, ha, t, ⟨t0, ?_⟩, hz⟩
    by_contra hlt
    push Not at hlt
    have hpi : t ≤ Real.pi := by
      by_contra hc
      push Not at hc
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * Real.pi) (by linarith)
        (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
    have a2 : 0 < α := lt_of_le_of_ne a0 (by rintro rfl; simp at hs)
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := α - t) (by linarith) (by linarith)
    linarith

/-- **An arc above the horizontal line through its center** consists of the points of the circle
that are above this line, between the abscissas of the two ends. -/
theorem mem_arc_iff_re {c p q z : ℂ} (hq : ‖q - c‖ = ‖p - c‖) (h : q.re < p.re)
    (hp0 : c.im ≤ p.im) (hq0 : c.im ≤ q.im) : z ∈ arc c p q true ↔
      ‖z - c‖ = ‖p - c‖ ∧ c.im ≤ z.im ∧ q.re ≤ z.re ∧ z.re ≤ p.re := by
  set r := ‖p - c‖ with hr
  have polar : ∀ {w : ℂ}, ‖w - c‖ = r → c.im ≤ w.im → ∃ t ∈ Set.Icc 0 Real.pi,
      w - c = r * exp ((t : ℝ) * I) ∧ w.re = c.re + r * Real.cos t := by
    intro w hw h0
    have e : w - c = r * exp (arg (w - c) * I) := by rw [← hw, norm_mul_exp_arg_mul_I]
    refine ⟨arg (w - c), ⟨arg_nonneg_iff.2 (by simpa using h0), arg_le_pi _⟩, e, ?_⟩
    have := congrArg Complex.re e
    rw [re_ofReal_mul, exp_ofReal_mul_I_re, sub_re] at this
    linarith
  obtain ⟨tp, ⟨p0, p1⟩, ep, rp⟩ := polar hr.symm hp0
  obtain ⟨tq, ⟨q0, q1⟩, eq, rq⟩ := polar hq hq0
  have r0 : 0 < r := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at rp rq
    linarith
  have hc : Real.cos tq < Real.cos tp := by
    rw [rp, rq] at h
    exact lt_of_mul_lt_mul_left (by linarith) r0.le
  have hlt : tp < tq := by
    by_contra hle
    exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi q0 p1 (not_lt.1 hle)) (not_le.2 hc)
  have hpi := Real.pi_pos
  have turn : ∀ s : ℝ, exp (s * I) * (p - c) = r * exp (((tp + s : ℝ) : ℂ) * I) := by
    intro s
    rw [ep, ofReal_add, add_mul, exp_add]
    ring
  rw [mem_arc_true hq]
  constructor
  · rintro ⟨α, ⟨a0, a1⟩, ha, t, ⟨t0, t1⟩, hz⟩
    have e : α = tq - tp := by
      rw [eq, turn] at ha
      have := mul_left_cancel₀ (ofReal_ne_zero.2 r0.ne') ha
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
      have hn' : tq = tp + α + n * (2 * Real.pi) := by
        have := congrArg Complex.im hn
        simpa using this
      have h1 : (n : ℝ) < 1 := by
        by_contra hc
        have : 2 * Real.pi ≤ n * (2 * Real.pi) := by nlinarith
        linarith
      have h2 : (-1 : ℝ) < n := by
        by_contra hc
        have : n * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
        linarith
      have : n = 0 := by
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [this] at hn'
      push_cast at hn'
      linarith
    subst e
    rw [turn] at hz
    have hre : z.re = c.re + r * Real.cos (tp + t) := by
      have := congrArg Complex.re hz
      rw [re_ofReal_mul, exp_ofReal_mul_I_re, sub_re] at this
      linarith
    have him : z.im = c.im + r * Real.sin (tp + t) := by
      have := congrArg Complex.im hz
      rw [im_ofReal_mul, exp_ofReal_mul_I_im, sub_im] at this
      linarith
    refine ⟨by rw [hz, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg r0.le], ?_, ?_, ?_⟩
    · rw [him]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := tp + t) (by linarith) (by linarith)
      nlinarith
    · rw [hre, rq]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := tp + t) (y := tq) (by linarith) q1
        (by linarith)
      nlinarith
    · rw [hre, rp]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := tp) (y := tp + t) p0 (by linarith)
        (by linarith)
      nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨tz, ⟨z0, z1⟩, ez, rz⟩ := polar h1 h2
    have lt_of : ∀ {a b : ℝ}, 0 ≤ a → b ≤ Real.pi → r * Real.cos a ≤ r * Real.cos b → b ≤ a := by
      intro a b ha hb hab
      by_contra hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi ha hb (not_le.1 hlt)
      nlinarith
    refine ⟨tq - tp, ⟨by linarith, by linarith⟩, ?_, tz - tp,
      ⟨by linarith [lt_of z0 p1 (by linarith)], by linarith [lt_of q0 z1 (by linarith)]⟩, ?_⟩
    · rw [turn, eq]
      congr 4
      ring
    · rw [turn, ez]
      congr 4
      ring

/-! ### Paths -/

variable {K : Type} [Scalar K] [RealScalar K]

/-- A point of a picture as a complex number. -/
noncomputable def point (p : K × K) : ℂ := ⟨val p.1, val p.2⟩

@[simp] theorem point_re (p : K × K) : (point p).re = val p.1 := rfl

@[simp] theorem point_im (p : K × K) : (point p).im = val p.2 := rfl

/-- The points that the segments draw, from the point `cur`, in a subpath that started at `start`.
It is the whole plane when a segment is not a line, an arc or a circle between given points, and for
an arc whose end is not on its circle. -/
noncomputable def segs : List (Seg (Coord K)) → (cur start : ℂ) → Set ℂ
  | [], _, _ => ∅
  | .move (.pt q) :: l, _, _ => segs l (point q) (point q)
  | .line (.pt q) :: l, cur, start => _root_.segment ℝ cur (point q) ∪ segs l (point q) start
  | .arc (.pt c) (.pt q) ccw :: l, cur, start =>
    arc (point c) cur (point q) ccw ∪ segs l (point q) start
  | .circle (.pt c) (.pt q) _ :: l, _, _ =>
    Metric.sphere (point c) (dist (point q) (point c)) ∪ segs l (point q) (point q)
  | .close :: l, cur, start => _root_.segment ℝ cur start ∪ segs l start start
  | _, _, _ => Set.univ

/-- The points of `ℂ` that the path draws. It is the whole plane for a path with a part that is not
a line, an arc or a circle between given points, or with an arc whose end is not on its circle. -/
noncomputable def path : Path (Coord K) → Set ℂ
  | .segs ss _ => segs ss 0 0
  | _ => Set.univ

/-- The points of `ℂ` that the line of an element draws, for an element that is one path. It is the
whole plane for another element, also for a construction that does not apply to its data (a problem
of the picture). -/
noncomputable def elem : Elem K → Set ℂ
  | .leaf (.path _ p _ _) => path p
  | _ => Set.univ

/-- The points of a path that is drawn. -/
theorem elem_draw (p : Picture.Path (Coord K)) : elem (Picture.draw p) = path p := rfl

end PILean.Picture.PathTrace
