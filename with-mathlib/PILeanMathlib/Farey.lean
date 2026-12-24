/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import PILean.Hyperbolic.Modular
import PILeanMathlib.ModularDomain

/-!
# Farey fractions, continued fractions, and the Farey tessellation

`Modular.drawFarey n` draws the sides of the Farey tessellation between the fractions from 0 to 1
with denominators up to `n`, and `Modular.drawConvergents q` draws the continued fraction of `q`
as a path in the tessellation: from each convergent of Mathlib's `GenContFract.of q` to the next, up
to the last one, which is `q`. `Modular.drawConvergents q n` draws the first `n` steps only.

```
def path : Picture ℚ where
  elems := [Modular.drawFarey 7, Modular.drawConvergents (8 / 13)]
```

## Main results

* `Modular.mem_fareySequence`: `fareySequence n` has the rationals of `[0, 1]` with denominators up
  to `n`.
* `Modular.mem_fareySides`: two fractions `p / q < r / s` are joined when `q r - p s = 1`.
* `Modular.isFarey_of_mem`: such a pair is a Farey interval of Mathlib (`Real.Hurwitz.IsFarey`).
* `Modular.mem_farey_iff`: the drawn side is the image of the imaginary axis under an element of
  `SL(2, ℤ)`.
* `Modular.mem_convergentSteps`, `Modular.convs_neighbors`: the steps of the drawn path are from a
  convergent to the next, and each is a side of the tessellation.
* `Modular.mem_convergentSteps_bound`: without a number of steps, all of them are drawn.
* `Modular.exists_convs_eq`: the path ends at `q`.
-/

open scoped MatrixGroups Pointwise UpperHalfPlane

namespace PILean.Hyperbolic.Modular

open PILean.Picture Vec RealScalar PathTrace

/-! ### Farey fractions -/

theorem mem_insert (l : List ℚ) (x y : ℚ) :
    y ∈ fareySequence.insert l x ↔ y = x ∨ y ∈ l := by
  simp only [fareySequence.insert, List.mem_append, List.mem_filter, List.mem_cons,
    decide_eq_true_eq]
  constructor
  · tauto
  · rintro (h | h)
    · exact .inr (.inl h)
    · rcases lt_trichotomy y x with h' | h' | h' <;> tauto

theorem mem_foldl (xs l : List ℚ) (y : ℚ) :
    y ∈ xs.foldl fareySequence.insert l ↔ y ∈ xs ∨ y ∈ l := by
  induction xs generalizing l with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, mem_insert, List.mem_cons]; tauto

/-- **The Farey sequence**: exactly the rationals of `[0, 1]` with denominator at most `n`. -/
theorem mem_fareySequence (n : ℕ) (x : ℚ) :
    x ∈ fareySequence n ↔ x ∈ Set.Icc 0 1 ∧ x.den ≤ n := by
  rw [fareySequence, mem_foldl]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.not_mem_nil, or_false,
    Set.mem_Icc]
  constructor
  · rintro ⟨k, hk, p, hp, rfl⟩
    rw [Rat.mkRat_eq_div]
    refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]; exact_mod_cast Nat.lt_succ_iff.1 hp
    · refine le_trans (Nat.le_of_dvd k.succ_pos ?_) hk
      have := Rat.den_dvd (p : ℤ) (k + 1 : ℕ)
      exact_mod_cast this
  · rintro ⟨⟨h0, h1⟩, hd⟩
    have hn : 0 ≤ x.num := Rat.num_nonneg.2 h0
    have hle : x.num ≤ x.den := by
      have := Rat.num_div_den x
      rw [← this, div_le_one (by exact_mod_cast x.den_pos)] at h1; exact_mod_cast h1
    have hp := x.den_pos
    refine ⟨x.den - 1, by omega, x.num.toNat, by omega, ?_⟩
    rw [show x.den - 1 + 1 = x.den by omega, Int.toNat_of_nonneg hn]
    exact Rat.mkRat_self x

/-- **A drawn pair** is two Farey fractions `p/q < r/s` with `q r - p s = 1`. -/
theorem mem_fareySides (n : ℕ) (x y : ℚ) :
    (x, y) ∈ fareySides n ↔ (x ∈ Set.Icc 0 1 ∧ x.den ≤ n) ∧ (y ∈ Set.Icc 0 1 ∧ y.den ≤ n) ∧
      y.num * x.den - x.num * y.den = 1 := by
  simp only [fareySides, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq,
    Prod.mk.injEq, mem_fareySequence]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, h⟩, rfl, rfl⟩; exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩; exact ⟨x, ha, y, ⟨hb, h⟩, rfl, rfl⟩

/-- **Mathlib's Farey intervals**: between two neighbors, every number is in `IsFarey`. -/
theorem isFarey_of_mem {n : ℕ} {x y : ℚ} (h : (x, y) ∈ fareySides n) {ξ : ℝ}
    (h1 : (x : ℝ) < ξ) (h2 : ξ < y) : Real.Hurwitz.IsFarey ξ x.num x.den y.num y.den := by
  obtain ⟨-, -, h⟩ := (mem_fareySides n x y).1 h
  constructor
  all_goals first
    | exact_mod_cast x.den_pos
    | exact_mod_cast y.den_pos
    | linarith
    | (rw [Rat.cast_def] at h1; exact_mod_cast h1)
    | (rw [Rat.cast_def] at h2; exact_mod_cast h2)

/-- The sides of the Farey tessellation between the fractions from 0 to 1 with denominators up to
`n`. -/
def drawFarey {K : Type} [Scalar K] (n : ℕ) : Elem K :=
  .scope {} ((fareySides n).map fun s => farey s.1 s.2)

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

omit [AllNormal K] in
/-- The points of a side of the tessellation. -/
theorem elem_farey {x y : ℚ} (h : (x.num * y.den - y.num * x.den).natAbs = 1) :
    elem (farey x y : Elem K) =
      UHP.sideTrace ((Scalar.ofRat x, zero) : K × K) (Scalar.ofRat y, zero) := by
  have e : (farey x y : Elem K) = Picture.draw (.segs (.move (.pt (Scalar.ofRat x, zero)) ::
      UHP.segsTo ((Scalar.ofRat x, zero) : K × K) (Scalar.ofRat y, zero))) := by
    rw [farey]
    simp only [h]
    rfl
  have := UHP.segs_segsTo_append ((Scalar.ofRat x, zero) : K × K) (Scalar.ofRat y, zero) []
    (point ((Scalar.ofRat x, zero) : K × K))
  simp only [List.append_nil] at this
  rw [e, elem_draw, path, segs, this]
  simp [segs]

/-- A side drawn from `x` to `y` has the points of the side drawn from `y` to `x`. -/
theorem mem_farey_comm {x y : ℚ} (h : (x.num * y.den - y.num * x.den).natAbs = 1) (z : ℍ) :
    (z : ℂ) ∈ elem (farey x y : Elem K) ↔ (z : ℂ) ∈ elem (farey y x : Elem K) := by
  rw [elem_farey h, elem_farey (by omega), UHP.mem_sideTrace (by simp) (by simp) z.im_pos,
    UHP.mem_sideTrace (by simp) (by simp) z.im_pos]
  simp only [val_ofRat, val_zero, UHP.Geodesic.form, UHP.Geodesic.through, val_sub, val_add,
    val_mul, val_neg, Set.uIcc_self]
  by_cases hxy : (x : ℝ) = y
  · simp [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), Set.uIcc_comm]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;> linear_combination -h

/-- **The drawn side.** For neighbors `x < y`, the drawn geodesic is the image of the imaginary axis
under an element `g` of `SL(2, ℤ)`: the one that takes 0 to `x` and infinity to `y`. -/
theorem mem_farey_iff {x y : ℚ} (h : y.num * x.den - x.num * y.den = 1) :
    ∃ g : SL(2, ℤ), g 0 0 = y.num ∧ g 1 0 = y.den ∧ g 0 1 = x.num ∧ g 1 1 = x.den ∧
      ∀ z : ℍ, (z : ℂ) ∈ elem (farey x y : Elem K) ↔ z ∈ g • {w : ℍ | w.re = 0} := by
  have hx : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hy : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  have ex : (x : ℝ) = x.num / x.den := Rat.cast_def x
  have ey : (y : ℝ) = y.num / y.den := Rat.cast_def y
  have hr : (y.num : ℝ) * x.den - x.num * y.den = 1 := by exact_mod_cast h
  refine ⟨⟨!![y.num, x.num; y.den, x.den], by rw [Matrix.det_fin_two_of]; exact h⟩, rfl, rfl, rfl,
    rfl, fun z => ?_⟩
  set g : SL(2, ℤ) := ⟨!![y.num, x.num; y.den, x.den], _⟩ with hg
  have hd : (x.num * y.den - y.num * x.den).natAbs = 1 := by omega
  have hxy : (x : ℝ) < y := by
    rw [ex, ey, div_lt_div_iff₀ hx hy]
    linarith
  rw [elem_farey hd, UHP.mem_sideTrace (by simp) (by simp) z.im_pos]
  simp only [val_ofRat, val_zero, hxy.ne, ite_false, UHP.Geodesic.form, UHP.Geodesic.through,
    val_sub, val_add, val_mul, val_neg]
  obtain ⟨w, rfl⟩ : ∃ w, z = g • w := ⟨g⁻¹ • z, by simp⟩
  rw [Set.smul_mem_smul_set_iff, Set.mem_ofPred_eq]
  have act := form_act g ⟨0, 1, 0⟩ w
  have hw : 0 < Complex.normSq (UpperHalfPlane.denom g w) :=
    UpperHalfPlane.normSq_denom_pos _ w.im_ne_zero
  have him : 0 < ((g • w : ℍ) : ℂ).im := (g • w).im_pos
  have m1 : ofSL g = ⟨y.num, x.num, y.den, x.den⟩ := rfl
  rw [m1] at act
  simp only [UHP.Geodesic.form, UHP.Geodesic.act, Mob.ofInt, Scalar.ofRat, id, val_rat,
    UpperHalfPlane.coe_re w] at act
  push_cast at act
  generalize ((g • w : ℍ) : ℂ).re = u at *
  generalize ((g • w : ℍ) : ℂ).im = v at *
  have key : (u - x) * (y - u) = v ^ 2 → u ∈ Set.uIcc (x : ℝ) y := by
    intro h1
    have h2 : 0 ≤ (u - x) * (y - u) := by rw [h1]; positivity
    rw [Set.uIcc_of_le hxy.le]
    rcases mul_nonneg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  have hxy' : (y : ℝ) - x ≠ 0 := sub_ne_zero.2 hxy.ne'
  have dx : (x : ℝ) * x.den = x.num := by rw [ex]; field_simp
  have dy : (y : ℝ) * y.den = y.num := by rw [ey]; field_simp
  have act' : (y.den : ℝ) * x.den * ((u - x) * (y - u) - v ^ 2) =
      w.re / Complex.normSq (UpperHalfPlane.denom g w) := by
    rw [← dx, ← dy] at act
    linear_combination act
  constructor
  · rintro ⟨h1, -⟩
    have h2 : (u - x) * (y - u) - v ^ 2 = 0 := by
      apply mul_left_cancel₀ hxy'
      linear_combination -h1
    rw [h2, mul_zero, eq_comm, div_eq_zero_iff, or_iff_left hw.ne'] at act'
    exact act'
  · intro h1
    rw [h1, zero_div, mul_eq_zero, or_iff_right (mul_pos hy hx).ne'] at act'
    exact ⟨by linear_combination -(y - x : ℝ) * act', key (by linarith)⟩

/-- A drawn side between two neighbors, in any order, is the image of the imaginary axis under an
element of `SL(2, ℤ)`. -/
theorem exists_farey_eq {x y : ℚ} (h : (x.num * y.den - y.num * x.den).natAbs = 1) :
    ∃ g : SL(2, ℤ), ∀ z : ℍ, (z : ℂ) ∈ elem (farey x y : Elem K) ↔ z ∈ g • {w : ℍ | w.re = 0} := by
  rcases Int.natAbs_eq_iff.1 h with h1 | h1
  · obtain ⟨g, -, -, -, -, hg⟩ := mem_farey_iff (K := K) (x := y) (y := x)
      (by push_cast at h1; omega)
    exact ⟨g, fun z => (mem_farey_comm h z).trans (hg z)⟩
  · obtain ⟨g, -, -, -, -, hg⟩ := mem_farey_iff (K := K) (x := x) (y := y)
      (by push_cast at h1; omega)
    exact ⟨g, hg⟩

/-! ### Continued fractions -/

/-- Two rationals with numerators and denominators of determinant ±1 are Farey neighbors. -/
theorem neighbors_of_det {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (h : (a * d - b * c).natAbs = 1) :
    (((a / b : ℚ).num * (c / d : ℚ).den - (c / d : ℚ).num * (a / b : ℚ).den)).natAbs = 1 := by
  have u : IsUnit (a * d - b * c) := Int.isUnit_iff_natAbs_eq.2 h
  have cop1 : IsCoprime a b := by
    rcases Int.isUnit_iff.1 u with e | e
    · exact ⟨d, -c, by linarith⟩
    · exact ⟨-d, c, by linarith⟩
  have cop2 : IsCoprime c d := by
    rcases Int.isUnit_iff.1 u with e | e
    · exact ⟨-b, a, by linarith⟩
    · exact ⟨b, -a, by linarith⟩
  rw [Rat.num_div_eq_of_coprime hb (Int.isCoprime_iff_nat_coprime.1 cop1),
    Rat.num_div_eq_of_coprime hd (Int.isCoprime_iff_nat_coprime.1 cop2),
    Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_nat_coprime.1 cop1),
    Rat.den_div_eq_of_coprime hd (Int.isCoprime_iff_nat_coprime.1 cop2), mul_comm c b]
  exact h

/-- The continuants of a rational number are integers. -/
theorem conts_int (q : ℚ) (n : ℕ) : (∃ a b : ℤ, (GenContFract.of q).contsAux n = ⟨a, b⟩) ∧
    ∃ a b : ℤ, (GenContFract.of q).contsAux (n + 1) = ⟨a, b⟩ := by
  induction n with
  | zero =>
    refine ⟨⟨1, 0, by simp [GenContFract.contsAux]⟩, ⟨⌊q⌋, 1, ?_⟩⟩
    simp [GenContFract.contsAux, GenContFract.of_h_eq_floor]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨a, b, h1⟩, c, d, h2⟩ := ih
    rcases hs : (GenContFract.of q).s.get? n with _ | gp
    · refine ⟨c, d, ?_⟩
      rw [← h2]; simp only [GenContFract.contsAux, hs]
    · obtain ⟨ha, z, hz⟩ := GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hs
      refine ⟨z * c + a, z * d + b, ?_⟩
      rw [GenContFract.contsAux_recurrence hs h1 h2, ha, hz]; push_cast; simp

/-- **Consecutive convergents are neighbors**: each step of the path is a side of the
tessellation. -/
theorem convs_neighbors (q : ℚ) (n : ℕ) (h : ¬(GenContFract.of q).TerminatedAt n) :
    let x := (GenContFract.of q).convs n
    let y := (GenContFract.of q).convs (n + 1)
    (x.num * y.den - y.num * x.den).natAbs = 1 := by
  intro x y
  obtain ⟨⟨-, a, b, h1⟩, -, c, d, h2⟩ := And.intro (conts_int q n) (conts_int q (n + 1))
  have na : (GenContFract.of q).nums n = a := by
    rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, h1]
  have nb : (GenContFract.of q).dens n = b := by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, h1]
  have nc : (GenContFract.of q).nums (n + 1) = c := by
    rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, h2]
  have nd : (GenContFract.of q).dens (n + 1) = d := by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, h2]
  have det := SimpContFract.determinant (s := SimpContFract.of q) (n := n) h
  change (GenContFract.of q).nums n * (GenContFract.of q).dens (n + 1) -
    (GenContFract.of q).dens n * (GenContFract.of q).nums (n + 1) = _ at det
  rw [na, nb, nc, nd] at det
  have det' : a * d - b * c = (-1) ^ (n + 1) := by exact_mod_cast det
  have pos (k : ℕ) (hk : k = 0 ∨ ¬(GenContFract.of q).TerminatedAt (k - 1)) :
      0 < (GenContFract.of q).dens k := by
    have := GenContFract.succ_nth_fib_le_of_nth_den hk
    exact lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.2 k.succ_pos) this
  have hb : 0 < b := by
    have := pos n (by
      rcases n.eq_zero_or_pos with h0 | h0
      · exact .inl h0
      · exact .inr fun ht => h (GenContFract.terminated_stable (Nat.sub_le _ _) ht))
    rw [nb] at this; exact_mod_cast this
  have hd : 0 < d := by
    have := pos (n + 1) (.inr h)
    rw [nd] at this; exact_mod_cast this
  have hx : x = (a / b : ℚ) := by rw [← na, ← nb]; exact GenContFract.conv_eq_num_div_den
  have hy : y = (c / d : ℚ) := by rw [← nc, ← nd]; exact GenContFract.conv_eq_num_div_den
  rw [hx, hy]
  exact neighbors_of_det hb hd (by rw [det', Int.natAbs_pow]; simp)

/-- The Fibonacci numbers grow at least like the powers of `√2`. -/
theorem two_pow_le_fib (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Nat.fib (2 * (m + 1) + 2) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
      Nat.fib_add_two
    have h2 : Nat.fib (2 * m + 2) ≤ Nat.fib (2 * m + 3) := Nat.fib_le_fib_succ
    rw [pow_succ]
    omega

/-- A convergent after which the continued fraction goes on is not the number itself. -/
theorem convs_ne {q : ℚ} {k : ℕ} (h : ¬(GenContFract.of q).TerminatedAt k) :
    q ≠ (GenContFract.of q).convs k := by
  rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none] at h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨r, hr, hr0, -⟩ := GenContFract.IntFractPair.succ_nth_stream_eq_some_iff.1 hp
  have hf : 0 < r.fr :=
    lt_of_le_of_ne (GenContFract.IntFractPair.nth_stream_fr_nonneg hr) (Ne.symm hr0)
  have hB : 0 < ((GenContFract.of q).contsAux (k + 1)).b := by
    refine lt_of_lt_of_le ?_ (GenContFract.fib_le_of_contsAux_b (n := k + 1) ?_)
    · exact_mod_cast Nat.fib_pos.2 k.succ_pos
    · rcases k with _ | k
      · exact .inl le_rfl
      · refine .inr fun ht => h ?_
        rw [← GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
        exact GenContFract.terminated_stable (by omega) ht
  have hb : 0 ≤ ((GenContFract.of q).contsAux k).b := GenContFract.zero_le_of_contsAux_b
  have e := GenContFract.sub_convs_eq hr
  dsimp only at e
  rw [ite_eq_right hr0] at e
  rw [← sub_ne_zero, e]
  positivity

/-- The denominators of the convergents of `q` are at most the denominator of `q`. -/
theorem dens_succ_le_den {q : ℚ} {k : ℕ} (h : ¬(GenContFract.of q).TerminatedAt k)
    {a b : ℤ} (ha : (GenContFract.of q).nums k = a) (hb : (GenContFract.of q).dens k = b) :
    (GenContFract.of q).dens (k + 1) ≤ q.den := by
  have b0 : (0 : ℚ) < b := by
    rw [← hb]
    refine lt_of_lt_of_le ?_ (GenContFract.succ_nth_fib_le_of_nth_den ?_)
    · exact_mod_cast Nat.fib_pos.2 k.succ_pos
    · rcases k with _ | k
      · exact .inl rfl
      · exact .inr fun ht => h (GenContFract.terminated_stable (by omega) ht)
  have d0 : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hc : (GenContFract.of q).convs k = a / b := by
    rw [← ha, ← hb]
    exact GenContFract.conv_eq_num_div_den
  have hne := convs_ne h
  have hle := GenContFract.abs_sub_convs_le h
  have c0 : 0 < (GenContFract.of q).dens (k + 1) := by
    refine lt_of_lt_of_le ?_ (GenContFract.succ_nth_fib_le_of_nth_den (.inr h))
    exact_mod_cast Nat.fib_pos.2 (k + 1).succ_pos
  rw [hc] at hne hle
  rw [hb] at hle
  have e : q - a / b = ((q.num * b - a * q.den : ℤ) : ℚ) / (q.den * b) := by
    nth_rw 1 [← Rat.num_div_den q]
    push_cast
    field_simp
  have hi : q.num * b - a * q.den ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div, sub_eq_zero] at e
    exact hne e
  have h1 : (1 : ℚ) ≤ |((q.num * b - a * q.den : ℤ) : ℚ)| := by
    exact_mod_cast Int.one_le_abs hi
  rw [e, abs_div, abs_of_pos (mul_pos d0 b0),
    div_le_div_iff₀ (mul_pos d0 b0) (mul_pos b0 c0)] at hle
  have : (GenContFract.of q).dens (k + 1) * b ≤ q.den * b := by nlinarith [mul_pos b0 c0]
  exact le_of_mul_le_mul_right this b0

/-- A number of steps after which the continued fraction of `q` has ended (`terminatedAt`): twice
the number of binary digits of the denominator. -/
def convergentBound (q : ℚ) : ℕ := 2 * Nat.log2 q.den + 2

/-- **The continued fraction of a rational number ends** within `convergentBound` steps. -/
theorem terminatedAt (q : ℚ) {n : ℕ} (hn : convergentBound q ≤ n) :
    (GenContFract.of q).TerminatedAt n := by
  refine GenContFract.terminated_stable hn ?_
  by_contra h
  obtain ⟨-, a, b, hab⟩ := conts_int q (convergentBound q)
  have h1 := dens_succ_le_den h (a := a) (b := b)
    (by rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, hab])
    (by rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hab])
  have h2 : Nat.fib (convergentBound q + 1 + 1) ≤ q.den := by
    exact_mod_cast (GenContFract.succ_nth_fib_le_of_nth_den (.inr h)).trans h1
  have h3 := two_pow_le_fib (Nat.log2 q.den + 1)
  have h4 : q.den < 2 ^ (Nat.log2 q.den + 1) := Nat.lt_log2_self
  rw [convergentBound] at h2
  rw [show 2 * (Nat.log2 q.den + 1) + 2 = 2 * Nat.log2 q.den + 2 + 1 + 1 by ring] at h3
  omega

/-- The steps of the continued fraction of `q` among the first `n`: the pairs of a convergent and
the next one, up to the last convergent, which is `q`. -/
def convergentSteps (q : ℚ) (n : ℕ) : List (ℚ × ℚ) :=
  ((List.range n).filter fun k => decide ¬(GenContFract.of q).TerminatedAt k).map fun k =>
    ((GenContFract.of q).convs k, (GenContFract.of q).convs (k + 1))

theorem mem_convergentSteps (q : ℚ) (n : ℕ) (s : ℚ × ℚ) : s ∈ convergentSteps q n ↔
    ∃ k < n, ¬(GenContFract.of q).TerminatedAt k ∧
      s = ((GenContFract.of q).convs k, (GenContFract.of q).convs (k + 1)) := by
  rw [convergentSteps, List.mem_map]
  refine exists_congr fun k => ?_
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc, eq_comm (a := s)]

/-- **Every step is in the list** when the number of steps is not given. -/
theorem mem_convergentSteps_bound (q : ℚ) (s : ℚ × ℚ) :
    s ∈ convergentSteps q (convergentBound q) ↔ ∃ k, ¬(GenContFract.of q).TerminatedAt k ∧
      s = ((GenContFract.of q).convs k, (GenContFract.of q).convs (k + 1)) := by
  rw [mem_convergentSteps]
  refine exists_congr fun k => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hk
  exact h.1 (terminatedAt q (not_lt.1 hk))

/-- **The path ends at `q`**: the convergent at the first place where the continued fraction ends is
`q`, and each place before it is the start of a step. -/
theorem exists_convs_eq (q : ℚ) : ∃ k ≤ convergentBound q, (GenContFract.of q).convs k = q ∧
    ∀ j, ¬(GenContFract.of q).TerminatedAt j ↔ j < k := by
  classical
  have h : ∃ k, (GenContFract.of q).TerminatedAt k := ⟨_, terminatedAt q le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (terminatedAt q le_rfl),
    (GenContFract.of_correctness_of_terminatedAt (Nat.find_spec h)).symm, fun j => ⟨fun hj => ?_,
      Nat.find_min h⟩⟩
  by_contra hk
  exact hj (GenContFract.terminated_stable (not_lt.1 hk) (Nat.find_spec h))

/-- The continued fraction of `q` as a path in the Farey tessellation: from each convergent to the
next, up to `q`. A number `n` limits the path to the first `n` steps. -/
def drawConvergents {K : Type} [Scalar K] (q : ℚ) (n : ℕ := convergentBound q) : Elem K :=
  .scope {} ((convergentSteps q n).map fun s => farey s.1 s.2)

end PILean.Hyperbolic.Modular
