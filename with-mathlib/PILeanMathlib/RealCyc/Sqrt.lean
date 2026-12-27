/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.RealCyc
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The square roots that `RealCyc` finds

This module has the lemmas on which square roots `RealCyc.sqrt?` finds: when 4 divides `m`, the root
of each rational number `r ^ 2 * ∏ p ∈ S, p`, for a rational `r` and a set `S` of prime factors of
`m`, where 2 is allowed when 8 divides `m`. For an odd prime `p` the root of `p` is a quadratic
Gauss sum.

## Main results

* `val_gaussSum_mul_self`: the square of `RealCyc.gaussSum p p` is `p`.
* `sqrt?_isSome`: the roots that `RealCyc.sqrt?` finds.
* `Picture.ratSqrt?_mul_self`: `Picture.ratSqrt?` finds the root of each square of a rational.
-/

namespace PILean.Picture

/-- The digits that `natSqrtGo` adds give the square root, when `r` is right down to the bit `i`. -/
private theorem natSqrtGo_spec (n : Nat) : ∀ i r : Nat, r * r ≤ n → n < (r + 2 ^ i) * (r + 2 ^ i) →
    natSqrtGo n i r * natSqrtGo n i r ≤ n ∧
      n < (natSqrtGo n i r + 1) * (natSqrtGo n i r + 1)
  | 0, r, h1, h2 => ⟨h1, by simpa [natSqrtGo] using h2⟩
  | i + 1, r, h1, h2 => by
    unfold natSqrtGo
    simp only
    have e : r + 2 ^ (i + 1) = r + 2 ^ i + 2 ^ i := by omega
    split
    · next h => exact natSqrtGo_spec n i _ h (by rwa [← e])
    · next h => exact natSqrtGo_spec n i r h1 (by omega)

/-- `natSqrt n` is the greatest number whose square is at most `n`. -/
private theorem natSqrt_spec (n : Nat) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) := by
  refine natSqrtGo_spec n _ 0 (by omega) ?_
  rw [Nat.zero_add, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega))

/-- `natSqrt` is Mathlib's `Nat.sqrt`. -/
theorem natSqrt_eq (n : ℕ) : natSqrt n = n.sqrt := Nat.eq_sqrt.2 (natSqrt_spec n)

/-- `ratSqrt?` finds the square root of each square of a rational number. -/
theorem ratSqrt?_mul_self (s : ℚ) : ratSqrt? (s * s) = some |s| := by
  have h0 : ¬ s * s < 0 := not_lt.2 (mul_self_nonneg s)
  have hn : (s * s).num.toNat = s.num.natAbs * s.num.natAbs := by
    rw [Rat.mul_self_num, ← Int.natAbs_mul_self' s.num]; rfl
  have hr : ((s.num.natAbs : ℕ) : ℚ) / (s.den : ℚ) = |s| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    nth_rw 3 [← Rat.num_div_den s]
    rw [abs_div, abs_of_pos (a := (s.den : ℚ)) (by exact_mod_cast s.den_pos)]
  rw [ratSqrt?, ite_eq_right h0]
  simp only [natSqrt_eq, hn, Rat.mul_self_den, Nat.sqrt_eq, hr, abs_mul_abs_self, ite_true]

end PILean.Picture

namespace PILean.Exact.RealCyc

variable {m : ℕ}

/-! ### Gauss sums -/

/-- The square of the sum of `exp (2πi n² / p)` over a period is `p` or `-p`. -/
theorem sum_exp_sq (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    (∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (n * n : ℕ) / p)) ^ 2 =
      (ZMod.χ₄ p : ℂ) * p := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hψ1 : ψ ≠ 1 := by
    have := hψ (one_ne_zero (α := ZMod p))
    rwa [AddChar.mulShift_one] at this
  have hsum : ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (n * n : ℕ) / p) =
      ∑ x : ZMod p, ψ (x ^ 2) := by
    refine Finset.sum_bij' (fun n _ => (n : ZMod p)) (fun x _ => x.val)
      (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.2 x.val_lt)
      (fun n hn => ZMod.val_cast_of_lt (Finset.mem_range.1 hn))
      (fun x _ => ZMod.natCast_zmod_val x) fun n _ => ?_
    have h := ZMod.stdAddChar_coe (N := p) ((n * n : ℕ) : ℤ)
    rw [Int.cast_natCast (R := ℂ)] at h
    rw [← h]
    change _ = ZMod.stdAddChar _
    congr 1
    push_cast
    ring
  have hgauss : ∑ x : ZMod p, ψ (x ^ 2) = _root_.gaussSum χ ψ := by
    have h1 : ∑ x : ZMod p, ψ (x ^ 2) = ∑ a : ZMod p, ((χ a + 1) * ψ a) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : ZMod p => x ^ 2) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
        nsmul_eq_mul]
      congr 1
      have h2 := quadraticChar_card_sqrts hchar a
      have h3 : {x : ZMod p | x ^ 2 = a}.toFinset = Finset.univ.filter fun x => x ^ 2 = a := by
        ext x; simp
      rw [h3] at h2
      have h4 := congrArg (Int.cast (R := ℂ)) h2
      push_cast at h4
      exact h4
    rw [h1, _root_.gaussSum]
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
    rw [AddChar.sum_eq_zero_of_ne_one hψ1, add_zero]
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).2 (quadraticChar_ne_one hchar)
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [hsum, hgauss, gaussSum_sq hχ1 hχ2 hψ, ZMod.card]
  congr 1
  change ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = _
  rw [quadraticChar_neg_one hchar, ZMod.card]

theorem val_gaussSum (h4 : 4 ∣ m) (hm : m ≠ 0) {p : ℕ} (hp : p ∣ m) (n : ℕ) :
    val (gaussSum p n : RealCyc m) = if p % 4 = 1 then
        ∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * (k * k : ℕ) / p)
      else ∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * (k * k : ℕ) / p) := by
  obtain ⟨q, hq⟩ := h4
  obtain ⟨c, hc⟩ := hp
  have hp0 : p ≠ 0 := by rintro rfl; omega
  have hc0 : c ≠ 0 := by rintro rfl; omega
  have hq0 : (q : ℝ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  have hp0' : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hc0' : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
  have hmc : m / p = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  have hmq : m / 4 = q := by omega
  have hmpc : (m : ℝ) = p * c := by exact_mod_cast hc
  have hm4q : (m : ℝ) = 4 * q := by exact_mod_cast hq
  -- the angle of the term `k`, less whole turns
  have hang (k : ℕ) : 2 * Real.pi * ((k * k % p * c : ℕ) : ℝ) / m =
      2 * Real.pi * (k * k : ℕ) / p - (k * k / p : ℕ) * (2 * Real.pi) := by
    have h1 : ((k * k : ℕ) : ℝ) = p * (k * k / p : ℕ) + (k * k % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (k * k) p).symm
    rw [h1, hmpc]
    push_cast
    field_simp
    ring
  induction n with
  | zero => simp [gaussSum]
  | succ n ih =>
    rw [gaussSum, val_add, ih, val_cos, hmc, hmq]
    split_ifs with h
    · rw [Finset.sum_range_succ, add_zero, hang, Real.cos_sub_nat_mul_two_pi]
    · have h1 : 2 * Real.pi * ((n * n % p * c + 3 * q : ℕ) : ℝ) / m =
          2 * Real.pi * ((n * n % p * c : ℕ) : ℝ) / m - Real.pi / 2 + 2 * Real.pi := by
        rw [Nat.cast_add, mul_add, add_div]
        nth_rw 2 [hm4q]
        push_cast
        field_simp
        ring
      rw [Finset.sum_range_succ, h1, Real.cos_add_two_pi, Real.cos_sub_pi_div_two, hang,
        Real.sin_sub_nat_mul_two_pi]

/-- The square of the Gauss sum for an odd prime factor `p` of `m` is `p`. -/
theorem val_gaussSum_mul_self (h4 : 4 ∣ m) (hm : m ≠ 0) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hpm : p ∣ m) :
    val (gaussSum p p : RealCyc m) * val (gaussSum p p : RealCyc m) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hT := sum_exp_sq p h2
  set T := ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (n * n : ℕ) / p) with hTd
  have hexp (n : ℕ) : 2 * Real.pi * Complex.I * (n * n : ℕ) / p =
      ((2 * Real.pi * (n * n : ℕ) / p : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hre : T.re = ∑ k ∈ Finset.range p, Real.cos (2 * Real.pi * (k * k : ℕ) / p) := by
    rw [hTd, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [hexp, Complex.exp_ofReal_mul_I_re]
  have him : T.im = ∑ k ∈ Finset.range p, Real.sin (2 * Real.pi * (k * k : ℕ) / p) := by
    rw [hTd, Complex.im_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [hexp, Complex.exp_ofReal_mul_I_im]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    have := hp.eq_two_or_odd
    omega
  rw [val_gaussSum h4 hm hpm, ← hre, ← him]
  rcases hodd with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, Int.cast_one, one_mul] at hT
    have h1 := congrArg Complex.re hT
    have h3 := congrArg Complex.im hT
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im] at h1 h3
    have h5 : T.re ≠ 0 := by intro h0; rw [h0] at h1; nlinarith [mul_self_nonneg T.im]
    have h6 : T.im = 0 := by
      have : T.re * T.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h5
    rw [ite_eq_left h]
    rw [h6] at h1
    linarith
  · rw [ZMod.χ₄_nat_three_mod_four h] at hT
    push_cast at hT
    have h1 := congrArg Complex.re hT
    have h3 := congrArg Complex.im hT
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.neg_re,
      Complex.neg_im, neg_mul, one_mul, Complex.natCast_im] at h1 h3
    have h5 : T.im ≠ 0 := by intro h0; rw [h0] at h1; nlinarith [mul_self_nonneg T.re]
    have h6 : T.re = 0 := by
      have : T.re * T.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right h5
    rw [ite_eq_right (by omega : ¬ p % 4 = 1)]
    rw [h6] at h1
    linarith

/-- The primes whose root `sqrt?` finds: the odd prime factors of `m`, and 2 when 8 divides `m`. -/
def HasRoot (m p : ℕ) : Prop := p.Prime ∧ p ∣ m ∧ (p = 2 → 8 ∣ m)

theorem primeRoot?_spec (h4 : 4 ∣ m) (hm : m ≠ 0) {p : ℕ} (hp : HasRoot m p) :
    ∃ s : RealCyc m, primeRoot? p = some s ∧ val s * val s = p := by
  obtain ⟨hp, hpm, h8⟩ := hp
  have hc : ¬ (m % 4 ≠ 0 ∨ m = 0) := by
    simp [Nat.mod_eq_zero_of_dvd h4, hm]
  by_cases h2 : p = 2
  · obtain ⟨q, hq⟩ := h8 h2
    have hq0 : (q : ℝ) ≠ 0 := by
      have : q ≠ 0 := by omega
      exact_mod_cast this
    refine ⟨mul (ofRat 2) (cos (m / 8)), ?_, ?_⟩
    · rw [primeRoot?, ite_eq_right hc, ite_eq_left h2, ite_eq_left (by omega)]
    · have hang : 2 * Real.pi * ((m / 8 : ℕ) : ℝ) / m = Real.pi / 4 := by
        rw [show m / 8 = q by omega, hq]; push_cast; field_simp; norm_num
      rw [val_mul _ (normal_cos _), val_ofRat, val_cos, hang, Real.cos_pi_div_four, h2]
      push_cast
      linear_combination Real.mul_self_sqrt (zero_le_two (α := ℝ))
  · exact ⟨gaussSum p p, by
      rw [primeRoot?, ite_eq_right hc, ite_eq_right h2, ite_eq_left (Nat.mod_eq_zero_of_dvd hpm)],
      val_gaussSum_mul_self h4 hm hp h2 hpm⟩

theorem mulRoots_spec (h4 : 4 ∣ m) (hm : m ≠ 0) (ps : List ℕ) (h : ∀ p ∈ ps, HasRoot m p)
    (r : RealCyc m) : ∃ s : RealCyc m, mulRoots r ps = some s ∧
      val s * val s = val r * val r * (ps.foldr (· * ·) 1 : ℕ) := by
  induction ps generalizing r with
  | nil => exact ⟨r, rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨s, hs, hs2⟩ := primeRoot?_spec h4 hm (h p List.mem_cons_self)
    obtain ⟨t, ht, ht2⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (mul r s)
    refine ⟨t, by rw [mulRoots, hs]; exact ht, ?_⟩
    rw [ht2, val_mul _ (normal_primeRoot? hs), List.foldr_cons, Nat.cast_mul, ← hs2]
    ring

/-! ### The primes of a rational number -/

theorem mem_primes (hm : m ≠ 0) {p : ℕ} : p ∈ primes m ↔ p.Prime ∧ p ∣ m := by
  simp only [primes, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨-, ⟨h2, hd⟩, hf⟩
    rw [leastFactor_eq h2] at hf
    exact ⟨Nat.prime_def_minFac.2 ⟨h2, hf⟩, Nat.dvd_of_mod_eq_zero hd⟩
  · rintro ⟨hp, hd⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd),
      ⟨hp.two_le, Nat.mod_eq_zero_of_dvd hd⟩, ?_⟩
    rw [leastFactor_eq hp.two_le, hp.minFac_eq]

theorem oddPower_eq {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : n ≠ 0) (hf : n < 2 ^ fuel) :
    oddPower p fuel n = true ↔ Odd (multiplicity p n) := by
  have : Fact p.Prime := ⟨hp⟩
  induction fuel generalizing n with
  | zero => simp at hf; omega
  | succ fuel ih =>
    rw [oddPower]
    split_ifs with h
    · have hd := Nat.dvd_of_mod_eq_zero h
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      have h1 : n / p ≠ 0 := (Nat.div_pos hle hp.pos).ne'
      have h2 : n / p < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        exact hf.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.two_le)
      have h3 := ih _ h1 h2
      have h5 : 1 ≤ multiplicity p n := one_le_multiplicity_of_dvd hn hd
      rw [Nat.multiplicity_div hd] at h3
      have h6 : (!oddPower p fuel (n / p)) = true ↔ ¬ Odd (multiplicity p n - 1) := by
        rw [← not_congr h3]; simp
      rw [h6, Nat.not_odd_iff_even]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
    · have hd : ¬ p ∣ n := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
      simp [multiplicity_eq_zero_of_not_dvd hd]

theorem multiplicity_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) :
    multiplicity p (∏ q ∈ S, q) = if p ∈ S then 1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction S using Finset.induction_on with
  | empty => simp [multiplicity_eq_zero_of_not_dvd hp.not_dvd_one]
  | insert a S ha ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hap := hS a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Nat.multiplicity_mul hap.ne_zero
      (Finset.prod_ne_zero_iff.2 fun q hq => (hS' q hq).ne_zero), ih hS']
    by_cases hpa : p = a
    · subst hpa
      rw [Nat.Prime.multiplicity_self]
      simp [ha]
    · have : Fact a.Prime := ⟨hap⟩
      rw [multiplicity_primes hpa]
      simp [hpa]

/-- The parity of the power of `p` in the numerator and the denominator of `r ^ 2 * ∏ S`. -/
theorem odd_multiplicity_iff {r : ℚ} (hr : r ≠ 0) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) {q : ℚ} (hq : q = r * r * (∏ q ∈ S, q : ℕ)) :
    Odd (multiplicity p (q.num.natAbs * q.den)) ↔ p ∈ S := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hS q hq).ne_zero
  have hP' : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hP
  have hq0 : q ≠ 0 := by rw [hq]; exact mul_ne_zero (mul_ne_zero hr hr) hP'
  have hn0 : q.num.natAbs * q.den ≠ 0 :=
    Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq0)) q.den_ne_zero
  have ha : q.den * r.num.natAbs ≠ 0 :=
    Nat.mul_ne_zero q.den_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr))
  have hnat : q.num.natAbs * q.den * (r.den * r.den) =
      q.den * r.num.natAbs * (q.den * r.num.natAbs) * ∏ q ∈ S, q := by
    have h1 : ((q.num.natAbs : ℕ) : ℚ) = q * q.den := by
      have h2 : 0 ≤ q := by
        rw [hq]; exact mul_nonneg (mul_self_nonneg r) (Nat.cast_nonneg _)
      rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 h2), Rat.mul_den_eq_num]
    have h2 : ((r.num.natAbs : ℕ) : ℚ) * (r.num.natAbs : ℕ) = r * r * (r.den * r.den) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_mul_abs_self, ← Rat.mul_den_eq_num]
      ring
    have h3 : (((q.num.natAbs * q.den * (r.den * r.den) : ℕ)) : ℚ) =
        ((q.den * r.num.natAbs * (q.den * r.num.natAbs) * ∏ q ∈ S, q : ℕ) : ℚ) := by
      rw [Nat.cast_mul (_ * _ * _) (∏ q ∈ S, q)]
      push_cast [h1] at h2 ⊢
      rw [Nat.cast_prod] at hq
      linear_combination (q.den * q.den * (r.den * r.den) : ℚ) * hq -
        (q.den * q.den * ∏ q ∈ S, (q : ℚ)) * h2
    exact_mod_cast h3
  have h1 := congrArg (multiplicity p) hnat
  rw [Nat.multiplicity_mul hn0 (Nat.mul_ne_zero r.den_ne_zero r.den_ne_zero),
    Nat.multiplicity_mul r.den_ne_zero r.den_ne_zero,
    Nat.multiplicity_mul (Nat.mul_ne_zero ha ha) hP, Nat.multiplicity_mul ha ha,
    multiplicity_prod S hS hp] at h1
  rw [Nat.odd_iff]
  split_ifs at h1 with hpS <;> simp only [hpS, iff_true, iff_false] <;> omega

/-- The square roots that `sqrt?` finds. When 4 divides `m`, it finds the root of each number
`r ^ 2 * ∏ p ∈ S, p`, for a rational `r` and a set `S` of odd prime factors of `m`, and of 2 when 8
divides `m`. -/
theorem sqrt?_isSome (h4 : 4 ∣ m) (hm : m ≠ 0) (r : ℚ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ (p = 2 → 8 ∣ m)) :
    (Picture.Scalar.sqrt?
      (Picture.Scalar.ofRat (r ^ 2 * ∏ p ∈ S, (p : ℚ)) : RealCyc m)).isSome := by
  classical
  change (sqrt? (ofRat _ : RealCyc m)).isSome
  have hq : r ^ 2 * ∏ p ∈ S, (p : ℚ) = r * r * (∏ q ∈ S, q : ℕ) := by push_cast; ring
  generalize r ^ 2 * ∏ p ∈ S, (p : ℚ) = q at hq
  by_cases hr : r = 0
  · have : q = 0 := by rw [hq, hr]; ring
    subst this
    rfl
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have hP : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hSp q hq).ne_zero
  have hP' : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hP
  have hq0 : q ≠ 0 := by rw [hq]; exact mul_ne_zero (mul_ne_zero hr hr) hP'
  have hof : (ofRat q : RealCyc m) = ⟨[q]⟩ := by simp [ofRat, trim, hq0]
  -- the root that the search gives has the right square
  suffices h : ∃ s : RealCyc m, ratRoot? q = some s ∧ val s * val s = q by
    obtain ⟨s, hs, hs2⟩ := h
    have hn := normal_ratRoot? hs
    have hsq : mul s s = ⟨[q]⟩ := by
      rw [← hof]
      exact val_injective (normal_mul hn hn) (normal_ofRat q) (by
        rw [val_mul _ hn, hs2, val_ofRat])
    rw [hof, sqrt?]
    simp only [hs, hsq, ite_true, Option.isSome_some]
  rw [ratRoot?]
  split
  · next s hs => exact ⟨ofRat s, rfl, by rw [val_ofRat]; exact_mod_cast Picture.ratSqrt?_sq hs⟩
  · simp only
    set n := q.num.natAbs * q.den with hn
    have hn0 : n ≠ 0 :=
      Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq0)) q.den_ne_zero
    set ps := (primes m).filter fun p => oddPower p (n.log2 + 1) n with hps
    have hmem (p : ℕ) : p ∈ ps ↔ p ∈ S := by
      rw [hps, List.mem_filter, mem_primes hm]
      constructor
      · rintro ⟨⟨hp, -⟩, ho⟩
        exact (odd_multiplicity_iff hr S hSp hp hq).1
          ((oddPower_eq hp _ _ hn0 Nat.lt_log2_self).1 ho)
      · intro hpS
        have hp := hSp p hpS
        exact ⟨⟨hp, (hS p hpS).2.1⟩, (oddPower_eq hp _ _ hn0 Nat.lt_log2_self).2
          ((odd_multiplicity_iff hr S hSp hp hq).2 hpS)⟩
    have hnodup : ps.Nodup := (List.nodup_range.filter _).filter _
    have hprod : ps.foldr (· * ·) 1 = ∏ q ∈ S, q := by
      have h1 : ps.toFinset = S := by ext p; rw [List.mem_toFinset, hmem]
      rw [← h1, List.prod_toFinset _ hnodup, List.map_id', List.prod_eq_foldr]
    have hdiv : q / ((ps.foldr (· * ·) 1 : ℕ) : ℚ) = r * r := by
      rw [hprod, hq, mul_div_cancel_right₀ _ hP']
    rw [hdiv, Picture.ratSqrt?_mul_self]
    obtain ⟨s, hs, hs2⟩ := mulRoots_spec h4 hm ps (fun p hp => hS p ((hmem p).1 hp))
      (ofRat |r| : RealCyc m)
    refine ⟨s, hs, ?_⟩
    rw [hs2, val_ofRat, hprod]
    rw [hq]
    push_cast
    rw [abs_mul_abs_self]

end PILean.Exact.RealCyc
