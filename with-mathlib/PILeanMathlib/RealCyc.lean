/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.RealCyc.Sign

/-!
# The field of the regular polygons against the real numbers

`PILean.Exact.RealCyc m` is a type of numbers of a picture, for regular polygons and square roots:
lists of rational coefficients in the powers of `2 cos (2π/m)`. This module states that its
operations, as an instance of `PILean.Picture.Scalar`, are those of the real numbers.

The value of a number is `RealCyc.val : RealCyc m → ℝ`. A list that is not in normal form
(`RealCyc.Normal`) has a value too, but `isZero` and `pos` can be wrong for it. Each operation gives
a number in normal form from numbers in normal form, and the audit refuses a picture with another
number. There is no instance of `PILean.Picture.LawfulScalar`, whose laws range over every list.

## Main results

* `val_scalar_add`, `val_scalar_sub`, `val_scalar_neg`, `val_scalar_mul`, `val_scalar_div`,
  `val_scalar_ofRat`: the operations.
* `isZero_iff`, `pos_iff`: the tests for zero and for a positive number.
* `val_cos`, `val_unit?`, `unit?_isSome`: the directions.
* `sqrt?_spec`: a square root that `sqrt?` gives is one, and it is not negative.
* `val_vertex`: the vertices of the regular polygons in `PolygonField n`.
* `val_toReal`: the real and the imaginary part of an element of ℤ[ζ₅].
-/

namespace PILean.Exact.RealCyc

open _root_.Polynomial

variable {m : ℕ}

/-! ### The operations of the instance -/

/-- The value of a rational number is that number. -/
theorem val_scalar_ofRat (q : ℚ) : val (Picture.Scalar.ofRat q : RealCyc m) = q := val_ofRat q

/-- The value of a sum is the sum of the values, for every two lists. -/
theorem val_scalar_add (x y : RealCyc m) : val (x + y) = val x + val y := val_add x y

/-- The value of a difference is the difference of the values, for every two lists. -/
theorem val_scalar_sub (x y : RealCyc m) : val (x - y) = val x - val y := val_sub x y

/-- The value of the opposite is the opposite of the value, for every list. -/
theorem val_scalar_neg (x : RealCyc m) : val (-x) = -val x := val_neg x

/-- The value of a product is the product of the values. -/
theorem val_scalar_mul (x : RealCyc m) {y : RealCyc m} (hy : Normal y) :
    val (x * y) = val x * val y := val_mul x hy

/-- The value of a quotient is the quotient of the values. A quotient by zero is zero, as for the
real numbers of Mathlib. -/
theorem val_scalar_div (x : RealCyc m) {y : RealCyc m} (hy : Normal y) :
    val (x / y) = val x / val y := by
  rw [div_eq_mul_inv, ← val_inv hy]
  exact val_mul x (normal_inv hy)

theorem normal_scalar_div {x y : RealCyc m} (hx : Normal x) (hy : Normal y) : Normal (x / y) :=
  normal_mul hx (normal_inv hy)

/-- The test for zero is right for a number in normal form. -/
theorem isZero_iff {x : RealCyc m} (hx : Normal x) :
    Picture.Scalar.isZero x = true ↔ val x = 0 := by
  rw [val_eq_zero_iff hx]
  exact List.isEmpty_iff

/-- The test for a positive number is right for a number in normal form. -/
theorem pos_iff {x : RealCyc m} (hx : Normal x) :
    Picture.Scalar.pos x = true ↔ 0 < val x := by
  have h : Picture.Scalar.pos x = (sign x == 1) := rfl
  rw [h, beq_iff_eq, sign_eq hx, ← sign_eq_one_iff]
  generalize SignType.sign (val x) = σ
  revert σ
  decide

/-! ### Directions -/

theorem cosineFrom_spec (k : ℕ) {a b : List ℚ} (x y : ℝ) (hy : y = 2 * Real.pi / m)
    (ha : a.length = degree m) (hb : b.length = degree m)
    (hav : aeval (gen m) (toPoly a) = 2 * Real.cos x)
    (hbv : aeval (gen m) (toPoly b) = 2 * Real.cos (x + y)) :
    (cosineFrom (modulus m) k a b).length = degree m ∧
      aeval (gen m) (toPoly (cosineFrom (modulus m) k a b)) = 2 * Real.cos (x + k * y) := by
  induction k generalizing a b x with
  | zero => simpa [cosineFrom] using ⟨ha, hav⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := mulX_spec hb
    obtain ⟨h3, h4⟩ := ih (a := b) (b := addL (mulX (modulus m) b) (smul (-1) a)) (x + y) hb
      (by rw [length_addL, h1, length_smul, ha, max_self]) hbv (by
        rw [toPoly_addL, toPoly_smul, map_add, map_mul, h2, hav, hbv, gen, ← hy]
        simp only [map_neg, map_one]
        rw [Real.cos_add (x + y) y]
        have h5 : Real.cos x = Real.cos (x + y - y) := by ring_nf
        rw [h5, Real.cos_sub]
        ring)
    refine ⟨h3, h4.trans ?_⟩
    push_cast
    ring_nf

/-- The number `cos k` is the cosine of the turn `k / m`. -/
@[simp] theorem val_cos (k : ℕ) : val (cos k : RealCyc m) = Real.cos (2 * Real.pi * k / m) := by
  have hd := one_le_degree m
  have h1 : (oneL (modulus m)).length = degree m := by simp [oneL]; omega
  have h1v : aeval (gen m) (toPoly (oneL (modulus m))) = 1 := by
    simp [oneL, toPoly_replicate_zero]
  obtain ⟨h2, h3⟩ := mulX_spec h1
  obtain ⟨-, h4⟩ := cosineFrom_spec (m := m) (min (k % m) (m - k % m))
    (a := smul 2 (oneL (modulus m))) (b := mulX (modulus m) (oneL (modulus m)))
    0 _ rfl (by rw [length_smul, h1]) h2 (by
      rw [toPoly_smul, map_mul, h1v, aeval_C]; simp)
      (by rw [h3, h1v, gen, zero_add, mul_one])
  rw [cos]
  simp only [val_mk, toPoly_trim, toPoly_smul, map_mul, aeval_C, h4, zero_add]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hlt := Nat.mod_lt k hm
  have hk : (2 * Real.pi * k / m : ℝ) =
      2 * Real.pi * (k % m : ℕ) / m + (k / m : ℕ) * (2 * Real.pi) := by
    have : (k : ℝ) = (m : ℝ) * (k / m : ℕ) + (k % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod k m).symm
    rw [this]
    field_simp
    ring
  rw [hk, Real.cos_add_nat_mul_two_pi]
  rcases le_total (k % m) (m - k % m) with h | h
  · rw [min_eq_left h, show ((k % m : ℕ) : ℝ) * (2 * Real.pi / m) = 2 * Real.pi * (k % m : ℕ) / m
      by ring]
    simp
  · rw [min_eq_right h, ← Real.cos_two_pi_sub (2 * Real.pi * (k % m : ℕ) / m), Nat.cast_sub hlt.le,
      show ((m : ℝ) - (k % m : ℕ)) * (2 * Real.pi / m) =
        2 * Real.pi - 2 * Real.pi * (k % m : ℕ) / m by field_simp]
    simp

theorem normal_cos (k : ℕ) : Normal (cos k : RealCyc m) := by
  have hd := one_le_degree m
  have h1 : (oneL (modulus m)).length = degree m := by simp [oneL]; omega
  refine normal_trim ?_
  rw [length_smul]
  have key (j : ℕ) (a b : List ℚ) (ha : a.length = degree m) (hb : b.length = degree m) :
      (cosineFrom (modulus m) j a b).length = degree m := by
    induction j generalizing a b with
    | zero => exact ha
    | succ j ih =>
      exact ih _ _ hb (by rw [length_addL, (mulX_spec hb).1, length_smul, ha, max_self])
  exact (key _ _ _ (by rw [length_smul, h1]) (mulX_spec h1).1).le

theorem quarterUnit?_spec {t : Picture.Turn} {u : RealCyc m × RealCyc m}
    (h : Picture.quarterUnit? ofRat t = some u) :
    (Normal u.1 ∧ Normal u.2) ∧
      val u.1 = Real.cos (2 * Real.pi * (t : ℚ)) ∧ val u.2 = Real.sin (2 * Real.pi * (t : ℚ)) := by
  rw [Picture.quarterUnit?] at h
  split_ifs at h with hden
  have hden : (t * 4).den = 1 := by simpa using hden
  have ht : ((t * 4).num : ℚ) = t * 4 := Rat.intCast_num_of_den_eq_one hden
  generalize (t * 4).num = N at h ht
  have hdiv := Int.emod_add_mul_ediv N 4
  have hang : (2 * Real.pi * ((t : ℚ) : ℝ)) =
      (N % 4 : ℤ) * (Real.pi / 2) + (N / 4 : ℤ) * (2 * Real.pi) := by
    have h1 : ((t : ℚ) : ℝ) * 4 = N := by exact_mod_cast ht.symm
    have h2 : (N : ℝ) = (N % 4 : ℤ) + 4 * (N / 4 : ℤ) := by exact_mod_cast hdiv.symm
    rw [h2] at h1
    linear_combination (Real.pi / 2) * h1
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hr0 := Int.emod_nonneg N (show (4 : ℤ) ≠ 0 by norm_num)
  have hr4 := Int.emod_lt_of_pos N (show (0 : ℤ) < 4 by norm_num)
  generalize N % 4 = r at h hr0 hr4
  have h3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  interval_cases r <;> simp only [Option.some.injEq] at h <;> subst h <;>
    refine ⟨⟨normal_ofRat _, normal_ofRat _⟩, ?_⟩ <;>
    simp [h2, h3, Real.cos_add_pi, Real.sin_add_pi]

/-- The unit vector that `unit? t` gives is `(cos 2πt, sin 2πt)`. -/
theorem val_unit? {t : Picture.Turn} {u : RealCyc m × RealCyc m}
    (h : Picture.Scalar.unit? t = some u) :
    (Normal u.1 ∧ Normal u.2) ∧
      val u.1 = Real.cos (2 * Real.pi * (t : ℚ)) ∧ val u.2 = Real.sin (2 * Real.pi * (t : ℚ)) := by
  replace h : unit? t = some u := h
  rw [unit?] at h
  split at h
  · next v hv => cases h; exact quarterUnit?_spec hv
  · simp only at h
    split_ifs at h with hc
    obtain ⟨hden, h4, hm⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨⟨normal_cos _, normal_cos _⟩, ?_⟩
    have ht : ((t * m).num : ℚ) = t * m := Rat.intCast_num_of_den_eq_one hden
    generalize (t * m).num = N at ht
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h4
    have hq0 : (q : ℝ) ≠ 0 := by rintro h; apply hm0; rw [hq]; push_cast; rw [h, mul_zero]
    have hk : (((N % m).toNat : ℕ) : ℝ) = N - m * (N / m : ℤ) := by
      have h1 : (((N % m).toNat : ℕ) : ℤ) = N - m * (N / m) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmz), Int.emod_def]
      exact_mod_cast h1
    have hN : (N : ℝ) = ((t : ℚ) : ℝ) * m := by exact_mod_cast ht
    have hang : 2 * Real.pi * ((N % m).toNat : ℕ) / m =
        2 * Real.pi * ((t : ℚ) : ℝ) - (N / m : ℤ) * (2 * Real.pi) := by
      rw [hk, hN]; field_simp
    refine ⟨by rw [val_cos, hang, Real.cos_sub_int_mul_two_pi], ?_⟩
    have hang2 : 2 * Real.pi * (((N % m).toNat + 3 * (m / 4) : ℕ) : ℝ) / m =
        2 * Real.pi * ((t : ℚ) : ℝ) - (N / m : ℤ) * (2 * Real.pi) - Real.pi / 2 + 2 * Real.pi := by
      rw [← hang, show m / 4 = q by omega, hq]
      push_cast
      field_simp
      ring
    rw [val_cos, hang2, Real.cos_add_two_pi, Real.cos_sub_pi_div_two,
      Real.sin_sub_int_mul_two_pi]

/-- The field `RealCyc m` holds every multiple of the turn `1 / m` when 4 divides `m`. -/
theorem unit?_isSome (h4 : 4 ∣ m) (hm : m ≠ 0) {t : ℚ} (k : ℤ) (ht : t * m = k) :
    (Picture.Scalar.unit? t : Option (RealCyc m × RealCyc m)).isSome := by
  change (unit? t : Option (RealCyc m × RealCyc m)).isSome
  rw [unit?]
  split
  · rfl
  · simp [ht, hm, Nat.mod_eq_zero_of_dvd h4]

/-- The vertex `k` of the regular `n`-gon in `PolygonField n` is `(cos (2πk/n), sin (2πk/n))`. -/
theorem val_vertex {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (Normal (Picture.vertex n k : PolygonField n × PolygonField n).1 ∧
      Normal (Picture.vertex n k : PolygonField n × PolygonField n).2) ∧
    val (Picture.vertex n k : PolygonField n × PolygonField n).1 =
        Real.cos (2 * Real.pi * k / n) ∧
      val (Picture.vertex n k : PolygonField n × PolygonField n).2 =
        Real.sin (2 * Real.pi * k / n) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨c, hc⟩ := Nat.dvd_lcm_right 4 n
  have hs := unit?_isSome (Nat.dvd_lcm_left 4 n) (Nat.lcm_ne_zero (by norm_num) hn)
    (t := (k : ℚ) / n) (k * c : ℕ) (by
      rw [hc]; push_cast; field_simp)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
  have hv : (Picture.vertex n k : PolygonField n × PolygonField n) = u := by
    rw [Picture.vertex, hu]; rfl
  rw [hv]
  have h := val_unit? hu
  have hcast : (2 * Real.pi * (((k : ℚ) / n : ℚ) : ℝ)) = 2 * Real.pi * k / n := by
    push_cast; ring
  rw [hcast] at h
  exact h

/-- `Zeta5.toReal z` is the point `∑ cⱼ ζʲ`, for `ζ = e^{2πi/5}` and the coefficients `cⱼ` of `z`:
its real part is the sum of the numbers `cⱼ cos (2πj/5)`, and its imaginary part that of the numbers
`cⱼ sin (2πj/5)`. -/
theorem val_toReal (z : Zeta5) :
    (Normal z.toReal.1 ∧ Normal z.toReal.2) ∧
      val z.toReal.1 = ∑ j ∈ Finset.range 4, z.coeff j * Real.cos (2 * Real.pi * j / 5) ∧
      val z.toReal.2 = ∑ j ∈ Finset.range 4, z.coeff j * Real.sin (2 * Real.pi * j / 5) := by
  have key (f : ℕ → PolygonField 5) (hf : ∀ j, Normal (f j)) (l : List ℕ) :
      Normal (l.foldr (fun j s => add (mul (ofRat (z.coeff j)) (f j)) s) (⟨[]⟩ : PolygonField 5)) ∧
        val (l.foldr (fun j s => add (mul (ofRat (z.coeff j)) (f j)) s) (⟨[]⟩ : PolygonField 5)) =
          (l.map fun j => (z.coeff j : ℝ) * val (f j)).sum := by
    induction l with
    | nil => exact ⟨normal_nil, (val_eq_zero_iff normal_nil).2 rfl⟩
    | cons j l ih =>
      refine ⟨normal_add (normal_mul (normal_ofRat _) (hf j)) ih.1, ?_⟩
      rw [List.foldr_cons, val_add, val_mul _ (hf j), val_ofRat, ih.2, List.map_cons, List.sum_cons]
      push_cast
      rfl
  have h20 : ((Nat.lcm 4 5 : ℕ) : ℝ) = 20 := by norm_num
  have hcos (j : ℕ) : val (cos (4 * j) : PolygonField 5) = Real.cos (2 * Real.pi * j / 5) := by
    rw [val_cos, h20]; congr 1; push_cast; ring
  have hsin (j : ℕ) : val (cos (4 * j + 15) : PolygonField 5) = Real.sin (2 * Real.pi * j / 5) := by
    rw [val_cos, h20, show (2 * Real.pi * ((4 * j + 15 : ℕ) : ℝ) / 20 : ℝ) =
      2 * Real.pi * j / 5 - Real.pi / 2 + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi,
      Real.cos_sub_pi_div_two]
  have h1 := key (fun j => cos (4 * j)) (fun _ => normal_cos _) (List.range 4)
  have h2 := key (fun j => cos (4 * j + 15)) (fun _ => normal_cos _) (List.range 4)
  refine ⟨⟨h1.1, h2.1⟩, h1.2.trans ?_, h2.2.trans ?_⟩
  · simp only [hcos, Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · simp only [hsin, Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-! ### Square roots -/

theorem normal_gaussSum (p n : ℕ) : Normal (gaussSum p n : RealCyc m) := by
  induction n with
  | zero => exact normal_nil
  | succ n ih => exact normal_add ih (normal_cos _)

theorem normal_primeRoot? {p : ℕ} {s : RealCyc m} (h : primeRoot? p = some s) : Normal s := by
  rw [primeRoot?] at h
  split_ifs at h <;> cases h
  · exact normal_mul (normal_ofRat _) (normal_cos _)
  · exact normal_gaussSum _ _

theorem normal_mulRoots {ps : List ℕ} {r s : RealCyc m} (hr : Normal r)
    (h : mulRoots r ps = some s) : Normal s := by
  induction ps generalizing r with
  | nil => cases h; exact hr
  | cons p ps ih =>
    rw [mulRoots] at h
    split at h
    · cases h
    · next s' hs' => exact ih (normal_mul hr (normal_primeRoot? hs')) h

theorem normal_ratRoot? {q : ℚ} {s : RealCyc m} (h : ratRoot? q = some s) : Normal s := by
  rw [ratRoot?] at h
  split at h
  · cases h; exact normal_ofRat _
  · simp only at h
    split at h
    · cases h
    · exact normal_mulRoots (normal_ofRat _) h

/-- A square root that `sqrt?` gives is one, and it is not negative. -/
theorem sqrt?_spec {v r : RealCyc m} (h : Picture.Scalar.sqrt? v = some r) :
    Normal r ∧ 0 ≤ val r ∧ val r * val r = val v := by
  replace h : sqrt? v = some r := h
  obtain ⟨l⟩ := v
  rw [sqrt?] at h
  split at h
  · next h0 =>
    simp only at h0; subst h0; cases h
    exact ⟨normal_nil, by simp, by simp⟩
  · split at h
    · cases h
    · next s hs =>
      split_ifs at h with hsq hneg <;> simp only [Option.some.injEq] at h <;>
        subst h
      all_goals
        have hn := normal_ratRoot? hs
        have hval : val s * val s = val (⟨l⟩ : RealCyc m) := by rw [← val_mul _ hn, hsq]
        have hsg := sign_eq hn
      · rw [hneg] at hsg
        have : val s < 0 := by
          rw [← sign_eq_neg_one_iff]
          generalize SignType.sign (val s) = σ at hsg
          revert σ
          decide
        exact ⟨normal_neg hn, by rw [val_neg]; linarith, by rw [val_neg]; linarith⟩
      · refine ⟨hn, ?_, hval⟩
        by_contra hlt
        rw [sign_neg (not_le.1 hlt)] at hsg
        exact hneg (hsg.trans rfl)
  · cases h

/-- A square root that `sqrt?` gives is the square root of the real numbers. -/
theorem val_sqrt? {v r : RealCyc m} (h : Picture.Scalar.sqrt? v = some r) :
    val r = √(val v) := by
  obtain ⟨-, h0, h1⟩ := sqrt?_spec h
  rw [← h1, Real.sqrt_mul_self h0]

end PILean.Exact.RealCyc
