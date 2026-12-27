/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact.RealCyc
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The polynomials of `RealCyc`

`PILean.Exact.RealCyc` computes with polynomials as lists of coefficients, the constant first.
`toPoly l` is the polynomial of the list `l`. This module has the lemmas that
relate the lists that the core computes to the polynomials of Mathlib.

## Main results

* `toPoly_cyclotomic`: `RealCyc.cyclotomic m` is Mathlib's cyclotomic polynomial of `m`.
* `aeval_minPoly_add_inv`: for `3 ≤ m`, the polynomial `minPolyZ m` at `z + z⁻¹` is
  `z⁻ⁿ Φ(z)`, for the cyclotomic polynomial `Φ` of `m`, of the degree `2 n`.
* `monic_minPolyZ`, `natDegree_minPolyZ`, `two_mul_degree`: it is monic, and its degree
  `RealCyc.degree m` is the half of the totient of `m`.
-/

namespace PILean.Exact.RealCyc

open _root_.Polynomial

section Lists

variable {R : Type*} [CommRing R]

/-- The polynomial with the coefficients of the list, the constant first. -/
noncomputable def toPoly : List R → R[X]
  | [] => 0
  | a :: as => C a + X * toPoly as

@[simp] theorem toPoly_nil : toPoly ([] : List R) = 0 := rfl

@[simp] theorem toPoly_cons (a : R) (l : List R) : toPoly (a :: l) = C a + X * toPoly l := rfl

theorem getD_of_length_le {α : Type*} (l : List α) (d : α) {i : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, h]

theorem getD_drop {α : Type*} (l : List α) (d : α) (n i : ℕ) :
    (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD]

theorem coeff_toPoly (l : List R) (i : ℕ) : (toPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp [ih, coeff_C]

theorem toPoly_append (l l' : List R) :
    toPoly (l ++ l') = toPoly l + X ^ l.length * toPoly l' := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

theorem toPoly_replicate_zero (n : ℕ) : toPoly (List.replicate n (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

end Lists

section Core

variable {R : Type} [CommRing R]

@[simp] theorem addL_nil_right (l : List R) : addL l [] = l := by cases l <;> rfl

@[simp] theorem addL_nil_left (l : List R) : addL [] l = l := by cases l <;> rfl

@[simp] theorem addL_cons (a b : R) (l l' : List R) :
    addL (a :: l) (b :: l') = (a + b) :: addL l l' := rfl

theorem toPoly_addL (l l' : List R) : toPoly (addL l l') = toPoly l + toPoly l' := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' => simp [ih]; ring

theorem length_addL (l l' : List R) : (addL l l').length = max l.length l'.length := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih => cases l' <;> simp [ih]

theorem addL_append_left (l l' : List R) (x : R) (h : l'.length ≤ l.length) :
    addL (l ++ [x]) l' = addL l l' ++ [x] := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' => simpa using ih l' (by simpa using h)

theorem addL_append_right (l l' : List R) (x : R) (h : l.length ≤ l'.length) :
    addL l (l' ++ [x]) = addL l l' ++ [x] := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons b l' => simpa using ih l' (by simpa using h)

theorem toPoly_smul (c : R) (l : List R) : toPoly (smul c l) = C c * toPoly l := by
  induction l with
  | nil => simp [smul]
  | cons a l ih => simp only [smul, List.map_cons, toPoly_cons] at ih ⊢; rw [ih]; simp; ring

@[simp] theorem length_smul (c : R) (l : List R) : (smul c l).length = l.length := by simp [smul]

theorem smul_append (c : R) (l l' : List R) : smul c (l ++ l') = smul c l ++ smul c l' := by
  simp [smul]

end Core

theorem toPoly_map_intCast (l : List ℤ) :
    toPoly (l.map fun a : ℤ => (a : ℚ)) = (toPoly l).map (Int.castRingHom ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, toPoly_cons, ih]; simp

theorem degree_toPoly_lt {R : Type*} [CommRing R] (l : List R) :
    (toPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_toPoly, getD_of_length_le _ _ hi]

/-! ### The cyclotomic polynomial -/

theorem leastFactorFrom_eq (n : ℕ) (fuel p : ℕ) (h2 : 2 ≤ p) (hp : p ≤ n.minFac)
    (hf : n.minFac ≤ p + fuel) : leastFactorFrom n fuel p = n.minFac := by
  induction fuel generalizing p with
  | zero => rw [leastFactorFrom]; omega
  | succ fuel ih =>
    rw [leastFactorFrom]
    split_ifs with h
    · exact le_antisymm hp (Nat.minFac_le_of_dvd h2 (Nat.dvd_of_mod_eq_zero h))
    · refine ih (p + 1) (by omega) (Nat.lt_of_le_of_ne hp ?_) (by omega)
      rintro rfl
      exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `leastFactor` is Mathlib's `Nat.minFac`. -/
theorem leastFactor_eq {n : ℕ} (h : 2 ≤ n) : leastFactor n = n.minFac :=
  leastFactorFrom_eq n n 2 le_rfl (Nat.minFac_prime (by omega)).two_le
    ((Nat.minFac_le (by omega)).trans (by omega))

theorem toPoly_expand {p : ℕ} (hp : 1 ≤ p) (l : List ℤ) :
    toPoly (expand p l) = Polynomial.expand ℤ p (toPoly l) := by
  fun_induction expand p l with
  | case1 => simp
  | case2 a => simp
  | case3 a b l ih =>
    rw [toPoly_cons, toPoly_append, toPoly_replicate_zero, ih, toPoly_cons a (b :: l), map_add,
      map_mul, expand_C, expand_X, List.length_replicate]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    simp only [Nat.add_sub_cancel]
    ring

theorem length_expand {p : ℕ} (hp : 1 ≤ p) (l : List ℤ) (h : l ≠ []) :
    (expand p l).length = (l.length - 1) * p + 1 := by
  fun_induction expand p l with
  | case1 => simp at h
  | case2 a => simp
  | case3 a b l ih =>
    simp only [List.length_cons, List.length_append, List.length_replicate, ih (by simp)]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    simp only [Nat.add_sub_cancel]
    ring

@[simp] theorem length_divide (d : List ℤ) (n : ℕ) (a : List ℤ) : (divide d n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [divide, ih]

theorem toPoly_tail {R : Type*} [CommRing R] (l : List R) :
    toPoly l = C ((toPoly l).coeff 0) + X * toPoly l.tail := by
  cases l <;> simp

theorem headD_eq_coeff {R : Type*} [CommRing R] (l : List R) :
    l.headD 0 = (toPoly l).coeff 0 := by
  cases l <;> simp

theorem toPoly_divide (d : List ℤ) (hd : d.headD 0 * d.headD 0 = 1) (n : ℕ) (a : List ℤ)
    (q : ℤ[X]) (hq : q.degree < n) (h : toPoly a = q * toPoly d) :
    toPoly (divide d n a) = q := by
  induction n generalizing a q with
  | zero =>
    rw [Nat.cast_zero] at hq
    rw [show q = 0 by simpa [Nat.WithBot.lt_zero_iff] using hq]; rfl
  | succ n ih =>
    have hc : d.headD 0 * a.headD 0 = q.coeff 0 := by
      rw [headD_eq_coeff a, h, mul_coeff_zero, ← headD_eq_coeff d]
      linear_combination q.coeff 0 * hd
    have hX := divX_mul_X_add q
    set r := addL a (smul (-(d.headD 0 * a.headD 0)) d) with hr
    have h1 : toPoly r = X * (q.divX * toPoly d) := by
      rw [hr, toPoly_addL, toPoly_smul, h, hc, C_neg]
      linear_combination (-toPoly d) * hX
    have h2 : toPoly r.tail = q.divX * toPoly d := by
      have := toPoly_tail r
      rw [h1, mul_coeff_zero, coeff_X_zero, zero_mul, C_0, zero_add] at this
      exact (mul_left_cancel₀ X_ne_zero this).symm
    have hdeg : q.divX.degree < n := by
      rw [degree_lt_iff_coeff_zero] at hq ⊢
      intro i hi
      rw [coeff_divX]
      exact hq _ (by omega)
    rw [divide]
    simp only [toPoly_cons]
    rw [ih _ _ hdeg h2, hc]
    linear_combination hX

theorem headD_mul_self_of_cyclotomic {n : ℕ} (hn : 1 ≤ n) {l : List ℤ}
    (h : toPoly l = Polynomial.cyclotomic n ℤ) : l.headD 0 * l.headD 0 = 1 := by
  rw [headD_eq_coeff, h]
  rcases hn.eq_or_lt with rfl | hn
  · simp [cyclotomic_one]
  · simp [cyclotomic_coeff_zero ℤ hn]

theorem cyclotomicFrom_spec (fuel m n : ℕ) (l : List ℤ) (hm : 1 ≤ m) (hf : m ≤ fuel) (hn : 1 ≤ n)
    (h : toPoly l = Polynomial.cyclotomic n ℤ) (hl : l.length = n.totient + 1) :
    toPoly (cyclotomicFrom fuel m n l) = Polynomial.cyclotomic (n * m) ℤ ∧
      (cyclotomicFrom fuel m n l).length = (n * m).totient + 1 := by
  induction fuel generalizing m n l with
  | zero => omega
  | succ fuel ih =>
    rw [cyclotomicFrom]
    split_ifs with h1
    · obtain rfl : m = 1 := by omega
      simpa using ⟨h, hl⟩
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    simp only [leastFactor_eq (show 2 ≤ m by omega)]
    have hdiv : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    generalize m.minFac = p at hp hdiv
    generalize m / p = k at hdiv
    subst hdiv
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hkf : k ≤ fuel := by nlinarith [hp.two_le]
    have he : toPoly (expand p l) = Polynomial.expand ℤ p (Polynomial.cyclotomic n ℤ) := by
      rw [toPoly_expand hp.one_le, h]
    have hel : (expand p l).length = n.totient * p + 1 := by
      rw [length_expand hp.one_le l (by rintro rfl; simp at hl), hl, Nat.add_sub_cancel]
    rw [← mul_assoc]
    split_ifs with hpn
    · have hpn := Nat.dvd_of_mod_eq_zero hpn
      refine ih k (n * p) _ hk hkf (Nat.mul_pos hn hp.pos) ?_ ?_
      · rw [he, cyclotomic_expand_eq_cyclotomic hp hpn]
      · rw [hel, mul_comm n p, Nat.totient_mul_of_dvd hpn, mul_comm]
    · have hpn : ¬ p ∣ n := fun hd => hpn (Nat.mod_eq_zero_of_dvd hd)
      have ht : (n * p).totient = (p - 1) * n.totient := by
        rw [mul_comm, Nat.totient_mul_of_prime_of_not_dvd hp hpn]
      have hc : (expand p l).length + 1 - l.length = (n * p).totient + 1 := by
        rw [hel, hl, ht]
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp.one_le
        simp only [Nat.add_sub_cancel]
        rw [mul_add, mul_one, mul_comm q]
        omega
      refine ih k (n * p) _ hk hkf (Nat.mul_pos hn hp.pos) ?_ (by rw [length_divide, hc])
      rw [hc]
      refine toPoly_divide l (headD_mul_self_of_cyclotomic hn h) _ _ _ ?_ ?_
      · rw [degree_cyclotomic]; exact_mod_cast Nat.lt_succ_self _
      · rw [he, h, cyclotomic_expand_eq_cyclotomic_mul hp hpn]

/-- The list `cyclotomic m` holds the coefficients of the cyclotomic polynomial of `m`. -/
theorem toPoly_cyclotomic {m : ℕ} (hm : 1 ≤ m) :
    toPoly (cyclotomic m) = Polynomial.cyclotomic m ℤ := by
  simpa [cyclotomic] using (cyclotomicFrom_spec m m 1 [-1, 1] hm le_rfl le_rfl
    (by simp [cyclotomic_one]; ring) (by simp)).1

theorem length_cyclotomic {m : ℕ} (hm : 1 ≤ m) : (cyclotomic m).length = m.totient + 1 := by
  simpa [cyclotomic] using (cyclotomicFrom_spec m m 1 [-1, 1] hm le_rfl le_rfl
    (by simp [cyclotomic_one]; ring) (by simp)).2

/-- The coefficients of a cyclotomic polynomial are the same from both ends. -/
theorem reverse_cyclotomic {m : ℕ} (hm : 2 ≤ m) :
    (Polynomial.cyclotomic m ℤ).reverse = Polynomial.cyclotomic m ℤ := by
  have h0 : (Polynomial.cyclotomic m ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ (by omega)
  have htr : (Polynomial.cyclotomic m ℤ).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; right; rw [h0]; exact one_ne_zero
  have hmonic : (Polynomial.cyclotomic m ℤ).reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff, htr, h0]
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  set z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  let := invertibleOfNonzero hz0
  have hroot : aeval z⁻¹ (Polynomial.cyclotomic m ℤ).reverse = 0 := by
    have := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z (Polynomial.cyclotomic m ℤ)).2 (by
      have := (isRoot_cyclotomic_iff_charZero (R := ℂ) (by omega : 0 < m)).2 hz
      rwa [← map_cyclotomic_int, IsRoot, eval_map] at this)
    rwa [invOf_eq_inv] at this
  have hz' : IsPrimitiveRoot z⁻¹ m := hz.inv
  have hdvd : Polynomial.cyclotomic m ℤ ∣ (Polynomial.cyclotomic m ℤ).reverse := by
    rw [cyclotomic_eq_minpoly hz' (by omega)] at hroot ⊢
    exact minpoly.isIntegrallyClosed_dvd (hz'.isIntegral (by omega)) hroot
  exact eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic m ℤ) hmonic hdvd
    (reverse_natDegree_le _)

/-! ### The polynomial of `2 cos (2π/m)` -/

theorem cosineSum_append (cs : List ℤ) (a b acc : List ℤ) (j : ℕ) (hj : 1 ≤ j)
    (ha : a.length = j) (hb : b.length = j) (hacc : acc.length = j) :
    ∃ r, cosineSum (cs ++ [1]) a (b ++ [1]) acc = r ++ [1] ∧ r.length = j + cs.length := by
  induction cs generalizing a b acc j with
  | nil =>
    refine ⟨addL acc (smul 1 b), ?_, by simp [length_addL, hacc, hb]⟩
    simp only [List.nil_append, cosineSum, smul_append]
    exact addL_append_right _ _ _ (by simp [hacc, hb])
  | cons c cs ih =>
    have h1 : addL (0 :: (b ++ [1])) (smul (-1) a) = addL (0 :: b) (smul (-1) a) ++ [1] :=
      addL_append_left (0 :: b) _ 1 (by simp [ha, hb])
    have h2 : addL acc (smul c (b ++ [1])) = addL acc (smul c b) ++ [c] := by
      rw [smul_append]
      simpa [smul] using addL_append_right acc (smul c b) (c * 1) (by simp [hacc, hb])
    obtain ⟨r, hr, hrl⟩ := ih (b ++ [1]) (addL (0 :: b) (smul (-1) a))
      (addL acc (smul c b) ++ [c]) (j + 1) (by omega) (by simp [hb])
      (by simp [length_addL, ha, hb]) (by simp [length_addL, hacc, hb])
    refine ⟨r, ?_, by rw [hrl, List.length_cons]; omega⟩
    rw [List.cons_append, cosineSum, h1, h2, hr]

theorem aeval_cosineSum {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (cs a b acc : List ℤ) (j : ℕ)
    (ha : aeval (z + z⁻¹) (toPoly a) = z ^ j + (z ^ j)⁻¹)
    (hb : aeval (z + z⁻¹) (toPoly b) = z ^ (j + 1) + (z ^ (j + 1))⁻¹) :
    aeval (z + z⁻¹) (toPoly (cosineSum cs a b acc)) = aeval (z + z⁻¹) (toPoly acc) +
      ∑ i ∈ Finset.range cs.length,
        (cs.getD i 0 : K) * (z ^ (j + 1 + i) + (z ^ (j + 1 + i))⁻¹) := by
  induction cs generalizing a b acc j with
  | nil => simp [cosineSum]
  | cons c cs ih =>
    rw [cosineSum, ih b _ _ (j + 1) hb, toPoly_addL, toPoly_smul, List.length_cons,
      Finset.sum_range_succ']
    · simp only [map_add, map_mul, hb, aeval_C, List.getD_cons_succ, List.getD_cons_zero,
        add_zero, algebraMap_int_eq, Int.coe_castRingHom]
      rw [add_assoc, add_comm (_ * _)]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + 1 + i = j + 1 + (i + 1) by ring]
    · simp only [toPoly_addL, toPoly_cons, toPoly_smul, map_add, map_mul, aeval_C, aeval_X, ha, hb,
        algebraMap_int_eq, Int.coe_castRingHom]
      push_cast
      field_simp
      ring

/-- The polynomial `minPoly m` with its last coefficient: a polynomial with whole coefficients
with the root `2 cos (2π/m)`. -/
noncomputable def minPolyZ (m : ℕ) : ℤ[X] := toPoly (minPoly m ++ [1])

theorem minPolyZ_eq (m : ℕ) : minPolyZ m = X ^ degree m + toPoly (minPoly m) := by
  rw [minPolyZ, toPoly_append, degree]; simp [add_comm]

theorem monic_minPolyZ (m : ℕ) : (minPolyZ m).Monic := by
  rw [minPolyZ_eq]; exact monic_X_pow_add (degree_toPoly_lt _)

theorem natDegree_minPolyZ (m : ℕ) : (minPolyZ m).natDegree = degree m := by
  rw [minPolyZ_eq]
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact degree_toPoly_lt _

theorem degree_of_lt_three {m : ℕ} (hm : m < 3) : degree m = 1 := by
  simp [degree, minPoly, hm]

/-- The parts of the cyclotomic polynomial that give `minPoly m`, for `3 ≤ m`. -/
theorem exists_minPoly {m : ℕ} (hm : 3 ≤ m) : ∃ (n : ℕ) (c : ℤ) (cs : List ℤ),
    m.totient = 2 * (n + 1) ∧ cs.length = n ∧
      (cyclotomic m).drop (n + 1) = c :: (cs ++ [1]) ∧
      minPoly m ++ [1] = cosineSum (cs ++ [1]) [2] [0, 1] [c] ∧ degree m = n + 1 := by
  obtain ⟨k, hk⟩ := Nat.totient_even (show 2 < m by omega)
  have hpos : 0 < m.totient := Nat.totient_pos.2 (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hlen := length_cyclotomic (show 1 ≤ m by omega)
  have hlast : (cyclotomic m).getD (2 * (n + 1)) 0 = 1 := by
    rw [← coeff_toPoly, toPoly_cyclotomic (by omega), show 2 * (n + 1) = m.totient by omega,
      ← natDegree_cyclotomic m ℤ]
    exact cyclotomic.monic m ℤ
  obtain ⟨c, t, hct⟩ : ∃ c t, (cyclotomic m).drop (n + 1) = c :: t := by
    cases h : (cyclotomic m).drop (n + 1) with
    | nil => rw [List.drop_eq_nil_iff] at h; omega
    | cons c t => exact ⟨c, t, rfl⟩
  have htl : t.length = n + 1 := by
    have := congrArg List.length hct
    simp only [List.length_drop, List.length_cons] at this
    omega
  obtain ⟨cs, x, rfl⟩ : ∃ cs x, t = cs ++ [x] :=
    ⟨t.dropLast, t.getLast (by rintro rfl; simp at htl), (List.dropLast_append_getLast _).symm⟩
  have hcsl : cs.length = n := by simpa using htl
  obtain rfl : x = 1 := by
    rw [← hlast, show 2 * (n + 1) = (n + 1) + (n + 1) by ring, ← getD_drop, hct]
    simp [hcsl]
  obtain ⟨r, hr, hrl⟩ := cosineSum_append cs [2] [0] [c] 1 le_rfl rfl rfl rfl
  have hmp : minPoly m = r := by
    have h2 : (cyclotomic m).length / 2 = n + 1 := by omega
    simp only [minPoly, ite_eq_right (show ¬ m < 3 by omega), h2, hct, List.tail_cons,
      List.headD_cons]
    rw [show ([0, 1] : List ℤ) = [0] ++ [1] from rfl, hr, List.dropLast_concat]
  exact ⟨n, c, cs, by omega, hcsl, hct, by rw [hmp, ← hr]; rfl, by rw [degree, hmp, hrl]; omega⟩

/-- The degree is the half of the totient. -/
theorem two_mul_degree {m : ℕ} (hm : 3 ≤ m) : 2 * degree m = m.totient := by
  obtain ⟨n, c, cs, h1, -, -, -, h2⟩ := exists_minPoly hm
  omega

theorem one_le_degree (m : ℕ) : 1 ≤ degree m := by
  rcases lt_or_ge m 3 with hm | hm
  · rw [degree_of_lt_three hm]
  · obtain ⟨n, c, cs, -, -, -, -, h2⟩ := exists_minPoly hm
    omega

/-- A sum with the same coefficients from both ends. -/
theorem sum_symm {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (c : ℕ → K) (n : ℕ)
    (hc : ∀ i < n, c (n - 1 - i) = c (n + 1 + i)) :
    ∑ j ∈ Finset.range (2 * n + 1), c j * z ^ j =
      z ^ n * (c n + ∑ i ∈ Finset.range n, c (n + 1 + i) * (z ^ (i + 1) + (z ^ (i + 1))⁻¹)) := by
  rw [show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    ← Finset.sum_range_reflect, mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib,
    add_comm]
  congr 1
  · simp [mul_comm]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [hc i hi, show n + (i + 1) = n + 1 + i by ring]
    have : z ^ n = z ^ (n - 1 - i) * z ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    have h1 : z ^ (n + 1 + i) = z ^ n * z ^ (i + 1) := by rw [← pow_add]; congr 1; ring
    have h2 : z ^ n * (z ^ (i + 1))⁻¹ = z ^ (n - 1 - i) := by
      rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
    rw [h1, ← h2]
    ring

/-- The polynomial of `2 cos (2π/m)` at `z + z⁻¹` is the cyclotomic polynomial at `z`, divided by
the power of `z` of the half of its degree. -/
theorem aeval_minPoly_add_inv {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m) (z : K) (hz : z ≠ 0) :
    z ^ degree m * aeval (z + z⁻¹) (minPolyZ m) = aeval z (Polynomial.cyclotomic m ℤ) := by
  obtain ⟨n, c, cs, h1, hcsl, hdrop, hmp, h2⟩ := exists_minPoly hm
  have hcoeff (i : ℕ) : (Polynomial.cyclotomic m ℤ).coeff i = (cyclotomic m).getD i 0 := by
    rw [← toPoly_cyclotomic (by omega), coeff_toPoly]
  have hd (i : ℕ) : (cyclotomic m).getD (n + 1 + i) 0 = (c :: (cs ++ [1])).getD i 0 := by
    rw [← hdrop, getD_drop]
  rw [aeval_eq_sum_range' (p := Polynomial.cyclotomic m ℤ) (n := 2 * (n + 1) + 1)
    (by rw [natDegree_cyclotomic]; omega)]
  simp only [zsmul_eq_mul]
  rw [sum_symm z hz (fun i => ((Polynomial.cyclotomic m ℤ).coeff i : K)) (n + 1), h2]
  · congr 1
    rw [minPolyZ, hmp, aeval_cosineSum z hz _ _ _ _ 0
      (by rw [toPoly_cons, toPoly_nil, mul_zero, add_zero, aeval_C]; norm_num) (by simp)]
    have h0 := hd 0
    simp only [add_zero, List.getD_cons_zero] at h0
    simp only [hcoeff, h0, List.length_append, hcsl, List.length_singleton]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show n + 1 + 1 + i = n + 1 + (i + 1) by ring, hd, List.getD_cons_succ,
        show 0 + 1 + i = i + 1 by ring]
  · intro i hi
    have h := congrArg (fun p : ℤ[X] => p.coeff (n + 1 - 1 - i))
      (reverse_cyclotomic (show 2 ≤ m by omega))
    simp only [coeff_reverse, natDegree_cyclotomic] at h
    rw [revAt_le (by omega), h1, show 2 * (n + 1) - (n + 1 - 1 - i) = n + 1 + 1 + i by omega] at h
    rw [h]

end PILean.Exact.RealCyc
