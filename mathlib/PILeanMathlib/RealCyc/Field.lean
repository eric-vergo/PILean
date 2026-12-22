/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.RealCyc.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The values of the numbers of `RealCyc`

`RealCyc.val : RealCyc m → ℝ` is the real number that a number of `PILean.Exact.RealCyc` stands
for: the polynomial of its coefficients at `gen m = 2 cos (2π/m)`. The operations have the values
that their names say, and a number in normal form is zero exactly when its value is zero.

## Main definitions

* `RealCyc.gen`, `RealCyc.val`.
* `RealCyc.Normal`: the number is in normal form (`RealCyc.isNormal`).

## Main results

* `minpoly_gen`: the minimal polynomial of `gen m` over `ℚ` is the one that the core computes.
* `val_add`, `val_sub`, `val_neg`, `val_mul`, `val_inv`, `val_ofRat`, `val_ofCoeffs`: the values
  of the operations.
* `normal_add`, …: the operations give numbers in normal form.
* `val_eq_zero_iff`, `val_injective`: for numbers in normal form, the value is zero exactly when the
  list is empty, and two numbers of one value are equal.
-/

namespace PILean.Exact.RealCyc

open _root_.Polynomial

variable {m : ℕ}

/-- The generator of the field `RealCyc m`. For `m = 0` it is 2, as division by zero gives zero. -/
noncomputable def gen (m : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi / m)

/-- The real number that `x` stands for: the sum of its coefficients times the powers of
`2 cos (2π/m)`. -/
noncomputable def val (x : RealCyc m) : ℝ :=
  x.coeffs.foldr (fun (a : ℚ) (v : ℝ) => (a : ℝ) + gen m * v) 0

/-- The number is in normal form: no more coefficients than the degree of the field, and the last
one is not zero. -/
def Normal (x : RealCyc m) : Prop := x.isNormal = true

instance (x : RealCyc m) : Decidable (Normal x) := inferInstanceAs (Decidable (_ = true))

theorem val_eq (x : RealCyc m) : val x = aeval (gen m) (toPoly x.coeffs) := by
  obtain ⟨l⟩ := x
  simp only [val]
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem normal_iff (x : RealCyc m) :
    Normal x ↔ x.coeffs.length ≤ degree m ∧ x.coeffs.getLast? ≠ some 0 := by
  simp [Normal, isNormal]

/-! ### The generator -/

theorem ofReal_two_cos (θ : ℝ) : ((2 * Real.cos θ : ℝ) : ℂ) =
    Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, ← neg_mul]
  push_cast
  exact Complex.two_cos θ

theorem ofReal_gen (m : ℕ) : (gen m : ℂ) = Complex.exp (2 * Real.pi * Complex.I / m) +
    (Complex.exp (2 * Real.pi * Complex.I / m))⁻¹ := by
  rw [gen, ofReal_two_cos]
  congr 2 <;> push_cast <;> ring_nf

/-- `2 cos (2π/m)` is a root of the polynomial that the core computes. -/
theorem aeval_gen_minPolyZ (m : ℕ) : aeval (gen m) (minPolyZ m) = 0 := by
  rcases lt_or_ge m 3 with hm | hm
  · have h2 (x : ℝ) : aeval x (2 : ℤ[X]) = 2 := map_ofNat _ 2
    interval_cases m
    · simp [minPolyZ, minPoly, gen, h2]
    · simp [minPolyZ, minPoly, gen, h2]
    · simp [minPolyZ, minPoly, gen, mul_div_cancel_left₀, h2]
  · have hz := Complex.isPrimitiveRoot_exp m (by omega)
    have h := aeval_minPoly_add_inv hm (Complex.exp (2 * Real.pi * Complex.I / m))
      (Complex.exp_ne_zero _)
    have h0 := (isRoot_cyclotomic_iff_charZero (R := ℂ) (by omega : 0 < m)).2 hz
    rw [← map_cyclotomic_int, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def] at h0
    rw [h0, ← ofReal_gen] at h
    have h1 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
    have h2 := aeval_algebraMap_apply ℂ (gen m) (minPolyZ m)
    rw [Complex.coe_algebraMap, h1] at h2
    exact_mod_cast h2.symm

theorem aeval_gen_modulus (m : ℕ) :
    aeval (gen m) (toPoly (modulus m)) = -gen m ^ degree m := by
  have h := aeval_gen_minPolyZ m
  rw [minPolyZ_eq] at h
  have h1 : aeval (gen m) (toPoly (modulus m)) = aeval (gen m) (toPoly (minPoly m)) := by
    rw [modulus, toPoly_map_intCast]
    exact aeval_map_algebraMap ℚ (gen m) (toPoly (minPoly m))
  rw [h1]
  simp only [map_add, map_pow, aeval_X] at h
  linarith

/-- A polynomial that is not zero and has a degree below that of the field is not zero at `gen m`:
the powers of `gen m` below the degree are linearly independent. -/
theorem aeval_gen_ne_zero {q : ℚ[X]} (hq : q ≠ 0) (hd : q.natDegree < degree m) :
    aeval (gen m) q ≠ 0 := by
  intro h
  rcases lt_or_ge m 3 with hm | hm
  · rw [degree_of_lt_three hm, Nat.lt_one_iff] at hd
    rw [eq_C_of_natDegree_eq_zero hd, aeval_C] at h
    have : q.coeff 0 = 0 := by simpa using h
    exact hq (by rw [eq_C_of_natDegree_eq_zero hd, this, C_0])
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  have hg := ofReal_gen m
  set z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hc : aeval (z + z⁻¹) q = 0 := by
    have h2 := aeval_algebraMap_apply ℂ (gen m) q
    rw [Complex.coe_algebraMap, h, hg] at h2
    simpa using h2
  set e := q.natDegree with he
  let Q : ℚ[X] := ∑ i ∈ Finset.range (e + 1), C (q.coeff i) * (X ^ (e - i) * (X ^ 2 + 1) ^ i)
  have hQz : aeval z Q = 0 := by
    have : aeval z Q = z ^ e * aeval (z + z⁻¹) q := by
      rw [aeval_eq_sum_range (p := q), Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp
      simp only [map_mul, aeval_C, map_pow, aeval_X, map_add, map_one, h1, mul_pow,
        Algebra.smul_def]
      rw [← pow_sub_mul_pow z hi]
      ring
    rw [this, hc, mul_zero]
  have hmon : ((X : ℚ[X]) ^ 2 + 1).Monic := by
    simpa using monic_X_pow_add_C (1 : ℚ) (n := 2) two_ne_zero
  have hdeg : ((X : ℚ[X]) ^ 2 + 1).natDegree = 2 := by
    exact natDegree_X_pow_add_C (n := 2) (r := (1 : ℚ))
  have hterm (i : ℕ) : (X ^ (e - i) * ((X : ℚ[X]) ^ 2 + 1) ^ i).natDegree = e - i + 2 * i := by
    rw [(monic_X_pow _).natDegree_mul (hmon.pow i), natDegree_X_pow, hmon.natDegree_pow, hdeg]
    ring
  have hQne : Q ≠ 0 := by
    intro h0
    have h1 : Q.coeff (2 * e) = q.leadingCoeff := by
      rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul]
      · have := ((monic_X_pow (R := ℚ) (e - e)).mul (hmon.pow e)).coeff_natDegree
        rw [hterm, show e - e + 2 * e = 2 * e by omega] at this
        rw [this, mul_one, leadingCoeff]
      · intro i hi
        have hi := Finset.mem_range.1 hi
        have : (X ^ (e - i) * ((X : ℚ[X]) ^ 2 + 1) ^ i).coeff (2 * e) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hterm]; omega)
        rw [coeff_C_mul, this, mul_zero]
    rw [h0, coeff_zero] at h1
    exact hq (leadingCoeff_eq_zero.1 h1.symm)
  have hQd : Q.natDegree ≤ 2 * e := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    exact (natDegree_C_mul_le _ _).trans (by rw [hterm]; omega)
  have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z hQne hQz)
  rw [← cyclotomic_eq_minpoly_rat hz (by omega), natDegree_cyclotomic, ← two_mul_degree hm] at h1
  omega

/-- The minimal polynomial of `2 cos (2π/m)` over the rationals is the one that the core
computes. -/
theorem minpoly_gen (m : ℕ) :
    (minPolyZ m).map (Int.castRingHom ℚ) = minpoly ℚ (gen m) := by
  refine minpoly.unique ℚ (gen m) ((monic_minPolyZ m).map _) ?_ fun q hq h => ?_
  · exact (aeval_map_algebraMap ℚ (gen m) (minPolyZ m)).trans (aeval_gen_minPolyZ m)
  · rw [(monic_minPolyZ m).degree_map, degree_eq_natDegree (monic_minPolyZ m).ne_zero,
      degree_eq_natDegree hq.ne_zero, natDegree_minPolyZ]
    by_contra hlt
    exact aeval_gen_ne_zero hq.ne_zero (by exact_mod_cast not_le.1 hlt) h

theorem isIntegral_gen (m : ℕ) : IsIntegral ℤ (gen m) :=
  ⟨minPolyZ m, monic_minPolyZ m, aeval_gen_minPolyZ m⟩

theorem irreducible_minPolyZ_map (m : ℕ) :
    Irreducible ((minPolyZ m).map (Int.castRingHom ℚ)) := by
  rw [minpoly_gen]
  exact minpoly.irreducible (isIntegral_gen m).tower_top

/-! ### Normal form -/

theorem toPoly_trim (l : List ℚ) : toPoly (trim l) = toPoly l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trim, toPoly_cons, ← ih]
    cases h : trim l with
    | nil => by_cases ha : a = 0 <;> simp [ha]
    | cons b l' => simp

theorem length_trim_le (l : List ℚ) : (trim l).length ≤ l.length := by
  induction l with
  | nil => simp [trim]
  | cons a l ih =>
    rw [trim]
    cases h : trim l with
    | nil => by_cases ha : a = 0 <;> simp [ha]
    | cons b l' => simpa [h] using ih

theorem getLast?_trim (l : List ℚ) : (trim l).getLast? ≠ some 0 := by
  induction l with
  | nil => simp [trim]
  | cons a l ih =>
    rw [trim]
    cases h : trim l with
    | nil => by_cases ha : a = 0 <;> simp [ha]
    | cons b l' => simpa [h, List.getLast?_cons_cons] using ih

theorem normal_trim {l : List ℚ} (h : l.length ≤ degree m) : Normal (⟨trim l⟩ : RealCyc m) :=
  (normal_iff _).2 ⟨(length_trim_le l).trans h, getLast?_trim l⟩

@[simp] theorem val_mk (l : List ℚ) :
    val (⟨l⟩ : RealCyc m) = aeval (gen m) (toPoly l) := val_eq _

/-- The degree of a polynomial from a list whose last coefficient is not zero. -/
theorem toPoly_ne_zero {l : List ℚ} (hl : l ≠ []) (h : l.getLast? ≠ some 0) :
    toPoly l ≠ 0 ∧ (toPoly l).natDegree + 1 = l.length := by
  have hlen := List.length_pos_iff.2 hl
  have hc : (toPoly l).coeff (l.length - 1) ≠ 0 := by
    rw [coeff_toPoly, List.getD]
    rw [List.getLast?_eq_getElem?] at h
    have : l.length - 1 < l.length := by omega
    simp only [List.getElem?_eq_getElem this, Option.getD_some, ne_eq, Option.some.injEq] at h ⊢
    exact h
  have h0 : toPoly l ≠ 0 := fun h0 => hc (by rw [h0, coeff_zero])
  refine ⟨h0, ?_⟩
  have h1 := le_natDegree_of_ne_zero hc
  have h2 := (natDegree_lt_iff_degree_lt h0).2 (degree_toPoly_lt l)
  omega

/-- A number in normal form is zero exactly when its list is empty. -/
theorem val_eq_zero_iff {x : RealCyc m} (hx : Normal x) : val x = 0 ↔ x.coeffs = [] := by
  rw [normal_iff] at hx
  constructor
  · intro h
    by_contra hne
    obtain ⟨h1, h2⟩ := toPoly_ne_zero hne hx.2
    exact aeval_gen_ne_zero (m := m) h1 (by omega) (by rwa [← val_eq])
  · intro h
    simp [val_eq, h]

/-- Two numbers in normal form with one value are equal. -/
theorem val_injective {x y : RealCyc m} (hx : Normal x) (hy : Normal y) (h : val x = val y) :
    x = y := by
  have hx' := (normal_iff x).1 hx
  have hy' := (normal_iff y).1 hy
  have hp : toPoly x.coeffs = toPoly y.coeffs := by
    by_contra hne
    refine aeval_gen_ne_zero (m := m) (sub_ne_zero.2 hne) ?_ (by
      rw [map_sub, ← val_eq, ← val_eq, h, sub_self])
    rw [natDegree_lt_iff_degree_lt (sub_ne_zero.2 hne)]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_toPoly_lt _).trans_le (by exact_mod_cast hx'.1)
    · exact (degree_toPoly_lt _).trans_le (by exact_mod_cast hy'.1)
  have hlen : x.coeffs.length = y.coeffs.length := by
    by_cases hx0 : x.coeffs = []
    · rw [((val_eq_zero_iff hy).1 (by rw [← h, (val_eq_zero_iff hx).2 hx0])), hx0]
    · have hy0 : y.coeffs ≠ [] := fun h0 => hx0 ((val_eq_zero_iff hx).1 (by
        rw [h, (val_eq_zero_iff hy).2 h0]))
      rw [← (toPoly_ne_zero hx0 hx'.2).2, ← (toPoly_ne_zero hy0 hy'.2).2, hp]
  obtain ⟨l⟩ := x
  obtain ⟨l'⟩ := y
  congr 1
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have := congrArg (fun p : ℚ[X] => p.coeff i) hp
  simpa [coeff_toPoly, List.getD, h1, h2] using this

/-! ### Rational numbers, sums and opposites -/

@[simp] theorem val_nil : val (⟨[]⟩ : RealCyc m) = 0 := by simp

theorem normal_nil : Normal (⟨[]⟩ : RealCyc m) := by simp [normal_iff]

@[simp] theorem val_ofRat (q : ℚ) : val (ofRat q : RealCyc m) = q := by
  simp [ofRat, toPoly_trim]

theorem normal_ofRat (q : ℚ) : Normal (ofRat q : RealCyc m) :=
  normal_trim (by simpa using one_le_degree m)

/-- The value of a sum is the sum of the values. -/
@[simp] theorem val_add (x y : RealCyc m) : val (x.add y) = val x + val y := by
  simp [add, toPoly_trim, toPoly_addL, val_eq]

theorem normal_add {x y : RealCyc m} (hx : Normal x) (hy : Normal y) : Normal (x.add y) := by
  rw [normal_iff] at hx hy
  exact normal_trim (by rw [length_addL]; exact max_le hx.1 hy.1)

/-- The value of the opposite is the opposite of the value. -/
@[simp] theorem val_neg (x : RealCyc m) : val x.neg = -val x := by
  simp [neg, toPoly_smul, val_eq]

theorem normal_neg {x : RealCyc m} (hx : Normal x) : Normal x.neg := by
  rw [normal_iff] at hx ⊢
  simpa [neg, smul, List.getLast?_map] using hx

/-- The value of a difference is the difference of the values. -/
@[simp] theorem val_sub (x y : RealCyc m) : val (x.sub y) = val x - val y := by
  simp [sub, toPoly_trim, toPoly_addL, toPoly_smul, val_eq, sub_eq_add_neg]

theorem normal_sub {x y : RealCyc m} (hx : Normal x) (hy : Normal y) : Normal (x.sub y) := by
  rw [normal_iff] at hx hy
  exact normal_trim (by rw [length_addL, length_smul]; exact max_le hx.1 hy.1)

/-! ### Products -/

@[simp] theorem length_modulus (m : ℕ) : (modulus m).length = degree m := by
  simp [modulus, degree]

theorem mulX_spec {l : List ℚ} (hl : l.length = degree m) :
    (mulX (modulus m) l).length = degree m ∧
      aeval (gen m) (toPoly (mulX (modulus m) l)) = gen m * aeval (gen m) (toPoly l) := by
  have h1 := one_le_degree m
  obtain ⟨l, c, rfl⟩ : ∃ l' c, l = l' ++ [c] :=
    ⟨l.dropLast, l.getLast (by rintro rfl; simp at hl; omega),
      (List.dropLast_append_getLast _).symm⟩
  have hl' : l.length + 1 = degree m := by simpa using hl
  have hc : (l ++ [c]).getLastD 0 = c := by simp
  rw [mulX]
  simp only [hc, List.dropLast_concat]
  split_ifs with h0
  · refine ⟨by simpa using hl', ?_⟩
    simp [toPoly_append, h0]
  · refine ⟨by simp [length_addL, hl'], ?_⟩
    rw [toPoly_addL, toPoly_smul, map_add, map_mul, aeval_gen_modulus, toPoly_append, ← hl']
    simp
    ring

theorem mulL_spec (a : List ℚ) {b : List ℚ} (hb : b.length ≤ degree m) :
    (mulL (modulus m) a b).length = degree m ∧ aeval (gen m) (toPoly (mulL (modulus m) a b)) =
      aeval (gen m) (toPoly a) * aeval (gen m) (toPoly b) := by
  induction a with
  | nil => simp [mulL, toPoly_replicate_zero]
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := mulX_spec ih.1
    refine ⟨by rw [mulL, length_addL, h1, length_smul]; exact max_eq_right hb, ?_⟩
    rw [mulL, toPoly_addL, toPoly_smul, map_add, h2, ih.2]
    simp
    ring

/-- The value of a product of numbers in normal form is the product of the values. -/
theorem val_mul (x : RealCyc m) {y : RealCyc m} (hy : Normal y) :
    val (x.mul y) = val x * val y := by
  rw [normal_iff] at hy
  obtain ⟨k⟩ := x
  obtain ⟨l⟩ := y
  rw [mul]
  split
  · next h => simp_all
  · next h _ => simp_all
  · next _ _ a h1 _ => simp only at h1; subst h1; simp [toPoly_smul]
  · next _ _ b h1 _ _ => simp only at h1; subst h1; simp [toPoly_smul, mul_comm]
  · simp only [val_mk, toPoly_trim]
    exact (mulL_spec _ hy.1).2

theorem normal_smul {a : ℚ} (ha : a ≠ 0) {l : List ℚ} (h : Normal (⟨l⟩ : RealCyc m)) :
    Normal (⟨smul a l⟩ : RealCyc m) := by
  rw [normal_iff] at h ⊢
  simpa [smul, List.getLast?_map, ha] using h

theorem normal_mul {x y : RealCyc m} (hx : Normal x) (hy : Normal y) : Normal (x.mul y) := by
  obtain ⟨k⟩ := x
  obtain ⟨l⟩ := y
  rw [mul]
  split
  · exact normal_nil
  · exact normal_nil
  · next _ _ a h1 _ =>
    simp only at h1; subst h1
    exact normal_smul (by simpa [normal_iff] using ((normal_iff _).1 hx).2) hy
  · next _ _ b h1 _ _ =>
    simp only at h1; subst h1
    exact normal_smul (by simpa [normal_iff] using ((normal_iff _).1 hy).2) hx
  · exact normal_trim (mulL_spec _ ((normal_iff _).1 hy).1).1.le

/-- The number `ofCoeffs l` has the value of the polynomial `l` at `2 cos (2π/m)`. -/
@[simp] theorem val_ofCoeffs (l : List ℚ) :
    val (ofCoeffs l : RealCyc m) = aeval (gen m) (toPoly l) := by
  rw [ofCoeffs]
  split_ifs
  · simp [toPoly_trim]
  · simp [toPoly_trim, (mulL_spec l (b := [1]) (by simpa using one_le_degree m)).2]

theorem normal_ofCoeffs (l : List ℚ) : Normal (ofCoeffs l : RealCyc m) := by
  rw [ofCoeffs]
  split_ifs with h
  · exact normal_trim h
  · exact normal_trim (mulL_spec l (b := [1]) (by simpa using one_le_degree m)).1.le

/-! ### Inverses -/

/-- The polynomial with the coefficients of the list, the highest first. -/
noncomputable def highPoly (l : List ℚ) : ℚ[X] := toPoly l.reverse

theorem highPoly_cons (a : ℚ) (l : List ℚ) :
    highPoly (a :: l) = C a * X ^ l.length + highPoly l := by
  simp [highPoly, toPoly_append]; ring

theorem highPoly_smul (c : ℚ) (l : List ℚ) : highPoly (smul c l) = C c * highPoly l := by
  rw [highPoly, highPoly, ← toPoly_smul]; simp [smul]

theorem highPoly_addL (l u : List ℚ) (h : u.length ≤ l.length) :
    highPoly (addL l u) = highPoly l + X ^ (l.length - u.length) * highPoly u := by
  induction l generalizing u with
  | nil => obtain rfl : u = [] := by simpa using h
           simp [highPoly]
  | cons a l ih =>
    cases u with
    | nil => simp [highPoly]
    | cons b u =>
      have h : u.length ≤ l.length := by simpa using h
      rw [addL_cons, highPoly_cons, ih u h, highPoly_cons, highPoly_cons, length_addL,
        max_eq_left h, List.length_cons, List.length_cons, Nat.add_sub_add_right, C_add]
      have : (X : ℚ[X]) ^ l.length = X ^ (l.length - u.length) * X ^ u.length := by
        rw [← pow_add, Nat.sub_add_cancel h]
      rw [this]; ring

theorem natDegree_highPoly_one_cons (l : List ℚ) :
    (highPoly (1 :: l)).natDegree = l.length := by
  rw [highPoly_cons, C_1, one_mul]
  refine natDegree_eq_of_degree_eq_some ?_
  have : (highPoly l).degree < l.length := by
    simpa [highPoly] using degree_toPoly_lt l.reverse
  rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact this

theorem invFrom_spec (X' : ℝ) (fuel : ℕ) (a sa bt sb : List ℚ)
    (hab : IsCoprime (highPoly a) (highPoly (1 :: bt)))
    (ha : aeval (gen m) (highPoly a) = aeval (gen m) (toPoly sa) * X')
    (hb : aeval (gen m) (highPoly (1 :: bt)) = aeval (gen m) (toPoly sb) * X')
    (hf : 2 * (a.length + (bt.length + 1)) + (if a.length < bt.length + 1 then 1 else 0) ≤ fuel) :
    aeval (gen m) (toPoly (invFrom fuel a sa (1 :: bt) sb)) * X' = 1 := by
  induction fuel generalizing a sa bt sb with
  | zero => omega
  | succ fuel ih =>
    rw [invFrom.eq_def]
    dsimp only
    split_ifs with h1
    · obtain rfl : bt = [] := by simpa using h1
      rw [← hb]; simp [highPoly]
    have h1 : 1 ≤ bt.length := by rw [List.length_cons] at h1; omega
    match a with
    | [] =>
      exfalso
      have h2 : IsUnit (highPoly (1 :: bt)) := isCoprime_zero_left.1 (by simpa [highPoly] using hab)
      have := natDegree_eq_zero_of_isUnit h2
      rw [natDegree_highPoly_one_cons] at this
      omega
    | c :: cs =>
      simp only [List.length_cons] at hf ⊢
      split_ifs with h2 h3
      · subst h2
        have h0 : highPoly (0 :: cs) = highPoly cs := by simp [highPoly_cons]
        rw [h0] at hab ha
        refine ih cs sa bt sb hab ha hb ?_
        split_ifs at hf ⊢ <;> omega
      · have hlen : bt.length ≤ cs.length := by omega
        have h4 : highPoly (addL cs (smul (-c) bt)) =
            highPoly (c :: cs) + (-C c * X ^ (cs.length - bt.length)) * highPoly (1 :: bt) := by
          rw [highPoly_addL _ _ (by simpa using hlen), highPoly_smul, highPoly_cons, highPoly_cons,
            length_smul]
          have : (X : ℚ[X]) ^ cs.length = X ^ (cs.length - bt.length) * X ^ bt.length := by
            rw [← pow_add, Nat.sub_add_cancel hlen]
          rw [this]; simp; ring
        refine ih _ _ bt sb ?_ ?_ hb ?_
        · rw [List.tail_cons, h4]; exact hab.add_mul_right_left _
        · rw [List.tail_cons, h4, map_add, map_mul, ha, hb, toPoly_addL, toPoly_append,
            toPoly_replicate_zero, toPoly_smul]
          simp only [Nat.add_sub_add_right, List.length_replicate, map_add, map_mul, map_neg,
            aeval_C, map_pow, aeval_X, map_zero]
          ring
        · rw [List.tail_cons, length_addL, length_smul, max_eq_left hlen]
          split_ifs at hf ⊢ <;> omega
      · have hc : smul (1 / c) (c :: cs) = 1 :: smul (1 / c) cs := by
          simp [smul, h2]
        have hu : IsUnit (C (1 / c) : ℚ[X]) := isUnit_C.2 (by simp [h2])
        have h5 : highPoly (1 :: smul (1 / c) cs) = C (1 / c) * highPoly (c :: cs) := by
          rw [← hc, highPoly_smul]
        rw [hc]
        refine ih (1 :: bt) sb (smul (1 / c) cs) _ ?_ hb ?_ ?_
        · rw [h5]
          exact ((isCoprime_mul_unit_left_left hu _ _).2 hab).symm
        · rw [h5, map_mul, ha, toPoly_smul, map_mul]; ring
        · simp only [List.length_cons, length_smul]
          split_ifs at hf ⊢ <;> omega

/-- The value of the inverse of a number in normal form is the inverse of the value. -/
theorem val_inv {x : RealCyc m} (hx : Normal x) : val x.inv = (val x)⁻¹ := by
  have hx' := (normal_iff x).1 hx
  obtain ⟨l⟩ := x
  rw [inv]
  split
  · next h => simp_all
  · next a h => simp only at h; subst h; simp
  · next h0 _ =>
    simp only at h0
    have hne : l ≠ [] := h0
    obtain ⟨hp, hdeg⟩ := toPoly_ne_zero hne hx'.2
    simp only at hx'
    obtain ⟨c, t, hct⟩ : ∃ c t, l.reverse = c :: t := by
      cases h : l.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hne
      | cons c t => exact ⟨c, t, rfl⟩
    have hl : l = t.reverse ++ [c] := by rw [← List.reverse_reverse l, hct]; simp
    have hc : l.getLastD 0 = c := by rw [hl]; simp
    have hc0 : c ≠ 0 := by have := hx'.2; rw [hl] at this; simpa using this
    have hlen : t.length + 1 = l.length := by rw [hl]; simp
    have hhead : smul (1 / c) l.reverse = 1 :: smul (1 / c) t := by rw [hct]; simp [smul, hc0]
    have hhp : highPoly (1 :: smul (1 / c) t) = C (1 / c) * toPoly l := by
      rw [← hhead, highPoly_smul, highPoly, List.reverse_reverse]
    have hP : highPoly (1 :: (modulus m).reverse) = (minPolyZ m).map (Int.castRingHom ℚ) := by
      rw [highPoly_cons, highPoly, List.reverse_reverse, List.length_reverse, length_modulus,
        minPolyZ_eq, modulus, toPoly_map_intCast]
      simp
    simp only [hc, hhead, val_ofCoeffs]
    refine eq_inv_of_mul_eq_one_left ?_
    refine invFrom_spec (m := m) _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [hP, hhp]
      refine (isCoprime_mul_unit_left_right (isUnit_C.2 (by simp [hc0])) _ _).2 ?_
      refine (irreducible_minPolyZ_map m).coprime_iff_not_dvd.2 fun hd => ?_
      have := natDegree_le_of_dvd hd hp
      rw [(monic_minPolyZ m).natDegree_map, natDegree_minPolyZ] at this
      omega
    · rw [hP]
      simpa using (aeval_map_algebraMap ℚ (gen m) (minPolyZ m)).trans (aeval_gen_minPolyZ m)
    · rw [hhp]; simp
    · simp only [List.length_cons, List.length_reverse, length_modulus, length_smul]
      split_ifs <;> omega

theorem normal_inv {x : RealCyc m} (hx : Normal x) : Normal x.inv := by
  obtain ⟨l⟩ := x
  rw [inv]
  split
  · exact normal_nil
  · next a h =>
    simp only at h; subst h
    rw [normal_iff] at hx ⊢
    simpa using hx
  · exact normal_ofCoeffs _

end PILean.Exact.RealCyc
