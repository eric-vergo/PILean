/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.RealCyc.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# The signs of the numbers of `RealCyc`

`RealCyc.sign` halves an interval that holds `gen m` and no other root of its polynomial. This
module has the lemmas that relate this sign to the sign of the real number, for each number in
normal form. In particular the number of halvings (`RealCyc.halvings`) is enough.

## Main results

* `minPolyZ_pos_iff`: at the right of `2 - 40 / m ^ 2` the polynomial of `gen m` is positive exactly
  at the right of `gen m`.
* `one_le_abs_mul_pow`: a polynomial `p` with whole coefficients that is not zero at `gen m` has
  there an absolute value of at least `1 / H ^ (d - 1)`, for the degree `d` of the field and a bound
  `H` of `p` on the disk of the radius 2. It is the norm of an algebraic integer.
* `sign_eq`: the sign.
* `abs_near_sub_le`: `RealCyc.near x k` is at a distance of at most `1 / 2 ^ k` from the number.
-/

namespace PILean.Exact.RealCyc

open _root_.Polynomial

variable {m : ℕ}

/-! ### The roots of the polynomial of the generator -/

/-- The complex roots of the polynomial of `2 cos (2π/m)` are the numbers `z + z⁻¹` for the
primitive roots of unity `z` of the order `m`. -/
theorem exists_of_isRoot (hm : 3 ≤ m) {w : ℂ} (hw : aeval w (minPolyZ m) = 0) :
    ∃ z : ℂ, IsPrimitiveRoot z m ∧ w = z + z⁻¹ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 2 + (C (-w) * X + C 1) : ℂ[X]) (by
    have h : (C (-w) * X + C 1 : ℂ[X]).degree < (2 : ℕ) :=
      degree_linear_le.trans_lt (by norm_num)
    have h2 : (X ^ 2 + (C (-w) * X + C 1) : ℂ[X]).degree = (2 : ℕ) := by
      rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      exact h
    rw [h2]; norm_num)
  have hz : z ^ 2 + (-w * z + 1) = 0 := by simpa [IsRoot] using hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hzw : w = z + z⁻¹ := by field_simp; linear_combination -hz
  refine ⟨z, ?_, hzw⟩
  have h := aeval_minPoly_add_inv hm z hz0
  rw [← hzw, hw, mul_zero] at h
  rw [← isRoot_cyclotomic_iff_charZero (R := ℂ) (by omega : 0 < m), ← map_cyclotomic_int, IsRoot,
    eval_map, ← algebraMap_int_eq, ← aeval_def, ← h]

/-- The absolute value of each complex root of the polynomial of `2 cos (2π/m)` is at most 2. -/
theorem norm_le_two_of_isRoot {w : ℂ} (hw : aeval w (minPolyZ m) = 0) : ‖w‖ ≤ 2 := by
  rcases lt_or_ge m 3 with hm | hm
  · have h2 (x : ℂ) : aeval x (2 : ℤ[X]) = 2 := map_ofNat _ 2
    have : w = 2 ∨ w = -2 := by
      interval_cases m <;> simp [minPolyZ, minPoly, h2] at hw
      · left; linear_combination hw
      · left; linear_combination hw
      · right; linear_combination hw
    rcases this with rfl | rfl <;> simp
  · obtain ⟨z, hz, rfl⟩ := exists_of_isRoot hm hw
    have h1 : ‖z‖ = 1 := hz.norm'_eq_one (by omega)
    calc ‖z + z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_add_le _ _
      _ = 2 := by rw [norm_inv, h1]; norm_num

theorem abs_gen_le (m : ℕ) : |gen m| ≤ 2 := by
  rw [gen, abs_mul, abs_two]
  linarith [Real.abs_cos_le_one (2 * Real.pi / m)]

/-- The generator is at least `2 - 40 / m ^ 2`. -/
theorem le_gen (hm : 1 ≤ m) : 2 - 40 / (m : ℝ) ^ 2 ≤ gen m := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h1 : (2 * Real.pi / m) ^ 2 ≤ 40 / (m : ℝ) ^ 2 := by
    rw [div_pow]
    gcongr
    nlinarith
  rw [gen]
  linarith

/-- A real root of the polynomial of the generator that is at least `2 - 40 / m ^ 2` is the
generator. -/
theorem eq_gen_of_isRoot (hm : 5 ≤ m) {x : ℝ} (hx : aeval x (minPolyZ m) = 0)
    (hx2 : 2 - 40 / (m : ℝ) ^ 2 ≤ x) : x = gen m := by
  have hw : aeval (x : ℂ) (minPolyZ m) = 0 := by
    have := aeval_algebraMap_apply ℂ x (minPolyZ m)
    rw [Complex.coe_algebraMap, hx] at this
    simpa using this
  obtain ⟨z, hz, hxz⟩ := exists_of_isRoot (by omega) hw
  obtain ⟨k, hkm, hcop, rfl⟩ := (Complex.isPrimitiveRoot_iff _ _ (by omega)).1 hz
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hxk : x = 2 * Real.cos (2 * Real.pi * k / m) := by
    have h := ofReal_two_cos (2 * Real.pi * k / m)
    rw [show ((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (k / m) by push_cast; ring, ← hxz] at h
    exact_mod_cast h.symm
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hcop
    omega
  -- the index `j` of the same cosine in the first half of the turn
  obtain ⟨j, hj1, hj2, hxj⟩ : ∃ j : ℕ, 1 ≤ j ∧ 2 * j ≤ m ∧
      x = 2 * Real.cos (2 * Real.pi * j / m) := by
    rcases le_or_gt (2 * k) m with h | h
    · exact ⟨k, by omega, h, hxk⟩
    · refine ⟨m - k, by omega, by omega, ?_⟩
      rw [hxk, Nat.cast_sub hkm.le, ← Real.cos_two_pi_sub]
      congr 2
      field_simp
  rcases hj1.eq_or_lt with rfl | hj1
  · rw [hxj, gen]; simp
  · exfalso
    have hpi := Real.pi_pos
    have hj2' : (2 : ℝ) * j ≤ m := by exact_mod_cast hj2
    have hj1' : (2 : ℝ) ≤ j := by exact_mod_cast hj1
    have hs := Real.mul_le_sin (x := Real.pi * j / m) (by positivity) (by
      rw [div_le_div_iff₀ hm0 two_pos]; nlinarith)
    have h4 : 4 / (m : ℝ) ≤ Real.sin (Real.pi * j / m) := by
      refine le_trans ?_ hs
      rw [show 2 / Real.pi * (Real.pi * j / m) = 2 * j / m by field_simp]
      gcongr
      linarith
    have hc : Real.cos (2 * Real.pi * j / m) = 1 - 2 * Real.sin (Real.pi * j / m) ^ 2 := by
      rw [show 2 * Real.pi * j / m = 2 * (Real.pi * j / m) by ring, Real.cos_two_mul,
        Real.cos_sq']
      ring
    have h5 : (4 / (m : ℝ)) ^ 2 ≤ Real.sin (Real.pi * j / m) ^ 2 := by gcongr
    have h6 : (4 / (m : ℝ)) ^ 2 = 16 / (m : ℝ) ^ 2 := by rw [div_pow]; norm_num
    have h7 : 40 / (m : ℝ) ^ 2 < 4 * (16 / (m : ℝ) ^ 2) := by
      rw [← mul_div_assoc]; gcongr; norm_num
    rw [hxj, hc] at hx2
    linarith

/-- A monic real polynomial without a root at `a` and at its right is positive there. -/
theorem eval_pos_of_forall_ne {p : ℝ[X]} (hp : p.Monic) {a : ℝ}
    (h : ∀ x, a ≤ x → p.eval x ≠ 0) : 0 < p.eval a := by
  by_cases hd : p.natDegree = 0
  · rw [hp.natDegree_eq_zero.1 hd]; simp
  · by_contra hle
    have ht := tendsto_atTop_of_leadingCoeff_nonneg (P := p)
      (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hd))
      (by rw [hp.leadingCoeff]; exact zero_le_one)
    obtain ⟨b, hb, hab⟩ := ((ht.eventually_ge_atTop 0).and (Filter.eventually_ge_atTop a)).exists
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab p.continuous.continuousOn
      ⟨not_lt.1 hle, hb⟩
    exact h c hc.1 hc0

/-- At the right of `2 - 40 / m ^ 2` the polynomial of the generator is positive exactly at the
right of the generator. -/
theorem minPolyZ_pos_iff (hm : 5 ≤ m) {x : ℝ} (hx : 2 - 40 / (m : ℝ) ^ 2 ≤ x) :
    0 < aeval x (minPolyZ m) ↔ gen m < x := by
  have hroot := aeval_gen_minPolyZ m
  set P : ℝ[X] := (minPolyZ m).map (algebraMap ℤ ℝ) with hP
  have hev (y : ℝ) : P.eval y = aeval y (minPolyZ m) := by rw [hP, eval_map, aeval_def]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (show IsRoot P (gen m) by rw [IsRoot, hev, hroot])
  have hPm : P.Monic := (monic_minPolyZ m).map _
  have hQm : Q.Monic := (monic_X_sub_C (gen m)).of_mul_monic_left (hQ ▸ hPm)
  have hsep : P.Separable := by
    have h1 := (irreducible_minPolyZ_map m).separable
    have h2 := h1.map (f := algebraMap ℚ ℝ)
    rwa [map_map, Subsingleton.elim ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℝ)]
      at h2
  have hQg : Q.eval (gen m) ≠ 0 := by
    intro h0
    obtain ⟨Q', rfl⟩ := dvd_iff_isRoot.2 (show IsRoot Q (gen m) from h0)
    have h3 := hsep.squarefree (X - C (gen m)) ⟨Q', by rw [hQ]; ring⟩
    exact not_isUnit_X_sub_C _ h3
  have hQpos : 0 < Q.eval x := by
    refine eval_pos_of_forall_ne hQm fun y hy h0 => ?_
    have h4 : aeval y (minPolyZ m) = 0 := by rw [← hev, hQ, eval_mul, h0, mul_zero]
    rw [eq_gen_of_isRoot hm h4 (hx.trans hy)] at h0
    exact hQg h0
  rw [← hev, hQ, eval_mul, eval_sub, eval_X, eval_C, mul_pos_iff_of_pos_right hQpos, sub_pos]

/-! ### Values and bounds -/

theorem scaledValue_spec (n s : ℤ) (hs : (s : ℝ) ≠ 0) (l : List ℤ) :
    ((scaledValue n s l).2 : ℝ) = (s : ℝ) ^ l.length ∧
      ((scaledValue n s l).1 : ℝ) = aeval ((n : ℝ) / s) (toPoly l) * (s : ℝ) ^ l.length := by
  induction l with
  | nil => simp [scaledValue]
  | cons a l ih =>
    simp only [scaledValue]
    push_cast
    rw [ih.1, ih.2, List.length_cons, pow_succ, toPoly_cons]
    refine ⟨rfl, ?_⟩
    simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq, Int.coe_castRingHom]
    field_simp

theorem norm_aeval_le_bound (l : List ℤ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖aeval w (toPoly l)‖ ≤ bound l := by
  induction l with
  | nil => simp [bound]
  | cons a l ih =>
    simp only [toPoly_cons, map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq,
      Int.coe_castRingHom, bound]
    push_cast
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    · rw [norm_mul]
      exact mul_le_mul hw ih (norm_nonneg _) zero_le_two

theorem ofReal_aeval (x : ℝ) (p : ℤ[X]) : ((aeval x p : ℝ) : ℂ) = aeval (x : ℂ) p :=
  (aeval_algebraMap_apply ℂ x p).symm

theorem abs_aeval_le_bound (l : List ℤ) {x : ℝ} (hx : |x| ≤ 2) :
    |aeval x (toPoly l)| ≤ bound l := by
  have := norm_aeval_le_bound l (w := x) (by simpa using hx)
  rwa [← ofReal_aeval, Complex.norm_real] at this

theorem abs_aeval_sub_le (l : List ℤ) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |aeval x (toPoly l) - aeval y (toPoly l)| ≤ slope l * |x - y| := by
  induction l with
  | nil => simp [slope]
  | cons a l ih =>
    simp only [toPoly_cons, map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq,
      Int.coe_castRingHom, slope]
    push_cast
    rw [show (a : ℝ) + x * aeval x (toPoly l) - (a + y * aeval y (toPoly l)) =
      (x - y) * aeval x (toPoly l) + y * (aeval x (toPoly l) - aeval y (toPoly l)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (abs_aeval_le_bound l hx) (abs_nonneg (x - y))
    have h2 := mul_le_mul hy ih (abs_nonneg _) zero_le_two
    linarith

/-- The norm of an algebraic integer that is not zero is at least 1. So a polynomial with whole
coefficients that is not zero at the generator is not near zero there. -/
theorem one_le_abs_mul_pow (l : List ℤ) (hne : aeval (gen m) (toPoly l) ≠ 0) :
    1 ≤ |aeval (gen m) (toPoly l)| * (bound l : ℝ) ^ (degree m - 1) := by
  classical
  have hint : IsIntegral ℚ (gen m) := (isIntegral_gen m).tower_top
  let L := IntermediateField.adjoin ℚ {gen m}
  let g : L := IntermediateField.AdjoinSimple.gen ℚ (gen m)
  have hgv : (g : ℝ) = gen m := IntermediateField.AdjoinSimple.coe_gen ℚ (gen m)
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hint
  let y : L := aeval g (toPoly l)
  have hyv : (y : ℝ) = aeval (gen m) (toPoly l) := by
    rw [← hgv]; exact (aeval_algebraMap_apply ℝ g (toPoly l)).symm
  have hy0 : y ≠ 0 := fun h => hne (by rw [← hyv, h]; rfl)
  have hg0 : aeval g (minPolyZ m) = 0 := by
    have h := aeval_gen_minPolyZ m
    rw [← hgv] at h
    have h' := (aeval_algebraMap_apply ℝ g (minPolyZ m)).symm.trans h
    exact (algebraMap L ℝ).injective (by rw [h', map_zero])
  have hgint : IsIntegral ℤ g := ⟨minPolyZ m, monic_minPolyZ m, hg0⟩
  have hyint : IsIntegral ℤ y := by
    have hmem : g ∈ integralClosure ℤ L := hgint
    have h := Subalgebra.aeval_coe (integralClosure ℤ L) ⟨g, hmem⟩ (toPoly l)
    have h' : y = (aeval (⟨g, hmem⟩ : integralClosure ℤ L) (toPoly l) : L) := h
    rw [h']
    exact (aeval (⟨g, hmem⟩ : integralClosure ℤ L) (toPoly l)).2
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hyint)
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hy0 (Algebra.norm_eq_zero_iff.1 (by rw [← hN, map_zero]))
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ y
  have hcard : Fintype.card (L →ₐ[ℚ] ℂ) = degree m := by
    rw [AlgHom.card, IntermediateField.adjoin.finrank hint, ← minpoly_gen,
      (monic_minPolyZ m).natDegree_map, natDegree_minPolyZ]
  have hσ (σ : L →ₐ[ℚ] ℂ) : ‖σ y‖ ≤ bound l := by
    have h1 : σ y = aeval (σ g) (toPoly l) := by
      exact (aeval_algHom_apply (σ.restrictScalars ℤ) g (toPoly l)).symm
    rw [h1]
    refine norm_aeval_le_bound l (norm_le_two_of_isRoot (m := m) ?_)
    have h2 := aeval_algHom_apply (σ.restrictScalars ℤ) g (minPolyZ m)
    rw [hg0, map_zero] at h2
    exact h2
  let σ₀ : L →ₐ[ℚ] ℂ := (Complex.ofRealAm.restrictScalars ℚ).comp L.val
  have hσ₀ : ‖σ₀ y‖ = |aeval (gen m) (toPoly l)| := by
    have : σ₀ y = ((y : ℝ) : ℂ) := rfl
    rw [this, hyv, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ := by
    rw [← hN]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, eq_ratCast, Rat.cast_intCast,
      Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hN0
  rw [hprod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₀), hσ₀] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine (Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) fun σ _ => hσ σ).trans_eq ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]

/-! ### The halvings -/

/-- The interval from `n / s` to `(n + 40) / s` holds the generator and no other root of its
polynomial. -/
structure Encloses (m : ℕ) (n s : ℤ) : Prop where
  /-- The denominator is positive. -/
  pos : 0 < s
  /-- The left end is at the right of the other roots. -/
  start : 2 - 40 / (m : ℝ) ^ 2 ≤ (n : ℝ) / s
  /-- The left end. -/
  left : (n : ℝ) / s ≤ gen m
  /-- The right end. -/
  right : gen m ≤ ((n : ℝ) + 40) / s
  /-- The right end is at most 2. -/
  stop : ((n : ℝ) + 40) / s ≤ 2

theorem encloses_start (hm : 5 ≤ m) : Encloses m (2 * (m * m) - 40) (m * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : (((2 * (m * m) - 40 : ℤ) : ℝ)) / ((m * m : ℤ) : ℝ) = 2 - 40 / (m : ℝ) ^ 2 := by
    push_cast; field_simp
  have h2 : (((2 * (m * m) - 40 : ℤ) : ℝ) + 40) / ((m * m : ℤ) : ℝ) = 2 := by
    push_cast; field_simp; ring
  refine ⟨by positivity, h1.ge, h1 ▸ le_gen (by omega), ?_, h2.le⟩
  rw [h2]
  exact (abs_le.1 (abs_gen_le m)).2

theorem encloses_halve (hm : 5 ≤ m) {n s : ℤ} (h : Encloses m n s) :
    Encloses m (halve (minPoly m ++ [1]) n s).1 (halve (minPoly m ++ [1]) n s).2 ∧
      (halve (minPoly m ++ [1]) n s).2 = 2 * s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast h.pos
  have e1 : (((2 * n : ℤ) : ℝ)) / ((2 * s : ℤ) : ℝ) = n / s := by push_cast; field_simp
  have e2 : (((2 * n + 40 : ℤ) : ℝ)) / ((2 * s : ℤ) : ℝ) = (n + 20) / s := by
    push_cast; field_simp; ring
  have e3 : (((2 * n + 40 : ℤ) : ℝ) + 40) / ((2 * s : ℤ) : ℝ) = (n + 40) / s := by
    push_cast; field_simp; ring
  have e4 : (((2 * n : ℤ) : ℝ) + 40) / ((2 * s : ℤ) : ℝ) = (n + 20) / s := by
    push_cast; field_simp; ring
  have h1 : (n : ℝ) / s ≤ (n + 20) / s := by gcongr; linarith
  have h2 : ((n : ℝ) + 20) / s ≤ (n + 40) / s := by gcongr; linarith
  have hs2 : ((2 * s : ℤ) : ℝ) ≠ 0 := by push_cast; positivity
  have hiff : 0 < (scaledValue (2 * n + 40) (2 * s) (minPoly m ++ [1])).1 ↔
      gen m < (n + 20) / s := by
    rw [← minPolyZ_pos_iff hm (h.start.trans h1), ← e2, minPolyZ, ← Int.cast_pos (R := ℝ),
      (scaledValue_spec _ _ hs2 _).2]
    refine mul_pos_iff_of_pos_right (pow_pos ?_ _)
    push_cast; positivity
  have hpos : 0 < 2 * s := by have := h.pos; omega
  rw [halve]
  split_ifs with hc
  · exact ⟨⟨hpos, e1 ▸ h.start, e1 ▸ h.left, e4 ▸ (hiff.1 hc).le, e4 ▸ h2.trans h.stop⟩, rfl⟩
  · exact ⟨⟨hpos, e2 ▸ h.start.trans h1, e2 ▸ not_lt.1 fun hg => hc (hiff.2 hg), e3 ▸ h.right,
      e3 ▸ h.stop⟩, rfl⟩

/-- The value of a polynomial at the left end of the interval is near its value at the
generator. -/
theorem Encloses.abs_sub_le (hm : 5 ≤ m) {n s : ℤ} (h : Encloses m n s) (l : List ℤ) :
    |aeval ((n : ℝ) / s) (toPoly l) - aeval (gen m) (toPoly l)| ≤ 40 * slope l / s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast h.pos
  have hm0 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ n / s := by
    refine le_trans ?_ h.start
    have : 40 / (m : ℝ) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h3 : ((n : ℝ) + 40) / s = n / s + 40 / s := by ring
  have hr := h.right
  rw [h3] at hr
  have h2 : (n : ℝ) / s ≤ 2 := h.left.trans (abs_le.1 (abs_gen_le m)).2
  refine (abs_aeval_sub_le l (abs_le.2 ⟨by linarith, h2⟩) (abs_gen_le m)).trans ?_
  have h4 : |(n : ℝ) / s - gen m| ≤ 40 / s := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h.left])]; linarith
  calc (slope l : ℝ) * |(n : ℝ) / s - gen m| ≤ slope l * (40 / s) := by gcongr
    _ = 40 * slope l / s := by ring

/-- What one comparison of `signFrom` says: a value that is larger than the error has the sign of
the value at the generator, and else the value at the generator is small. -/
theorem Encloses.compare (hm : 5 ≤ m) {n s : ℤ} (h : Encloses m n s) (l : List ℤ) :
    (40 * (slope l : ℤ) * (scaledValue n s l).2 < (scaledValue n s l).1 * s →
        0 < aeval (gen m) (toPoly l)) ∧
      ((scaledValue n s l).1 * s < -(40 * (slope l : ℤ) * (scaledValue n s l).2) →
        aeval (gen m) (toPoly l) < 0) ∧
      (¬ 40 * (slope l : ℤ) * (scaledValue n s l).2 < (scaledValue n s l).1 * s →
        ¬ (scaledValue n s l).1 * s < -(40 * (slope l : ℤ) * (scaledValue n s l).2) →
          |aeval (gen m) (toPoly l)| * s ≤ 80 * slope l) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast h.pos
  obtain ⟨e1, e2⟩ := scaledValue_spec n s hs.ne' l
  have hd := h.abs_sub_le hm l
  have ht : (0 : ℝ) < (s : ℝ) ^ l.length := by positivity
  set y := aeval (gen m) (toPoly l)
  set x := aeval ((n : ℝ) / s) (toPoly l)
  rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_le] at hd
  have c1 : 40 * (slope l : ℤ) * (scaledValue n s l).2 < (scaledValue n s l).1 * s ↔
      40 * (slope l : ℝ) < x * s := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    rw [e1, e2, mul_right_comm x, mul_lt_mul_iff_left₀ ht]
  have c2 : (scaledValue n s l).1 * s < -(40 * (slope l : ℤ) * (scaledValue n s l).2) ↔
      x * s < -(40 * (slope l : ℝ)) := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    rw [e1, e2, mul_right_comm x, ← neg_mul, mul_lt_mul_iff_left₀ ht]
  rw [c1, c2]
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · refine pos_of_mul_pos_left (b := (s : ℝ)) ?_ hs.le
    linarith [hd.2]
  · refine neg_of_mul_neg_left (b := (s : ℝ)) ?_ hs.le
    linarith [hd.1]
  · rw [← abs_of_pos hs, ← abs_mul, abs_le]
    constructor <;> linarith [hd.1, hd.2]

theorem signFrom_eq (hm : 5 ≤ m) (l : List ℤ) {δ : ℝ} (hδ : δ ≤ |aeval (gen m) (toPoly l)|)
    (fuel : ℕ) (n s : ℤ) (h : Encloses m n s) (hf : 80 * (slope l : ℝ) < δ * (s * 2 ^ fuel)) :
    signFrom (minPoly m ++ [1]) l (40 * slope l) (fuel + 1) n s =
      SignType.sign (aeval (gen m) (toPoly l)) := by
  induction fuel generalizing n s with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := h.compare hm l
    have hs : (0 : ℝ) < s := by exact_mod_cast h.pos
    rw [signFrom]
    simp only
    split_ifs with c1 c2
    · rw [sign_pos (h1 c1)]; rfl
    · rw [sign_neg (h2 c2)]; rfl
    · exfalso
      have h4 := h3 c1 c2
      have h5 := mul_le_mul_of_nonneg_right hδ hs.le
      rw [pow_zero, mul_one] at hf
      linarith
  | succ fuel ih =>
    obtain ⟨h1, h2, -⟩ := h.compare hm l
    rw [signFrom]
    simp only
    split_ifs with c1 c2
    · rw [sign_pos (h1 c1)]; rfl
    · rw [sign_neg (h2 c2)]; rfl
    · obtain ⟨h4, h5⟩ := encloses_halve hm h
      refine ih _ _ h4 ?_
      rw [h5]
      push_cast
      rw [pow_succ] at hf
      linarith

/-! ### The sign of a number -/

theorem den_dvd_denominator {l : List ℚ} {q : ℚ} (hq : q ∈ l) : q.den ∣ denominator l := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rw [denominator]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.dvd_lcm_left _ _
    · exact (ih hq).trans (Nat.dvd_lcm_right _ _)

theorem denominator_pos (l : List ℚ) : 0 < denominator l := by
  induction l with
  | nil => exact one_pos
  | cons a l ih => exact Nat.lcm_pos a.den_pos ih

theorem aeval_numerators (x : ℝ) (d : ℕ) (l : List ℚ) (h : ∀ q ∈ l, q.den ∣ d) :
    aeval x (toPoly (numerators d l)) = d * aeval x (toPoly l) := by
  induction l with
  | nil => simp [numerators]
  | cons a l ih =>
    have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨k, hk⟩ := h a List.mem_cons_self
    have ha : (a : ℝ) * a.den = a.num := by exact_mod_cast Rat.mul_den_eq_num a
    have hdk : d / a.den = k := by rw [hk, Nat.mul_div_cancel_left _ a.den_pos]
    simp only [numerators, List.map_cons, toPoly_cons, map_add, map_mul, aeval_C, aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom, eq_ratCast, hdk] at ih ⊢
    rw [ih]
    push_cast
    rw [← ha, hk]
    push_cast
    ring

/-- A number in normal form with at least two coefficients is in a field with `5 ≤ m`. -/
theorem five_le_of_two_le_degree (h : 2 ≤ degree m) : 5 ≤ m := by
  by_contra hm
  rcases lt_or_ge m 3 with h3 | h3
  · rw [degree_of_lt_three h3] at h; omega
  · have h4 := two_mul_degree h3
    have : m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl
    · rw [show Nat.totient 3 = 2 by decide] at h4; omega
    · rw [show Nat.totient 4 = 2 by decide] at h4; omega

/-- The sign that the core computes is the sign of the real number, for a number in normal form. -/
theorem sign_eq {x : RealCyc m} (hx : Normal x) : x.sign = SignType.sign (val x) := by
  have hx' := (normal_iff x).1 hx
  obtain ⟨l⟩ := x
  rw [sign]
  split
  · next h => simp only at h; subst h; simp
  · next a h =>
    simp only at h; subst h
    have ha : a ≠ 0 := by simpa using hx'.2
    simp only [val_mk, toPoly_cons, toPoly_nil, mul_zero, add_zero, aeval_C, eq_ratCast]
    split_ifs with h0
    · rw [sign_pos (by exact_mod_cast h0)]; rfl
    · rw [sign_neg (by exact_mod_cast lt_of_le_of_ne (not_lt.1 h0) ha)]; rfl
  · next h0 h1 =>
    simp only at h0 h1 hx'
    have hlen : 2 ≤ l.length := by
      match l, h0, h1 with
      | [], h0, _ => exact absurd rfl h0
      | [a], _, h1 => exact absurd rfl (h1 a)
      | _ :: _ :: _, _, _ => simp
    have hm := five_le_of_two_le_degree (hlen.trans hx'.1)
    have hval : val (⟨l⟩ : RealCyc m) ≠ 0 := fun h => h0 ((val_eq_zero_iff hx).1 h)
    have hd : (0 : ℝ) < denominator l := by exact_mod_cast denominator_pos l
    set k := numerators (denominator l) l with hk
    have hkv : aeval (gen m) (toPoly k) = denominator l * val (⟨l⟩ : RealCyc m) := by
      rw [hk, aeval_numerators _ _ _ fun q hq => den_dvd_denominator hq, val_mk]
    have hk0 : aeval (gen m) (toPoly k) ≠ 0 := by rw [hkv]; exact mul_ne_zero hd.ne' hval
    have hb := one_le_abs_mul_pow k hk0
    have hsign : SignType.sign (val (⟨l⟩ : RealCyc m)) =
        SignType.sign (aeval (gen m) (toPoly k)) := by
      rw [hkv, sign_mul, sign_pos hd, one_mul]
    rw [hsign]
    simp only
    refine signFrom_eq hm k le_rfl _ _ _ (encloses_start hm) ?_
    set A := |aeval (gen m) (toPoly k)|
    have h2 : (80 * slope k * bound k ^ (degree m - 1) : ℝ) < 2 ^ halvings (degree m) k := by
      rw [halvings]; exact_mod_cast Nat.lt_log2_self
    have hm0 : (1 : ℝ) ≤ ((m * m : ℤ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m)
    have hA : 0 < A := abs_pos.2 hk0
    calc (80 * slope k : ℝ) ≤ 80 * slope k * (A * bound k ^ (degree m - 1)) :=
          le_mul_of_one_le_right (by positivity) hb
      _ = A * (80 * slope k * bound k ^ (degree m - 1)) := by ring
      _ < A * 2 ^ halvings (degree m) k := by gcongr
      _ ≤ A * (((m * m : ℤ) : ℝ) * 2 ^ halvings (degree m) k) := by
          gcongr; exact le_mul_of_one_le_left (by positivity) hm0

/-! ### The number that is drawn -/

theorem encloses_halveTimes (hm : 5 ≤ m) (k : ℕ) {n s : ℤ} (h : Encloses m n s) :
    Encloses m (halveTimes (minPoly m ++ [1]) k n s).1 (halveTimes (minPoly m ++ [1]) k n s).2 ∧
      (halveTimes (minPoly m ++ [1]) k n s).2 = 2 ^ k * s := by
  induction k generalizing n s with
  | zero => exact ⟨h, by simp [halveTimes]⟩
  | succ k ih =>
    obtain ⟨h4, h5⟩ := encloses_halve hm h
    obtain ⟨h6, h7⟩ := ih h4
    refine ⟨h6, h7.trans ?_⟩
    rw [h5, pow_succ]; ring

/-- The rational number `near x k` is at a distance of at most `1 / 2 ^ k` from the number. -/
theorem abs_near_sub_le (x : RealCyc m) (k : ℕ) : |(near x k : ℝ) - val x| ≤ 1 / 2 ^ k := by
  have hk0 : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
  obtain ⟨l⟩ := x
  rw [near]
  split
  · next h => simp only at h; subst h; simp
  · next a h => simp only at h; subst h; simp
  simp only
  -- the coefficients of the number, reduced when there are more of them than the degree
  have hy : (if l.length ≤ (minPoly m).length then l else (ofCoeffs l : RealCyc m).coeffs).length ≤
        degree m ∧
      val (⟨if l.length ≤ (minPoly m).length then l else (ofCoeffs l : RealCyc m).coeffs⟩ :
        RealCyc m) = val (⟨l⟩ : RealCyc m) := by
    split_ifs with h
    · exact ⟨h, rfl⟩
    · exact ⟨((normal_iff _).1 (normal_ofCoeffs l)).1, (val_ofCoeffs l).trans (val_mk l).symm⟩
  rw [← hy.2]
  replace hy := hy.1
  generalize (if l.length ≤ (minPoly m).length then l else (ofCoeffs l : RealCyc m).coeffs) = l
    at hy
  split
  · simp
  · simp
  · next h0 h1 =>
    have hlen : 2 ≤ l.length := by
      match l, h0, h1 with
      | [], h0, _ => exact absurd rfl h0
      | [a], _, h1 => exact absurd rfl (h1 a)
      | _ :: _ :: _, _, _ => simp
    have hm := five_le_of_two_le_degree (hlen.trans hy)
    have hd : (1 : ℝ) ≤ denominator l := by exact_mod_cast denominator_pos l
    set c := numerators (denominator l) l with hc
    have hcv : aeval (gen m) (toPoly c) = denominator l * val (⟨l⟩ : RealCyc m) := by
      rw [hc, aeval_numerators _ _ _ fun q hq => den_dvd_denominator hq, val_mk]
    obtain ⟨h2, h3⟩ := encloses_halveTimes hm ((40 * slope c).log2 + 1 + k) (encloses_start hm)
    set r := halveTimes (minPoly m ++ [1]) ((40 * slope c).log2 + 1 + k) (2 * (m * m) - 40) (m * m)
    have hs : (0 : ℝ) < r.2 := by exact_mod_cast h2.pos
    obtain ⟨e1, e2⟩ := scaledValue_spec r.1 r.2 hs.ne' c
    have ht : (0 : ℝ) < (r.2 : ℝ) ^ c.length := by positivity
    have h4 := h2.abs_sub_le hm c
    rw [hcv] at h4
    set X := aeval ((r.1 : ℝ) / r.2) (toPoly c)
    set D : ℝ := ((denominator l : ℕ) : ℝ)
    have hD0 : 0 < D := by linarith
    have h5 : ((((scaledValue r.1 r.2 c).1 : ℚ) /
        (((scaledValue r.1 r.2 c).2 : ℚ) * (denominator l : ℚ)) : ℚ) : ℝ) = X / D := by
      push_cast
      rw [e1, e2, mul_comm X, mul_div_mul_left _ _ ht.ne']
    rw [h5, show X / D - val (⟨l⟩ : RealCyc m) = (X - D * val (⟨l⟩ : RealCyc m)) / D by
      field_simp, abs_div, abs_of_pos hD0]
    refine (div_le_self (abs_nonneg _) hd).trans (h4.trans ?_)
    have h6 : (40 * slope c : ℝ) ≤ 2 ^ ((40 * slope c).log2 + 1) := by
      exact_mod_cast Nat.lt_log2_self.le
    have hm0 : (1 : ℝ) ≤ ((m * m : ℤ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m)
    rw [div_le_div_iff₀ hs (by positivity), one_mul, h3]
    push_cast at hm0 ⊢
    rw [pow_add]
    calc (40 * slope c : ℝ) * 2 ^ k ≤ 2 ^ ((40 * slope c).log2 + 1) * 2 ^ k := by gcongr
      _ ≤ 2 ^ ((40 * slope c).log2 + 1) * 2 ^ k * (m * m) :=
          le_mul_of_one_le_right (by positivity) hm0

end PILean.Exact.RealCyc
