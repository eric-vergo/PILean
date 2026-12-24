/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import PILeanMathlib.Examples.GaloisFigures

/-!
# The Galois correspondence of a cubic: the theorem

`CubicField` is the splitting field of `X³ - 2` in `ℂ`. Its Galois group over `ℚ` is the group of
all permutations of the three roots `ω^i ∛2`, for `i = 0, 1, 2`. The figure `galoisFigure` therefore
shows its intermediate fields, and each field has the name of its generator.

## Main definitions

* `CubicField`: the extension of `ℚ` by the complex roots of `X³ - 2`.
* `root i`: the root `ω^i ∛2`, for `i = 0, 1, 2`; `omega`: the root of unity `ω`.
* `galoisEquiv`: the permutations of the numbers 0, 1, 2 as the Galois group.

## Main results

* `galoisEquiv_root`: the automorphism of `σ` takes root `i` to root `σ i`.
* `galoisFigure_spec`: the picture has all intermediate fields, with the covers, the degrees, the
  normal fields and the classes of conjugate fields, and each name is that of its field.
-/

open PILean PILean.Diagram PILean.Algebra Polynomial IntermediateField Module

namespace PILeanMathlib.Examples

/-- The splitting field of `X³ - 2` over `ℚ`, in the complex numbers. -/
noncomputable abbrev CubicField : IntermediateField ℚ ℂ := adjoin ℚ ((X ^ 3 - C 2 : ℚ[X]).rootSet ℂ)

/-- The real cube root of 2. -/
noncomputable def cubeRoot : ℂ := ((2 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹ : ℝ)

/-- The root of unity `e^(2πi/3)`. -/
noncomputable def unity : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

theorem cubeRoot_pow : cubeRoot ^ 3 = 2 := by
  rw [cubeRoot, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)]
  norm_num

theorem unity_isPrimitiveRoot : IsPrimitiveRoot unity 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem cubeRoot_ne_zero : cubeRoot ≠ 0 := by
  intro h
  have := cubeRoot_pow
  rw [h] at this
  norm_num at this

theorem mem_rootSet_iff (x : ℂ) :
    x ∈ (X ^ 3 - C 2 : ℚ[X]).rootSet ℂ ↔ ∃ i : Fin 3, x = unity ^ (i : ℕ) * cubeRoot := by
  rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by norm_num) _)]
  simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero]
  constructor
  · intro h
    have h1 : (x / cubeRoot) ^ 3 = 1 := by
      rw [div_pow, h, cubeRoot_pow, div_self two_ne_zero]
    obtain ⟨i, hi, hx⟩ := unity_isPrimitiveRoot.eq_pow_of_pow_eq_one h1
    exact ⟨⟨i, hi⟩, by rw [hx, div_mul_cancel₀ _ cubeRoot_ne_zero]⟩
  · rintro ⟨i, rfl⟩
    rw [mul_pow, cubeRoot_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul,
      unity_isPrimitiveRoot.pow_eq_one, one_pow, one_mul]

/-- The root `ω^i ∛2` of `X³ - 2`. -/
noncomputable def root (i : Fin 3) : CubicField :=
  ⟨unity ^ (i : ℕ) * cubeRoot, subset_adjoin _ _ ((mem_rootSet_iff _).2 ⟨i, rfl⟩)⟩

/-- The root of unity `ω`, the quotient of two roots. -/
noncomputable def omega : CubicField := root 1 / root 0

theorem coe_omega : (omega : ℂ) = unity := by
  simp [omega, root, cubeRoot_ne_zero]

theorem root_pow (i : Fin 3) : root i ^ 3 = 2 := by
  apply Subtype.ext
  have := ((mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by norm_num) _)).1
    ((mem_rootSet_iff _).2 ⟨i, rfl⟩))
  simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero] at this
  exact this

theorem root_ne_zero (i : Fin 3) : root i ≠ 0 := by
  intro h
  have := root_pow i
  rw [h] at this
  norm_num at this

theorem exists_root {x : CubicField} (h : x ^ 3 = 2) : ∃ i, x = root i := by
  have h1 : (x : ℂ) ∈ (X ^ 3 - C 2 : ℚ[X]).rootSet ℂ := by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by norm_num) _)]
    have : (x : ℂ) ^ 3 = 2 := congrArg (Subtype.val : CubicField → ℂ) h
    simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero]
    exact this
  obtain ⟨i, hi⟩ := (mem_rootSet_iff _).1 h1
  exact ⟨i, Subtype.ext hi⟩

theorem root_eq (i : Fin 3) : root i = omega ^ (i : ℕ) * root 0 := by
  apply Subtype.ext
  simp [coe_omega, root]

theorem root_injective : Function.Injective root := by
  intro i j h
  have h1 := congrArg (Subtype.val : CubicField → ℂ) h
  have h2 := mul_right_cancel₀ cubeRoot_ne_zero h1
  exact Fin.ext (unity_isPrimitiveRoot.pow_inj i.2 j.2 h2)

theorem irreducible_cubic : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_three fun b hb => ?_
  have h : (b : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast congrArg (Rat.cast (K := ℝ)) hb
  refine (irrational_nrt_of_notint_nrt 3 2 h ?_ (by norm_num)) ⟨b, rfl⟩
  rintro ⟨y, hy⟩
  rw [hy] at h
  have h3 : y ^ 3 = 2 := by exact_mod_cast h
  have h4 : y < 2 := by
    by_contra hc
    nlinarith [sq_nonneg y, sq_nonneg (y - 2)]
  have h5 : 0 < y := by
    by_contra hc
    nlinarith [sq_nonneg y]
  obtain rfl : y = 1 := by omega
  norm_num at h3

instance : (X ^ 3 - C 2 : ℚ[X]).IsSplittingField ℚ CubicField :=
  adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance : FiniteDimensional ℚ CubicField :=
  IsSplittingField.finiteDimensional _ (X ^ 3 - C 2 : ℚ[X])

instance : IsGalois ℚ CubicField :=
  .of_separable_splitting_field (p := X ^ 3 - C 2) irreducible_cubic.separable

theorem finrank_root (i : Fin 3) : finrank ℚ ℚ⟮root i⟯ = 3 := by
  rw [adjoin.finrank (.of_finite ℚ _), ← minpoly.eq_of_irreducible_of_monic irreducible_cubic
    (by simp [root_pow]) (monic_X_pow_sub_C _ (by norm_num)), natDegree_X_pow_sub_C]

theorem omega_isPrimitiveRoot : IsPrimitiveRoot omega 3 := by
  refine IsPrimitiveRoot.of_map_of_injective (f := CubicField.val) ?_ CubicField.val.injective
  change IsPrimitiveRoot (omega : ℂ) 3
  rw [coe_omega]
  exact unity_isPrimitiveRoot

theorem finrank_omega : finrank ℚ ℚ⟮omega⟯ = 2 := by
  rw [adjoin.finrank (.of_finite ℚ _),
    ← cyclotomic_eq_minpoly_rat omega_isPrimitiveRoot (by norm_num), natDegree_cyclotomic]
  decide

theorem adjoin_roots : adjoin ℚ (Set.range root) = ⊤ := by
  apply map_injective CubicField.val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  congr 1
  ext x
  rw [mem_rootSet_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

/-- The two generators give the whole field. -/
theorem adjoin_root_omega : ℚ⟮root 0, omega⟯ = ⊤ := by
  rw [eq_top_iff, ← adjoin_roots, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, root_eq i]
  have h0 : root 0 ∈ ℚ⟮root 0, omega⟯ := subset_adjoin _ _ (Set.mem_insert _ _)
  have hw : omega ∈ ℚ⟮root 0, omega⟯ := subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  exact mul_mem (pow_mem hw _) h0

theorem exists_perm (τ : Gal(CubicField/ℚ)) (i : Fin 3) : ∃ j, τ (root i) = root j :=
  exists_root (by rw [← map_pow, root_pow, map_ofNat])

/-- The permutation of the roots by an automorphism. -/
noncomputable def permOf : Gal(CubicField/ℚ) →* Equiv.Perm (Fin 3) where
  toFun τ := .ofBijective (fun i => (exists_perm τ i).choose) <| Finite.injective_iff_bijective.1
    fun i j h => root_injective (τ.injective (by
      rw [(exists_perm τ i).choose_spec, (exists_perm τ j).choose_spec]
      exact congrArg root h))
  map_one' := by
    ext i
    exact congrArg Fin.val (root_injective (exists_perm 1 i).choose_spec.symm)
  map_mul' τ υ := by
    ext i
    refine congrArg Fin.val (root_injective ?_)
    change root (exists_perm (τ * υ) i).choose =
      root (exists_perm τ (exists_perm υ i).choose).choose
    rw [← (exists_perm (τ * υ) i).choose_spec, ← (exists_perm τ _).choose_spec,
      ← (exists_perm υ i).choose_spec]
    rfl

theorem root_permOf (τ : Gal(CubicField/ℚ)) (i : Fin 3) : root (permOf τ i) = τ (root i) :=
  (exists_perm τ i).choose_spec.symm

theorem permOf_injective : Function.Injective permOf := by
  intro τ υ h
  have h1 : (τ : CubicField →ₐ[ℚ] CubicField).comp topEquiv.toAlgHom =
      (υ : CubicField →ₐ[ℚ] CubicField).comp topEquiv.toAlgHom := by
    refine algHom_ext_of_eq_adjoin _ adjoin_roots.symm ?_
    rintro _ ⟨i, rfl⟩
    change τ (root i) = υ (root i)
    rw [← root_permOf, ← root_permOf, h]
  ext1 x
  exact DFunLike.congr_fun h1 ⟨x, mem_top⟩

theorem card_galois : Nat.card Gal(CubicField/ℚ) = 6 := by
  have h2 : 2 ∣ finrank ℚ CubicField :=
    ⟨_, by rw [← finrank_mul_finrank ℚ ℚ⟮omega⟯ CubicField, finrank_omega]⟩
  have h3 : 3 ∣ finrank ℚ CubicField :=
    ⟨_, by rw [← finrank_mul_finrank ℚ ℚ⟮root 0⟯ CubicField, finrank_root]⟩
  have hle : Nat.card Gal(CubicField/ℚ) ≤ 6 := by
    refine (Nat.card_le_card_of_injective _ permOf_injective).trans_eq ?_
    rw [Nat.card_eq_fintype_card]
    decide
  have h0 : 0 < finrank ℚ CubicField := finrank_pos
  rw [IsGalois.card_aut_eq_finrank] at hle ⊢
  omega

/-- **The Galois group of `X³ - 2` is the group of all permutations of its roots.** -/
noncomputable def galoisEquiv : Equiv.Perm (Fin 3) ≃* Gal(CubicField/ℚ) :=
  (MulEquiv.ofBijective permOf ((Nat.bijective_iff_injective_and_card _).2
    ⟨permOf_injective, by rw [card_galois, Nat.card_eq_fintype_card]; decide⟩)).symm

/-- The automorphism of a permutation permutes the roots as it does. -/
theorem galoisEquiv_root (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    galoisEquiv σ (root i) = root (σ i) := by
  rw [← root_permOf]
  exact congrArg (fun τ : Equiv.Perm (Fin 3) => root (τ i))
    ((MulEquiv.ofBijective permOf _).apply_symm_apply σ)

theorem galoisEquiv_omega (σ : Equiv.Perm (Fin 3)) :
    galoisEquiv σ omega = root (σ 1) / root (σ 0) := by
  rw [omega, map_div₀, galoisEquiv_root, galoisEquiv_root]

/-! ### The fields by their names -/

/-- Field `i` of the picture of the intermediate fields. -/
noncomputable def field (i : Fin (FinMagma.of (Equiv.Perm (Fin 3))).subgroups.length) :
    IntermediateField ℚ CubicField :=
  FinMagma.nthField galoisEquiv i

/-- A field with the generator `x` is field `i` when each permutation of subgroup `i` fixes `x` and
the degree is right. -/
theorem field_eq (i : Fin (FinMagma.of (Equiv.Perm (Fin 3))).subgroups.length) (x : CubicField)
    (hx : ∀ a : Fin (FinEnum.card (Equiv.Perm (Fin 3))),
      (FinMagma.of (Equiv.Perm (Fin 3))).subgroups[i].testBit a = true →
      galoisEquiv (nth (Equiv.Perm (Fin 3)) a) x = x)
    (hd : finrank ℚ ℚ⟮x⟯ * ((FinMagma.of (Equiv.Perm (Fin 3))).members
      (FinMagma.of (Equiv.Perm (Fin 3))).subgroups[i]).length = 6) :
    field i = ℚ⟮x⟯ := by
  have hle : ℚ⟮x⟯ ≤ field i := by
    rw [adjoin_simple_le_iff, field, FinMagma.mem_nthField]
    intro g hg
    obtain ⟨a, rfl⟩ := (nth (Equiv.Perm (Fin 3))).surjective g
    exact hx a ((FinMagma.mem_nthSubgroup i a).1 hg)
  refine (eq_of_le_of_finrank_eq' hle ?_).symm
  have h1 : finrank (field i) CubicField = ((FinMagma.of (Equiv.Perm (Fin 3))).members
      (FinMagma.of (Equiv.Perm (Fin 3))).subgroups[i]).length := by
    rw [← FinMagma.card_nthSubgroup, field, FinMagma.nthField_eq, finrank_fixedField_eq_card]
    exact Nat.card_congr ((FinMagma.nthSubgroup _ i).equivMapOfInjective _
      galoisEquiv.injective).symm.toEquiv
  have h2 := finrank_mul_finrank ℚ ℚ⟮x⟯ CubicField
  rw [← IsGalois.card_aut_eq_finrank ℚ CubicField, card_galois, ← hd] at h2
  rw [h1]
  exact Nat.eq_of_mul_eq_mul_left finrank_pos h2

/-- There are six subgroups. -/
theorem length_subgroups : (FinMagma.of (Equiv.Perm (Fin 3))).subgroups.length = 6 := by
  decide +kernel

/-- **The names are right**: field 0 is the whole field with the generators `∛2` and `ω`, the fields
1, 2 and 3 are those of `∛2`, `ω²∛2` and `ω∛2`, field 4 is that of `ω`, and field 5 is `ℚ`. -/
theorem field_names (i : Fin 6) : field (i.cast length_subgroups.symm) =
    ![ℚ⟮root 0, omega⟯, ℚ⟮root 0⟯, ℚ⟮root 2⟯, ℚ⟮root 1⟯, ℚ⟮omega⟯, ⊥] i := by
  have hroot : ∀ (i : Fin 6) (j : Fin 3),
      (∀ a : Fin (FinEnum.card (Equiv.Perm (Fin 3))),
        (FinMagma.of (Equiv.Perm (Fin 3))).subgroups[i.cast length_subgroups.symm].testBit a =
          true → nth (Equiv.Perm (Fin 3)) a j = j) →
      ((FinMagma.of (Equiv.Perm (Fin 3))).members
        (FinMagma.of (Equiv.Perm (Fin 3))).subgroups[i.cast length_subgroups.symm]).length = 2 →
      field (i.cast length_subgroups.symm) = ℚ⟮root j⟯ := fun i j h hl =>
    field_eq _ _ (fun a ha => by rw [galoisEquiv_root, h a ha]) (by rw [finrank_root, hl])
  fin_cases i
  · change field _ = ℚ⟮root 0, omega⟯
    rw [adjoin_root_omega, field, FinMagma.nthField_eq]
    have h : Nat.card (FinMagma.nthSubgroup (Equiv.Perm (Fin 3))
        ((0 : Fin 6).cast length_subgroups.symm)) = 1 := by
      rw [FinMagma.card_nthSubgroup]
      decide +kernel
    change fixedField (Subgroup.map _ (FinMagma.nthSubgroup (Equiv.Perm (Fin 3))
      ((0 : Fin 6).cast length_subgroups.symm))) = ⊤
    rw [Subgroup.card_eq_one.1 h, Subgroup.map_bot, fixedField_bot]
  · exact hroot 1 0 (by decide +kernel) (by decide +kernel)
  · exact hroot 2 2 (by decide +kernel) (by decide +kernel)
  · exact hroot 3 1 (by decide +kernel) (by decide +kernel)
  · refine field_eq _ _ (fun a ha => ?_) ?_
    · have key : ∀ a : Fin (FinEnum.card (Equiv.Perm (Fin 3))),
          (FinMagma.of (Equiv.Perm (Fin 3))).subgroups[
          (4 : Fin 6).cast length_subgroups.symm].testBit a = true →
          (nth (Equiv.Perm (Fin 3)) a 0, nth (Equiv.Perm (Fin 3)) a 1) ∈
            [((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)] := by decide +kernel
      have h0 := root_ne_zero 0
      have hw : omega ≠ 0 := omega_isPrimitiveRoot.ne_zero (by norm_num)
      have hw3 : omega ^ 3 = 1 := omega_isPrimitiveRoot.pow_eq_one
      rw [galoisEquiv_omega]
      have := key a ha
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h', div_eq_iff (root_ne_zero _)]
      · rw [root_eq 1]
        simp
      · rw [root_eq 1, root_eq 2]
        simp
        ring
      · rw [root_eq 2]
        change root 0 = omega * (omega ^ 2 * root 0)
        rw [← mul_assoc, ← pow_succ', hw3, one_mul]
    · rw [finrank_omega]
      decide +kernel
  · change field _ = ⊥
    rw [field, FinMagma.nthField_eq]
    change fixedField (Subgroup.map _ (FinMagma.nthSubgroup (Equiv.Perm (Fin 3))
      ((5 : Fin 6).cast length_subgroups.symm))) = ⊥
    rw [FinMagma.nthSubgroup_last _ (by decide +kernel), ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 galoisEquiv.surjective, IsGalois.fixedField_top]

/-- The Galois correspondence of the splitting field of `X³ - 2`.

* On the left are the subgroups of the group of the permutations of the three roots, with the covers
  and the indices.
* On the right are the intermediate fields of `CubicField` over `ℚ`, each once, with the covers and
  the degrees. Field `i` is the fixed field of subgroup `i`.
* A field is in color exactly when it is normal over `ℚ`, and two fields are in one frame exactly
  when they are conjugate and not normal.
* The names of the fields are, in this order, those of the fields `ℚ(∛2, ω)`, `ℚ(∛2)`, `ℚ(ω²∛2)`,
  `ℚ(ω∛2)`, `ℚ(ω)` and `ℚ`, where root `i` is `ω^i ∛2`.
* The drawing leaves out no index and no degree. -/
theorem galoisFigure_spec :
    galoisFigure = {
      title := "The Galois correspondence of the splitting field of X³ - 2"
      description := "On the left, the six subgroups of the symmetric group of the letters 0, 1, \
        2, with the indices at the lines. A permutation is written by the images of 0, 1 and 2, so \
        021 exchanges 1 and 2. On the right, the six fields between the rational numbers and \
        the splitting field, with the degrees at the lines: the fixed fields of the subgroups, in \
        the same order, with the field of the whole group at the bottom. Normal subgroups and \
        normal fields are in color, and a dashed frame holds a class of conjugates."
      width := 760
      elems := [rootSubgroups.draw (name := "groups"),
        cubicFields.draw (name := "fields") |>.shift (15 / 2, 0)] } ∧
    figure_pins% galoisFigure trusting Mathlib ∧
    rootSubgroups.Presents (FinMagma.nthSubgroup (Equiv.Perm (Fin 3))) Subgroup.relIndex ∧
    cubicFields.Presents (FinMagma.nthField galoisEquiv) relfinrank ∧
    (∀ i, FinMagma.nthField galoisEquiv i =
      fixedField ((FinMagma.nthSubgroup (Equiv.Perm (Fin 3)) i).map galoisEquiv)) ∧
    (∀ i : Fin (FinMagma.of (Equiv.Perm (Fin 3))).subgroups.length,
      (i : ℕ) ∈ cubicFields.marked ↔ Normal ℚ (FinMagma.nthField galoisEquiv i)) ∧
    (∀ i j : Fin (FinMagma.of (Equiv.Perm (Fin 3))).subgroups.length,
      (∃ d ∈ cubicFields.classes, (i : ℕ) ∈ d ∧ (j : ℕ) ∈ d) ↔
        ¬ Normal ℚ (FinMagma.nthField galoisEquiv i) ∧ ∃ σ : Gal(CubicField/ℚ),
          (FinMagma.nthField galoisEquiv i).map σ.toAlgHom = FinMagma.nthField galoisEquiv j) ∧
    cubicFields.names = ["\\mathbb{Q}(\\sqrt[3]{2},\\omega)", "\\mathbb{Q}(\\sqrt[3]{2})",
      "\\mathbb{Q}(\\omega^2\\sqrt[3]{2})", "\\mathbb{Q}(\\omega\\sqrt[3]{2})",
      "\\mathbb{Q}(\\omega)", "\\mathbb{Q}"] ∧
    (∀ i : Fin 6, FinMagma.nthField galoisEquiv (i.cast length_subgroups.symm) =
      ![ℚ⟮root 0, omega⟯, ℚ⟮root 0⟯, ℚ⟮root 2⟯, ℚ⟮root 1⟯, ℚ⟮omega⟯, ⊥] i) ∧
    rootSubgroups.omittedDegrees = [] ∧ cubicFields.omittedDegrees = [] ∧
    (∀ i, (root i : ℂ) = unity ^ (i : ℕ) * cubeRoot) ∧ (omega : ℂ) = unity ∧
    cubicFields.problems = [] :=
  ⟨rfl, by figure_pins, FinMagma.presents_subgroupLattice _ _ (.inl rfl),
    FinMagma.presents_fieldLattice _ _ _ (.inr length_subgroups.symm), FinMagma.nthField_eq _,
    FinMagma.mem_marked_fieldLattice _ _ _, FinMagma.mem_classes_fieldLattice _ _ _, rfl,
    field_names, by decide +kernel, by decide +kernel, fun _ => rfl, coe_omega, by decide +kernel⟩

set_option maxHeartbeats 1000000 in
-- the link checks the definitions of the numbering and of the lattice one by one
figure_links galoisFigure galoisFigure_spec trusting Mathlib

end PILeanMathlib.Examples
