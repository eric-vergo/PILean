/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import PILean.Algebra.Weights
import PILeanMathlib.CartanMatrix
import PILeanMathlib.RealValue

/-!
# Mathlib's root systems of rank 2

The root system of a Cartan matrix with two rows is drawn by `Matrix.drawRoots`, and the orbit of a
weight under its Weyl group by `Matrix.drawOrbit`:

```
CartanMatrix.G₂.drawRoots .positive
(CartanMatrix.A 2).drawOrbit 2 1
```

## From a root system of your own

`RootPairing` and its bases have no code that runs, so a picture cannot begin with them. Write the
Cartan matrix `A` of your base down and prove that it is the matrix:

```
theorem cartan_eq : b.cartanMatrix.submatrix e e = A := …
```

with an enumeration `e : Fin 2 ≃ b.support` of the base. `Rank2.range_root_of_matrix` then says that
the roots of your system are exactly the combinations of the simple roots that `A.drawRoots` draws.

## What is proved

* **The combinations.** `Rank2.draw` draws an arrow for each pair `(m, n)` of `Rank2.coeffs`. For a
  reduced crystallographic root system with a base, `m • αᵢ + n • αⱼ` is a root exactly for the
  pairs of this list (`Rank2.range_root_eq`). Thus no root is missing and none is added.
* **The vectors.** The arrows, as vectors of the real plane, are the roots of a root pairing of
  Mathlib (`Rank2.toRootPairing`), for every system that passes PILean's check `Rank2.IsRootSystem`.
  This includes BC₂, which is not reduced. And the linear map that takes the simple roots to the two
  thick arrows takes the roots of Mathlib's system onto the arrows (`Rank2.image_range_root`).
* **The Weyl group.** Mathlib has no name for fundamental weights. `Matrix.fundamentalWeight`
  defines them for the root system of a finite Cartan matrix of any rank, by the rows of the inverse
  matrix, and `Matrix.IsFiniteCartan.coroot'_fundamentalWeight` proves the property that says what
  they are. The orbit of `x • ω₁ + y • ω₂` under Mathlib's `RootPairing.weylGroup` is exactly the
  list of the dots that are drawn (`Rank2.orbit_eq`).

The theorems are about the exact data. How an arrow is drawn is the tested code of the core. The
places of the labels, the size of the tinted chamber and the lengths of the dashed lines are choices
of the drawing. The multiplicities of `Rank2.weightDiagram` are not tied to Mathlib.

## Main definitions

* `PILean.Algebra.Rank2.ofMatrix?`: the system of a Cartan matrix with two rows.
* `Matrix.drawRoots`, `Matrix.drawOrbit`: the pictures.
* `Matrix.fundamentalWeight`: the fundamental weights in the basis of the simple roots.
* `PILean.Algebra.Rank2.vec`, `PILean.Algebra.Rank2.plane`: drawn vectors as real vectors, and the
  map from the span of the simple roots to the page.
* `PILean.Algebra.Rank2.toRootPairing`: the arrows as a root pairing.

## Main results

* `PILean.Algebra.Rank2.range_root_eq`, `range_root_of_matrix`, `range_root_toRootPairing`: the
  roots are the drawn combinations, for a root pairing with a base, for one with a given Cartan
  matrix, and for the root system that Mathlib makes from the matrix.
* `PILean.Algebra.Rank2.isSome_ofMatrix?`: every finite Cartan matrix with two rows has a picture.
* `PILean.Algebra.Rank2.range_toRootPairing_root`: the arrows are the roots of
  `Rank2.toRootPairing`.
* `PILean.Algebra.Rank2.image_range_root`, `image_orbit`: the roots and the orbits on the page.
* `PILean.Algebra.Rank2.orbit_eq`, `orbit_toRootPairing`: the orbits of the Weyl group.
-/

open Matrix Module PILean.Exact PILean.Picture PILean.Picture.Vec Set

namespace PILean.Algebra.Rank2

variable {K : Type}

/-! ### The roots as combinations of the simple roots -/

/-- A property of pairs that both reflections keep holds for the members of `Rank2.close`. -/
theorem close_induction (R : Rank2 K) {Q : ℤ × ℤ → Prop}
    (h1 : ∀ r, Q r → Q (R.reflect₁ r)) (h2 : ∀ r, Q r → Q (R.reflect₂ r)) :
    ∀ (fuel : ℕ) (rs : List (ℤ × ℤ)), (∀ r ∈ rs, Q r) → ∀ r ∈ R.close fuel rs, Q r
  | 0, _, h => h
  | fuel + 1, rs, h => by
    unfold close
    simp only
    split
    · exact h
    · refine close_induction R h1 h2 fuel _ fun r hr => ?_
      rw [List.mem_append] at hr
      rcases hr with hr | hr
      · exact h r hr
      · have := List.mem_eraseDups.1 (List.mem_filter.1 hr).1
        rw [List.mem_flatMap] at this
        obtain ⟨s, hs, hr⟩ := this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact h1 _ (h s hs)
        · exact h2 _ (h s hs)

/-- The property that the list `Rank2.coeffs` is closed under the two simple reflections and under
the opposite, and has the simple roots; it can be decided. -/
def Closed (R : Rank2 K) : Prop :=
  R.doubled = false ∧ (1, 0) ∈ R.coeffs ∧ (0, 1) ∈ R.coeffs ∧
    ∀ r ∈ R.coeffs, R.reflect₁ r ∈ R.coeffs ∧ R.reflect₂ r ∈ R.coeffs ∧ (-r.1, -r.2) ∈ R.coeffs

instance (R : Rank2 K) : Decidable R.Closed :=
  haveI (r : ℤ × ℤ) : Decidable (r ∈ R.coeffs) := List.instDecidableMemOfLawfulBEq r _
  haveI := List.decidableBAll (fun r => R.reflect₁ r ∈ R.coeffs ∧ R.reflect₂ r ∈ R.coeffs ∧
    (-r.1, -r.2) ∈ R.coeffs) R.coeffs
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

section
variable {ι A M N : Type*} [CommRing A] [CharZero A] [IsDomain A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Finite ι]

/-- **The drawn roots are the roots.** Let `P` be a reduced crystallographic root pairing with a
base `{i, j}` whose Cartan numbers are those of `R`. Then the roots of `P` are the vectors
`m • αᵢ + n • αⱼ` for the pairs `(m, n)` that `Rank2.draw` draws. -/
theorem range_root_eq (R : Rank2 K) (hR : R.Closed) (P : RootPairing ι A M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (i j : ι) [DecidableEq ι]
    (hb : b.support = {i, j}) (hij : P.pairingIn ℤ i j = R.a₁₂) (hji : P.pairingIn ℤ j i = R.a₂₁) :
    range P.root = {v | ∃ r ∈ R.coeffs, v = r.1 • P.root i + r.2 • P.root j} := by
  obtain ⟨hd, h10, h01, hc⟩ := hR
  have eij : P.pairing i j = (R.a₁₂ : A) := by rw [← hij, ← P.algebraMap_pairingIn ℤ]; simp
  have eji : P.pairing j i = (R.a₂₁ : A) := by rw [← hji, ← P.algebraMap_pairingIn ℤ]; simp
  have r1 (r : ℤ × ℤ) : P.reflection i (r.1 • P.root i + r.2 • P.root j) =
      (R.reflect₁ r).1 • P.root i + (R.reflect₁ r).2 • P.root j := by
    simp only [map_add, map_zsmul, P.reflection_apply_self, P.reflection_apply_root, eji, reflect₁]
    rw [Int.cast_smul_eq_zsmul]
    module
  have r2 (r : ℤ × ℤ) : P.reflection j (r.1 • P.root i + r.2 • P.root j) =
      (R.reflect₂ r).1 • P.root i + (R.reflect₂ r).2 • P.root j := by
    simp only [map_add, map_zsmul, P.reflection_apply_self, P.reflection_apply_root, eij, reflect₂]
    rw [Int.cast_smul_eq_zsmul]
    module
  apply Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    refine b.induction_reflect k (p := fun k => P.root k ∈ _) ?_ ?_ ?_
    · rintro k ⟨r, hr, h⟩
      refine ⟨(-r.1, -r.2), (hc r hr).2.2, ?_⟩
      rw [P.root_reflectionPerm, P.reflection_apply_self, h]
      module
    · intro k hk
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨_, h10, by simp⟩
      · exact ⟨_, h01, by simp⟩
    · rintro k l ⟨r, hr, h⟩ hl
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨_, (hc r hr).1, by rw [P.root_reflectionPerm, h, r1]⟩
      · exact ⟨_, (hc r hr).2.1, by rw [P.root_reflectionPerm, h, r2]⟩
  · rintro _ ⟨r, hr, rfl⟩
    rw [coeffs, hd] at hr
    refine close_induction R (Q := fun r => r.1 • P.root i + r.2 • P.root j ∈ range P.root)
      ?_ ?_ 6 _ ?_ r (by simpa using hr)
    · rintro r ⟨k, hk⟩
      exact ⟨P.reflectionPerm i k, by rw [P.root_reflectionPerm, hk, r1]⟩
    · rintro r ⟨k, hk⟩
      exact ⟨P.reflectionPerm j k, by rw [P.root_reflectionPerm, hk, r2]⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨i, by simp⟩
      · exact ⟨j, by simp⟩
end


/-! ### The system of a Cartan matrix -/

/-- The reduced systems of rank 2, each matrix one time. In the last one the short simple root is
the first one, as in Bourbaki. -/
def systems : List (Rank2 (QSqrt 3)) := [A1A1, A2, B2, C2, G2, G2.swap]

/-- The system with the Cartan matrix `A`; `none` when `A` is not a finite Cartan matrix. -/
def ofMatrix? (A : Matrix (Fin 2) (Fin 2) ℤ) : Option (Rank2 (QSqrt 3)) :=
  systems.find? fun R => R.cartan = .ofMatrix A

/-- The six systems pass PILean's check, and their lists of roots are closed. -/
theorem isRootSystem_and_closed : ∀ R ∈ systems, R.IsRootSystem ∧ R.Closed := by decide +kernel

/-- The system of a matrix has this Cartan matrix, and it is a root system. -/
theorem ofMatrix?_spec {A : Matrix (Fin 2) (Fin 2) ℤ} {R : Rank2 (QSqrt 3)}
    (h : ofMatrix? A = some R) :
    R ∈ systems ∧ R.a₁₂ = A 0 1 ∧ R.a₂₁ = A 1 0 ∧ R.IsRootSystem ∧ R.Closed := by
  have hc : R.cartan = .ofMatrix A := by simpa using List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  refine ⟨hm, ?_, ?_, isRootSystem_and_closed R hm⟩
  · rw [← Cartan.entry_ofMatrix A 0 1, ← hc]
    rfl
  · rw [← Cartan.entry_ofMatrix A 1 0, ← hc]
    rfl

/-- **Every finite Cartan matrix with two rows has a picture.** -/
theorem isSome_ofMatrix? {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.IsFiniteCartan) :
    (ofMatrix? A).isSome := by
  have hd := hA.det_pos
  rw [det_fin_two, hA.diag, hA.diag] at hd
  have h1 := hA.offDiag_nonpos 0 1 (by decide)
  have h2 := hA.offDiag_nonpos 1 0 (by decide)
  have h0 := hA.zero_comm 0 1
  have e : A = !![2, A 0 1; A 1 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA.diag]
  generalize A 0 1 = a at *
  generalize A 1 0 = b at *
  subst e
  have ha : -3 ≤ a := by
    by_contra hlt
    have : b ≤ -1 := by omega
    nlinarith
  have hb : -3 ≤ b := by
    by_contra hlt
    have : a ≤ -1 := by omega
    nlinarith
  clear hA
  interval_cases a <;> interval_cases b <;> first | omega | decide +kernel

section
variable {ι A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The support of a base that is enumerated by `Fin 2`. -/
theorem support_eq_pair [DecidableEq ι] {P : RootPairing ι A M N} (b : P.Base)
    (e : Fin 2 ≃ b.support) : b.support = {(e 0 : ι), (e 1 : ι)} := by
  ext x
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := e.surjective ⟨x, hx⟩
    have : x = e t := by rw [ht]
    fin_cases t
    · exact Or.inl this
    · exact Or.inr this
  · rintro (rfl | rfl) <;> exact Subtype.property _

/-- **A root system of your own.** Let `P` be a reduced crystallographic root pairing with a base
`b`, enumerated by `e`, whose Cartan matrix is `B`. Then the roots of `P` are exactly the
combinations of its two simple roots that `B.drawRoots` draws. -/
theorem range_root_of_matrix [CharZero A] [IsDomain A] [Finite ι] (P : RootPairing ι A M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (e : Fin 2 ≃ b.support)
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : b.cartanMatrix.submatrix e e = B) {R : Rank2 (QSqrt 3)}
    (h : ofMatrix? B = some R) :
    range P.root = {v | ∃ r ∈ R.coeffs, v = r.1 • P.root (e 0) + r.2 • P.root (e 1)} := by
  classical
  obtain ⟨-, h1, h2, -, hc⟩ := ofMatrix?_spec h
  have m01 := congrFun (congrFun hB 0) 1
  have m10 := congrFun (congrFun hB 1) 0
  exact range_root_eq R hc P b (e 0) (e 1) (support_eq_pair b e) (m01.trans h1.symm)
    (m10.trans h2.symm)

/-- **The dual root system.** The coroots of `P` are the combinations of its two simple coroots that
the drawing for the transpose of its Cartan matrix has. -/
theorem range_coroot_of_matrix [CharZero A] [IsDomain A] [IsTorsionFree A M]
    [IsTorsionFree A N] [Finite ι] (P : RootPairing ι A M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (e : Fin 2 ≃ b.support) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : b.cartanMatrix.submatrix e e = B) {R : Rank2 (QSqrt 3)} (h : ofMatrix? Bᵀ = some R) :
    range P.coroot = {v | ∃ r ∈ R.coeffs, v = r.1 • P.coroot (e 0) + r.2 • P.coroot (e 1)} := by
  have := P.instFlipIsReduced
  refine range_root_of_matrix P.flip b.flip e ?_ h
  ext i j
  rw [transpose_apply, ← hB]
  apply FaithfulSMul.algebraMap_injective ℤ A
  exact (P.flip.algebraMap_pairingIn ℤ _ _).trans (P.algebraMap_pairingIn ℤ _ _).symm

end

/-- **The root system that Mathlib makes from a Cartan matrix** with two rows, over any field of
characteristic 0: its roots are the vectors `(m, n)` for the pairs that are drawn. -/
theorem range_root_toRootPairing {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.IsFiniteCartan)
    (k : Type*) [Field k] [CharZero k] {R : Rank2 (QSqrt 3)} (h : ofMatrix? A = some R) :
    range (hA.toRootPairing k).root = {v | ∃ r ∈ R.coeffs, v = ![(r.1 : k), (r.2 : k)]} := by
  rw [range_root_of_matrix (hA.toRootPairing k) (hA.rootPairingBase k)
    (hA.rootPairingBaseEquiv k) (hA.rootPairingBase_cartanMatrix_eq k) h]
  have key (r : ℤ × ℤ) : r.1 • (Pi.single 0 1 : Fin 2 → k) + r.2 • (Pi.single 1 1 : Fin 2 → k) =
      ![(r.1 : k), (r.2 : k)] := by
    ext t
    fin_cases t <;> simp
  rw [show (hA.toRootPairing k).root (hA.rootPairingBaseEquiv k 0) = Pi.single 0 1 from rfl,
    show (hA.toRootPairing k).root (hA.rootPairingBaseEquiv k 1) = Pi.single 1 1 from rfl]
  simp only [key]

/-! ### The arrows as vectors of the real plane -/

section Plane

open RealScalar

variable [Scalar K] [RealScalar K]

/-- A drawn vector as a vector of the real plane. -/
noncomputable def vec (p : K × K) : Fin 2 → ℝ := ![val p.1, val p.2]

/-- The arrows of the drawing as vectors of the real plane: their ends (`Rank2.map_arrows`). -/
def arrowSet (R : Rank2 K) : Set (Fin 2 → ℝ) := {v | ∃ r ∈ R.roots, vec r = v}

instance (R : Rank2 K) : Finite R.arrowSet := (R.roots.finite_toSet.image vec).to_subtype

/-- The vector of a sum. -/
theorem vec_vadd (p q : K × K) : vec (vadd p q) = vec p + vec q := by
  ext i
  fin_cases i <;> simp [vec, vadd]

/-- The vector of a difference. -/
theorem vec_vsub (p q : K × K) : vec (vsub p q) = vec p - vec q := by
  ext i
  fin_cases i <;> simp [vec, Vec.vsub]

variable [AllNormal K]

/-- The vector of a multiple. -/
theorem vec_vsmul (k : K) (p : K × K) : vec (vsmul k p) = val k • vec p := by
  ext i
  fin_cases i <;> simp [vec, vsmul]

/-- The dot product of two drawn vectors. -/
theorem val_vdot_eq (p q : K × K) : val (vdot p q) = vec p ⬝ᵥ vec q := by
  simp [vec]

/-- The test for equal drawn vectors. -/
theorem veq_iff_vec (p q : K × K) : veq p q = true ↔ vec p = vec q := by
  rw [veq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    simp [vec, h1, h2]
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩

/-- The vector of the root `m α₁ + n α₂`. -/
theorem vec_ofRoot (R : Rank2 K) (r : ℤ × ℤ) :
    vec (R.ofRoot r) = (r.1 : ℝ) • vec R.α₁ + (r.2 : ℝ) • vec R.α₂ := by
  rw [ofRoot, vec_vadd, vec_vsmul, vec_vsmul, val_ofRat, val_ofRat]
  push_cast
  rfl

omit [Scalar K] [RealScalar K] [AllNormal K] in
/-- The two simple roots are drawn. -/
theorem mem_coeffs_start (R : Rank2 K) : ∀ r ∈ [(1, 0), (0, 1)], r ∈ R.coeffs := by
  have mono : ∀ fuel (rs : List (ℤ × ℤ)), ∀ r ∈ rs, r ∈ R.close fuel rs := by
    intro fuel
    induction fuel with
    | zero => intro rs r h; exact h
    | succ f ih =>
      intro rs r h
      unfold close
      simp only
      split
      · exact h
      · exact ih _ _ (List.mem_append_left _ h)
  intro r hr
  unfold coeffs
  simp only
  split
  · exact List.mem_append_left _ (mono 6 _ r hr)
  · exact mono 6 _ r hr

omit [Scalar K] [RealScalar K] [AllNormal K] in
/-- No arrow is the zero combination. -/
theorem ne_zero_of_mem_coeffs (R : Rank2 K) : ∀ r ∈ R.coeffs, r ≠ (0, 0) := by
  have base : ∀ r ∈ R.close 6 [(1, 0), (0, 1)], r ≠ (0, 0) := by
    refine close_induction R ?_ ?_ 6 _ (by simp)
    · rintro ⟨x, y⟩ h h'
      simp only [reflect₁, Prod.mk.injEq] at h'
      obtain ⟨h1, rfl⟩ := h'
      exact h (by simp at h1 ⊢; omega)
    · rintro ⟨x, y⟩ h h'
      simp only [reflect₂, Prod.mk.injEq] at h'
      obtain ⟨rfl, h1⟩ := h'
      exact h (by simp at h1 ⊢; omega)
  intro r hr
  unfold coeffs at hr
  simp only at hr
  split at hr
  · rw [List.mem_append, List.mem_map] at hr
    rcases hr with hr | ⟨s, hs, rfl⟩
    · exact base r hr
    · have := base s (List.mem_filter.1 hs).1
      intro h
      simp only [Prod.mk.injEq] at h
      exact this (Prod.ext (by simp; omega) (by simp; omega))
  · exact base r hr

variable {R : Rank2 K}

/-- The two simple roots are independent. -/
theorem det_ne_zero (h : R.IsRootSystem) :
    vec R.α₁ 0 * vec R.α₂ 1 - vec R.α₁ 1 * vec R.α₂ 0 ≠ 0 := by
  have := h.1
  have h2 : ¬ Scalar.isZero (vcross R.α₁ R.α₂) = true := by simpa using this
  simpa [vec] using h2

/-- No arrow is zero. -/
theorem arrow_ne_zero (h : R.IsRootSystem) {v} (hv : v ∈ R.arrowSet) : v ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  rw [vec_ofRoot]
  intro h0
  have d := det_ne_zero h
  have e0 := congrFun h0 0
  have e1 := congrFun h0 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
  have a : (r.1 : ℝ) * (vec R.α₁ 0 * vec R.α₂ 1 - vec R.α₁ 1 * vec R.α₂ 0) = 0 := by
    linear_combination vec R.α₂ 1 * e0 - vec R.α₂ 0 * e1
  have b : (r.2 : ℝ) * (vec R.α₁ 0 * vec R.α₂ 1 - vec R.α₁ 1 * vec R.α₂ 0) = 0 := by
    linear_combination vec R.α₁ 0 * e1 - vec R.α₁ 1 * e0
  have a' := (mul_eq_zero.1 a).resolve_right d
  have b' := (mul_eq_zero.1 b).resolve_right d
  exact R.ne_zero_of_mem_coeffs r hr (Prod.ext (by exact_mod_cast a') (by exact_mod_cast b'))

/-- A vector that is not zero has a square that is not zero. -/
theorem dot_self_ne_zero {v : Fin 2 → ℝ} (h : v ≠ 0) : v ⬝ᵥ v ≠ 0 :=
  fun h' => h (dotProduct_self_eq_zero.1 h')

/-- The integer of the axiom, and the reflected root. -/
theorem exists_int (h : R.IsRootSystem) {r s} (hr : r ∈ R.arrowSet) (hs : s ∈ R.arrowSet) :
    ∃ k : ℤ, 2 * (s ⬝ᵥ r) = k * (r ⬝ᵥ r) ∧ s - (k : ℝ) • r ∈ R.arrowSet := by
  obtain ⟨p, hp, rfl⟩ := hr
  obtain ⟨q, hq, rfl⟩ := hs
  obtain ⟨k, -, h1, h2⟩ := h.2.2.1 p hp q hq
  refine ⟨k, ?_, ?_⟩
  · rw [keq_iff, val_mul, val_mul, val_vdot_eq, val_vdot_eq, val_ofRat, val_ofRat] at h1
    exact_mod_cast h1
  · obtain ⟨t, ht, h3⟩ := List.any_eq_true.1 h2
    refine ⟨t, ht, ?_⟩
    rw [veq_iff_vec, vec_vsub, vec_vsmul, val_ofRat] at h3
    rw [← h3]; push_cast; rfl

/-- The coroot of a vector for the dot product. -/
noncomputable def co (v : Fin 2 → ℝ) : Fin 2 → ℝ := (2 / (v ⬝ᵥ v)) • v

/-- Two vectors with the same coroot are equal. -/
theorem co_injOn {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h : co v = co w) : v = w := by
  have dv := dot_self_ne_zero hv
  have dw := dot_self_ne_zero hw
  have key {u : Fin 2 → ℝ} (hu : u ⬝ᵥ u ≠ 0) : (2 / (co u ⬝ᵥ co u)) • co u = u := by
    unfold co
    rw [smul_dotProduct, dotProduct_smul, smul_smul]
    simp only [smul_eq_mul]
    rw [show 2 / (2 / (u ⬝ᵥ u) * (2 / (u ⬝ᵥ u) * (u ⬝ᵥ u))) * (2 / (u ⬝ᵥ u)) = 1 by
      field_simp, one_smul]
  rw [← key dv, h, key dw]

/-- The dot product as a perfect pairing. -/
noncomputable def dotPairing : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (dotProductEquiv ℝ (Fin 2)).toLinearMap

noncomputable instance : dotPairing.IsPerfPair := LinearEquiv.instIsPerfPair _

/-- The value of the pairing. -/
@[simp] theorem dotPairing_apply (v w) : dotPairing v w = v ⬝ᵥ w := rfl

/-- The arrows span the plane. -/
theorem span_arrowSet (h : R.IsRootSystem) : Submodule.span ℝ (R.arrowSet) = ⊤ := by
  have d := det_ne_zero h
  have m1 : vec R.α₁ ∈ R.arrowSet :=
    ⟨_, List.mem_map.2 ⟨(1, 0), R.mem_coeffs_start _ (by simp), rfl⟩, by rw [vec_ofRoot]; simp⟩
  have m2 : vec R.α₂ ∈ R.arrowSet :=
    ⟨_, List.mem_map.2 ⟨(0, 1), R.mem_coeffs_start _ (by simp), rfl⟩, by rw [vec_ofRoot]; simp⟩
  rw [eq_top_iff]
  rintro v -
  set a := vec R.α₁
  set b := vec R.α₂
  have : v = ((v 0 * b 1 - v 1 * b 0) / (a 0 * b 1 - a 1 * b 0)) • a +
      ((a 0 * v 1 - a 1 * v 0) / (a 0 * b 1 - a 1 * b 0)) • b := by
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d] <;> ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span m1))
    (Submodule.smul_mem _ _ (Submodule.subset_span m2))

/-- The product with a coroot. -/
theorem dot_co (r s : Fin 2 → ℝ) {k : ℝ} (hr : r ≠ 0) (h : 2 * (s ⬝ᵥ r) = k * (r ⬝ᵥ r)) :
    s ⬝ᵥ co r = k := by
  have := dot_self_ne_zero hr
  rw [co, dotProduct_smul, smul_eq_mul]
  field_simp
  linarith

/-- **The drawn arrows are the roots of a root pairing of Mathlib**, for every system that passes
the check `IsRootSystem`; BC₂ too. -/
noncomputable def toRootPairing (h : R.IsRootSystem) :
    RootPairing (R.arrowSet) ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  .mk'' dotPairing (.subtype _)
    ⟨fun v => co v, fun v w e =>
      Subtype.ext (co_injOn (arrow_ne_zero h v.2) (arrow_ne_zero h w.2) e)⟩
    (fun v => by
      change (v : Fin 2 → ℝ) ⬝ᵥ co v = 2
      exact dot_co _ _ (arrow_ne_zero h v.2) rfl)
    (by
      rintro v _ ⟨w, rfl⟩
      obtain ⟨k, h1, h2⟩ := exists_int h v.2 w.2
      refine ⟨⟨_, h2⟩, ?_⟩
      have := dot_co _ _ (arrow_ne_zero h v.2) h1
      change (w : Fin 2 → ℝ) - (k : ℝ) • (v : Fin 2 → ℝ) =
        (w : Fin 2 → ℝ) - ((w : Fin 2 → ℝ) ⬝ᵥ co v) • (v : Fin 2 → ℝ)
      rw [this])
    (by simpa using span_arrowSet h)

/-- A root is its arrow. -/
@[simp] theorem toRootPairing_root (h : R.IsRootSystem) (v : R.arrowSet) :
    (toRootPairing h).root v = v := rfl

/-- **The arrows are the roots of a root pairing of Mathlib.** -/
theorem range_toRootPairing_root (h : R.IsRootSystem) :
    range (toRootPairing h).root = R.arrowSet := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact w.2
  · intro h'
    exact ⟨⟨v, h'⟩, rfl⟩

/-- The product of a root and a coroot is a whole number. -/
theorem toRootPairing_int (h : R.IsRootSystem) (v w : R.arrowSet) :
    ∃ z : ℤ, (z : ℝ) = (v : Fin 2 → ℝ) ⬝ᵥ co w := by
  obtain ⟨k, h1, -⟩ := exists_int h w.2 v.2
  exact ⟨k, (dot_co _ _ (arrow_ne_zero h w.2) h1).symm⟩

instance (h : R.IsRootSystem) : (toRootPairing h).IsCrystallographic :=
  ⟨fun v w => toRootPairing_int h v w⟩

instance (h : R.IsRootSystem) : (toRootPairing h).IsRootSystem :=
  RootPairing.isRootSystem_mk'' fun v w => toRootPairing_int h v w

/-- The linear map to the page: the simple roots of the matrix go to the two thick arrows. -/
noncomputable def plane (R : Rank2 K) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Fintype.linearCombination ℝ ![vec R.α₁, vec R.α₂]

omit [AllNormal K] in
/-- The value of the map to the page. -/
@[simp] theorem plane_apply (R : Rank2 K) (x : Fin 2 → ℝ) :
    R.plane x = x 0 • vec R.α₁ + x 1 • vec R.α₂ := by
  simp [plane, Fintype.linearCombination_apply]

/-- **The roots on the page.** Let `P` be a real reduced crystallographic root pairing with a base
`{i, j}` whose Cartan numbers are those of `R`. A linear map that takes the two simple roots to the
thick arrows takes the roots of `P` onto the arrows. -/
theorem image_range_root {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [Finite ι] [DecidableEq ι] (R : Rank2 K) (hR : R.Closed) (P : RootPairing ι ℝ M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (i j : ι) (hb : b.support = {i, j})
    (hij : P.pairingIn ℤ i j = R.a₁₂) (hji : P.pairingIn ℤ j i = R.a₂₁)
    (f : M →ₗ[ℝ] (Fin 2 → ℝ)) (hi : f (P.root i) = vec R.α₁) (hj : f (P.root j) = vec R.α₂) :
    f '' range P.root = R.arrowSet := by
  rw [range_root_eq R hR P b i j hb hij hji]
  have key (r : ℤ × ℤ) : f (r.1 • P.root i + r.2 • P.root j) = vec (R.ofRoot r) := by
    rw [vec_ofRoot, map_add, map_zsmul, map_zsmul, hi, hj, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul]
  ext v
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, (key r).symm⟩
  · rintro ⟨_, h, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    exact ⟨_, ⟨r, hr, rfl⟩, key r⟩

end Plane

/-- The arrows of `A.drawRoots` are the roots of the real root system that Mathlib makes from `A`,
on the page. -/
theorem image_range_root_toRootPairing {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.IsFiniteCartan)
    {R : Rank2 (QSqrt 3)} (h : ofMatrix? A = some R) :
    R.plane '' range (hA.toRootPairing ℝ).root = R.arrowSet := by
  rw [range_root_toRootPairing hA ℝ h]
  ext v
  simp only [arrowSet, roots, mem_image, mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, by simp [vec_ofRoot]⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, by simp [vec_ofRoot]⟩

/-! ### The orbits of the Weyl group -/

/-- The word of reflections is linear in the weight. -/
theorem word_eq (R : Rank2 K) (x y : ℤ) : ∀ n first, R.word n first (x, y) =
    (x * (R.word n first (1, 0)).1 + y * (R.word n first (0, 1)).1,
      x * (R.word n first (1, 0)).2 + y * (R.word n first (0, 1)).2)
  | 0, _ => by simp [word]
  | n + 1, first => by
    simp only [word]
    rw [word_eq R x y n]
    cases first <;> simp only [Bool.false_eq_true, ite_true, ite_false, weylStep₁, weylStep₂,
      Prod.mk.injEq] <;> constructor <;> ring

/-- The property that the alternating words of `Rank2.orbit` are closed under the two simple
reflections: it is decided on the two fundamental weights. -/
def WordsClosed (R : Rank2 K) : Prop :=
  0 < R.order ∧ ∀ n ∈ List.range R.order,
    (∃ m ∈ List.range R.order, ∀ w ∈ [((1 : ℤ), (0 : ℤ)), (0, 1)],
      R.weylStep₁ (R.word n true w) = R.word m true w) ∧
    ∃ m ∈ List.range R.order, ∀ w ∈ [((1 : ℤ), (0 : ℤ)), (0, 1)],
      R.weylStep₂ (R.word n true w) = R.word m true w

instance (R : Rank2 K) : Decidable R.WordsClosed := inferInstanceAs (Decidable (_ ∧ _))

/-- The words of the six systems are closed. -/
theorem wordsClosed : ∀ R ∈ systems, R.WordsClosed := by decide +kernel

/-- The orbit that is drawn has its weight and is closed under the two simple reflections. -/
theorem orbit_closed {R : Rank2 K} (h : R.WordsClosed) (w : ℤ × ℤ) :
    w ∈ R.orbit w ∧ ∀ v ∈ R.orbit w, R.weylStep₁ v ∈ R.orbit w ∧ R.weylStep₂ v ∈ R.orbit w := by
  obtain ⟨x, y⟩ := w
  simp only [orbit, List.mem_eraseDups, List.mem_map]
  refine ⟨⟨0, List.mem_range.2 h.1, rfl⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨⟨m, hm, e⟩, m', hm', e'⟩ := h.2 n hn
  have a := e (1, 0) (by simp)
  have b := e (0, 1) (by simp)
  have a' := e' (1, 0) (by simp)
  have b' := e' (0, 1) (by simp)
  refine ⟨⟨m, hm, ?_⟩, m', hm', ?_⟩
  · rw [word_eq R x y m, word_eq R x y n, ← a, ← b]
    simp only [weylStep₁, Prod.mk.injEq]
    constructor <;> ring
  · rw [word_eq R x y m', word_eq R x y n, ← a', ← b']
    simp only [weylStep₂, Prod.mk.injEq]
    constructor <;> ring

section
variable {ι A M N : Type*} [CommRing A] [CharZero A] [IsDomain A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Finite ι]

/-- **The orbits are the orbits of the Weyl group.** Let `P` be a reduced crystallographic root
system with a base `{i, j}` whose Cartan numbers are those of `R`, and let `ω₁` and `ω₂` be its
fundamental weights: the two simple coroots have the values 1 and 0 on `ω₁`, and 0 and 1 on `ω₂`.
Then the orbit of `x • ω₁ + y • ω₂` under Mathlib's `RootPairing.weylGroup` is the list
`Rank2.orbit` that `Rank2.orbitDiagram` draws. -/
theorem orbit_eq [DecidableEq ι] (R : Rank2 K) (hR : R.WordsClosed) (P : RootPairing ι A M N)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (i j : ι)
    (hb : b.support = {i, j}) (hij : P.pairingIn ℤ i j = R.a₁₂) (hji : P.pairingIn ℤ j i = R.a₂₁)
    (ω₁ ω₂ : M) (h11 : P.coroot' i ω₁ = 1) (h12 : P.coroot' j ω₁ = 0)
    (h21 : P.coroot' i ω₂ = 0) (h22 : P.coroot' j ω₂ = 1) (w : ℤ × ℤ) :
    MulAction.orbit P.weylGroup (w.1 • ω₁ + w.2 • ω₂) =
      {v | ∃ u ∈ R.orbit w, v = u.1 • ω₁ + u.2 • ω₂} := by
  have hw := orbit_closed hR w
  -- a vector on which the simple coroots are zero is zero
  have ext {x y : M} (h1 : P.coroot' i x = P.coroot' i y) (h2 : P.coroot' j x = P.coroot' j y) :
      x = y := by
    have hs : Submodule.span A (P.coroot '' b.support) = ⊤ := by
      rw [b.span_coroot_support]
      exact RootPairing.IsRootSystem.span_coroot_eq_top
    refine (LinearMap.IsPerfPair.bijective_left (p := P.toLinearMap)).injective ?_
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [hb, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h1, h2]
  have eij : P.pairing i j = (R.a₁₂ : A) := by
    rw [← hij, ← P.algebraMap_pairingIn ℤ]
    simp
  have eji : P.pairing j i = (R.a₂₁ : A) := by
    rw [← hji, ← P.algebraMap_pairingIn ℤ]
    simp
  have hi : P.root i = (2 : ℤ) • ω₁ + R.a₁₂ • ω₂ := by
    apply ext <;> simp only [map_add, map_zsmul, h11, h12, h21, h22,
      RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same, eij] <;> simp
  have hj : P.root j = R.a₂₁ • ω₁ + (2 : ℤ) • ω₂ := by
    apply ext <;> simp only [map_add, map_zsmul, h11, h12, h21, h22,
      RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same, eji] <;> simp
  have r1 (r : ℤ × ℤ) : P.reflection i (r.1 • ω₁ + r.2 • ω₂) =
      (R.weylStep₁ r).1 • ω₁ + (R.weylStep₁ r).2 • ω₂ := by
    rw [P.reflection_apply, map_add, map_zsmul, map_zsmul, h11, h21, hi]
    simp only [zsmul_eq_mul, mul_one, mul_zero, add_zero, weylStep₁, Int.cast_smul_eq_zsmul]
    module
  have r2 (r : ℤ × ℤ) : P.reflection j (r.1 • ω₁ + r.2 • ω₂) =
      (R.weylStep₂ r).1 • ω₁ + (R.weylStep₂ r).2 • ω₂ := by
    rw [P.reflection_apply, map_add, map_zsmul, map_zsmul, h12, h22, hj]
    simp only [zsmul_eq_mul, mul_one, mul_zero, zero_add, weylStep₂, Int.cast_smul_eq_zsmul]
    module
  have act (k : ι) (m : M) :
      RootPairing.weylGroup.ofIdx P k • m = P.reflection k m := rfl
  apply Subset.antisymm
  · set T : Set M := {v | ∃ u ∈ R.orbit w, v = u.1 • ω₁ + u.2 • ω₂} with hT
    have simple (k : ι) (hk : k ∈ b.support) : ∀ v ∈ T, P.reflection k v ∈ T := by
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hk
      rintro _ ⟨u, hu, rfl⟩
      rcases hk with rfl | rfl
      · exact ⟨_, (hw.2 u hu).1, r1 u⟩
      · exact ⟨_, (hw.2 u hu).2, r2 u⟩
    have conj (k l : ι) (hl : ∀ v ∈ T, P.reflection l v ∈ T) (hk : ∀ v ∈ T, P.reflection k v ∈ T) :
        ∀ v ∈ T, P.reflection (P.reflectionPerm k l) v ∈ T := by
      intro v hv
      rw [P.reflection_reflectionPerm]
      exact hk _ (hl _ (hk _ hv))
    have all (k : ι) : ∀ v ∈ T, P.reflection k v ∈ T :=
      b.induction_reflect k (fun k hk => conj k k hk hk) simple fun k l hk hl =>
        conj l k hk (simple l hl)
    have grp (g : RootPairing.Aut P) (hg : g ∈ P.weylGroup) :
        ∀ v ∈ T, (⟨g, hg⟩ : P.weylGroup) • v ∈ T := by
      induction hg using RootPairing.weylGroup.induction with
      | mem k => exact all k
      | one => intro v hv; simpa using hv
      | mul x y hx hy h1 h2 =>
        intro v hv
        have := h1 _ (h2 v hv)
        rwa [← mul_smul] at this
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    exact grp g hg _ ⟨w, hw.1, rfl⟩
  · have step (n : ℕ) : ∀ first, ((R.word n first w).1 • ω₁ + (R.word n first w).2 • ω₂) ∈
        MulAction.orbit P.weylGroup (w.1 • ω₁ + w.2 • ω₂) := by
      induction n with
      | zero => intro first; exact MulAction.mem_orbit_self _
      | succ n ih =>
        intro first
        obtain ⟨g, hg⟩ := ih (!first)
        cases first
        · exact ⟨RootPairing.weylGroup.ofIdx P j * g, by
            change (RootPairing.weylGroup.ofIdx P j * g) • _ = _
            change g • _ = _ at hg
            rw [mul_smul, hg, act, r2]; rfl⟩
        · exact ⟨RootPairing.weylGroup.ofIdx P i * g, by
            change (RootPairing.weylGroup.ofIdx P i * g) • _ = _
            change g • _ = _ at hg
            rw [mul_smul, hg, act, r1]; rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [orbit, List.mem_eraseDups, List.mem_map] at hu
    obtain ⟨n, -, rfl⟩ := hu
    exact step n true
end


/-! ### Fundamental weights -/

end PILean.Algebra.Rank2

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The fundamental weight number `j` of the root system of a finite Cartan matrix, in the basis of
the simple roots: the row number `j` of the inverse matrix. -/
noncomputable def fundamentalWeight (A : Matrix n n ℤ) (k : Type*) [Field k] (j : n) : n → k :=
  fun i => (A.map (Int.cast : ℤ → k))⁻¹ j i

/-- The product of a vector and a simple coroot of the root system of a finite Cartan matrix. -/
theorem IsFiniteCartan.coroot'_baseEquiv {A : Matrix n n ℤ} (hA : A.IsFiniteCartan) (k : Type*)
    [Field k] [CharZero k] (i : n) (x : n → k) :
    (hA.toRootPairing k).coroot' (hA.rootPairingBaseEquiv k i) x =
      (x ᵥ* A.map (Int.cast : ℤ → k)) i := by
  change ((A.map (Int.cast : ℤ → k)) *ᵥ (Pi.single i 1)) ⬝ᵥ x = _
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_single_one]

/-- **The fundamental weights are the dual basis of the simple coroots.** This is the property that
says what fundamental weights are. -/
theorem IsFiniteCartan.coroot'_fundamentalWeight {A : Matrix n n ℤ} (hA : A.IsFiniteCartan)
    (k : Type*) [Field k] [CharZero k] (i j : n) :
    (hA.toRootPairing k).coroot' (hA.rootPairingBaseEquiv k i) (A.fundamentalWeight k j) =
      if j = i then 1 else 0 := by
  have hu : IsUnit (A.map (Int.cast : ℤ → k)).det :=
    (isUnit_iff_isUnit_det _).1 (hA.isUnit_map k)
  rw [hA.coroot'_baseEquiv]
  exact (congrFun (congrFun (nonsing_inv_mul (A.map (Int.cast : ℤ → k)) hu) j) i).trans
    Matrix.one_apply

end Matrix

open Matrix PILean.Exact PILean.Picture PILean.Picture.Vec RealScalar Set

namespace PILean.Algebra.Rank2

variable {K : Type} {A : Matrix (Fin 2) (Fin 2) ℤ}

/-- **The orbits of the root system that Mathlib makes from a Cartan matrix** with two rows: the
orbit of `x • ω₁ + y • ω₂` under the Weyl group is the list that is drawn. -/
theorem orbit_toRootPairing (hA : A.IsFiniteCartan) (k : Type*) [Field k] [CharZero k]
    {R : Rank2 (QSqrt 3)} (h : ofMatrix? A = some R) (w : ℤ × ℤ) :
    MulAction.orbit (hA.toRootPairing k).weylGroup
        (w.1 • A.fundamentalWeight k 0 + w.2 • A.fundamentalWeight k 1) =
      {v | ∃ u ∈ R.orbit w,
        v = u.1 • A.fundamentalWeight k 0 + u.2 • A.fundamentalWeight k 1} := by
  classical
  obtain ⟨hm, h1, h2, -, -⟩ := ofMatrix?_spec h
  have hB := hA.rootPairingBase_cartanMatrix_eq k
  have m01 := congrFun (congrFun hB 0) 1
  have m10 := congrFun (congrFun hB 1) 0
  exact orbit_eq R (wordsClosed R hm) _ (hA.rootPairingBase k) (hA.rootPairingBaseEquiv k 0)
    (hA.rootPairingBaseEquiv k 1) (support_eq_pair _ _) (m01.trans h1.symm) (m10.trans h2.symm) _ _
    (by simp [hA.coroot'_fundamentalWeight]) (by simp [hA.coroot'_fundamentalWeight])
    (by simp [hA.coroot'_fundamentalWeight]) (by simp [hA.coroot'_fundamentalWeight]) w

/-- The dots of the drawing of an orbit, as vectors of the real plane. -/
def orbitSet [Scalar K] [RealScalar K] (R : Rank2 K) (w : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {v | ∃ p ∈ R.orbitPoints w, vec p = v}

section
variable [Scalar K] [RealScalar K] [AllNormal K]

/-- The vector of the weight `x ω₁ + y ω₂`. -/
theorem vec_ofWeight (R : Rank2 K) (w : ℚ × ℚ) :
    vec (R.ofWeight w) = (w.1 : ℝ) • vec R.fundamental.1 + (w.2 : ℝ) • vec R.fundamental.2 := by
  rw [ofWeight, vec_vadd, vec_vsmul, vec_vsmul, val_ofRat, val_ofRat]

/-- The fundamental weights of the matrix go to the fundamental weights of the picture. -/
theorem plane_fundamentalWeight (hA : A.IsFiniteCartan) (R : Rank2 K) (h1 : R.a₁₂ = A 0 1)
    (h2 : R.a₂₁ = A 1 0) :
    R.plane (A.fundamentalWeight ℝ 0) = vec R.fundamental.1 ∧
      R.plane (A.fundamentalWeight ℝ 1) = vec R.fundamental.2 := by
  have hd : A.det = R.det := by
    rw [det_fin_two, hA.diag, hA.diag, det, h1, h2]
    ring
  have hd' : (A.map (Int.cast : ℤ → ℝ)).det = (R.det : ℝ) := by
    rw [← hd]
    exact (Int.cast_det A).symm
  have key (j : Fin 2) : A.fundamentalWeight ℝ j =
      fun i => (R.det : ℝ)⁻¹ * adjugate (A.map (Int.cast : ℤ → ℝ)) j i := by
    ext i
    simp only [fundamentalWeight, inv_def, hd', Ring.inverse_eq_inv']
    rfl
  simp only [plane_apply, key, adjugate_fin_two, fundamental, vec_vadd, vec_vsmul, val_ofRat]
  simp [hA.diag, h1, h2, div_eq_inv_mul]

end

/-- **The dots on the page.** The dots of `A.drawOrbit x y` are the orbit of `x • ω₁ + y • ω₂` under
the Weyl group of the real root system that Mathlib makes from `A`, on the page. -/
theorem image_orbit (hA : A.IsFiniteCartan) {R : Rank2 (QSqrt 3)} (h : ofMatrix? A = some R)
    (w : ℤ × ℤ) :
    R.plane '' MulAction.orbit (hA.toRootPairing ℝ).weylGroup
        (w.1 • A.fundamentalWeight ℝ 0 + w.2 • A.fundamentalWeight ℝ 1) = R.orbitSet w := by
  obtain ⟨-, h1, h2, -, -⟩ := ofMatrix?_spec h
  obtain ⟨p1, p2⟩ := plane_fundamentalWeight hA R h1 h2
  have key (u : ℤ × ℤ) : R.plane (u.1 • A.fundamentalWeight ℝ 0 + u.2 • A.fundamentalWeight ℝ 1) =
      vec (R.ofWeight ((u.1 : ℚ), (u.2 : ℚ))) := by
    rw [vec_ofWeight, map_add, map_zsmul, map_zsmul, p1, p2, Rat.cast_intCast, Rat.cast_intCast,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  rw [orbit_toRootPairing hA ℝ h]
  ext v
  simp only [orbitSet, orbitPoints, mem_image, mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (key u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, key u⟩

end PILean.Algebra.Rank2

/-! ### The pictures -/

namespace Matrix

open PILean.Algebra

/-- The root system of a Cartan matrix with two rows, as an element of a picture
(`PILean.Algebra.Rank2.draw`): an arrow to each root, the two simple roots thick, the lines of the
reflections and the dominant chamber. For a matrix that is not a finite Cartan matrix the picture
has a problem.

* `labels` says which roots have a label, and `names` are the names of the two simple roots.
* `chamber` and `walls` are true for the tinted dominant chamber and for the lines.
* `weights` adds the fundamental weights. -/
def drawRoots (A : Matrix (Fin 2) (Fin 2) ℤ) (labels : Rank2.RootLabels := .simple)
    (chamber walls : Bool := true) (weights : Bool := false)
    (names : String × String := ("\\alpha_1", "\\alpha_2")) : Elem (QSqrt 3) :=
  match Rank2.ofMatrix? A with
  | some R => R.draw labels chamber walls weights names
  | none => refusal "the root system of a matrix that is not a finite Cartan matrix"

/-- The orbit of the weight `x • ω₁ + y • ω₂` under the Weyl group of a Cartan matrix with two rows,
as an element of a picture (`PILean.Algebra.Rank2.orbitDiagram`): a dot at each weight of the orbit,
and their hull. For a matrix that is not a finite Cartan matrix the picture has a problem.

* `walls` and `chamber` are true for the lines of the reflections and for the dominant chamber.
* `name` is the label of the weight `x • ω₁ + y • ω₂`, a formula. -/
def drawOrbit (A : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℕ) (walls chamber : Bool := true)
    (name : String := "") : Elem (QSqrt 3) :=
  match Rank2.ofMatrix? A with
  | some R => R.orbitDiagram x y walls chamber name
  | none => refusal "the orbit of a weight for a matrix that is not a finite Cartan matrix"

/-- The picture of the roots is the drawing of the system of the matrix. -/
theorem drawRoots_eq {A : Matrix (Fin 2) (Fin 2) ℤ} {R : Rank2 (QSqrt 3)}
    (h : Rank2.ofMatrix? A = some R) (labels : Rank2.RootLabels) (chamber walls weights : Bool)
    (names : String × String) :
    A.drawRoots labels chamber walls weights names = R.draw labels chamber walls weights names := by
  rw [drawRoots, h]

/-- The picture of the orbit is the drawing for the system of the matrix. -/
theorem drawOrbit_eq {A : Matrix (Fin 2) (Fin 2) ℤ} {R : Rank2 (QSqrt 3)}
    (h : Rank2.ofMatrix? A = some R) (x y : ℕ) (walls chamber : Bool) (name : String) :
    A.drawOrbit x y walls chamber name = R.orbitDiagram x y walls chamber name := by
  rw [drawOrbit, h]

end Matrix
