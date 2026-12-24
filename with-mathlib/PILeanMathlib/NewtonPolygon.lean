/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Algebra.Basic
import PILeanMathlib.ConvexHull

/-!
# Newton polygons and Newton polytopes of polynomials of Mathlib

Mathlib has polynomials and the `p`-adic valuation, and no Newton polygon. So the two sets here are
our definitions, in terms of Mathlib:

* `newtonRegion p P`, for `P : ℚ[X]`: the convex hull of the points `(i, y)` of the real plane on
  or above the point `(i, v)`, where `v` is the valuation at `p` of the coefficient of `Xⁱ`, for
  each `i` in the support. The Newton polygon is the lower border of this set.
* the Newton polytope of `P : MvPolynomial (Fin 2) ℚ`: the convex hull of the exponents in the
  support.

A polynomial of Mathlib is not data that a program can read. A `CoeffList P` is the list of the
coefficients with a proof that `P` has them, and it draws the polygon:

```
noncomputable def P : ℚ[X] := X ^ 2 + 2 * X + 2

def coeffs : CoeffList P := ⟨[2, 2, 1], by poly_list P⟩

def picture : Picture ℚ where
  elems := [coeffs.drawNewtonPolygon 2]
```

In the same way a `TermList P` is the list of the terms of a polynomial in two variables. The
picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole library.

That the sides of the polygon give the valuations of the roots is a theorem of the theory, and it is
not proved here.

## Main definitions

* `ofCoeffs`, `CoeffList`, `CoeffList.drawNewtonPolygon`: polynomials in one variable.
* `newtonRegion`: the set whose lower border is the Newton polygon.
* `polyline`, `above`: the points on a chain of segments, and the points on or above it.
* `ofTerms`, `TermList`, `TermList.drawNewtonPolytope`: polynomials in two variables.
* `poly_list`: the tactic that proves that a list has the coefficients or the terms of a polynomial.

## Main results

* `isPrime_iff_prime`, `multiplicity_eq`, `valuation_eq`: the valuation of the picture is Mathlib's
  `padicValRat`.
* `CoeffList.mem_newtonPoints`: the points drawn.
* `IsLowerHull.above_eq`: a certified lower hull is the lower border of the convex hull of the
  points above the given ones.
* `CoeffList.above_newtonPolygon`: the polygon drawn is the lower border of `newtonRegion p P`.
* `TermList.region_newtonPolytope`: the polytope drawn is the hull of the support.
* `CoeffList.drawNewtonPolygon_spec`, `TermList.drawNewtonPolytope_spec`: the elements drawn, with
  what they show.
-/

namespace PILean.CompGeom

open PILean.Picture Polynomial

/-! ### Valuations -/

/-- `isPrime` is Mathlib's `Nat.Prime`. -/
theorem isPrime_iff_prime {n : ℕ} : isPrime n = true ↔ n.Prime := by
  rw [isPrime_iff, Nat.prime_def]

/-- `multiplicity` of a picture is Mathlib's. -/
theorem multiplicity_eq {p n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0) :
    multiplicity p n = _root_.multiplicity p n := by
  obtain ⟨h1, h2⟩ := multiplicity_spec hp.1.two_le hn
  refine le_antisymm ((multiplicity_dvd_iff_le hn).1 h1) ?_
  by_contra h
  exact h2 ((multiplicity_dvd_iff_le hn).2 (by omega))

/-- `valuation` of a picture is Mathlib's `padicValRat`. -/
theorem valuation_eq {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    valuation p q = padicValRat p q := by
  rw [valuation, multiplicity_eq (by simpa using hq), multiplicity_eq q.den_nz]
  rfl

/-! ### The points on or above a chain of segments -/

/-- The points of the real plane on a chain of segments with the corners `vs`. -/
def polyline (vs : List Pt) : Set (ℝ × ℝ) :=
  {x | (∃ v ∈ vs, x = toReal v) ∨ ∃ e ∈ steps vs, x ∈ segment ℝ (toReal e.1) (toReal e.2)}

/-- The points of the real plane on or above a set. -/
def above (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {x | ∃ y ≤ x.2, (x.1, y) ∈ S}

private theorem steps_mem {vs : List Pt} {e : Pt × Pt} (h : e ∈ steps vs) :
    e.1 ∈ vs ∧ e.2 ∈ vs := by
  induction vs with
  | nil => simp [steps] at h
  | cons v vs ih =>
    cases vs with
    | nil => simp [steps] at h
    | cons w ws =>
      rw [steps, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- A number between the ends of a chain is over one of its sides. -/
private theorem exists_step {x : ℝ} : ∀ {v w : Pt} {ws : List Pt}, (v.1 : ℝ) ≤ x →
    (∀ u ∈ (v :: w :: ws).getLast?, x ≤ u.1) →
    ∃ e ∈ steps (v :: w :: ws), (e.1.1 : ℝ) ≤ x ∧ x ≤ e.2.1
  | v, w, [], h, hl => ⟨(v, w), by simp [steps], h, hl w (by simp)⟩
  | v, w, u :: us, h, hl => by
    by_cases hw : x ≤ w.1
    · exact ⟨(v, w), by simp [steps], h, hw⟩
    · obtain ⟨e, he, h'⟩ := exists_step (v := w) (w := u) (ws := us) (not_le.1 hw).le
        (by simpa using hl)
      exact ⟨e, by rw [steps]; exact List.mem_cons_of_mem _ he, h'⟩

private theorem above_convexHull {S : Set (ℝ × ℝ)} :
    above (convexHull ℝ (above S)) ⊆ convexHull ℝ (above S) := by
  rintro x ⟨y, hy, hx⟩
  have key : convexHull ℝ (above S) ⊆
      {z | z + ((0 : ℝ), x.2 - y) ∈ convexHull ℝ (above S)} := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).translate_preimage_left _)
    rintro z ⟨t, ht, hz⟩
    refine subset_convexHull ℝ _ ⟨t, ?_, by simpa using hz⟩
    simp only [Prod.snd_add]
    linarith
  simpa using key hx

/-- A certified lower hull of points is the lower border of the convex hull of the points on or
above them. -/
theorem IsLowerHull.above_eq {ps vs : List Pt} (h : IsLowerHull ps vs) :
    above (polyline vs) = convexHull ℝ (above (toReal '' {p | p ∈ ps})) := by
  obtain ⟨hsub, hside, -, hend⟩ := h
  have cle {a b : ℚ} (h : a < b) : (a : ℝ) ≤ b := by exact_mod_cast h.le
  apply Set.Subset.antisymm
  · -- the chain is in the hull, and the hull has the points above its points
    have hv : ∀ v ∈ vs, toReal v ∈ convexHull ℝ (above (toReal '' {p | p ∈ ps})) := fun v hv =>
      subset_convexHull ℝ _ ⟨_, le_rfl, ⟨v, hsub v hv, rfl⟩⟩
    refine subset_trans ?_ above_convexHull
    rintro x ⟨y, hy, hx⟩
    refine ⟨y, hy, ?_⟩
    rcases hx with ⟨v, hv', e⟩ | ⟨e, he, hx⟩
    · rw [e]
      exact hv v hv'
    · exact (convex_convexHull ℝ _).segment_subset (hv _ (steps_mem he).1)
        (hv _ (steps_mem he).2) hx
  · match vs with
    | [] =>
      have : ps = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by simpa using hend p hp
      simp [this, above]
    | [v] =>
      have hp : ∀ p ∈ ps, p.1 = v.1 ∧ v.2 ≤ p.2 := by
        intro p hp
        obtain ⟨h1, h2⟩ := hend p hp
        simp only [List.head?_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq,
          exists_eq_left'] at h1 h2
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact absurd (h1.trans h2) (lt_irrefl _)
          · exact absurd h2.1 h1.ne
        · exact ⟨h1.1.symm, h1.2⟩
      have hc : Convex ℝ {x : ℝ × ℝ | x.1 = v.1 ∧ (v.2 : ℝ) ≤ x.2} := by
        have e : {x : ℝ × ℝ | x.1 = v.1 ∧ (v.2 : ℝ) ≤ x.2} =
            ({(v.1 : ℝ)} : Set ℝ) ×ˢ Set.Ici (v.2 : ℝ) := by
          ext x
          simp
        rw [e]
        exact (convex_singleton _).prod (convex_Ici _)
      refine (convexHull_min ?_ hc).trans fun x hx => ⟨v.2, hx.2, .inl ⟨v, by simp, ?_⟩⟩
      · rintro x ⟨y, hy, p, hp', e⟩
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [toReal_fst, toReal_snd] at e1 e2
        obtain ⟨h1, h2⟩ := hp p hp'
        have h2 : (v.2 : ℝ) ≤ p.2 := by exact_mod_cast h2
        exact ⟨by rw [← e1, h1], by linarith⟩
      · exact Prod.ext hx.1 rfl
    | v :: w :: ws =>
      obtain ⟨l, hl⟩ : ∃ l, (v :: w :: ws).getLast? = some l :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      -- the set of the points between the two ends and on the left of each side
      let A : Set (ℝ × ℝ) := {x | (v.1 : ℝ) ≤ x.1 ∧ x.1 ≤ l.1} ∩
        ⋂ e ∈ steps (v :: w :: ws), {x | 0 ≤ area2R (toReal e.1) (toReal e.2) x}
      have hA : Convex ℝ A := by
        refine Convex.inter ?_ (convex_iInter₂ fun e _ => convex_area2R _ _)
        exact (convex_Icc (v.1 : ℝ) l.1).is_linear_preimage (LinearMap.fst ℝ ℝ ℝ).isLinear
      refine (convexHull_min (t := A) ?_ hA).trans ?_
      · rintro x ⟨y, hy, p, hp, e⟩
        have e1 : (p.1 : ℝ) = x.1 := congrArg Prod.fst e
        have e2 : (p.2 : ℝ) = y := congrArg Prod.snd e
        obtain ⟨h1, h2⟩ := hend p hp
        rw [hl] at h2
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left'] at h1 h2
        refine ⟨⟨?_, ?_⟩, Set.mem_iInter₂.2 fun e he => ?_⟩
        · rw [← e1]
          exact h1.elim cle fun h => by rw [h.1]
        · rw [← e1]
          exact h2.elim cle fun h => by rw [h.1]
        · obtain ⟨hd, hs⟩ := hside e he
          have hs : (0 : ℝ) ≤ area2 e.1 e.2 p := by exact_mod_cast hs p hp
          have hd : (e.1.1 : ℝ) < e.2.1 := by exact_mod_cast hd
          rw [← area2R_toReal] at hs
          change 0 ≤ area2R (toReal e.1) (toReal e.2) x
          simp only [area2R, toReal_fst, toReal_snd] at hs ⊢
          rw [e1, e2] at hs
          have := mul_nonneg (sub_nonneg.2 hd.le) (sub_nonneg.2 hy)
          linarith
      · rintro x ⟨⟨h1, h2⟩, hx⟩
        obtain ⟨e, he, a1, a2⟩ := exists_step h1 (by
          rintro u hu
          rw [hl] at hu
          cases hu
          exact h2)
        have hs : 0 ≤ area2R (toReal e.1) (toReal e.2) x := Set.mem_iInter₂.1 hx e he
        have hd : (0 : ℝ) < e.2.1 - e.1.1 := sub_pos.2 (by exact_mod_cast (hside e he).1)
        simp only [area2R, toReal_fst, toReal_snd] at hs
        -- the part of the side on the left of the point
        set r : ℝ := (x.1 - e.1.1) / (e.2.1 - e.1.1) with hr
        have hr' : r * (e.2.1 - e.1.1) = x.1 - e.1.1 := div_mul_cancel₀ _ hd.ne'
        have r0 : 0 ≤ r := div_nonneg (by linarith) hd.le
        have r1 : r ≤ 1 := (div_le_one hd).2 (by linarith)
        refine ⟨(1 - r) * e.1.2 + r * e.2.2, ?_,
          .inr ⟨e, he, 1 - r, r, by linarith, r0, by ring, ?_⟩⟩
        · refine le_of_mul_le_mul_right ?_ hd
          linear_combination hs + (e.2.2 - e.1.2 : ℝ) * hr'
        · apply Prod.ext
          · simp only [Prod.fst_add, Prod.smul_fst, toReal_fst, smul_eq_mul]
            linear_combination hr'
          · simp

/-! ### Polynomials in one variable -/

/-- The polynomial with the coefficients `a₀, a₁, …`. -/
noncomputable def ofCoeffs : List ℚ → ℚ[X]
  | [] => 0
  | a :: l => C a + X * ofCoeffs l

/-- The coefficients of `ofCoeffs l` are the entries of `l`. -/
theorem coeff_ofCoeffs (l : List ℚ) (i : ℕ) : (ofCoeffs l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [ofCoeffs]
  | cons a l ih => cases i <;> simp [ofCoeffs, ih]

/-- The coefficients of a polynomial of Mathlib, as a list that a program can read. -/
structure CoeffList (P : ℚ[X]) where
  /-- The coefficients `a₀, a₁, …`. -/
  coeffs : List ℚ
  /-- The polynomial has these coefficients. -/
  eq : P = ofCoeffs coeffs

/-- The set above the Newton polygon of `P` at `p`: the convex hull of the points on or above
`(i, v)`, for each `i` in the support, where `v` is the `p`-adic valuation of the coefficient of
`Xⁱ`. -/
def newtonRegion (p : ℕ) (P : ℚ[X]) : Set (ℝ × ℝ) :=
  convexHull ℝ {x | ∃ i ∈ P.support, x.1 = i ∧ (padicValRat p (P.coeff i) : ℝ) ≤ x.2}

variable {P : ℚ[X]}

/-- The Newton polygon of the polynomial at the prime `p`, drawn, with a dot at each point. -/
@[macro_inline] def CoeffList.drawNewtonPolygon (c : CoeffList P) (p : ℕ) : Elem ℚ :=
  CompGeom.drawNewtonPolygon p c.coeffs

/-- The points of the Newton polygon are the exponents of the support with the valuations of their
coefficients. -/
theorem CoeffList.mem_newtonPoints (c : CoeffList P) {p : ℕ} [Fact p.Prime] (x : Pt) :
    x ∈ newtonPoints p c.coeffs ↔
      ∃ i ∈ P.support, x = ((i : ℚ), (padicValRat p (P.coeff i) : ℚ)) := by
  have h : ∀ i, P.coeff i = c.coeffs.getD i 0 := fun i => by
    conv_lhs => rw [c.eq]
    exact coeff_ofCoeffs _ _
  simp only [newtonPoints, List.mem_filterMap, Prod.exists, List.mem_zipIdx_iff_getElem?,
    Polynomial.mem_support_iff, h]
  constructor
  · rintro ⟨a, i, hi, hx⟩
    split_ifs at hx with ha
    cases hx
    have : c.coeffs.getD i 0 = a := by
      rw [List.getD_eq_getElem?_getD, hi]
      rfl
    exact ⟨i, by rwa [this], by rw [this, valuation_eq ha]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨c.coeffs.getD i 0, i, ?_, by rw [ite_eq_right hi, valuation_eq hi]⟩
    rw [List.getD_eq_getElem?_getD] at hi ⊢
    cases e : c.coeffs[i]? with
    | none => simp [e] at hi
    | some a => simp

/-- The Newton polygon drawn is the lower border of the convex hull `newtonRegion p P`. -/
theorem CoeffList.above_newtonPolygon (c : CoeffList P) {p : ℕ} (hp : p.Prime)
    (h : IsLowerHull (newtonPoints p c.coeffs) (newtonPolygon p c.coeffs)) :
    above (polyline (newtonPolygon p c.coeffs)) = newtonRegion p P := by
  have : Fact p.Prime := ⟨hp⟩
  rw [h.above_eq, newtonRegion]
  congr 1
  ext x
  simp only [above, Set.mem_image, Set.mem_ofPred_eq, c.mem_newtonPoints]
  constructor
  · rintro ⟨y, hy, _, ⟨i, hi, rfl⟩, e⟩
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [toReal_fst, toReal_snd, Rat.cast_natCast, Rat.cast_intCast] at e1 e2
    exact ⟨i, hi, e1.symm, by rw [e2]; exact hy⟩
  · rintro ⟨i, hi, e, hy⟩
    refine ⟨_, hy, _, ⟨i, hi, rfl⟩, Prod.ext ?_ ?_⟩ <;> simp [e]

/-- What `drawNewtonPolygon` draws: the chain through the corners `newtonPolygon p c.coeffs`, which
is the lower border of `newtonRegion p P`, and a dot at each point of `newtonPoints p c.coeffs`
(`CoeffList.mem_newtonPoints`). The other case is a problem of the picture, which then has no
output. -/
theorem CoeffList.drawNewtonPolygon_spec (c : CoeffList P) (p : ℕ) :
    (c.drawNewtonPolygon p = .scope {}
        [.leaf (.path "" (.polyline ((newtonPolygon p c.coeffs).map .pt))
          { stroke := some (.accent 0) }), drawSites (newtonPoints p c.coeffs)] ∧
      p.Prime ∧ above (polyline (newtonPolygon p c.coeffs)) = newtonRegion p P) ∨
      ∃ es, c.drawNewtonPolygon p = .scope {} es ∧ ∃ what e, .leaf (.misused what e) ∈ es := by
  rw [CoeffList.drawNewtonPolygon, CompGeom.drawNewtonPolygon]
  by_cases hp : isPrime p = true
  · rw [ite_eq_left hp, Impl.certified]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hp := isPrime_iff_prime.1 hp
      exact .inl ⟨rfl, hp, c.above_newtonPolygon hp h.2⟩
    · exact .inr ⟨_, rfl, _, _, List.mem_cons_self⟩
  · rw [ite_eq_right hp]
    exact .inr ⟨_, rfl, _, _, List.mem_cons_self⟩

/-! ### Polynomials in two variables -/

/-- The sum of the terms `c Xⁱ Yʲ`, each given as `((i, j), c)`. -/
noncomputable def ofTerms : List ((ℕ × ℕ) × ℚ) → MvPolynomial (Fin 2) ℚ
  | [] => 0
  | t :: l => .C t.2 * .X 0 ^ t.1.1 * .X 1 ^ t.1.2 + ofTerms l

/-- The terms of a polynomial of Mathlib in two variables, as a list that a program can read. -/
structure TermList (P : MvPolynomial (Fin 2) ℚ) where
  /-- The terms `c Xⁱ Yʲ`, each as `((i, j), c)`. -/
  terms : List ((ℕ × ℕ) × ℚ)
  /-- The polynomial is the sum of the terms. -/
  eq : P = ofTerms terms
  /-- The exponents are different, and no coefficient is zero. -/
  reduced : (terms.map (·.1)).Nodup ∧ ∀ t ∈ terms, t.2 ≠ 0 := by decide +kernel

/-- `poly_list P` proves that the polynomial `P`, a definition, is `ofCoeffs l` or `ofTerms l` for a
list `l` that is written out. `P` can have sums, differences, products and powers, also of factors
that are not multiplied out. A fraction in `P` is written with `C`, as in `X ^ 2 - C (3 / 4) * X`.
-/
macro "poly_list " P:ident : tactic => `(tactic|
  simp only [$P:ident, ofCoeffs, ofTerms, Polynomial.C_eq_algebraMap,
    MvPolynomial.C_eq_algebraMap] <;>
  algebra)

private theorem term_eq (t : (ℕ × ℕ) × ℚ) :
    (.C t.2 * .X 0 ^ t.1.1 * .X 1 ^ t.1.2 : MvPolynomial (Fin 2) ℚ) =
      .monomial (Finsupp.single 0 t.1.1 + Finsupp.single 1 t.1.2) t.2 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial]
  simp

private theorem exponent_eq_iff (i j : ℕ) (m : Fin 2 →₀ ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) = m ↔ (i, j) = (m 0, m 1) := by
  rw [Finsupp.ext_iff]
  simp [Fin.forall_fin_two]

/-- The exponents of the support of a sum of terms with different exponents. -/
theorem mem_support_ofTerms : ∀ {l : List ((ℕ × ℕ) × ℚ)}, (l.map (·.1)).Nodup →
    (∀ t ∈ l, t.2 ≠ 0) → ∀ m : Fin 2 →₀ ℕ,
    m ∈ (ofTerms l).support ↔ (m 0, m 1) ∈ l.map (·.1)
  | [], _, _, m => by simp [ofTerms]
  | t :: l, hn, h0, m => by
    rw [List.map_cons, List.nodup_cons] at hn
    have ih := mem_support_ofTerms hn.2 (fun t ht => h0 t (List.mem_cons_of_mem _ ht)) m
    rw [MvPolynomial.mem_support_iff] at ih ⊢
    rw [ofTerms, term_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, List.map_cons, List.mem_cons]
    by_cases e : t.1 = (m 0, m 1)
    · have : (ofTerms l).coeff m = 0 := by
        by_contra hc
        exact hn.1 (e ▸ ih.1 hc)
      rw [ite_eq_left ((exponent_eq_iff _ _ _).2 e), this, add_zero]
      exact ⟨fun _ => .inl e.symm, fun _ => h0 t (by simp)⟩
    · rw [ite_eq_right fun h => e ((exponent_eq_iff _ _ _).1 h), zero_add, ih]
      exact ⟨.inr, fun h => h.resolve_left fun h => e h.symm⟩

variable {Q : MvPolynomial (Fin 2) ℚ}

/-- The exponents of the terms. -/
@[macro_inline] def TermList.exponents (l : TermList Q) : List (ℕ × ℕ) := l.terms.map (·.1)

/-- The exponents of the list are those of the support of the polynomial. -/
theorem TermList.mem_support (l : TermList Q) (m : Fin 2 →₀ ℕ) :
    m ∈ Q.support ↔ (m 0, m 1) ∈ l.exponents := by
  conv_lhs => rw [l.eq]
  exact mem_support_ofTerms l.reduced.1 l.reduced.2 m

/-- The Newton polytope of the polynomial, drawn, with a dot at each exponent. -/
@[macro_inline] def TermList.drawNewtonPolytope (l : TermList Q) : Elem ℚ :=
  CompGeom.drawNewtonPolytope l.exponents

/-- The Newton polytope drawn is the convex hull of the support of the polynomial. -/
theorem TermList.region_newtonPolytope (l : TermList Q)
    (hc : IsHull (exponentPoints l.exponents) (newtonPolytope l.exponents)) :
    region (newtonPolytope l.exponents) =
      convexHull ℝ ((fun m : Fin 2 →₀ ℕ => ((m 0 : ℝ), (m 1 : ℝ))) '' (Q.support : Set _)) := by
  rw [hc.region_eq, region]
  congr 1
  ext x
  simp only [exponentPoints, Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Finset.mem_coe,
    l.mem_support]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm ![e.1, e.2], by simpa using he, ?_⟩
    simp [toReal]
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, ⟨_, hm, rfl⟩, by simp [toReal]⟩

/-- What `drawNewtonPolytope` draws: the tinted polygon with the corners
`newtonPolytope l.exponents`, whose region is the hull of the support, and a dot at each exponent.
The other case is a problem of the picture, which then has no output. -/
theorem TermList.drawNewtonPolytope_spec (l : TermList Q) :
    (l.drawNewtonPolytope = .scope {}
        [(.leaf (.path "" (polygonPath (newtonPolytope l.exponents)) {}) : Elem ℚ).tint,
          drawSites (exponentPoints l.exponents)] ∧
      region (newtonPolytope l.exponents) =
        convexHull ℝ ((fun m : Fin 2 →₀ ℕ => ((m 0 : ℝ), (m 1 : ℝ))) '' (Q.support : Set _))) ∨
      ∃ es, l.drawNewtonPolytope = .scope {} es ∧ ∃ what e, .leaf (.misused what e) ∈ es := by
  unfold TermList.drawNewtonPolytope CompGeom.drawNewtonPolytope
  rcases drawHull_cases (exponentPoints l.exponents) with ⟨e, h⟩ | ⟨what, e, h⟩
  · rw [e]
    exact .inl ⟨rfl, l.region_newtonPolytope h⟩
  · rw [h]
    exact .inr ⟨_, rfl, _, _, List.mem_cons_self⟩

end PILean.CompGeom
