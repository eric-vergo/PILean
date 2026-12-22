/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Convex

/-!
# Newton polygons

Two objects have this name, and both are here.

* The Newton polytope of a polynomial in two variables: the convex hull of the exponents of its
  monomials (`newtonPolytope`). The polytope of a product is the Minkowski sum of the polytopes.
* The Newton polygon of a polynomial in one variable at a prime `p`: the lower hull of the points
  `(i, v)`, where `v` is the exponent of `p` in the coefficient of `xⁱ` (`newtonPolygon`). A side
  with the slope `m` over a length `l` says that the polynomial has `l` roots with the valuation
  `-m`, with multiplicity, in an algebraic closure of the field of the `p`-adic numbers.

`IsHull` and `IsLowerHull` are the certificates, decidable propositions that the kernel checks for
the data at hand. That the sides give the valuations of the roots is the theorem of the theory and
not a theorem of this module.

## Main definitions

* `newtonPolytope`: the hull of exponents.
* `isPrime`: the test for a prime number.
* `multiplicity`, `valuation`: the exponent of a prime in a natural number, and in a rational.
* `lowerHull`, `IsLowerHull`: the lower hull of a set of points, and the certificate.
* `newtonPoints`, `newtonPolygon`, `slopes`.

## Main results

* `isPrime_iff`: the test is true if and only if the number is prime.
* `multiplicity_spec`: the power of `p` with the exponent `multiplicity p n` divides `n`, and the
  next power does not.
* `IsLowerHull.le`: each point is on or above the line of each side.
-/

namespace PILean.CompGeom

/-! ### The Newton polytope -/

/-- The exponents of a polynomial in two variables, as points. -/
def exponentPoints (exponents : List (Nat × Nat)) : List Pt :=
  exponents.map fun e => ((e.1 : Rat), (e.2 : Rat))

/-- The vertices of the Newton polytope of a polynomial in two variables, from the exponents of its
monomials. -/
def newtonPolytope (exponents : List (Nat × Nat)) : List Pt := hull (exponentPoints exponents)

/-! ### Valuations -/

/-- True if no number from `d` on whose square is at most `n` divides `n`. `fuel` is a bound on the
number of steps. -/
def noDivisorFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false
      else noDivisorFrom n fuel (d + 1)

/-- True if `n` is a prime number, by division by the numbers whose square is at most `n`. -/
def isPrime (n : Nat) : Bool := 2 ≤ n && noDivisorFrom n n 2

private theorem noDivisorFrom_iff {n : Nat} : ∀ (fuel d : Nat), n < d + fuel →
    (noDivisorFrom n fuel d = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, h => by
    simp only [noDivisorFrom, true_iff]
    intro k hk hs
    have := Nat.le_mul_self k
    omega
  | fuel + 1, d, h => by
    unfold noDivisorFrom
    split
    · next hd =>
      simp only [true_iff]
      intro k hk hs
      have := Nat.mul_le_mul hk hk
      omega
    · next hd =>
      split
      · next h0 =>
        simp only [Bool.false_eq_true, false_iff]
        exact fun hc => hc d (Nat.le_refl d) (by omega) (Nat.dvd_of_mod_eq_zero h0)
      · next h0 =>
        rw [noDivisorFrom_iff fuel (d + 1) (by omega)]
        constructor
        · intro hc k hk hs
          rcases Nat.eq_or_lt_of_le hk with rfl | hlt
          · exact fun hdvd => h0 (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hc k hlt hs
        · exact fun hc k hk => hc k (by omega)

/-- The test `isPrime` is true if and only if the number is at least two and its divisors are one
and the number. -/
theorem isPrime_iff {n : Nat} : isPrime n = true ↔ 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hn => ?_
  rw [noDivisorFrom_iff n 2 (by omega)]
  constructor
  · intro h d hd
    obtain ⟨e, he⟩ := hd
    -- the smaller one of a divisor and its cofactor has a square of at most `n`
    have hd0 : d ≠ 0 := by rintro rfl; simp at he; omega
    have he0 : e ≠ 0 := by rintro rfl; simp at he; omega
    by_cases h1 : d = 1
    · exact .inl h1
    · by_cases h2 : e = 1
      · subst h2; exact .inr (by omega)
      · rcases Nat.le_total d e with hle | hle
        · exact absurd ⟨e, he⟩ (h d (by omega) (he ▸ Nat.mul_le_mul_left d hle))
        · exact absurd ⟨d, by rw [he, Nat.mul_comm]⟩
            (h e (by omega) (he ▸ Nat.mul_le_mul_right e hle))
  · intro h k hk hs hdvd
    rcases h k hdvd with rfl | rfl
    · omega
    · have := Nat.mul_le_mul_right k hk
      omega

/-- The exponent of `p` in `n`, by at most `fuel` divisions. -/
def multiplicityAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % p = 0 then multiplicityAux p fuel (n / p) + 1 else 0

/-- The exponent of `p` in `n`, for `2 ≤ p` and `n ≠ 0`. -/
def multiplicity (p n : Nat) : Nat := multiplicityAux p n n

private theorem multiplicityAux_spec {p : Nat} (hp : 2 ≤ p) : ∀ (fuel n : Nat), n ≠ 0 → n ≤ fuel →
    p ^ multiplicityAux p fuel n ∣ n ∧ ¬ p ^ (multiplicityAux p fuel n + 1) ∣ n
  | 0, n, h0, h => absurd (Nat.le_zero.mp h) h0
  | fuel + 1, n, h0, h => by
    unfold multiplicityAux
    split
    · next hd =>
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hd
      have hp0 : 0 < p := by omega
      have hk : k ≠ 0 := by rintro rfl; simp at h0
      have hlt : k < p * k := by
        have := Nat.mul_le_mul_right k hp
        omega
      rw [Nat.mul_div_cancel_left _ hp0]
      have ih := multiplicityAux_spec hp fuel k hk (by omega)
      constructor
      · rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_dvd_mul_left p ih.1
      · rw [Nat.pow_succ, Nat.mul_comm]
        exact fun hc => ih.2 (Nat.dvd_of_mul_dvd_mul_left hp0 hc)
    · next hd =>
      refine ⟨by simp, fun hc => hd ?_⟩
      rw [Nat.zero_add, Nat.pow_one] at hc
      exact Nat.mod_eq_zero_of_dvd hc

/-- What `multiplicity` is: the greatest exponent of a power of `p` that divides `n`. -/
theorem multiplicity_spec {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    p ^ multiplicity p n ∣ n ∧ ¬ p ^ (multiplicity p n + 1) ∣ n :=
  multiplicityAux_spec hp n n hn (Nat.le_refl n)

/-- The valuation at `p` of a rational that is not zero: the exponent of `p` in the numerator, less
the exponent in the denominator. -/
def valuation (p : Nat) (q : Rat) : Int := (multiplicity p q.num.natAbs : Int) -
    multiplicity p q.den

/-! ### The lower hull -/

/-- The sides of a chain of points. -/
def steps : List Pt → List (Pt × Pt)
  | v :: w :: vs => (v, w) :: steps (w :: vs)
  | _ => []

/-- Removes from a sorted list the points above another point with the same `x`. -/
def lowest : List Pt → List Pt
  | [] => []
  | p :: ps => p :: (lowest ps).filter fun q => q.1 ≠ p.1

/-- The vertices of the lower hull, from left to right. -/
def lowerHull (ps : List Pt) : List Pt := (chain (lowest (sortPts ps))).reverse

/-- The certificate of a lower hull: the vertices are points of the set and go from left to right,
the slopes increase, no point is below the line of a side, and no point is on the left of the first
vertex or on the right of the last. -/
def IsLowerHull (ps vs : List Pt) : Prop :=
  (∀ v ∈ vs, v ∈ ps) ∧
    (∀ e ∈ steps vs, e.1.1 < e.2.1 ∧ ∀ p ∈ ps, 0 ≤ area2 e.1 e.2 p) ∧
    (∀ e ∈ steps vs, ∀ v ∈ vs, v = e.1 ∨ v = e.2 ∨ 0 < area2 e.1 e.2 v) ∧
    ∀ p ∈ ps, (∃ v ∈ vs.head?, v.1 < p.1 ∨ (v.1 = p.1 ∧ v.2 ≤ p.2)) ∧
      ∃ v ∈ vs.getLast?, p.1 < v.1 ∨ (v.1 = p.1 ∧ v.2 ≤ p.2)

instance (ps vs : List Pt) : Decidable (IsLowerHull ps vs) := inferInstanceAs (Decidable (_ ∧ _))

/-- The slope of the line through two points. -/
def slope (v w : Pt) : Rat := (w.2 - v.2) / (w.1 - v.1)

/-- Each point is on or above the line of each side of the lower hull. -/
theorem IsLowerHull.le {ps vs : List Pt} (h : IsLowerHull ps vs) {e : Pt × Pt} (he : e ∈ steps vs)
    {p : Pt} (hp : p ∈ ps) : e.1.2 + slope e.1 e.2 * (p.1 - e.1.1) ≤ p.2 := by
  obtain ⟨h1, h2⟩ := h.2.1 e he
  have h2 := h2 p hp
  have hd : 0 < e.2.1 - e.1.1 := by grind
  have := nonneg_of_mul hd (x := p.2 - (e.1.2 + slope e.1 e.2 * (p.1 - e.1.1))) (by
    simp only [slope, area2] at *
    have : (e.2.2 - e.1.2) / (e.2.1 - e.1.1) * (e.2.1 - e.1.1) = e.2.2 - e.1.2 := by
      have : e.2.1 - e.1.1 ≠ 0 := by grind
      grind
    grind)
  grind

/-! ### The Newton polygon at a prime -/

/-- The points `(i, v)` of a polynomial, from its coefficients `a₀, a₁, …`: `v` is the valuation at
`p` of the coefficient `aᵢ`. A coefficient that is zero has no point. -/
def newtonPoints (p : Nat) (coeffs : List Rat) : List Pt :=
  coeffs.zipIdx.filterMap fun (a, i) =>
    if a = 0 then none else some ((i : Rat), (valuation p a : Rat))

/-- The vertices of the Newton polygon at `p` of the polynomial with the coefficients `a₀, a₁, …`,
from left to right. Its certificate is
`IsLowerHull (newtonPoints p coeffs) (newtonPolygon p coeffs)`. -/
def newtonPolygon (p : Nat) (coeffs : List Rat) : List Pt := lowerHull (newtonPoints p coeffs)

/-- The slopes of the sides of a chain, each with its horizontal length. -/
def slopes (vs : List Pt) : List (Rat × Rat) :=
  (steps vs).map fun e => (slope e.1 e.2, e.2.1 - e.1.1)

end PILean.CompGeom
