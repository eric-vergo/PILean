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

`IsHull` and `IsLowerHull` are decidable conditions that test the answers for the data at hand.

## Main definitions

* `newtonPolytope`: the hull of exponents.
* `isPrime`: the test for a prime number.
* `multiplicity`, `valuation`: the exponent of a prime in a natural number, and in a rational.
* `lowerHull`, `IsLowerHull`: the lower hull of a set of points, and the test of an answer.
* `newtonPoints`, `newtonPolygon`, `slopes`.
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

/-- The exponent of `p` in `n`, by at most `fuel` divisions. -/
def multiplicityAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % p = 0 then multiplicityAux p fuel (n / p) + 1 else 0

/-- The exponent of `p` in `n`, for `2 ≤ p` and `n ≠ 0`. -/
def multiplicity (p n : Nat) : Nat := multiplicityAux p n n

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

/-- The test of a lower hull: the vertices are points of the set and go from left to right,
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

/-! ### The Newton polygon at a prime -/

/-- The points `(i, v)` of a polynomial, from its coefficients `a₀, a₁, …`: `v` is the valuation at
`p` of the coefficient `aᵢ`. A coefficient that is zero has no point. -/
def newtonPoints (p : Nat) (coeffs : List Rat) : List Pt :=
  coeffs.zipIdx.filterMap fun (a, i) =>
    if a = 0 then none else some ((i : Rat), (valuation p a : Rat))

/-- The vertices of the Newton polygon at `p` of the polynomial with the coefficients `a₀, a₁, …`,
from left to right. It is tested by
`IsLowerHull (newtonPoints p coeffs) (newtonPolygon p coeffs)`. -/
def newtonPolygon (p : Nat) (coeffs : List Rat) : List Pt := lowerHull (newtonPoints p coeffs)

/-- The slopes of the sides of a chain, each with its horizontal length. -/
def slopes (vs : List Pt) : List (Rat × Rat) :=
  (steps vs).map fun e => (slope e.1 e.2, e.2.1 - e.1.1)

end PILean.CompGeom
