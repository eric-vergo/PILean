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

Mathlib has polynomials and the `p`-adic valuation, and no Newton polygon. The pictures are of

* the Newton polygon of `P : ℚ[X]` at a prime `p`: the lower border of the convex hull of the points
  on or above the points `(i, v)`, where `v` is the valuation at `p` of the coefficient of `Xⁱ`;
* the Newton polytope of `P : MvPolynomial (Fin 2) ℚ`: the convex hull of the exponents of its
  terms.

A polynomial of Mathlib is not data that a program can read. A `CoeffList P` is the list of the
coefficients together with the equation that `P` has them, and it draws the polygon:

```
noncomputable def P : ℚ[X] := X ^ 2 + 2 * X + 2

def coeffs : CoeffList P := ⟨[2, 2, 1], by poly_list P⟩

def picture : Picture ℚ where
  elems := [coeffs.drawNewtonPolygon 2]
```

In the same way a `TermList P` is the list of the terms of a polynomial in two variables. The
picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole library.

## Main definitions

* `PILeanMathlib.ofCoeffs`: the polynomial with a list of coefficients.
* `CoeffList`, `CoeffList.drawNewtonPolygon`: polynomials in one variable, by the list of their
  coefficients.
* `ofTerms`, `TermList`, `TermList.drawNewtonPolytope`: polynomials in two variables.
* `poly_list`: the tactic that checks that a list has the coefficients or the terms of a polynomial.
-/

open Polynomial in
/-- The polynomial with the rational coefficients `cs`, constant first. -/
noncomputable def PILeanMathlib.ofCoeffs : List ℚ → ℚ[X]
  | [] => 0
  | c :: cs => C c + X * ofCoeffs cs

namespace PILean.CompGeom

open PILean.Picture Polynomial
open PILeanMathlib (ofCoeffs)

/-! ### Polynomials in one variable -/

/-- The coefficients of a polynomial of Mathlib, as a list that a program can read. -/
structure CoeffList (P : ℚ[X]) where
  /-- The coefficients `a₀, a₁, …`. -/
  coeffs : List ℚ
  /-- The polynomial has these coefficients. -/
  eq : P = ofCoeffs coeffs

variable {P : ℚ[X]}

/-- The Newton polygon of the polynomial at the prime `p`, drawn, with a dot at each point. -/
@[macro_inline] def CoeffList.drawNewtonPolygon (c : CoeffList P) (p : ℕ) : Elem ℚ :=
  CompGeom.drawNewtonPolygon p c.coeffs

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

/-- `poly_list P` checks that the polynomial `P`, a definition, is `ofCoeffs l` or `ofTerms l` for a
list `l` that is written out. `P` can have sums, differences, products and powers, also of factors
that are not multiplied out. A fraction in `P` is written with `C`, as in `X ^ 2 - C (3 / 4) * X`.
-/
macro "poly_list " P:ident : tactic => `(tactic|
  simp only [$P:ident, ofCoeffs, ofTerms, Polynomial.C_eq_algebraMap,
    MvPolynomial.C_eq_algebraMap] <;>
  algebra)

variable {Q : MvPolynomial (Fin 2) ℚ}

/-- The exponents of the terms. -/
@[macro_inline] def TermList.exponents (l : TermList Q) : List (ℕ × ℕ) := l.terms.map (·.1)

/-- The Newton polytope of the polynomial, drawn, with a dot at each exponent. -/
@[macro_inline] def TermList.drawNewtonPolytope (l : TermList Q) : Elem ℚ :=
  CompGeom.drawNewtonPolytope l.exponents

end PILean.CompGeom
