/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Laurent polynomials with integer coefficients

The values of the Kauffman bracket and of the Jones polynomial. A polynomial is the list of its
terms, by increasing exponent and without a zero coefficient, so two polynomials that the
operations of this module give are equal exactly when their lists are equal, and the kernel decides
it.

## Main definitions

* `Laurent`, `Laurent.monomial`, `Laurent.add`, `Laurent.mul`, `Laurent.mapExponents`.
* `Laurent.coeff`, `Laurent.evalUnit`: a coefficient, and the value at `1` or `-1`.

## Main results

* `Laurent.coeff_addTerm`, `Laurent.coeff_add`: the sum adds the coefficients.
-/

namespace PILean.Topology

/-- A Laurent polynomial in one variable: the pairs of an exponent and its coefficient. -/
structure Laurent where
  /-- The terms, by increasing exponent. -/
  terms : List (Int × Int)
  deriving DecidableEq, Repr, Inhabited

namespace Laurent

/-- The polynomial `c * x ^ e`. -/
def monomial (e : Int) (c : Int := 1) : Laurent := ⟨if c = 0 then [] else [(e, c)]⟩

/-- The terms with `c * x ^ e` added at its place. -/
def insertTerm (e c : Int) : List (Int × Int) → List (Int × Int)
  | [] => if c = 0 then [] else [(e, c)]
  | (f, d) :: ts =>
    if e < f then (if c = 0 then (f, d) :: ts else (e, c) :: (f, d) :: ts)
    else if e = f then (if c + d = 0 then ts else (f, c + d) :: ts)
    else (f, d) :: insertTerm e c ts

/-- The polynomial with `c * x ^ e` added. -/
def addTerm (p : Laurent) (e c : Int) : Laurent := ⟨insertTerm e c p.terms⟩

/-- The sum. -/
def add (p q : Laurent) : Laurent := q.terms.foldl (fun r t => r.addTerm t.1 t.2) p

/-- The product. -/
def mul (p q : Laurent) : Laurent :=
  p.terms.foldl (fun r s => q.terms.foldl (fun r t => r.addTerm (s.1 + t.1) (s.2 * t.2)) r) ⟨[]⟩

instance : Zero Laurent := ⟨⟨[]⟩⟩
instance : One Laurent := ⟨⟨[(0, 1)]⟩⟩
instance : Add Laurent := ⟨add⟩
instance : Mul Laurent := ⟨mul⟩

/-- The polynomial with the exponent `e` of each term changed to `f e`. -/
def mapExponents (f : Int → Int) (p : Laurent) : Laurent :=
  p.terms.foldl (fun r t => r.addTerm (f t.1) t.2) 0

/-- The sum of the coefficients of the exponent `e` in a list of terms. -/
def coeffIn (e : Int) : List (Int × Int) → Int
  | [] => 0
  | (f, d) :: ts => (if f = e then d else 0) + coeffIn e ts

/-- The coefficient of `x ^ e`. -/
def coeff (p : Laurent) (e : Int) : Int := coeffIn e p.terms

/-- The value at `x = 1`, or at `x = -1` when `neg`. -/
def evalUnit (p : Laurent) (neg : Bool := false) : Int :=
  p.terms.foldl (fun r t => r + if neg && t.1 % 2 != 0 then -t.2 else t.2) 0

/-- A term added changes the coefficient of its exponent alone. -/
theorem coeffIn_insertTerm (e c f : Int) (ts : List (Int × Int)) :
    coeffIn f (insertTerm e c ts) = (if e = f then c else 0) + coeffIn f ts := by
  induction ts with
  | nil => simp only [insertTerm]; split <;> simp_all [coeffIn]
  | cons t ts ih =>
    obtain ⟨g, d⟩ := t
    simp only [insertTerm]
    split
    · split <;> simp_all [coeffIn]
    · split
      · next h =>
        subst h
        split
        · next h => simp only [coeffIn]; split <;> omega
        · simp only [coeffIn]; split <;> omega
      · simp only [coeffIn, ih]; omega

/-- A term added changes the coefficient of its exponent alone. -/
theorem coeff_addTerm (p : Laurent) (e c f : Int) :
    (p.addTerm e c).coeff f = (if e = f then c else 0) + p.coeff f :=
  coeffIn_insertTerm e c f p.terms

/-- The coefficients of a sum are the sums of the coefficients. -/
theorem coeff_add (p q : Laurent) (e : Int) : (p + q).coeff e = p.coeff e + q.coeff e := by
  change (q.terms.foldl _ p).coeff e = p.coeff e + coeffIn e q.terms
  generalize q.terms = ts
  induction ts generalizing p with
  | nil => simp [coeffIn]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, coeff_addTerm, coeffIn]
    omega

end Laurent

end PILean.Topology
