/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
import PILean.Hyperbolic.Modular
import PILeanMathlib.ModularDomain

/-!
# Farey fractions, continued fractions, and the Farey tessellation

`Modular.drawFarey n` draws the sides of the Farey tessellation between the fractions from 0 to 1
with denominators up to `n`, and `Modular.drawConvergents q` draws the continued fraction of `q`
as a path in the tessellation: from each convergent of Mathlib's `GenContFract.of q` to the next, up
to the last one, which is `q`. `Modular.drawConvergents q n` draws the first `n` steps only.

```
def path : Picture ℚ where
  elems := [Modular.drawFarey 7, Modular.drawConvergents (8 / 13)]
```
-/

namespace PILean.Hyperbolic.Modular

open PILean.Picture

/-! ### Farey fractions -/

/-- The sides of the Farey tessellation between the fractions from 0 to 1 with denominators up to
`n`. -/
def drawFarey {K : Type} [Scalar K] (n : ℕ) : Elem K :=
  .scope {} ((fareySides n).map fun s => farey s.1 s.2)

/-! ### Continued fractions -/

/-- A number of steps after which the continued fraction of `q` has ended: twice the number of
binary digits of the denominator. -/
def convergentBound (q : ℚ) : ℕ := 2 * Nat.log2 q.den + 2

/-- The steps of the continued fraction of `q` among the first `n`: the pairs of a convergent and
the next one, up to the last convergent, which is `q`. -/
def convergentSteps (q : ℚ) (n : ℕ) : List (ℚ × ℚ) :=
  ((List.range n).filter fun k => decide ¬(GenContFract.of q).TerminatedAt k).map fun k =>
    ((GenContFract.of q).convs k, (GenContFract.of q).convs (k + 1))

/-- The continued fraction of `q` as a path in the Farey tessellation: from each convergent to the
next, up to `q`. A number `n` limits the path to the first `n` steps. -/
def drawConvergents {K : Type} [Scalar K] (q : ℚ) (n : ℕ := convergentBound q) : Elem K :=
  .scope {} ((convergentSteps q n).map fun s => farey s.1 s.2)

end PILean.Hyperbolic.Modular
