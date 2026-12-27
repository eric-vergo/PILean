/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Weights
import PILeanMathlib.CartanMatrix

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
Cartan matrix of your base down and draw that. `A.drawRoots` draws an arrow for each combination
`m • αᵢ + n • αⱼ` of the simple roots that the system of `A` has, and `A.drawOrbit x y` a dot for
each point of the orbit of the weight `x • ω₁ + y • ω₂`.

## Main definitions

* `PILean.Algebra.Rank2.ofMatrix?`: the system of a Cartan matrix with two rows.
* `Matrix.drawRoots`, `Matrix.drawOrbit`: the pictures.
-/

open Matrix PILean.Exact PILean.Picture

namespace PILean.Algebra.Rank2

/-! ### The system of a Cartan matrix -/

/-- The reduced systems of rank 2, each matrix one time. In the last one the short simple root is
the first one, as in Bourbaki. -/
def systems : List (Rank2 (QSqrt 3)) := [A1A1, A2, B2, C2, G2, G2.swap]

/-- The system with the Cartan matrix `A`; `none` when `A` is not a finite Cartan matrix. -/
def ofMatrix? (A : Matrix (Fin 2) (Fin 2) ℤ) : Option (Rank2 (QSqrt 3)) :=
  systems.find? fun R => R.cartan = .ofMatrix A

end PILean.Algebra.Rank2

/-! ### The pictures -/

namespace Matrix

open PILean.Algebra

/-- The root system of a Cartan matrix with two rows, as an element of a picture
(`PILean.Algebra.Rank2.draw`): an arrow to each root, the two simple roots thick, the lines of the
reflections and the dominant chamber. For a matrix that is not a finite Cartan matrix the picture
has a problem. The picture needs about 34 points for one unit: write `unit := some 34`.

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

end Matrix
