/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.Mon
import PILean.Trust.Attr
import PILeanMathlib.Automaton
import PILeanMathlib.Braid
import PILeanMathlib.LinearSystem
import PILeanMathlib.StringDiagramRead

/-!
# An automaton, a linear system, a monoid object and braids of Mathlib: the figures

Each figure has the object of Mathlib first and its picture after it. The objects are a `DFA`, a
system `A *ᵥ x = b`, the laws of a `MonObj` and elements of a `FreeGroup`.
`PILeanMathlib.Examples.Object` proves what each picture shows.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.Logic PILean.Topology

/-! ### An automaton -/

/-- The automaton that computes the remainder by three of a binary number,
digit by digit. -/
abbrev div3 : DFA (Fin 2) (Fin 3) where
  step r d := Fin.ofNat 3 (2 * r + d)
  start := 0
  accept := {0}

/-- The state diagram for divisibility by three. -/
@[figure]
def div3Figure : Picture Rat :=
  (Automaton.ofDFA div3).picture
    (title := "The binary numbers that are divisible by three")
    (description := "A state diagram with the states 0, 1 and 2 in a row. \
      State 0 is the start and the only accepting state. The digit d \
      leads from state r to the remainder of 2r + d by 3.")

/-! ### A linear system -/

/-- The coefficients of three equations. -/
def systemMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 1; 1, 2, 3; 1, 2, 4]

/-- The right side of the three equations. -/
def systemRight : Fin 3 → ℚ := ![6, 14, 17]

/-- The system, solved step by step. -/
@[figure]
def systemFigure : Picture Rat :=
  (Elimination.ofSystem systemMatrix systemRight).picture
    (title := "A linear system, solved by elimination")
    (description := "The augmented matrix of three equations with three \
      unknowns, and the matrices after each step of the elimination of \
      Gauss and Jordan, with the row operations over the arrows. The last \
      one has the identity matrix on the left and 1, 2, 3 on the right.")

/-! ### A monoid object -/

section Monoid

universe v u

open CategoryTheory MonoidalCategory MonObj PILean.Algebra
open PILean.Algebra.StringDiagram (equation)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of three factors, the first two of them first. -/
def mulLeftHom (M : C) [MonObj M] : (M ⊗ M) ⊗ M ⟶ M := μ[M] ▷ M ≫ μ[M]

/-- The product of three factors, the last two of them first. -/
def mulRightHom (M : C) [MonObj M] : (M ⊗ M) ⊗ M ⟶ M :=
  (α_ M M M).hom ≫ M ◁ μ[M] ≫ μ[M]

/-- The unit times `M`. -/
def oneMulHom (M : C) [MonObj M] : 𝟙_ C ⊗ M ⟶ M := η[M] ▷ M ≫ μ[M]

/-- `M` times the unit. -/
def mulOneHom (M : C) [MonObj M] : M ⊗ 𝟙_ C ⟶ M := M ◁ η[M] ≫ μ[M]

/-- The laws of a monoid object of a monoidal category. -/
@[figure]
def monoidObject : Picture Rat where
  title := "The laws of a monoid object"
  description := "Two equations of string diagrams, read from the top \
    down: the two products of three factors are equal, and a unit, a small \
    circle, on either side of a wire can be removed."
  unit := some 34
  elems :=
    [ equation [string_diagram% mulLeftHom, string_diagram% mulRightHom],
      equation
          [string_diagram% oneMulHom, .id ["M"], string_diagram% mulOneHom]
        |>.shift (15 / 2, 0) ]

end Monoid

/-! ### Braids -/

/-- The left side of the braid relation as an element of the free group. -/
def artinLeft : FreeGroup (Fin 2) := .of 0 * .of 1 * .of 0

/-- The right side of the braid relation as an element of the free group. -/
def artinRight : FreeGroup (Fin 2) := .of 1 * .of 0 * .of 1

/-- An element of the free group on three generators. -/
def threeGens : FreeGroup (Fin 3) :=
  .of 0 * (.of 1)⁻¹ * .of 2 * (.of 1)⁻¹ * .of 0

/-- The two sides of the braid relation, which are equal in the braid group,
and the braid of a word. -/
@[figure]
def braidWords : Picture Rat where
  title := "Words of a free group as braids, and the braid relation"
  description := "Two braids on three strands in three colors with an \
    equals sign between them: they are equal in the braid group. And a \
    braid on four strands with five crossings."
  elems :=
    [ (BraidWord.ofFreeGroup (n := 3) artinLeft).draw
        (palette := strandInks),
      node "" "$=$" |>.pos at(3, -3 / 2),
      (BraidWord.ofFreeGroup (n := 3) artinRight).draw
        (palette := strandInks) |>.shift (4, 0),
      node "" "$\\sigma_1\\sigma_2\\sigma_1=\\sigma_2\\sigma_1\\sigma_2$"
        |>.pos at(3, -19 / 4),
      (BraidWord.ofFreeGroup (n := 4) threeGens).draw
        (palette := strandInks) |>.shift (8, 1),
      node "" "$\\sigma_1\\sigma_2^{-1}\\sigma_3\\sigma_2^{-1}\\sigma_1$"
        |>.pos at(19 / 2, -19 / 4) ]

/-- The pictures of this module with the names of their files. -/
def objectPictures : Array (String × Picture Rat) :=
  #[("dfa-multiples-of-three", div3Figure), ("linear-system", systemFigure),
    ("monoid-object", monoidObject), ("braid-words", braidWords)]

end PILeanMathlib.Examples
