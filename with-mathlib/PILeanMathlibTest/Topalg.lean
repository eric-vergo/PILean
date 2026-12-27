/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import PILeanMathlib.Coloring
import PILeanMathlib.Covering
import PILeanMathlib.Examples.CategoryFigures
import PILeanMathlib.Examples.ObjectFigures
import PILeanMathlib.Examples.TopologyFigures
import PILeanMathlib.SpectralGrading

/-!
# Calls for objects of algebra and topology

One call for each kind of object that `PILeanMathlib.StringDiagramRead`, `PILeanMathlib.Covering`,
`PILeanMathlib.Braid`, `PILeanMathlib.Coloring` and `PILeanMathlib.SpectralGrading` draw, and the
messages of `string_diagram%` for a morphism that it does not draw.
-/

namespace PILeanMathlibTest.Topalg

open CategoryTheory MonoidalCategory MonObj
open PILean PILean.Picture PILean.Topology PILean.Algebra PILean.Algebra.StringDiagram
open PILeanMathlib.Examples

/-! ### String diagrams -/

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A morphism of the category of a user. -/
def fork {X Y Z W : C} (f : X ⟶ Y ⊗ Z) (g : Z ⟶ W) : X ⊗ W ⟶ Y ⊗ W ⊗ W :=
  f ▷ W ≫ (α_ Y Z W).hom ≫ Y ◁ g ▷ W

example : Picture Rat := { elems := [(string_diagram% fork).draw] }

example : string_diagram% fork =
    ((StringDiagram.box "f" ["X"] ["Y", "Z"]).tensor (.id ["W"])).comp
      ((StringDiagram.id ["Y"]).tensor ((StringDiagram.box "g" ["Z"] ["W"]).tensor (.id ["W"]))) :=
  rfl

/-- The variables of the section are parameters. -/
string_diagram square := fun (M : C) [MonObj M] => μ[M]

example (M : C) [MonObj M] : (square.legend M).ob "M" = M := rfl

example : string_diagram% (fun (M : C) [MonObj M] => μ[M]) = square := rfl

section Variables

variable (M : C) [MonObj M] {X Y : C} (g : X ⟶ Y)

/-- The morphism is given by variables alone. -/
string_diagram unitBeside := η[M] ▷ Y

example : (unitBeside.legend (Y := Y) M).ob "Y" = Y := rfl

example : string_diagram% g = StringDiagram.box "g" ["X"] ["Y"] := rfl

end Variables

/-- The value of a functor at a morphism, beside an object. -/
def mapBeside {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) {X Y : C} (f : X ⟶ Y)
    (Z : D) : F.obj X ⊗ Z ⟶ F.obj Y ⊗ Z := F.map f ▷ Z

/-- An object that is the value of a functor has its text as its name, and the space in the name
is drawn. -/
example : string_diagram% mapBeside =
    (StringDiagram.box "F.\\mathrm{map}\\ f" ["F.\\mathrm{obj}\\ X"] ["F.\\mathrm{obj}\\ Y"]).tensor
      (.id ["Z"]) :=
  rfl

/-- The multiplication that a lax monoidal functor gives to the value of a monoid object. -/
def laxMul {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] (A : C)
    [MonObj A] : F.obj A ⊗ F.obj A ⟶ F.obj A :=
  Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]

/-- `laxMul`, read. -/
string_diagram laxMulRead := laxMul

/-- An object that is written in two ways keeps one wire. -/
abbrev copy (X : C) : C := X

example : string_diagram% (fun {X Y : C} (f : X ⟶ copy Y) (g : Y ⟶ X) => f ≫ g) =
    (StringDiagram.box "f" ["X"] ["\\mathrm{copy}\\ Y"]).comp
      (.box "g" ["\\mathrm{copy}\\ Y"] ["X"]) := rfl

/-- Two functions beside each other. -/
string_diagram functions := fun (X Y : Type) (f : X ⟶ Y) (g : Y ⟶ X) => f ⊗ₘ g

/-- Two wires of one legend with two different objects of the category of types. -/
example : (functions.legend Bool Nat (↾fun b => b.toNat) (↾fun n => n == 0)).ob "X" = Bool ∧
    (functions.legend Bool Nat (↾fun b => b.toNat) (↾fun n => n == 0)).ob "Y" = Nat :=
  ⟨rfl, rfl⟩

/-- Two multiplications on one object. -/
def twoProducts (M : C) (a b : MonObj M) : (M ⊗ M) ⊗ M ⟶ M := a.mul ▷ M ≫ b.mul

/--
error: two different morphisms are drawn as the same piece:
  μ
and
  μ
Give one of them another name.
-/
#guard_msgs in
example := string_diagram% twoProducts

/-- error: this is not a morphism of a category:
  n + 1 -/
#guard_msgs in
example := string_diagram% fun n : Nat => n + 1

/-! ### Topology -/

/-- Two permutations of three points. -/
def threePerms : Fin 2 → Equiv.Perm (Fin 3) := ![finRotate 3, Equiv.swap 0 1]

/-- The relator of a surface of genus two, a product of two commutators. -/
def genusTwoRelator : FreeGroup String :=
  .of "a" * .of "b" * (.of "a")⁻¹ * (.of "b")⁻¹ * (.of "c" * .of "d" * (.of "c")⁻¹ * (.of "d")⁻¹)

example : Picture Rat := { elems := [(RoseCover.ofPerms ![finRotate 4, Equiv.swap 0 2]).draw] }

example : Picture Rat :=
  let gens : Fin 2 → DihedralGroup 4 := ![.r 1, .sr 0]
  { elems := [(RoseCover.ofGroup gens).draw
      (sheetNames := (PILean.Diagram.enumNames (DihedralGroup 4)).toList)] }

/-- The action of the free group on three points through two permutations. -/
example : Picture Rat :=
  letI := MulAction.compHom (Fin 3) (FreeGroup.lift threePerms)
  { elems := [(RoseCover.ofAction 2 (Fin 3)).draw] }

example : Picture Rat := { elems := [(BraidWord.ofFreeGroup (n := 3) artinLeft).draw] }

example : Picture Rat := { elems := [(BraidWord.ofCoxeterWord (n := 4) [0, 1, 2, 1]).draw] }

example : Picture Rat := { elems := [(EdgeWord.ofFreeGroup genusTwoRelator).draw] }

/-- A coloring by the quandle of the reflections of a triangle. -/
example : Picture Rat :=
  { elems := [trefoil.drawColoring (fun q : Quandle.Dihedral 3 => .series (ZMod.val (q : ZMod 3)))
      (LinkDiagram.dihedral 3 [0, 1, 2])] }

example : ¬ trefoil.IsColoring (LinkDiagram.dihedral 3 [0, 1, 1]) := by decide +kernel

/-! ### The pages of a spectral sequence -/

example : Picture Rat := { elems := [(SpectralPage.cohomological 2 quadrant).draw .dots] }

end PILeanMathlibTest.Topalg
