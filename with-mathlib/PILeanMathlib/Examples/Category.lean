/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.IntervalCases
import PILeanMathlib.Examples.CategoryFigures
import PILeanMathlib.SpectralGrading
import PILeanMathlib.StringDiagramRead

/-!
# Pictures of categories and Mathlib's objects: the theorems

Each picture of `PILeanMathlib.Examples.CategoryFigures` is linked by `figure_links` to a theorem
that writes it out and says what it shows.

The string diagrams are read from morphisms: `mulLeftHom` is a morphism of Mathlib, the command
`string_diagram mulLeftRead := mulLeftHom` reads its diagram, and the theorem says that the drawn
diagram `mulLeft` is this one and that its value is the morphism, in each monoidal category and for
each monoid object. The equations between the diagrams are Mathlib's laws of the morphisms.

## Main results

* `monoidObject_spec`: `MonObj.mul_assoc`, `MonObj.one_mul`, `MonObj.mul_one`.
* `hopfObject_spec`: `BimonObj.mul_comul`, `HopfObj.antipode_left`, `HopfObj.antipode_right`.
* `dualAndBraiding_spec`: `ExactPairing.evaluation_coevaluation`, `BraidedCategory.yang_baxter`.
* `spectralGrading_spec`: the arrows of the pages 2 and 3 are the pairs of places that the complex
  shapes of `CohomologicalSpectralSequence` relate.
-/

universe v u

namespace PILeanMathlib.Examples

open CategoryTheory MonoidalCategory
open PILean PILean.Picture PILean.Algebra
open PILean.Algebra.StringDiagram (equation cap cup box braid Legend)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### A monoid object -/

section Monoid

open MonObj

/-- The product of three factors, the first two of them first. -/
def mulLeftHom (M : C) [MonObj M] : (M ⊗ M) ⊗ M ⟶ M := μ[M] ▷ M ≫ μ[M]

/-- The product of three factors, the last two of them first. -/
def mulRightHom (M : C) [MonObj M] : (M ⊗ M) ⊗ M ⟶ M := (α_ M M M).hom ≫ M ◁ μ[M] ≫ μ[M]

/-- The unit times `M`. -/
def oneMulHom (M : C) [MonObj M] : 𝟙_ C ⊗ M ⟶ M := η[M] ▷ M ≫ μ[M]

/-- `M` times the unit. -/
def mulOneHom (M : C) [MonObj M] : M ⊗ 𝟙_ C ⟶ M := M ◁ η[M] ≫ μ[M]

/-- `mulLeftHom`, read. -/
string_diagram mulLeftRead := mulLeftHom

/-- `mulRightHom`, read. -/
string_diagram mulRightRead := mulRightHom

/-- `oneMulHom`, read. -/
string_diagram oneMulRead := oneMulHom

/-- `mulOneHom`, read. -/
string_diagram mulOneRead := mulOneHom

end Monoid

/-- The picture shows the diagrams that are read from the morphisms `mulLeftHom`, `mulRightHom`,
`oneMulHom` and `mulOneHom`. In each monoidal category and for each monoid object `M`, the values of
the diagrams, with the legends that the reader makes, are these morphisms. The two products of three
factors are equal, and the products with the unit are the unitors, whose diagram is a wire. -/
theorem monoidObject_spec :
    monoidObject = {
      title := "The laws of a monoid object"
      description := "Two equations of string diagrams, read from the top down: the two products \
        of three factors are equal, and a unit, a small circle, on either side of a wire can be \
        removed."
      unit := some 34
      elems :=
        [ equation [mulLeft, mulRight],
          equation [oneMul, .id ["M"], mulOne] |>.shift (15 / 2, 0) ] } ∧
      (mulLeftRead = mulLeft ∧ mulRightRead = mulRight ∧ oneMulRead = oneMul ∧
        mulOneRead = mulOne) ∧
      (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) [MonObj M],
        let m : FreeMonoidalCategory Wire := .of "M"
        (mulLeftRead.legend M).Shows (a := .tensor (.tensor m m) m) (b := m) (mulLeftHom M)
          mulLeft ∧
        (mulRightRead.legend M).Shows (a := .tensor (.tensor m m) m) (b := m) (mulRightHom M)
          mulRight ∧
        (oneMulRead.legend M).Shows (a := .tensor .unit m) (b := m) (oneMulHom M) oneMul ∧
        (mulOneRead.legend M).Shows (a := .tensor m .unit) (b := m) (mulOneHom M) mulOne ∧
        (oneMulRead.legend M).Shows (a := .tensor .unit m) (b := m) (λ_ M).hom (.id ["M"]) ∧
        (mulOneRead.legend M).Shows (a := .tensor m .unit) (b := m) (ρ_ M).hom (.id ["M"]) ∧
        mulLeftHom M = mulRightHom M ∧ oneMulHom M = (λ_ M).hom ∧ mulOneHom M = (ρ_ M).hom) ∧
      figure_pins% monoidObject := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, by figure_pins⟩
  intro C _ _ M _
  exact ⟨mulLeftRead.shows M, mulRightRead.shows M, oneMulRead.shows M, mulOneRead.shows M,
    Legend.shows_leftUnitor_hom (L := oneMulRead.legend M) (.of "M"),
    Legend.shows_rightUnitor_hom (L := mulOneRead.legend M) (.of "M"),
    MonObj.mul_assoc M, MonObj.one_mul M, MonObj.mul_one M⟩

figure_links monoidObject monoidObject_spec

/-! ### A Hopf object -/

section Hopf

open MonObj ComonObj HopfObj

variable [BraidedCategory C]

/-- A product, and then the comultiplication. -/
def mulComulHom (H : C) [BimonObj H] : H ⊗ H ⟶ H ⊗ H := μ[H] ≫ Δ[H]

/-- The comultiplication of two factors, and then the products of the parts. -/
def comulMulHom (H : C) [BimonObj H] : H ⊗ H ⟶ H ⊗ H :=
  (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (μ[H] ⊗ₘ μ[H])

/-- The antipode on the left strand between the comultiplication and the multiplication. -/
def antipodeLeftHom (H : C) [HopfObj H] : H ⟶ H := Δ[H] ≫ 𝒮[H] ▷ H ≫ μ[H]

/-- The antipode on the right strand. -/
def antipodeRightHom (H : C) [HopfObj H] : H ⟶ H := Δ[H] ≫ H ◁ 𝒮[H] ≫ μ[H]

/-- The counit, and then the unit. -/
def counitUnitHom (H : C) [HopfObj H] : H ⟶ H := ε[H] ≫ η[H]

/-- `mulComulHom`, read. -/
string_diagram mulComulRead := mulComulHom

/-- `comulMulHom`, read. -/
string_diagram comulMulRead := comulMulHom

/-- `antipodeLeftHom`, read. -/
string_diagram antipodeLeftRead := antipodeLeftHom

/-- `antipodeRightHom`, read. -/
string_diagram antipodeRightRead := antipodeRightHom

/-- `counitUnitHom`, read. -/
string_diagram counitUnitRead := counitUnitHom

end Hopf

/-- The picture shows the diagrams that are read from the two sides of `BimonObj.mul_comul`, one of
the four laws of a bimonoid object, and from the three sides of the law of the antipode. In each
braided category and for each Hopf object `H`, the values of the diagrams are these morphisms, and
the sides are equal. -/
theorem hopfObject_spec :
    hopfObject = {
      title := "Two laws of a Hopf object"
      description := "Two equations of string diagrams. A product that splits is equal to two \
        splits, a crossing and two products. A split, a box S on the left or on the right strand \
        and a product are equal to a wire that is cut by a counit and a unit."
      unit := some 34
      elems :=
        [ equation [mulComul, comulMul],
          equation [antipodeLeft, counitUnit, antipodeRight] |>.shift (8, 0) ] } ∧
      (mulComulRead = mulComul ∧ comulMulRead = comulMul ∧ antipodeLeftRead = antipodeLeft ∧
        counitUnitRead = counitUnit ∧ antipodeRightRead = antipodeRight) ∧
      (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (H : C) [HopfObj H],
        let h : FreeMonoidalCategory Wire := .of "H"
        (mulComulRead.legend H).Shows (a := .tensor h h) (b := .tensor h h) (mulComulHom H)
          mulComul ∧
        (comulMulRead.legend H).Shows (a := .tensor h h) (b := .tensor h h) (comulMulHom H)
          comulMul ∧
        (antipodeLeftRead.legend H).Shows (a := h) (b := h) (antipodeLeftHom H) antipodeLeft ∧
        (counitUnitRead.legend H).Shows (a := h) (b := h) (counitUnitHom H) counitUnit ∧
        (antipodeRightRead.legend H).Shows (a := h) (b := h) (antipodeRightHom H) antipodeRight ∧
        mulComulHom H = comulMulHom H ∧ antipodeLeftHom H = counitUnitHom H ∧
        antipodeRightHom H = counitUnitHom H) ∧
      figure_pins% hopfObject := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, by figure_pins⟩
  intro C _ _ _ H _
  exact ⟨mulComulRead.shows H, comulMulRead.shows H, antipodeLeftRead.shows H,
    counitUnitRead.shows H, antipodeRightRead.shows H, BimonObj.mul_comul H,
    HopfObj.antipode_left H, HopfObj.antipode_right H⟩

figure_links hopfObject hopfObject_spec

/-! ### Duals and braidings -/

section Braided

/-- The wire of `X` goes down, up as the wire of its right dual, and down again. -/
def zigzagHom (X : C) [HasRightDual X] : 𝟙_ C ⊗ X ⟶ X ⊗ 𝟙_ C :=
  η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ

variable [BraidedCategory C]

/-- Three objects are braided, the first two first. -/
def braidLeftHom (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ Y ⊗ X :=
  (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫
    (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom

/-- Three objects are braided, the last two first. -/
def braidRightHom (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ Y ⊗ X :=
  (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
    Z ◁ (β_ X Y).hom

/-- `zigzagHom`, read. -/
string_diagram zigzagRead := zigzagHom

/-- `braidLeftHom`, read. -/
string_diagram braidLeftRead := braidLeftHom

/-- `braidRightHom`, read. -/
string_diagram braidRightRead := braidRightHom

end Braided

/-- The picture shows the diagrams that are read from `zigzagHom`, `braidLeftHom` and
`braidRightHom`. The values of the diagrams are these morphisms. The bent wire is the composite of
two unitors, whose diagram is a wire: this is one of the two identities of a dual pair. The two
braidings are equal. -/
theorem dualAndBraiding_spec :
    dualAndBraiding = {
      title := "A dual pair and the Yang–Baxter equation"
      description := "On the left a bent wire that is equal to a straight one. On the right two \
        ways in which three colored wires cross, with an equals sign between them."
      unit := some 40
      elems :=
        [ equation [zigzag, .id ["X"]] (directed := true),
          equation (accents := wireInks) [braidLeft, braidRight] |>.shift (11 / 2, 1 / 2) ] } ∧
      wireInks = [("X", 0), ("Y", 1), ("Z", 2)] ∧
      (zigzagRead = zigzag ∧ braidLeftRead = braidLeft ∧ braidRightRead = braidRight) ∧
      (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) [HasRightDual X],
        let x : FreeMonoidalCategory Wire := .of "X"
        (zigzagRead.legend X).Shows (a := .tensor .unit x) (b := .tensor x .unit) (zigzagHom X)
          zigzag ∧
        (zigzagRead.legend X).Shows (a := .tensor .unit x) (b := .tensor x .unit)
          ((λ_ X).hom ≫ (ρ_ X).inv) (.id ["X"]) ∧
        zigzagHom X = (λ_ X).hom ≫ (ρ_ X).inv) ∧
      (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (X Y Z : C),
        let x : FreeMonoidalCategory Wire := .of "X"
        let y : FreeMonoidalCategory Wire := .of "Y"
        let z : FreeMonoidalCategory Wire := .of "Z"
        (braidLeftRead.legend X Y Z).Shows (a := .tensor (.tensor x y) z)
          (b := .tensor z (.tensor y x)) (braidLeftHom X Y Z) braidLeft ∧
        (braidRightRead.legend X Y Z).Shows (a := .tensor (.tensor x y) z)
          (b := .tensor z (.tensor y x)) (braidRightHom X Y Z) braidRight ∧
        braidLeftHom X Y Z = braidRightHom X Y Z) ∧
      figure_pins% dualAndBraiding := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, ?_, by figure_pins⟩
  · intro C _ _ X _
    refine ⟨zigzagRead.shows X, ?_, ExactPairing.evaluation_coevaluation X Xᘁ⟩
    exact ((Legend.shows_leftUnitor_hom (L := zigzagRead.legend X) (.of "X")).comp
      (Legend.shows_rightUnitor_inv (L := zigzagRead.legend X) (.of "X"))).of_rows rfl
  · intro C _ _ _ X Y Z
    refine ⟨braidLeftRead.shows X Y Z, braidRightRead.shows X Y Z, ?_⟩
    rw [braidRightHom, ← BraidedCategory.yang_baxter, Iso.hom_inv_id_assoc]
    rfl

figure_links dualAndBraiding dualAndBraiding_spec

/-! ### The pages of a spectral sequence -/

/-- The places are those of the first quadrant up to `(5, 3)`. -/
theorem mem_quadrant (x : ℤ × ℤ) : x ∈ quadrant ↔ 0 ≤ x.1 ∧ x.1 ≤ 5 ∧ 0 ≤ x.2 ∧ x.2 ≤ 3 := by
  have h : ∀ y ∈ quadrant, 0 ≤ y.1 ∧ y.1 ≤ 5 ∧ 0 ≤ y.2 ∧ y.2 ≤ 3 := by decide +kernel
  refine ⟨h x, ?_⟩
  obtain ⟨p, q⟩ := x
  rintro ⟨h₁, h₂, h₃, h₄⟩
  dsimp only at h₁ h₂ h₃ h₄
  interval_cases p <;> interval_cases q <;> decide +kernel

/-- The picture shows `SpectralPage.cohomological r quadrant` for `r = 2` and `r = 3`. An arrow
goes from place `i` to place `j` exactly when the complex shape of that page of Mathlib's
`CohomologicalSpectralSequence` relates the two places. So between two of these places, a
differential of such a page is zero if it has no arrow (`SpectralPage.arrow_of_d_ne_zero`). -/
theorem spectralGrading_spec :
    spectralGrading = {
      title := "Where the differentials of two pages can be"
      description := "Two grids of dots. On the page 2 the arrows go two steps to the right and \
        one down, and on the page 3 three steps to the right and two down."
      width := 560
      elems :=
        [ (quadrantPage 2).draw .dots,
          (quadrantPage 3).draw .dots |>.shift (8, 0) ] } ∧
      (∀ x, x ∈ quadrant ↔ 0 ≤ x.1 ∧ x.1 ≤ 5 ∧ 0 ≤ x.2 ∧ x.2 ≤ 3) ∧
      quadrantPage 2 = SpectralPage.cohomological 2 quadrant ∧
      quadrantPage 3 = SpectralPage.cohomological 3 quadrant ∧
      (∀ r i j, (i, j) ∈ (SpectralPage.cohomological r quadrant).arrows ↔
        ∃ x y, quadrant[i]? = some x ∧ quadrant[j]? = some y ∧
          (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel x y) ∧
      figure_pins% spectralGrading := by
  refine ⟨rfl, mem_quadrant, ?_, ?_,
    fun r i j => SpectralPage.mem_arrows_cohomological r quadrant i j,
    by figure_pins⟩ <;> decide +kernel

figure_links spectralGrading spectralGrading_spec

end PILeanMathlib.Examples
