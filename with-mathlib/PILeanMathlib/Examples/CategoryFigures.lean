/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.SpectralSequence
import PILean.Algebra.StringDiagram
import PILean.Picture
import PILean.Trust.Attr

/-!
# Pictures of categories and Mathlib's objects: the pictures

The pictures, built from plain data with PILean only: this module imports nothing from Mathlib, so
the program that draws them does not contain it. `PILeanMathlib.Examples.Category` reads the same
diagrams from morphisms of Mathlib and proves that each has the value of its morphism.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.Algebra
open scoped PILean.Algebra.StringDiagram
open PILean.Algebra.StringDiagram (equation cap cup box braid)

/-! ### A monoid object -/

/-- The multiplication of a monoid object `M`. -/
def mulPiece : StringDiagram ["M", "M"] ["M"] := .spider ["M", "M"] ["M"]

/-- The unit of a monoid object `M`. -/
def onePiece : StringDiagram [] ["M"] := .spider [] ["M"] true

/-- The product of three factors, the first two of them first. -/
def mulLeft : StringDiagram ["M", "M", "M"] ["M"] := (mulPiece ⊗ .id ["M"]) ≫ mulPiece

/-- The product of three factors, the last two of them first. -/
def mulRight : StringDiagram ["M", "M", "M"] ["M"] := (.id ["M"] ⊗ mulPiece) ≫ mulPiece

/-- The unit times `M`. -/
def oneMul : StringDiagram ["M"] ["M"] := (onePiece ⊗ .id ["M"]) ≫ mulPiece

/-- `M` times the unit. -/
def mulOne : StringDiagram ["M"] ["M"] := (.id ["M"] ⊗ onePiece) ≫ mulPiece

/-- The laws of a monoid object of a monoidal category. -/
@[figure]
def monoidObject : Picture Rat where
  title := "The laws of a monoid object"
  description := "Two equations of string diagrams, read from the top down: the two products of \
    three factors are equal, and a unit, a small circle, on either side of a wire can be removed."
  unit := some 34
  elems :=
    [ equation [mulLeft, mulRight],
      equation [oneMul, .id ["M"], mulOne] |>.shift (15 / 2, 0) ]

/-! ### A Hopf object -/

/-- The multiplication of `H`. -/
def hopfMul : StringDiagram ["H", "H"] ["H"] := .spider ["H", "H"] ["H"]

/-- The comultiplication of `H`. -/
def hopfComul : StringDiagram ["H"] ["H", "H"] := .spider ["H"] ["H", "H"]

/-- The antipode of `H`. -/
def antipode : StringDiagram ["H"] ["H"] := box "\\mathcal{S}" ["H"] ["H"]

/-- A product, and then the comultiplication. -/
def mulComul : StringDiagram ["H", "H"] ["H", "H"] := hopfMul ≫ hopfComul

/-- The comultiplication of two factors, and then the products of the parts. -/
def comulMul : StringDiagram ["H", "H"] ["H", "H"] :=
  (hopfComul ⊗ hopfComul) ≫ (.id ["H"] ⊗ (braid "H" "H" ⊗ .id ["H"])) ≫ (hopfMul ⊗ hopfMul)

/-- The antipode on the left strand between a comultiplication and a multiplication. -/
def antipodeLeft : StringDiagram ["H"] ["H"] := hopfComul ≫ (antipode ⊗ .id ["H"]) ≫ hopfMul

/-- The antipode on the right strand. -/
def antipodeRight : StringDiagram ["H"] ["H"] := hopfComul ≫ (.id ["H"] ⊗ antipode) ≫ hopfMul

/-- The counit, and then the unit. -/
def counitUnit : StringDiagram ["H"] ["H"] := .spider ["H"] [] true ≫ .spider [] ["H"] true

/-- Two laws of a Hopf object: the comultiplication respects the products, and the antipode, with an
equation for each side. The other laws, which concern the unit and the counit, are not drawn. -/
@[figure]
def hopfObject : Picture Rat where
  title := "Two laws of a Hopf object"
  description := "Two equations of string diagrams. A product that splits is equal to two splits, \
    a crossing and two products. A split, a box S on the left or on the right strand and a product \
    are equal to a wire that is cut by a counit and a unit."
  unit := some 34
  elems :=
    [ equation [mulComul, comulMul],
      equation [antipodeLeft, counitUnit, antipodeRight] |>.shift (8, 0) ]

/-! ### Duals and braidings -/

/-- A wire that goes down, up and down again. -/
def zigzag : StringDiagram ["X"] ["X"] :=
  (cap "X" ⊗ .id ["X"]) ≫ (.id ["X"] ⊗ cup ⟨"X", true⟩)

/-- Three wires cross, the first two first. -/
def braidLeft : StringDiagram ["X", "Y", "Z"] ["Z", "Y", "X"] :=
  (braid "X" "Y" ⊗ .id ["Z"]) ≫ (.id ["Y"] ⊗ braid "X" "Z") ≫ (braid "Y" "Z" ⊗ .id ["X"])

/-- Three wires cross, the last two first. -/
def braidRight : StringDiagram ["X", "Y", "Z"] ["Z", "Y", "X"] :=
  (.id ["X"] ⊗ braid "Y" "Z") ≫ (braid "X" "Z" ⊗ .id ["Y"]) ≫ (.id ["Z"] ⊗ braid "X" "Y")

/-- The colors of the three wires. -/
def wireInks : List (String × Nat) := [("X", 0), ("Y", 1), ("Z", 2)]

/-- One of the two identities of a dual pair and the Yang–Baxter equation. -/
@[figure]
def dualAndBraiding : Picture Rat where
  title := "A dual pair and the Yang–Baxter equation"
  description := "On the left a bent wire that is equal to a straight one. On the right two ways \
    in which three colored wires cross, with an equals sign between them."
  unit := some 40
  elems :=
    [ equation [zigzag, .id ["X"]] (directed := true),
      equation (accents := wireInks) [braidLeft, braidRight] |>.shift (11 / 2, 1 / 2) ]

/-! ### The pages of a spectral sequence -/

/-- The places of the first quadrant up to `(5, 3)`, row by row. -/
def quadrant : List (Int × Int) :=
  (List.range 4).flatMap fun q => (List.range 6).map fun p => (Int.ofNat p, Int.ofNat q)

/-- Page `r` on the first quadrant: an arrow starts at `(p, q)` when its end is a place too. -/
def quadrantPage (r : Nat) : SpectralPage :=
  .of r (quadrant.map fun p => (p, s!"E_\{{r}}^\{{p.1},{p.2}}"))
    (quadrant.filter fun p => (p.1 + r, p.2 + (1 - r)) ∈ quadrant)

/-- Where the differentials of the pages 2 and 3 can be. -/
@[figure]
def spectralGrading : Picture Rat where
  title := "Where the differentials of two pages can be"
  description := "Two grids of dots. On the page 2 the arrows go two steps to the right and one \
    down, and on the page 3 three steps to the right and two down."
  width := 560
  elems :=
    [ (quadrantPage 2).draw .dots,
      (quadrantPage 3).draw .dots |>.shift (8, 0) ]

/-- The pictures of this module with the names of their files. -/
def categoryPictures : Array (String × Picture Rat) :=
  #[("monoid-object", monoidObject), ("hopf-object", hopfObject),
    ("dual-braiding", dualAndBraiding), ("spectral-grading", spectralGrading)]

end PILeanMathlib.Examples
