/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.ModularDomain
import PILeanMathlib.MoebiusDrawings

/-!
# Images under Möbius maps

`Mob.segment`, `Mob.circle`, `Mob.bisector` and `Mob.polygon` draw the image of a segment, a circle,
a perpendicular bisector and a polygon of the upper half-plane under a matrix of positive
determinant. For an element `g` of Mathlib's `SL(2, ℤ)`, `Mob.ofSL g` is the matrix.
`Modular.drawTileImage g h` draws the image under `g` of the tile `h • 𝒟` of the modular
tessellation.

```
def images (g : SL(2, ℤ)) : Picture ℚ where
  elems := [(Mob.ofSL g).circle (0, 1) (0, 2), (Mob.ofSL g).segment (0, 1) (1, 2)]
```

## Main definitions

* `Mob.ofSL`: the matrix over the field of the picture for an element of `SL(2, ℤ)`.
* `Modular.drawTileImage`: the image of a tile.
-/

open scoped MatrixGroups

namespace PILean.Hyperbolic

open PILean.Picture PILean.Exact

namespace Mob

/-! ### The group `SL(2, ℤ)` -/

/-- The matrix over the field of the picture for an element of `SL(2, ℤ)`. -/
def ofSL {K : Type} [Scalar K] (g : SL(2, ℤ)) : Mob K := .ofInt (Modular.ofSL g)

end Mob

/-! ### Tiles of the modular tessellation -/

namespace Modular

/-- The image under `g` of the tile `h • 𝒟`, where `𝒟` is Mathlib's fundamental domain of
`SL(2, ℤ)`. An image that goes to infinity is cut at the height `top` (`Modular.drawTile`). -/
def drawTileImage (g h : SL(2, ℤ)) (top : QSqrt 3 := Scalar.ofRat 2) : Elem (QSqrt 3) :=
  drawTile (mul (ofSL g) (ofSL h)) top

end Modular

end PILean.Hyperbolic
