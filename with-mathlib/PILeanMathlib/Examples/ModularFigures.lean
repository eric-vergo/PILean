/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.ModularDomain

/-!
# Fundamental domains of congruence subgroups: the figures

The figures draw a fundamental domain of a subgroup of `SL(2, ℤ)` that Mathlib defines: `Γ(3)` in
the disk and `Γ₀(11)` in the upper half-plane. `PILeanMathlib.Examples.Modular` proves what they
show.
-/

namespace PILeanMathlib.Examples

open CongruenceSubgroup PILean PILean.Exact PILean.Hyperbolic PILean.Picture
open scoped MatrixGroups

/-- The matrices of `SL(2, ℤ)` that are the identity modulo 3. -/
abbrev levelThree : Subgroup SL(2, ℤ) := Gamma 3

/-- A fundamental domain of `Γ(3)` in the disk: twelve translates of the domain of `SL(2, ℤ)`. -/
@[figure]
def levelThreeFigure : Picture (QSqrt 3) where
  title := "A fundamental domain of Γ(3)"
  width := 420
  elems := [Modular.drawDomainDisk levelThree, Disk.boundary]

/-- The matrices of `SL(2, ℤ)` whose lower left entry is a multiple of 11. -/
abbrev levelEleven : Subgroup SL(2, ℤ) := Gamma0 11

/-- A fundamental domain of `Γ₀(11)` in the half-plane, up to the height `3/2`. -/
@[figure]
def levelElevenFigure : Picture (QSqrt 3) where
  title := "A fundamental domain of Γ₀(11)"
  width := 420
  elems := [Modular.drawDomain levelEleven (top := ⟨3 / 2, 0⟩), UHP.axis ⟨-3 / 4, 0⟩ ⟨3 / 4, 0⟩]

/-- The pictures of this module with the names of their files. -/
def modularFigures : List (String × (DrawOptions → Drawing)) :=
  [("gamma-3", (levelThreeFigure.drawing ·)), ("gamma0-11", (levelElevenFigure.drawing ·))]

end PILeanMathlib.Examples
