/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.ModularFigures

/-!
# Fundamental domains of congruence subgroups: the theorems

Each figure of `PILeanMathlib.Examples.ModularFigures` is linked by `figure_links` to a theorem that
states what it shows. There is a list `L` of twelve elements of `SL(2, ℤ)` with these properties:

* The translates `g • 𝒟` for `g` in `L` are a fundamental domain of the subgroup
  (`Modular.IsDomain`), where `𝒟` is Mathlib's fundamental domain of `SL(2, ℤ)`.
* The figure draws the region inside one outline for each `g`, then these outlines.
* The outline for `g` consists of the points of the border `g • (𝒟 \ 𝒟ᵒ)`.

The theorems are about the outlines. They do not say that the region is the union of the tiles, and
they do not state the index of the subgroup.

## Main results

* `levelThreeFigure_spec`: `Γ(3)` in the disk.
* `levelElevenFigure_spec`: `Γ₀(11)` in the half-plane, up to the height `3/2`.
-/

open scoped MatrixGroups Modular Pointwise UpperHalfPlane

namespace PILeanMathlib.Examples

open CongruenceSubgroup PILean PILean.Exact PILean.Hyperbolic PILean.Picture

/-- The figure draws a fundamental domain of `Γ(3)`, and nothing else but the unit circle. -/
theorem levelThreeFigure_spec :
    levelThreeFigure = ({
      title := "A fundamental domain of Γ(3)"
      width := 420
      elems := [Modular.drawDomainDisk levelThree, Disk.boundary] } :
        Picture (QSqrt 3)) ∧
    figure_pins% levelThreeFigure trusting Mathlib, Batteries ∧
    levelThreeFigure.problems = [] ∧ levelThreeFigure.inexact = [] ∧
    ∃ L : List SL(2, ℤ), L.length = 12 ∧ Modular.IsDomain (Gamma 3) L ∧
      Modular.drawDomainDisk levelThree =
        Modular.drawTiles true (L.map fun g =>
          Disk.polygonPath (Modular.tileDisk (Modular.ofSL g))) ∧
      ∀ g ∈ L, ∀ w : Complex.UnitDisc,
        (w : ℂ) ∈ PathTrace.path
            (Disk.polygonPath (Modular.tileDisk (Modular.ofSL g))) ↔
          w ∈ Disk.cayley '' (g • (𝒟 \ 𝒟ᵒ : Set ℍ)) := by
  refine ⟨rfl, by figure_pins, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨L, e, hL, h1, h2⟩ := Modular.drawDomainDisk_spec levelThree 12 (by decide +kernel)
  have hl : (Modular.domainTiles levelThree 12).length = 12 := by decide +kernel
  exact ⟨L, by rwa [e, List.length_map] at hl, hL, h1, h2⟩

figure_links levelThreeFigure levelThreeFigure_spec trusting Mathlib, Batteries

/-- The figure draws a fundamental domain of `Γ₀(11)` up to the height `3/2`, and nothing else but a
part of the axis. -/
theorem levelElevenFigure_spec :
    levelElevenFigure = ({
      title := "A fundamental domain of Γ₀(11)"
      width := 420
      elems := [Modular.drawDomain levelEleven (top := ⟨3 / 2, 0⟩),
        UHP.axis ⟨-3 / 4, 0⟩ ⟨3 / 4, 0⟩] } : Picture (QSqrt 3)) ∧
    figure_pins% levelElevenFigure trusting Mathlib, Batteries ∧
    levelElevenFigure.problems = [] ∧ levelElevenFigure.inexact = [] ∧
    ∃ L : List SL(2, ℤ), L.length = 12 ∧ Modular.IsDomain (Gamma0 11) L ∧
      Modular.drawDomain levelEleven (top := ⟨3 / 2, 0⟩) =
        Modular.drawTiles true (L.map fun g =>
          UHP.polygonPath (Modular.tile (Modular.ofSL g)) ⟨3 / 2, 0⟩) ∧
      ∀ g ∈ L, ∀ z : ℍ,
        (z : ℂ) ∈ PathTrace.path
            (UHP.polygonPath (Modular.tile (Modular.ofSL g)) (⟨3 / 2, 0⟩ : QSqrt 3)) ↔
          z ∈ g • (𝒟 \ 𝒟ᵒ : Set ℍ) ∧ (g 1 0 = 0 → z.im ≤ 3 / 2) := by
  refine ⟨rfl, by figure_pins, by decide +kernel, by decide +kernel, ?_⟩
  have ht : RealScalar.val (⟨3 / 2, 0⟩ : QSqrt 3) = 3 / 2 := by simp [RealScalar.val_qsqrt]
  obtain ⟨L, e, hL, h1, h2⟩ := Modular.drawDomain_spec levelEleven 12 ⟨3 / 2, 0⟩
    (by decide +kernel) (by rw [ht]; norm_num)
  have hl : (Modular.domainTiles levelEleven 12).length = 12 := by decide +kernel
  rw [ht] at h2
  exact ⟨L, by rwa [e, List.length_map] at hl, hL, h1, h2⟩

figure_links levelElevenFigure levelElevenFigure_spec trusting Mathlib, Batteries

end PILeanMathlib.Examples
