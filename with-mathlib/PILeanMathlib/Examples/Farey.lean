/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.FareyFigures

/-!
# A continued fraction in the Farey tessellation: the theorem

`continuedFractionFigure` is linked by `figure_links` to a theorem in terms of Mathlib's continued
fractions (`GenContFract.of`) and of its action of `SL(2, ℤ)` on the half-plane.

## Main results

* `continuedFractionFigure_spec`: the thin sides join the pairs of neighbors among the fractions
  from 0 to 1 with denominators up to 8. The thick sides join each convergent of `8 / 13` to the
  next, up to the last one, `8 / 13`. Every drawn side is the image of the imaginary axis under an
  element of `SL(2, ℤ)`.
-/

open scoped MatrixGroups Pointwise UpperHalfPlane

namespace PILeanMathlib.Examples

open PILean PILean.Hyperbolic PILean.Picture PathTrace

/-- The figure draws the continued fraction of `8 / 13` as a path of sides of the Farey
tessellation. -/
theorem continuedFractionFigure_spec :
    continuedFractionFigure = ({
      title := "The continued fraction of 8/13 in the Farey tessellation"
      width := 720
      elems := [
        Modular.drawFarey 8 |>.thin,
        Modular.drawConvergents ratio |>.accent 1 |>.thick,
        UHP.axis (-1 / 20) (21 / 20),
        dot (.pt (0, 0)) |>.label "$0$" .below,
        dot (.pt (1, 0)) |>.label "$1$" .below,
        dot (.pt (1 / 2, 0)) |>.label "$1/2$" .below,
        dot (.pt (2 / 3, 0)) |>.label "$2/3$" .belowRight,
        dot (.pt (3 / 5, 0)) |>.label "$3/5$" .belowLeft,
        dot (.pt (8 / 13, 0)) |>.label "$8/13$" .below] } : Picture Rat) ∧
    figure_pins% continuedFractionFigure trusting Mathlib, Batteries ∧
    continuedFractionFigure.problems = [] ∧ continuedFractionFigure.inexact = [] ∧
    -- the thin sides
    Modular.drawFarey (K := Rat) 8 =
      .scope {} ((Modular.fareySides 8).map fun s => Modular.farey s.1 s.2) ∧
    (∀ x y : ℚ, (x, y) ∈ Modular.fareySides 8 ↔ (x ∈ Set.Icc 0 1 ∧ x.den ≤ 8) ∧
      (y ∈ Set.Icc 0 1 ∧ y.den ≤ 8) ∧ y.num * x.den - x.num * y.den = 1) ∧
    -- the thick sides
    Modular.drawConvergents (K := Rat) ratio =
      .scope {} ((Modular.convergentSteps ratio 16).map fun s => Modular.farey s.1 s.2) ∧
    (∀ s : ℚ × ℚ, s ∈ Modular.convergentSteps ratio 16 ↔
      ∃ k, ¬(GenContFract.of ratio).TerminatedAt k ∧
        s = ((GenContFract.of ratio).convs k, (GenContFract.of ratio).convs (k + 1))) ∧
    (GenContFract.of ratio).convs 5 = 8 / 13 ∧ (GenContFract.of ratio).TerminatedAt 5 ∧
    -- every side
    ∀ s ∈ Modular.fareySides 8 ++ Modular.convergentSteps ratio 16,
      ∃ g : SL(2, ℤ), ∀ z : ℍ, (z : ℂ) ∈ elem (Modular.farey s.1 s.2 : Elem Rat) ↔
        z ∈ g • {w : ℍ | w.re = 0} := by
  have h5 : (GenContFract.of ratio).TerminatedAt 5 := by decide +kernel
  refine ⟨rfl, by figure_pins, by decide +kernel, by decide +kernel, rfl,
    Modular.mem_fareySides 8, rfl, fun s => ?_, by decide +kernel, h5, fun s hs => ?_⟩
  · rw [Modular.mem_convergentSteps]
    refine ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h1, h2⟩ => ⟨k, ?_, h1, h2⟩⟩
    by_contra hk
    exact h1 (GenContFract.terminated_stable (by omega) h5)
  · apply Modular.exists_farey_eq
    rcases List.mem_append.1 hs with h | h
    · have := ((Modular.mem_fareySides 8 s.1 s.2).1 h).2.2
      omega
    · obtain ⟨k, -, h1, rfl⟩ := (Modular.mem_convergentSteps ratio 16 s).1 h
      exact Modular.convs_neighbors ratio k h1

figure_links continuedFractionFigure continuedFractionFigure_spec trusting Mathlib, Batteries

end PILeanMathlib.Examples
