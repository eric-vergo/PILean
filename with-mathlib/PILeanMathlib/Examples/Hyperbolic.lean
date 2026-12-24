/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.HyperbolicFigures
import PILeanMathlib.HyperbolicPlane

/-!
# The hyperbolic plane: the theorem

`equilateralFigure` is linked by `figure_links` to a theorem in terms of Mathlib's `UpperHalfPlane`
and its metric.

## Main results

* `equilateralFigure_spec`: the three points of the figure are at equal distances. The two drawn
  circles are the spheres about `A` through `B` and about `B` through `A`, the drawn sides are the
  metric segments, and the drawn bisector consists of the points at equal distances from `A` and
  `B`.
-/

open scoped UpperHalfPlane

namespace PILeanMathlib.Examples

open PILean PILean.Hyperbolic PILean.Picture PathTrace

/-- The figure draws Euclid's construction in the hyperbolic plane: `A`, `B` and `C` are the
vertices of an equilateral triangle, and each drawn line is the set of points of `ℍ` that Mathlib's
metric gives. -/
theorem equilateralFigure_spec :
    equilateralFigure = ({
      title := "An equilateral triangle in the hyperbolic plane"
      width := 460
      elems := [
        UHP.axis (-7 / 2) (7 / 2),
        UHP.circle vertexA vertexB |>.accent 0,
        UHP.circle vertexB vertexA |>.accent 0,
        UHP.geodesic (.bisector vertexA vertexB) |>.accent 1 |>.dashed,
        UHP.segment vertexA vertexB |>.thick,
        UHP.segment vertexB vertexC |>.thick,
        UHP.segment vertexC vertexA |>.thick,
        dot (.pt vertexA) |>.label "$A$" .below,
        dot (.pt vertexB) |>.label "$B$" .right,
        dot (.pt vertexC) |>.label "$C$" .aboveLeft] } : Picture Rat) ∧
    figure_pins% equilateralFigure ∧
    equilateralFigure.problems = [] ∧ equilateralFigure.inexact = [] ∧
    ∃ A B C : ℍ, (A : ℂ) = point vertexA ∧ (B : ℂ) = point vertexB ∧ (C : ℂ) = point vertexC ∧
      dist A B = dist B C ∧ dist B C = dist C A ∧
      elem (UHP.circle vertexA vertexB) = ((↑) : ℍ → ℂ) '' Metric.sphere A (dist B A) ∧
      elem (UHP.circle vertexB vertexA) = ((↑) : ℍ → ℂ) '' Metric.sphere B (dist A B) ∧
      ∀ z : ℍ,
        ((z : ℂ) ∈ elem (UHP.segment vertexA vertexB) ↔ dist A z + dist z B = dist A B) ∧
        ((z : ℂ) ∈ elem (UHP.segment vertexB vertexC) ↔ dist B z + dist z C = dist B C) ∧
        ((z : ℂ) ∈ elem (UHP.segment vertexC vertexA) ↔ dist C z + dist z A = dist C A) ∧
        ((z : ℂ) ∈ elem (UHP.geodesic (.bisector vertexA vertexB)) ↔ dist z A = dist z B) := by
  refine ⟨rfl, by figure_pins, by decide +kernel, by decide +kernel, ?_⟩
  have hA : 0 < RealScalar.val vertexA.2 := by simp [vertexA]
  have hB : 0 < RealScalar.val vertexB.2 := by simp [vertexB]
  have hC : 0 < RealScalar.val vertexC.2 := by simp [vertexC]
  refine ⟨UHP.toHalfPlane vertexA hA, UHP.toHalfPlane vertexB hB, UHP.toHalfPlane vertexC hC,
    rfl, rfl, rfl, ?_, ?_, UHP.elem_circle _ _ hA hB (by decide),
    UHP.elem_circle _ _ hB hA (by decide), fun z =>
      ⟨UHP.mem_segment_iff _ _ hA hB z, UHP.mem_segment_iff _ _ hB hC z,
        UHP.mem_segment_iff _ _ hC hA z,
        UHP.mem_geodesic_bisector_iff _ _ hA hB ?_ (by decide +kernel) _ z⟩⟩
  · rw [UHP.dist_eq_dist_iff]
    decide +kernel
  · rw [UHP.dist_eq_dist_iff]
    decide +kernel
  · simp [vertexA, vertexB]

figure_links equilateralFigure equilateralFigure_spec

end PILeanMathlib.Examples
