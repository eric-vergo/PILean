/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.MoebiusFigures
import PILeanMathlib.MoebiusMap

/-!
# The powers of a hyperbolic map: the theorem

`slideFigure` is linked by `figure_links` to a theorem in terms of Mathlib's `UpperHalfPlane`, its
metric, and the action of `GL(2, ℝ)`.

## Main results

* `slideFigure_spec`: the drawn circles, segments and outlines are the images of one circle, one
  segment and one outline under the powers of one element `g` of `GL(2, ℝ)`. The segments follow
  each other, and the distance between the centers of two circles that follow each other is the sum
  of their radii.
-/

open scoped Pointwise UpperHalfPlane

namespace PILeanMathlib.Examples

open PILean PILean.Hyperbolic PILean.Picture PathTrace

theorem slide_det : 0 < RealScalar.val slide.det := by
  rw [← RealScalar.pos_iff]
  decide +kernel

/-- The figure draws the images of a circle, a segment and a quadrilateral under the powers of an
element of `GL(2, ℝ)` that acts by `z ↦ (13 z + 5) / (5 z + 13)`. -/
theorem slideFigure_spec :
    slideFigure = ({
      title := "The powers of a hyperbolic map"
      width := 640
      elems :=
        (UHP.polygon slideTile |>.tint (.accent 1) |>.noStroke) ::
        slidePowers.map (fun k => (slide.zpow k).polygon slideTile |>.thin) ++
        slidePowers.map (fun k => (slide.zpow k).circle slideCenter slideRim
          |>.accent (if k = 0 then 1 else 0) |>.thick) ++
        slidePowers.map (fun k => (slide.zpow k).segment slideStart slideEnd |>.thick) ++
        [UHP.axis (-5 / 4) (5 / 4),
          dot (.pt (-1, 0)) |>.label "$-1$" .below,
          dot (.pt (1, 0)) |>.label "$1$" .below] } : Picture Rat) ∧
    figure_pins% slideFigure ∧
    slideFigure.problems = [] ∧ slideFigure.inexact = [] ∧
    ∃ (g : GL (Fin 2) ℝ) (O A B : ℍ), g.val = !![13, 5; 5, 13] ∧
      (O : ℂ) = point slideCenter ∧ (A : ℂ) = point slideStart ∧ (B : ℂ) = point slideEnd ∧
      (∀ k : ℤ, elem ((slide.zpow k).circle slideCenter slideRim) =
        ((↑) : ℍ → ℂ) '' Metric.sphere (g ^ k • O) (Real.log (3 / 2))) ∧
      (∀ k : ℤ, elem ((slide.zpow k).segment slideStart slideEnd) =
        ((↑) : ℍ → ℂ) '' (g ^ k • {z : ℍ | dist A z + dist z B = dist A B})) ∧
      (∀ k : ℤ, elem ((slide.zpow k).polygon slideTile) =
        ((↑) : ℍ → ℂ) '' (g ^ k • ((↑) ⁻¹' elem (UHP.polygon slideTile) : Set ℍ))) ∧
      (∀ k : ℤ, dist (g ^ k • O) (g ^ (k + 1) • O) = Real.log (3 / 2) + Real.log (3 / 2)) ∧
      ∀ k : ℤ, g ^ k • B = g ^ (k + 1) • A := by
  refine ⟨rfl, by figure_pins, by decide +kernel, by decide +kernel, ?_⟩
  have hO : 0 < RealScalar.val slideCenter.2 := by simp [slideCenter]
  have hP : 0 < RealScalar.val slideRim.2 := by simp [slideRim]
  have hA : 0 < RealScalar.val slideStart.2 := by simp [slideStart]
  have hB : 0 < RealScalar.val slideEnd.2 := by simp [slideEnd]
  have hT : ∀ p ∈ slideTile, 0 < RealScalar.val p.2 := by
    simp only [slideTile, List.forall_mem_cons]
    norm_num
  have hm := slide_det
  have hne : slideCenter ≠ slideRim := by decide +kernel
  set g := UHP.toGL slide hm with hg
  have hk : ∀ k : ℤ, 0 < (g ^ k).det.val := fun k => by
    rw [hg, ← UHP.toGL_zpow]
    exact UHP.det_toGL_pos _ _
  have hr : dist (UHP.toHalfPlane slideRim hP) (UHP.toHalfPlane slideCenter hO) =
      Real.log (3 / 2) := by
    rw [UpperHalfPlane.dist_of_re_eq (z := UHP.toHalfPlane slideRim hP)
      (w := UHP.toHalfPlane slideCenter hO) rfl]
    have h1 : (UHP.toHalfPlane slideRim hP).im = 3 / 2 := by
      change RealScalar.val slideRim.2 = _
      simp [slideRim]
    have h2 : (UHP.toHalfPlane slideCenter hO).im = 1 := by
      change RealScalar.val slideCenter.2 = _
      simp [slideCenter]
    rw [h1, h2, Real.log_one, Real.dist_eq, sub_zero, abs_of_pos (Real.log_pos (by norm_num))]
  refine ⟨g, UHP.toHalfPlane slideCenter hO, UHP.toHalfPlane slideStart hA,
    UHP.toHalfPlane slideEnd hB, ?_, rfl, rfl, rfl, fun k => ?_, fun k => ?_, fun k => ?_,
    fun k => ?_, fun k => ?_⟩
  · change !![RealScalar.val slide.a, RealScalar.val slide.b; RealScalar.val slide.c,
      RealScalar.val slide.d] = _
    simp [slide]
  · have hOP : ∀ p ∈ [slideCenter, slideRim], 0 < RealScalar.val p.2 :=
      List.forall_mem_cons.2 ⟨hO, List.forall_mem_singleton.2 hP⟩
    rw [Mob.circle, Mob.checked_eq _ (UHP.det_zpow_pos _ hm k) hOP,
      UHP.elem_circle _ _ (UHP.act_im_pos _ (UHP.det_zpow_pos _ hm k) hO)
        (UHP.act_im_pos _ (UHP.det_zpow_pos _ hm k) hP)
        (UHP.act_ne _ (UHP.det_zpow_pos _ hm k) hO hP hne),
      UHP.toHalfPlane_act _ (UHP.det_zpow_pos _ hm k), UHP.toHalfPlane_act _
        (UHP.det_zpow_pos _ hm k) _ hP, UHP.toGL_zpow slide hm, UHP.dist_smul (hk k), hr]
  · rw [Mob.elem_segment _ (UHP.det_zpow_pos _ hm k) _ _ hA hB, UHP.toGL_zpow slide hm,
      UHP.elem_segment _ _ hA hB, Set.preimage_image_eq _ UpperHalfPlane.coe_injective]
  · rw [Mob.elem_polygon _ (UHP.det_zpow_pos _ hm k) _ hT, UHP.toGL_zpow slide hm]
  · rw [zpow_add_one, mul_smul, UHP.dist_smul (hk k), ← UHP.toHalfPlane_act slide hm _ hO]
    have hl : 0 ≤ Real.log (3 / 2) + Real.log (3 / 2) := by
      have := Real.log_nonneg (x := 3 / 2) (by norm_num)
      positivity
    rw [← abs_of_nonneg (dist_nonneg (x := UHP.toHalfPlane slideCenter hO)), ← abs_of_nonneg hl]
    apply le_antisymm <;> rw [← Real.cosh_le_cosh, ← UHP.val_cosh, ← Real.log_mul (by norm_num)
      (by norm_num), Real.cosh_log (by norm_num),
      show UHP.cosh slideCenter (slide.act slideCenter) = 97 / 72 by decide +kernel] <;>
      norm_num
  · rw [zpow_add_one, mul_smul, ← UHP.toHalfPlane_act slide hm _ hA]
    congr 1
    exact UpperHalfPlane.ext (congrArg point (show slideEnd = slide.act slideStart by
      decide +kernel))

figure_links slideFigure slideFigure_spec

end PILeanMathlib.Examples
