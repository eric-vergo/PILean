/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Topology.Path
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PILean.Picture

/-!
# The picture core beside Mathlib

A check that a file can import Mathlib, open `PILean.Picture` and write a picture without a
clash of names. Mathlib has `Path` (a continuous path between two points) and `midpoint` at the
top; the picture core has `PILean.Picture.Path`, and keeps its geometry in `PILean.Picture.Geo`
and its helpers in sub-namespaces, so that opening `PILean.Picture` brings no general name into
scope.

## Main definitions

* `PILean.PictureNames.lens`: a picture written with both libraries open.

## Main results

* `PILean.PictureNames.lens_exact`: the picture has no problem and no floating part.
* `PILean.PictureNames.midpoint_real`, `PILean.PictureNames.path_refl`: Mathlib's `midpoint` and
  `Path` mean what they mean without the picture core.
-/

namespace PILean.PictureNames

open PILean PILean.Picture Real

/-- A picture with paths, a disk about a point, literal points and a construction of the picture
core's geometry, written with Mathlib imported and `PILean.Picture` open. -/
def lens : Picture Rat where
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let a := Path.disk A 5
    let b := Path.disk B 5
    [ fill (a ∩ b),
      draw a |>.named "a",
      draw b |>.named "b",
      coord "X" (.meet "a" "b"),
      draw (Path.start at(0, 0) |>.lineTo "X" |>.lineTo (Geo.midpoint A B) |>.close),
      dot (Geo.foot (3, 4) A B) ]

/-- The picture has no problem and no floating part. -/
theorem lens_exact : lens.problems = [] ∧ lens.inexact = [] := by decide +kernel

/-- Mathlib's `midpoint` is Mathlib's, with the picture core open. -/
theorem midpoint_real : midpoint ℝ (0 : ℝ) 2 = 1 := by
  simp [midpoint_eq_smul_add]

/-- Mathlib's `Path` is Mathlib's, with the picture core open. -/
theorem path_refl (x : ℝ) : (Path.refl x) 0 = x := by simp

/-- A variable with the name `p` before a parenthesis, and a hypothesis used with `at`, read as
they do without the picture core. -/
theorem names_unchanged (p : ℕ → ℕ) (h : p 0 = 1) (k : 1 = 2 - 1) : p (0) = 2 - 1 := by
  rw [k] at h
  simpa using h

end PILean.PictureNames
