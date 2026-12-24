/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.TriangleFigures

/-!
# The figures of triangles draw Mathlib's points and circles

For each figure of `PILeanMathlib.Examples.TriangleFigures`, a theorem that determines the whole
figure and says that the points and the circles in it are those that Mathlib defines for the
triangle. The triangle has exact coordinates, and `Affine.Triangle.toReal` is the same triangle in
the Euclidean plane.

## Main results

* `centersFigure_spec`: the circumsphere, the insphere, the nine-point circle and five centers.
* `excirclesFigure_spec`: the insphere and the three exspheres.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Exact PILean.Picture PILean.Picture.Geo
open scoped PILean.Picture.ExactField

/-- **The figure of the centers draws Mathlib's circles and centers.** The three circles are the
circumsphere, the insphere and the nine-point circle of the triangle in the Euclidean plane, and the
dots are the circumcenter, the centroid, the center of the nine-point circle, the orthocenter and
the incenter. Every number in the picture is exact.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem centersFigure_spec :
    figure_pins% centersFigure trusting Mathlib ∧
    centersFigure = {
      title := "The centers and the circles of a triangle"
      elems :=
        let t := scalene.toTri
        [ t.circumcircle.draw,
          t.incircle.draw |>.accent 1,
          t.ninePointCircle.draw |>.accent 0,
          (Line.mk t.orthocenter t.circumcenter).draw (1 / 3) (1 / 3) |>.dashed,
          scalene.draw |>.thick,
          dot t.incenter |>.accent 1 |>.label "$I$" .belowLeft,
          dot t.circumcenter |>.label "$O$" .below,
          dot t.centroid |>.label "$G$" .above,
          dot t.ninePointCenter |>.accent 0 |>.label "$N$" .above,
          dot t.orthocenter |>.label "$H$" .aboveRight,
          dot (scalene.points 0) |>.label "$A$" .left,
          dot (scalene.points 1) |>.label "$B$" .right,
          dot (scalene.points 2) |>.label "$C$" .above ] } ∧
    scalene = .ofPoints (0, 0) (21, 0) (5, 12) ∧
    (∀ i, scalene.toReal.points i = realPoint (scalene.points i)) ∧
    scalene.toTri.circumcircle.toSphere = scalene.toReal.circumsphere ∧
    scalene.toTri.incircle.toSphere = scalene.toReal.insphere ∧
    scalene.toTri.ninePointCircle.toSphere = scalene.toReal.ninePointCircle ∧
    realPoint scalene.toTri.circumcenter = scalene.toReal.circumcenter ∧
    realPoint scalene.toTri.centroid = scalene.toReal.centroid ∧
    realPoint scalene.toTri.ninePointCenter = scalene.toReal.ninePointCircle.center ∧
    realPoint scalene.toTri.orthocenter = scalene.toReal.orthocenter ∧
    realPoint scalene.toTri.incenter = scalene.toReal.incenter ∧
    centersFigure.problems = [] ∧ centersFigure.inexact = [] := by
  have h := scalene.toTri_ok
  exact ⟨by figure_pins, rfl, rfl, scalene.toReal_points, Tri.circumcircle_eq _ h,
    Tri.incircle_eq _ h (by decide +kernel), Tri.ninePointCircle_eq _ h, Tri.circumcenter_eq _ h,
    Tri.centroid_eq _ h, Tri.ninePointCenter_eq _ h, Tri.orthocenter_eq _ h,
    Tri.incenter_eq _ h _, by decide +kernel⟩

figure_links centersFigure centersFigure_spec trusting Mathlib

/-- **The figure of the excircles draws Mathlib's exspheres.** The four circles are the insphere and
the exspheres opposite to the three vertices, and the dots are their centers. The coordinates are in
the field `ℚ(√3)`, and every number in the picture is exact.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem excirclesFigure_spec :
    figure_pins% excirclesFigure trusting Mathlib ∧
    excirclesFigure = {
      title := "The four circles that touch the lines of a triangle"
      elems :=
        let t := equilateral.toTri
        [ t.incircle.draw |>.tint (.accent 1) |>.accent 1,
          (Line.mk t.a t.b).draw (2 / 3) (2 / 3),
          (Line.mk t.b t.c).draw (2 / 3) (2 / 3),
          (Line.mk t.c t.a).draw (2 / 3) (2 / 3),
          (t.excircle 0).draw |>.accent 0,
          (t.excircle 1).draw |>.accent 0,
          (t.excircle 2).draw |>.accent 0,
          polygon [t.excenter 0, t.excenter 1, t.excenter 2] |>.faint |>.dashed,
          equilateral.draw |>.thick,
          dot t.incenter |>.label "$I$" .above,
          dot (t.excenter 0) |>.label "$I_A$" .right,
          dot (t.excenter 1) |>.label "$I_B$" .left,
          dot (t.excenter 2) |>.label "$I_C$" .below ] } ∧
    equilateral = .ofPoints (0, 0) (6, 0) (3, ⟨0, 3⟩) ∧
    (∀ i, equilateral.toReal.points i = realPoint (equilateral.points i)) ∧
    equilateral.toTri.incircle.toSphere = equilateral.toReal.insphere ∧
    (∀ i, (equilateral.toTri.excircle i).toSphere = equilateral.toReal.exsphere {i}) ∧
    realPoint equilateral.toTri.incenter = equilateral.toReal.incenter ∧
    realPoint (equilateral.toTri.excenter 0) = equilateral.toReal.excenter {0} ∧
    realPoint (equilateral.toTri.excenter 1) = equilateral.toReal.excenter {1} ∧
    realPoint (equilateral.toTri.excenter 2) = equilateral.toReal.excenter {2} ∧
    excirclesFigure.problems = [] ∧ excirclesFigure.inexact = [] := by
  have h := equilateral.toTri_ok
  have hs : ∀ i, (equilateral.toTri.excenter? i).isSome = true := by decide +kernel
  exact ⟨by figure_pins, rfl, rfl, equilateral.toReal_points,
    Tri.incircle_eq _ h (by decide +kernel), fun i => Tri.excircle_eq _ h i (hs i),
    Tri.incenter_eq _ h _, Tri.excenter_eq _ h 0 _, Tri.excenter_eq _ h 1 _,
    Tri.excenter_eq _ h 2 _, by decide +kernel⟩

figure_links excirclesFigure excirclesFigure_spec trusting Mathlib

end PILeanMathlib.Examples
