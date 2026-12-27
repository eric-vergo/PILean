/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Topology.Path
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

end PILean.PictureNames
