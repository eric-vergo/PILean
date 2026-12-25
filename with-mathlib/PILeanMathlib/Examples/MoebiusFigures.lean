/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.MoebiusDrawings

/-!
# The powers of a hyperbolic map: the figure

The map `z ↦ (13 z + 5) / (5 z + 13)` moves the points of the upper half-plane from `-1` to `1`. The
figure draws a circle, a segment and a quadrilateral, and their images under the powers of the map.
This module imports nothing from Mathlib, so the program that draws the figure does not contain it.
`PILeanMathlib.Examples.Moebius` proves what the figure shows.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Hyperbolic PILean.Picture

/-- The matrix of the map `z ↦ (13 z + 5) / (5 z + 13)`. -/
def slide : Mob Rat := ⟨13, 5, 5, 13⟩

/-- The center of the circle: the point `i`. -/
def slideCenter : Rat × Rat := (0, 1)

/-- A point of the circle: the point `3 i / 2`. -/
def slideRim : Rat × Rat := (0, 3 / 2)

/-- The first end of the segment, a point of the circle. -/
def slideStart : Rat × Rat := (-5 / 13, 12 / 13)

/-- The second end of the segment, the image of the first. -/
def slideEnd : Rat × Rat := (5 / 13, 12 / 13)

/-- The vertices of the quadrilateral. The map takes its left side to its
right side. -/
def slideTile : List (Rat × Rat) :=
  [(-25 / 101, 48 / 101), (-25 / 29, 48 / 29), (25 / 29, 48 / 29),
    (25 / 101, 48 / 101)]

/-- The exponents of the powers in the figure. -/
def slidePowers : List Int := [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5]

/-- A circle and a quadrilateral (both in the accent 1) and a segment, with
their images under the powers from `-5` to `5` of the map `z ↦ (13 z + 5) /
(5 z + 13)`. Each circle touches the next, and each segment ends where the
next one starts. -/
@[figure]
def slideFigure : Picture Rat where
  title := "The powers of a hyperbolic map"
  width := 640
  elems :=
    (UHP.polygon slideTile |>.tint (.accent 1) |>.noStroke) ::
    slidePowers.map (fun k => (slide.zpow k).polygon slideTile |>.thin) ++
    slidePowers.map (fun k => (slide.zpow k).circle slideCenter slideRim
      |>.accent (if k = 0 then 1 else 0) |>.thick) ++
    slidePowers.map (fun k => (slide.zpow k).segment slideStart slideEnd
      |>.thick) ++
    [UHP.axis (-5 / 4) (5 / 4),
      dot (.pt (-1, 0)) |>.label "$-1$" .below,
      dot (.pt (1, 0)) |>.label "$1$" .below]

/-- The pictures of this module with the names of their files. -/
def moebiusPictures : Array (String × Picture Rat) :=
  #[("moebius-powers", slideFigure)]

end PILeanMathlib.Examples
