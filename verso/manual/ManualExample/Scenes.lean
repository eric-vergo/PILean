/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# The scenes of the example manual

`squareMoves` has pause points, whose captions a page shows under the picture as its steps;
`squareLoops` has none and loops.
-/

namespace ManualExample

open PILean PILean.Picture PILean.Scene PILean.Trust

/-- The square of both scenes, centered at the origin. -/
def square : Elem Rat := box (-1, -1) (1, 1) |>.tint |>.named "square"

/-- A square slides, turns and changes its color, with a pause point after each move. -/
@[figure illustration]
def squareMoves : Scene Rat where
  title := "A square moves"
  description := "A square slides three units to the left, turns by an eighth of a turn about its \
    center and changes its color."
  stage := [square]
  poster := some 2
  play :=
    [ pause "start" "The square, centered at the origin.",
      slide "square" (-3, 0),
      pause "moved" "The center is at $(-3, 0)$.",
      turn "square" (1 / 8),
      pause "turned" "Its diagonal has length $2\\sqrt{2}$ and is upright.",
      paint "square" (.accent 1) ]

/-- A square that goes out and comes back, without a pause point. -/
@[figure illustration]
def squareLoops : Scene Rat where
  title := "A square goes out and back"
  stage := [square]
  play := [slide "square" (2, 0), slide "square" (-2, 0)]
  poster := some 1
  loop := some .cut

end ManualExample
