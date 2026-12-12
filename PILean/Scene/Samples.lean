/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Sketch
import PILean.Picture.Samples
import PILean.Exact.Plane

/-!
# The scene model: sample scenes of the design

Six scenes written with the declarations of `PILean.Scene.Sketch`, for the design in
`docs/design/scenes.md`. They show how a scene reads. The library root does not import this
module, and nothing writes these scenes: `PILeanTest.SceneSketch` checks that they have no
problem, and states some of their times and poses.

A scene is a stage and a play. The stage is a list of elements, as in a picture; a named element
is an object. The play is a list of clips, one after the other; `together` and `lagged` group
clips, and `|>.during` and `|>.rate` change one.

## Main definitions

* `squareToCircle`, `movingAround`, `pythagoras`, `tangent`, `row`, `migration`: the samples.
* `quarterTurn`: a key-frame motion as `PILean.Plane.Motion` writes it, used as a clip.
-/

namespace PILean.Scene.Samples

open PILean.Picture PILean.Scene

/-- A square is drawn, changes into a circle, and fades out.

Manim: the example `SquareToCircle` (`Create`, `Transform`, `FadeOut`). -/
def squareToCircle : Scene Rat where
  title := "A square becomes a circle"
  stage := [ rect (.pt (-1, -1)) (.pt (1, 1)) |>.named `shape ]
  play :=
    [ create `shape,
      morph `shape (circle (.pt (0, 0)) (.pt (1, 0))),
      fadeOut `shape ]

/-- A square slides to the left, takes the color of the second accent, shrinks, and turns by a
tenth of a turn. Every pose is exact: the centers are given, and the default rate is a
polynomial.

Manim: the example `MovingAround` (`.animate.shift`, `.animate.set_fill`, `.animate.scale`,
`.animate.rotate`). -/
def movingAround : Scene Rat where
  title := "A square moves around"
  stage := [ rect (.pt (-1, -1)) (.pt (1, 1)) |>.tint |>.named `square ]
  play :=
    [ slide `square (-3, 0),
      paint `square (.accent 1),
      scaleAbout `square (-3, 0) (3 / 10),
      turnAbout `square (-3, 0) (1 / 10) ]

/-- The theorem of Pythagoras is written, one part is painted, and the formula is rearranged.
The two pause points are the two slides of the scene.

Manim: `Write`, `Scene.next_section` (the slides of `manim-slides`), `.animate.set_color` on a
part of a `MathTex`, `TransformMatchingTex`. -/
def pythagoras : Scene Rat where
  title := "The theorem of Pythagoras, rearranged"
  stage := [ formula `eq "a^2 + b^2 = c^2" ]
  play :=
    [ write `eq,
      pause `stated "The theorem of Pythagoras.",
      paint (part `eq "c^2") .highlight,
      matchTo `eq "c = \\sqrt{a^2 + b^2}" (keys := [("c^2", "c")]),
      pause `solved "The same statement, solved for $c$." ]

/-- The height of the parabola `y = x² / 4` at `x`. -/
def height (x : Rat) : Rat := x * x / 4

/-- A point of a parabola and the tangent line there follow a tracked abscissa, which goes from
`-2` to `3` and back. The label follows the point because it is placed beside it by name. The
camera moves in on the point, follows it, and moves out.

Manim: `ValueTracker`, `always_redraw`, `add_updater` (`next_to`), the rate function
`there_and_back`, `MovingCameraScene` (the example `FollowingGraphCamera`). -/
def tangent : Scene Rat where
  title := "A tangent line follows a point of a parabola"
  trackers := [(`x, -2)]
  stage :=
    [ Picture.Samples.axes 4 4 |>.named `axes,
      draw (Path.start (.pt (-4, 4)) |>.quadTo (.pt (0, -4)) (.pt (4, 4))) |>.accent 0
        |>.named `graph ]
  derived :=
    [ fun v => let x := v `x
        segment (.pt (x - 2, height x - x)) (.pt (x + 2, height x + x)) |>.accent 1
          |>.named `line,
      fun v => dot (.pt (v `x, height (v `x))) |>.named `P,
      fun _ => node `name "$P$" |>.beside `P .aboveLeft 4 ]
  play :=
    [ create `graph,
      together [fadeIn `line, fadeIn `P, fadeIn `name],
      cameraTo (-2, 1) 4,
      together
        [ set `x 3 |>.during 4 |>.rate .thereAndBack,
          follow `P |>.during 4 ],
      cameraTo (0, 0) 8 ]

/-- The names of the five dots of `row`. -/
def dots : List Lean.Name := (List.range 5).map (.num `dot)

/-- Five dots in a row appear one after the other, turn together by half a turn about the middle
of the row, and vanish one after the other. The scene ends as it starts, so it loops with a cut
(`PILeanTest.SceneSketch.row_closes`).

Manim: `LaggedStart` (`LaggedStartMap`), `AnimationGroup` of `Rotate` about a common point. -/
def row : Scene Rat where
  title := "A row of dots turns"
  stage := (List.range 5).map fun (i : Nat) => dot (.pt ((i : Rat) - 2, 0)) |>.named (.num `dot i)
  play :=
    [ lagged (1 / 5) (dots.map fadeIn),
      together (dots.map (turnAbout · (0, 0) (1 / 2))),
      lagged (1 / 5) (dots.map fadeOut) ]
  loop := some .cut

/-- A triangle that turns a quarter of a turn about the origin, as a key-frame motion of plane
figures: two key frames and one declared step. It is written as the motions of the manual and of
TDCSG are written today. -/
def quarterTurn : Plane.Motion where
  keys :=
    let key (a b c : Rat × Rat) : Plane.Figure :=
      { items := #[(Plane.Exact.polygon [a, b, c] |>.filled |>.accent 0).actor "T"] }
    #[key (1, 0) (3, 0) (1, 1), key (0, 1) (0, 3) (-1, 1)]
  captions := #["The triangle T.", "T turns a quarter about the origin."]
  steps := #[{ moves := #[("T", Plane.Exact.turnAbout ((0, 0) : Rat × Rat) (1 / 4))] }]

/-- A key-frame motion as a clip between two other clips: a title is written, the motion runs
with its own key frames, steps and proofs, and the title fades out.

This is the way of an existing motion into a scene: the motion is not rewritten. -/
def migration : Scene Rat where
  title := "A key-frame motion inside a scene"
  stage := [ formula `title "T \\mapsto R_{1/4}\\, T" |>.pos (.pt (0, 3)) ]
  play :=
    [ write `title,
      motion `turn quarterTurn,
      fadeOut `title ]

end PILean.Scene.Samples
