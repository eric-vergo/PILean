/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene
import PILean.Picture.Render
import PILean.Image.Ops

/-!
# Scenes: the samples of the design and scenes of the reel

The six sample scenes of `docs/design/scenes.md` and eight scenes of the reel
(`docs/TIKZ-RANGE.md`), written with the surface of `PILean.Scene.Build`.

## Main definitions

* `squareToCircle`, `movingAround`, `pythagoras`, `tangent`, `row`, `migration`: the samples.
* `dotOnShapes` (R-06), `linkedDots` (R-09), `groupToTarget` (R-10), `spinningLine` (R-12),
  `minimumSeeker` (R-15), `rectangleUnderHyperbola` (R-17), `exactClock` (P-01),
  `twoThemes` (P-03): scenes of the reel.
* `sheet`, `writeSheets`: contact sheets of the scenes, stills at equal steps of time.
-/

namespace PILeanTest.Scenes

open PILean PILean.Picture PILean.Scene

/-! ### The samples of the design -/

/-- A square is drawn, changes into a circle, and fades out.

Manim: the example `SquareToCircle` (`Create`, `Transform`, `FadeOut`). -/
def squareToCircle : Scene Rat where
  title := "A square becomes a circle"
  stage := [ box (-1, -1) (1, 1) |>.named "shape" ]
  play :=
    [ create "shape",
      morph "shape" (circle at(0, 0) at(1, 0)),
      fadeOut "shape" ]

/-- A square slides to the left, takes the color of the second accent, shrinks, and turns by a
tenth of a turn. Every pose is exact: the centers are given, and the default rate is a
polynomial.

Manim: the example `MovingAround` (`.animate.shift`, `.animate.set_fill`, `.animate.scale`,
`.animate.rotate`). Reel: R-07 SquareTour. -/
def movingAround : Scene Rat where
  title := "A square moves around"
  stage := [ box (-1, -1) (1, 1) |>.tint |>.named "square" ]
  play :=
    [ slide "square" (-3, 0),
      paint "square" (.accent 1),
      scaleAbout "square" (-3, 0) (3 / 10),
      turnAbout "square" (-3, 0) (1 / 10) ]

/-- The theorem of Pythagoras is written, painted in the highlight, and rearranged. The two pause
points are the two slides of the scene. Both formulas need only exponents, which every text
engine of PILean draws.

Manim: `Write`, `Scene.next_section`, `.animate.set_color`, `TransformMatchingTex`. -/
def pythagoras : Scene Rat where
  title := "The theorem of Pythagoras, rearranged"
  stage := [ formula "eq" "a^2 + b^2 = c^2" |>.textSize 28 ]
  play :=
    [ write "eq",
      pause "stated" "The theorem of Pythagoras.",
      paint "eq" .highlight,
      matchTo "eq" "a^2 = c^2 - b^2",
      pause "solved" "The same statement, solved for $a^2$." ]

/-- The height of the parabola `y = x² / 4` at `x`. -/
def height (x : Rat) : Rat := x * x / 4

/-- Two axes with arrow tips, `w` units to each side and `h` units up and down. -/
def axes (w h : Rat) : Elem Rat :=
  scope [arrow at(-w, 0) at(w, 0), arrow at(0, -h) at(0, h)] |>.faint

/-- A point of a parabola and the tangent line there follow a tracked abscissa, which goes from
`-2` to `3` and back. The label follows the point because it is placed beside it by name. The
camera moves in on the point, pans with it under the same rate, and moves out: the abscissa of
the center of the view is the abscissa of the point at every time of the pan.

Manim: `ValueTracker`, `always_redraw`, `add_updater` (`next_to`), the rate function
`there_and_back`, `MovingCameraScene`. -/
def tangent : Scene Rat where
  title := "A tangent line follows a point of a parabola"
  trackers := [("x", -2)]
  stage :=
    [ axes 4 4 |>.named "axes",
      draw (Path.start at(-4, 4) |>.quadTo at(0, -4) at(4, 4)) |>.accent 0 |>.named "graph" ]
  derived :=
    [ fun v => let x := v "x"
        segment at(x - 2, height x - x) at(x + 2, height x + x) |>.accent 1 |>.named "line",
      fun v => dot at(v "x", height (v "x")) |>.named "P",
      fun _ => node "name" "P" |>.beside "P" .above 4 ]
  play :=
    [ create "graph",
      together [fadeIn "line", fadeIn "P", fadeIn "name"],
      cameraTo (-2, 1) 4,
      together
        [ set "x" 3 |>.during 4 |>.rate .thereAndBack,
          pan (5, 5 / 4) |>.during 4 |>.rate .thereAndBack ],
      cameraTo (0, 0) 8 ]

/-- The names of the five dots of `row`. -/
def dots : List String := ["dot0", "dot1", "dot2", "dot3", "dot4"]

/-- Five dots in a row appear one after the other, turn together by half a turn about the middle
of the row, and vanish one after the other. No dot is drawn at the start or at the end, but the
dots end half a turn round, so the scene does not close (`Scene.Closes`): it loops with a
crossfade.

Manim: `LaggedStart` (`LaggedStartMap`), `AnimationGroup` of `Rotate` about a common point. -/
def row : Scene Rat where
  title := "A row of dots turns"
  stage := dots.zipIdx.map fun (n, i) => disk at((i : Rat) - 2, 0) (1 / 6) |>.tint |>.named n
  play :=
    [ lagged (1 / 5) (dots.map fadeIn),
      together (dots.map (turnAbout · (0, 0) (1 / 2))),
      lagged (1 / 5) (dots.map fadeOut) ]
  loop := some (.crossfade (1 / 2))

/-- A triangle that turns a quarter of a turn about the origin, as a scene sees a key-frame
motion: four seconds, with key frames at the ends of its two rests, the drawing at each time,
and the reason `keyFrames` for its pictures between the key frames, as a motion of `PILean.Plane`
gives it. -/
def quarterTurn : Embedded Rat where
  dur := 4
  keys := [0, 1, 3, 4]
  between := [.keyFrames]
  draw t :=
    polygon [at(1, 0), at(3, 0), at(1, 1)] |>.tint |>.rotate (Rate.smooth.eval ((t - 1) / 2) / 4)

/-- A key-frame motion as a clip between two other clips: a title is written, the motion runs,
and the title fades out. -/
def migration : Scene Rat where
  title := "A key-frame motion inside a scene"
  stage := [ node "title" "a $\\frac{1}{4}$ turn" |>.pos at(0, 7 / 2) |>.textSize 20 ]
  play :=
    [ write "title",
      motion "turn" quarterTurn,
      fadeOut "title" ]

/-- A scene of free paths under exact moves: a square slides, is painted and shrinks; then a
curve is sheared as the square fades out. -/
def tour : Scene Rat where
  title := "Free paths under exact moves"
  stage :=
    [ box (-1, -1) (1, 1) |>.tint |>.named "square",
      draw (Path.start at(2, 0) |>.quadTo at(3, 2) at(4, 0)) |>.accent 2 |>.named "arc" ]
  play :=
    [ slide "square" (-3, 0),
      paint "square" (.accent 1),
      scaleAbout "square" (-3, 0) (3 / 10),
      together [applyMatrix "arc" 1 0 1 1, fadeOut "square"] ]

/-! ### Scenes of the reel -/

/-- R-06 DotOnShapes: a circle is drawn, a dot goes round it, then turns about another point.
The dot is on the path, so the center of its turn is given from its place there: `(1, 0)` from
the point `(2, 0)` of the circle is the marked point `(3, 0)`.

Manim: `PointMovingOnShapes` (`GrowFromCenter`, `MoveAlongPath`, `Rotating`). -/
def dotOnShapes : Scene Rat where
  title := "A dot on a circle"
  stage :=
    [ circle at(0, 0) at(2, 0) |>.accent 0 |>.named "circle",
      dot at(3, 0) |>.faint,
      dot at(0, 0) |>.named "dot" ]
  play :=
    [ create "circle",
      together [fadeIn "dot", alongPart "dot" "circle" 0 0 |>.during 0],
      along "dot" "circle" |>.during 2 |>.rate .linear,
      turnAbout "dot" (1, 0) 1 |>.during 2 ]

/-- R-09 LinkedDots: two dots move on their own, and the segment between them follows, because
its ends are the two dots by name.

Manim: `MovingDots` (`ValueTracker`, `add_updater`). -/
def linkedDots : Scene Rat where
  title := "Two dots and the segment between them"
  stage :=
    [ dot at(-3, -1) |>.named "A",
      dot at(3, -1) |>.named "B",
      segment "A" "B" |>.accent 0 |>.named "link" ]
  play :=
    [ together [slide "A" (0, 3), slide "B" (-4, 0) |>.during 2],
      together [slide "A" (0, -3), slide "B" (4, 0)] ]
  loop := some .cut

/-- The place of the target of `groupToTarget`. -/
def target : Rat × Rat := (2, 2)

/-- The place of dot `i` of the group of `groupToTarget` at the start. -/
def groupDot (i : Nat) : Rat × Rat := ((i : Rat) - 3, -1)

/-- R-10 GroupToTarget: a row of dots shifts so that its third dot lands on a target. The shift
is the difference of the two points.

Manim: `MovingGroupToDestination`. -/
def groupToTarget : Scene Rat where
  title := "A group moves so that one member reaches a target"
  stage :=
    [ circle (.pt target) (.pt (target.1 + 1 / 4, target.2)) |>.faint,
      scope ((List.range 4).map fun i =>
        dot (.pt (groupDot i)) |>.named s!"d{i}" |>.stroke (.accent (if i = 2 then 1 else 0)))
        |>.named "group" ]
  play := [ slide "group" (target.1 - (groupDot 2).1, target.2 - (groupDot 2).2) |>.during 2 ]

/-- The forward half of `spinningLine`. -/
def spin : Clip Rat := turnAbout "line" (0, 0) (1 / 4) |>.during 2 |>.rate .easeIn

/-- R-12 SpinningLine: a line turns a quarter of a turn, and then back: the second clip is the
first one backward.

Manim: `RotationUpdater`. -/
def spinningLine : Scene Rat where
  title := "A line turns forward and back"
  stage :=
    [ segment at(-2, 0) at(2, 0) |>.faint,
      segment at(0, 0) at(2, 0) |>.accent 0 |>.thick |>.named "line" ]
  play := [ spin, spin.reverse ]
  loop := some .cut

/-- R-15 MinimumSeeker: a dot slides down a parabola to its minimum.

Manim: `ArgMinExample` (`ValueTracker`, a dot on a graph). -/
def minimumSeeker : Scene Rat where
  title := "A dot goes to the minimum of a parabola"
  trackers := [("x", 3)]
  stage :=
    [ axes 4 3 |>.named "axes",
      draw (Path.start at(-4, 3) |>.quadTo at(0, -5) at(4, 3)) |>.accent 0 |>.named "graph" ]
  derived := [ fun v => dot at(v "x", height (v "x") - 1) |>.named "P" ]
  play := [ wait (1 / 2), set "x" 0 |>.during 3, wait (1 / 2) ]

/-- The area of the rectangle of `rectangleUnderHyperbola`. -/
def area : Rat := 2

/-- The rectangle with a corner at the origin and the opposite corner at `(x, area / x)`. -/
def underHyperbola (x : Rat) : List (Rat × Rat) := [(0, 0), (x, 0), (x, area / x), (0, area / x)]

/-- R-17 RectangleUnderHyperbola: a rectangle with a corner on `x y = 2` changes shape; its area
stays 2. The curve is a line through points of the hyperbola.

Manim: `PolygonOnAxes`. -/
def rectangleUnderHyperbola : Scene Rat where
  title := "A rectangle under a hyperbola keeps its area"
  trackers := [("x", 1 / 2)]
  frame := { center := (2, 2), height := 5 }
  stage :=
    [ scope [arrow at(-1 / 2, 0) at(9 / 2, 0), arrow at(0, -1 / 2) at(0, 9 / 2)] |>.faint,
      polyline ((List.range 33).map fun (i : Nat) =>
        let x : Rat := 1 / 2 + (i : Rat) / 8
        .pt (x, area / x)) |>.accent 0 |>.named "curve" ]
  derived :=
    [ fun v => polygon ((underHyperbola (v "x")).map .pt) |>.tint (.accent 1) |>.accent 1
        |>.named "rectangle",
      fun v => dot at(v "x", area / v "x") |>.named "corner" ]
  play := [ set "x" 4 |>.during 4 |>.rate .thereAndBack ]
  loop := some .cut

/-- P-01 ExactClock: in twelve seconds the long hand makes a full turn and the short hand a
twelfth of a turn, clockwise, at constant speed: at every rational time each hand is at an exact
fraction of a turn. -/
def exactClock : Scene Rat where
  title := "A clock with exact hands"
  stage :=
    [ circle at(0, 0) at(3, 0) |>.named "face",
      scope ((List.range 12).map fun (i : Nat) =>
        segment at(0, 27 / 10) at(0, 3) |>.rotate ((i : Rat) / 12)) |>.faint,
      segment at(0, 0) at(0, 3 / 2) |>.thick |>.named "hour",
      segment at(0, 0) at(0, 5 / 2) |>.accent 1 |>.thick |>.named "minute" ]
  play :=
    [ together
        [ turnAbout "minute" (0, 0) (-1) |>.during 12 |>.rate .linear,
          turnAbout "hour" (0, 0) (-1 / 12) |>.during 12 |>.rate .linear ] ]

/-- P-03 OneFileTwoThemes: three shapes change color between roles of the theme. The scene names
no color, so one value gives the light and the dark picture. -/
def twoThemes : Scene Rat where
  title := "One scene in the light and in the dark theme"
  stage :=
    [ rect at(-5, -1) at(-3, 1) |>.tint (.accent 0) |>.accent 0 |>.named "a",
      polygon [at(-1, -1), at(1, -1), at(0, 1)] |>.tint (.accent 1) |>.accent 1 |>.named "b",
      circle at(4, 0) at(5, 0) |>.tint (.accent 2) |>.accent 2 |>.named "c" ]
  play :=
    [ lagged (1 / 2) [paint "a" (.accent 1), paint "b" (.accent 2), paint "c" (.accent 0)],
      lagged (1 / 2) [paint "a" .ink, paint "b" .faint, paint "c" (.series 3)] ]

/-- The scenes by name: the samples, then the scenes of the reel. -/
def scenes : List (String × Scene Rat) :=
  [("squareToCircle", squareToCircle), ("movingAround", movingAround),
    ("pythagoras", pythagoras), ("tangent", tangent), ("row", row), ("migration", migration),
    ("dotOnShapes", dotOnShapes), ("linkedDots", linkedDots), ("groupToTarget", groupToTarget),
    ("spinningLine", spinningLine), ("minimumSeeker", minimumSeeker),
    ("rectangleUnderHyperbola", rectangleUnderHyperbola), ("exactClock", exactClock),
    ("twoThemes", twoThemes)]

/-! ### Contact sheets -/

/-- A contact sheet of the scene: `n` stills at equal steps of time from its start to its end,
`cols` to a row, each 240 points wide, in the theme. The errors of a drawing are the result when
a still has one. -/
def sheet (s : Scene Rat) (n : Nat) (theme : Theme) (cols : Nat := 4) :
    Except String ByteArray := do
  let s := { s with width := 240 }
  let ts : List Rat := (List.range n).map fun (i : Nat) =>
    s.dur * (i : Rat) / (((n - 1 : Nat) : Rat))
  let ims ← (s.atAll ts).mapM fun pic => (pic.drawing { theme }).toImage 1
  let w := (ims.map (·.width)).foldl max 0
  let h := (ims.map (·.height)).foldl max 0
  let rows := (n + cols - 1) / cols
  let mut out := Image.new .rgba ((w + 4) * cols + 4) ((h + 4) * rows + 4) ⟨128, 128, 128, 255⟩
  for (im, i) in ims.zipIdx do
    out := out.paste im (4 + (i % cols) * (w + 4) : Nat) (4 + (i / cols) * (h + 4) : Nat)
  match out.writePng with
  | .ok b => pure b
  | .error _ => throw "the sheet is not written"

/-- Writes the contact sheets of the scenes `list` into the folder `dir`: for each scene, eight
stills in the light theme (`name.png`) and in the dark theme (`name-dark.png`). -/
def writeSheets (dir : System.FilePath) (only : Option String := none)
    (list : List (String × Scene Rat) := scenes) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, s) in list do
    if only.isSome && only != some name then continue
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      match sheet s 8 theme with
      | .ok b => IO.FS.writeBinFile (dir / s!"{name}{suffix}.png") b
      | .error e => IO.println s!"{name}{suffix}: {e}"
    IO.println s!"{name}: {s.dur} s, problems {repr s.problems}"

end PILeanTest.Scenes
