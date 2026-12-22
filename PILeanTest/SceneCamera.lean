/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.Scenes

/-!
# Scenes with a camera that follows, insets, trails, numbers and effects

## Main definitions

* `fifths`: a point under turns by a fifth of a turn about two centers, with its trail, a camera
  that follows it and an inset.
* `cycloid`: a point of a rolling wheel, and its trail.
* `slidingTangent`: a tangent on a parabola, its numbers, a trail, a camera and an inset.
* `dotWithTrail` (R-13), `fadingTrail`, `cameraFollowsGraph` (R-19), `zoomedInset` (R-20).
* `openingInset`: an inset that comes in, goes 25 times nearer, and leaves.
* `movingTip`: a point where two circles meet, followed by an inset, and a walk on spokes given by
  polar points in a scope that turns.
* `effects`, `entrances`: every effect, and the entrances made of two phases.
* `cameraScenes`: the scenes by name.
-/

namespace PILeanTest.SceneCamera

open PILean PILean.Picture PILean.Scene

/-! ### A point under turns by a fifth of a turn -/

/-- The two centers. -/
def left : Rat × Rat := (-1, 0)

@[inherit_doc left]
def right : Rat × Rat := (1, 0)

/-- Six turns by a fifth of a turn, about the two centers in alternation. -/
def fifthTurns : List ((Rat × Rat) × Turn) :=
  [(left, 1 / 5), (right, 1 / 5), (left, 1 / 5), (right, 1 / 5), (left, 1 / 5), (right, 1 / 5)]

/-- The start of the point. -/
def fifthStart : Rat × Rat := (1 / 5, 1 / 2)

/-- A point makes six turns by a fifth of a turn about two centers, in alternation, and leaves its
path behind. The camera goes to the point, follows it, and returns; an inset magnifies the region
between the centers, then goes to another place. -/
def fifths : Scene Rat where
  title := "A point under turns by a fifth of a turn"
  frame := { height := 6 }
  stage :=
    [ circle (.pt left) at(11 / 10, 0) |>.accent 0 |>.named "leftDisk",
      circle (.pt right) at(-11 / 10, 0) |>.accent 1 |>.named "rightDisk",
      dot (.pt left) |>.faint, dot (.pt right) |>.faint,
      dot (.pt fifthStart) |>.named "p" ]
  trails := [trail "p" { stroke := some (.accent 2), width := some 2 }]
  insets := [inset "detail" (0, 0) (3 / 2) (13 / 20, 1 / 20) (97 / 100, 2 / 5)]
  play :=
    [ cameraTo fifthStart 4,
      together [turnsAbout "p" fifthTurns, follow "p" |>.during 6],
      together [cameraTo (0, 0) 6, (cameraTo (-1 / 2, 1) 1).inView "detail"] ]

/-! ### A cycloid -/

/-- A rational near one half of `π`: the half length of the road of half a turn. -/
def halfRoad : Rat := 355 / 226

/-- A wheel of the radius 1 rolls for two turns: it turns about its center, then the slide carries
the turned wheel (the order of the two clips is the order of the moves). A point of its rim traces a
cycloid, which is sampled; the center traces a segment. -/
def cycloid : Scene Rat where
  title := "A point of a rolling wheel"
  frame := { center := (0, 1), height := 8 }
  stage :=
    [ segment at(-7, 0) at(7, 0) |>.faint,
      scope
        [ circle at(-6, 1) at(-5, 1), segment at(-6, 1) at(-6, 0) |>.faint,
          dot at(-6, 0) |>.accent 1 |>.named "rim" ] |>.named "wheel" ]
  trails :=
    [ trail "wheel.rim" { stroke := some (.accent 1), width := some 2 },
      { of := "wheel", name := "axle", point := some (-6, 1), style := { stroke := some .faint } } ]
  play :=
    [ together
        [ turnAbout "wheel" (-6, 1) (-2) |>.during 6 |>.rate .linear,
          slide "wheel" (8 * halfRoad, 0) |>.during 6 |>.rate .linear ] ]

/-! ### A tangent that slides on a curve -/

/-- The height of the parabola of `slidingTangent`. -/
def parabola (x : Rat) : Rat := x * x / 4 - 1

/-- A tangent slides on a parabola; the numbers show the place and the slope, and keep their place
on the page while the camera goes. The point of contact has a trail; after a move to it the camera
follows it, and the inset follows it all the time, much nearer. The place is a rational function of
the time, so both cameras are exact. -/
def slidingTangent : Scene Rat where
  title := "A tangent slides on a parabola"
  trackers := [("x", -3)]
  frame := { height := 8 }
  stage :=
    [ Scenes.axes 6 3 |>.named "axes",
      draw (Path.start at(-4, 3) |>.quadTo at(0, -5) at(4, 3)) |>.accent 0 |>.named "graph" ]
  derived :=
    [ fun v =>
        let (x, m) := (v "x", v "x" / 2)
        segment (.pt (x - 2, parabola x - 2 * m)) (.pt (x + 2, parabola x + 2 * m)) |>.accent 1
          |>.named "tangent",
      fun v => dot (.pt (v "x", parabola (v "x"))) |>.named "P",
      readout "place" "x" at(-6, 7 / 2) 2 "x = ",
      fun v => number "slope" at(-6, 29 / 10) (v "x" / 2) 2 "slope = " ]
  trails :=
    [trail "P" { stroke := some (.accent 2), width := some 4, strokeOpacity := some (1 / 2) }]
  insets := [inset "near" (-3, parabola (-3)) 1 (7 / 10, 3 / 5) (49 / 50, 19 / 20)]
  pinned := ["place", "slope"]
  play :=
    [ wait (1 / 2),
      together
        [ set "x" 3 |>.during 4, (follow "P" |>.during 4).inView "near" ],
      cameraTo (3, parabola 3) 5,
      together
        [ set "x" 0 |>.during 2, follow "P" |>.during 2, (follow "P" |>.during 2).inView "near" ] ]

/-! ### Trails of the reel -/

/-- R-13 DotWithTrail: a dot goes along a path, slides, makes a half turn and slides again. Its
trail is made of a part of the path, segments and an arc: nothing is sampled.

Manim: `PointWithTrace` (`TracedPath`). -/
def dotWithTrail : Scene Rat where
  title := "A dot leaves its path behind"
  stage :=
    [ polyline [at(4, -3), at(4, 2), at(0, 2)] |>.faint |>.dashed |>.named "way",
      dot at(0, 1 / 2) |>.named "dot" ]
  trails := [trail "dot" { stroke := some (.accent 0), width := some 2 }]
  play :=
    [ along "dot" "way" |>.during 2, slide "dot" (-2, 0), turnAbout "dot" (-3, 1 / 2) (1 / 2),
      wait (1 / 2), slide "dot" (1, -2) ]

/-- A dot goes round a circle for two turns; each part of its trail fades one second after it was
traced. -/
def fadingTrail : Scene Rat where
  title := "A trail that fades"
  stage := [ dot at(3, 0) |>.accent 1 |>.named "dot" ]
  trails := [(trail "dot" { stroke := some (.accent 1), width := some 4 }).fading 1]
  play :=
    [ turnAbout "dot" (0, 0) 2 |>.during 4 |>.rate .linear, wait 1 ]

/-! ### Cameras of the reel -/

/-- R-19 CameraFollowsGraph: the view zooms in and follows a dot along a curve, then zooms out.

Manim: `FollowingGraphCamera`. -/
def cameraFollowsGraph : Scene Rat where
  title := "The view follows a dot on a curve"
  stage :=
    [ Scenes.axes 6 3 |>.named "axes",
      draw (Path.start at(-5, -1) |>.cubicTo at(-2, 5) at(1, -6) at(5, 2)) |>.accent 0
        |>.named "graph",
      dot at(0, 0) |>.accent 1 |>.named "dot" ]
  play :=
    [ alongPart "dot" "graph" 0 0 |>.during 0, cameraTo (-5, -1) 4,
      together [along "dot" "graph" |>.during 4, follow "dot" |>.during 4],
      cameraTo (0, 0) 8 ]

/-- R-20 ZoomedInset: a magnified inset of a detailed figure; its region moves and is resized.

Manim: `MovingZoomedSceneAround`. -/
def zoomedInset : Scene Rat where
  title := "A magnified part of a figure"
  stage :=
    (List.range 9).flatMap fun (i : Nat) => (List.range 5).map fun (j : Nat) =>
      let c : Rat × Rat := (-6 + (i : Rat) * 3 / 4, -3 / 2 + (j : Rat) * 3 / 4)
      circle (.pt c) (.pt (c.1 + (1 + ((i * j : Nat) : Rat)) / 100, c.2)) |>.tint (.accent (i % 3))
  insets :=
    [ inset "glass" (-6, -3 / 2) 1 (3 / 5, 1 / 5) (19 / 20, 4 / 5) (16 / 9)
        { stroke := some (.accent 1), width := some 2 }
        (some { stroke := some (.accent 1), width := some 1 }) ]
  play :=
    [ (cameraTo (0, 3 / 2) 1).inView "glass" |>.during 2, (zoom (1 / 3)).inView "glass",
      (pan (-2, -1)).inView "glass" ]

/-- Two lines `1 / 200` of a unit apart. In the scene's own view they are one line. An inset comes
in, goes nearer until its geometry is 25 times as large as in that view, where the lines are apart,
and leaves. -/
def openingInset : Scene Rat where
  title := "A gap that only the inset shows"
  frame := { height := 3 }
  stage :=
    [ segment at(-2, 0) at(2, 0) |>.accent 0 |>.width 1 |>.named "lower",
      segment at(-2, 1 / 200) at(2, 1 / 200) |>.accent 1 |>.width 1 |>.named "upper",
      dot at(-1, 0) |>.named "mark" ]
  insets :=
    [inset "gap" (-1, 1 / 400) 1 (11 / 20, 1 / 20) (19 / 20, 11 / 20) (16 / 9)
      { stroke := some .faint }]
  play :=
    [ wait (1 / 2), fadeIn "gap", (cameraTo (-3 / 4, 1 / 400) (3 / 50)).inView "gap" |>.during 2,
      wait (1 / 2), fadeOut "gap" ]

/-- Two circles meet at a tip. One of them moves, and an inset follows the tip, which leaves a trail.
Then a dot walks along three spokes, one path whose ends are polar points, while the wheel of the
spokes turns, and a line is drawn around the turned circle. -/
def movingTip : Scene Rat where
  title := "A tip where two circles meet"
  frame := { height := 6 }
  stage :=
    [ circle at(-2, 0) at(0, 0) |>.accent 0 |>.named "window",
      circle at(0, 0) at(2, 0) |>.accent 1 |>.named "moved",
      dot (.meet "window" "moved" 0) |>.named "tip",
      scope
        [ draw (.segs ((List.range 3).flatMap fun (k : Nat) =>
            [.move at(0, 0), .line (.polar at(0, 0) (4 / 3) (1 / 7 + (k : Rat) / 5))]))
            |>.named "spokes",
          dot at(0, 0) |>.named "walker" ] |>.shift (3, -1) |>.named "wheel" ]
  trails := [trail "tip" { stroke := some (.accent 2), width := some 2 },
    trail "wheel.walker" { stroke := some (.accent 3), width := some 2 }]
  insets := [inset "near" (-1, 7 / 4) 1 (3 / 5, 11 / 20) (19 / 20, 19 / 20)]
  play :=
    [ together [slide "moved" (3 / 2, -1 / 2), (follow "tip").inView "near"] |>.during 2,
      together [along "wheel.walker" "wheel.spokes", turnAbout "wheel" (3, -1) (1 / 5)]
        |>.during 3,
      turn "moved" (1 / 8), circumscribe "moved" ]

/-! ### Effects -/

/-- Every effect on its own object, one after the other. -/
def effects : Scene Rat where
  title := "Effects"
  stage :=
    [ node "word" "signal" |>.pos at(-5, 2),
      polygon [at(-1, 1), at(1, 1), at(0, 3)] |>.tint |>.rotate (1 / 10) (0, 2) |>.named "triangle",
      circle at(5, 2) at(6, 2) |>.accent 2 |>.named "ring",
      polyline ((List.range 9).map fun (i : Nat) =>
        .pt (-6 + (i : Rat) / 2, if i % 2 = 0 then -2 else -1)) |>.named "zigzag",
      box (0, -5 / 2) (2, -1 / 2) |>.tint (.accent 1) |>.named "square",
      dot at(5, -2) |>.named "source" ]
  play :=
    [ circumscribe "word", circumscribe "triangle" (.accent 0) true, focusOn "ring",
      passingFlash "zigzag", passingFlash "triangle", wave "square", wave "zigzag", wave "ring",
      broadcast "source", blink "word" ]

/-- The dots that spiral in, with their places. -/
def spiralDots : List (String × (Rat × Rat)) :=
  [("d0", (1, -5 / 2)), ("d1", (0, -3 / 2)), ("d2", (-1, -5 / 2)), ("d3", (0, -7 / 2))]

/-- Entrances: an outline and then its fill, an arrow that grows, a square that spins in, and four
dots that spiral in. -/
def entrances : Scene Rat where
  title := "Entrances"
  stage :=
    [ box (-6, -1) (-4, 1) |>.tint |>.named "square",
      arrow at(-2, -1) at(1, 1) |>.named "arrow",
      box (3, -1) (5, 1) |>.tint (.accent 1) |>.named "spinner" ] ++
    spiralDots.map fun (n, p) => dot (.pt p) |>.accent 2 |>.named n
  play :=
    [ together [borderThenFill "square", growArrow "arrow" |>.during 2,
        spinIn "spinner" (4, 0) |>.during 2, spiralIn spiralDots (0, -5 / 2) (1 / 2) 3 |>.during 2],
      (borderThenFill "square").reverse ]

/-- The scenes by name. -/
def cameraScenes : List (String × Scene Rat) :=
  [("fifths", fifths), ("cycloid", cycloid), ("slidingTangent", slidingTangent),
    ("dotWithTrail", dotWithTrail), ("fadingTrail", fadingTrail),
    ("cameraFollowsGraph", cameraFollowsGraph), ("zoomedInset", zoomedInset),
    ("openingInset", openingInset), ("movingTip", movingTip),
    ("effects", effects), ("entrances", entrances)]

end PILeanTest.SceneCamera
