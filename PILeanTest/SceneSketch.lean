/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Samples

/-!
# Checks of the scene model's design

The signatures of `PILean.Scene.Sketch` and the sample scenes of `PILean.Scene.Samples` elaborate
(this module imports them), the samples have no problem, their pictures resolve without a problem
at the start, at the end and at every pause point, and the rules of `docs/design/scenes.md` that
the signatures already carry hold: times come from the structure of the play, a rate changes the
progress and never the times, an object is absent before its entrance, an unknown object, two
acts on one property at one time, a rate out of order and a second pause point of one name are
each reported.

The module also holds the form of authoring that the design does not take (`Builder`: a `do`
block of `add` and `play`), so that the paired example of the design note is checked.

## Main results

* `row_closes`: the scene `row` ends as it starts.
* `movingAround_pose`: half a second into its turn, the square of `movingAround` has turned by a
  twentieth of a turn about `(-3, 0)`, after its slide and its scaling.
* `tangent_value`: one second into its move, the tracked abscissa of `tangent` is `1 / 2`.
* `quarterTurn_embedded_tiles`: the timeline of the key-frame motion `quarterTurn`, embedded
  with a rest before it and a rest after it, tiles its cycle.
* `Builder.squareToCircle_eq`: the `do` form of `squareToCircle` has the same stage and the same
  times.
-/

namespace PILeanTest.SceneSketch

open PILean PILean.Picture PILean.Scene PILean.Scene.Samples

/-- A measure for the checks: six points for each character. -/
def measure : Measure := ⟨fun s _ => ⟨6 * s.length, 7, 2⟩, 3, 2⟩

/-- The scene `row` ends as it starts: no dot is drawn at the start, and none at the end. So it
can loop with a cut. -/
theorem row_closes : row.Closes := by decide +kernel

/-- The pose of the square of `movingAround` at `7 / 2` seconds, half a second into its turn
under the default rate: the slide, the scaling about `(-3, 0)`, and a turn by half of a tenth of
a turn about `(-3, 0)`. -/
theorem movingAround_pose :
    movingAround.poseAt `square (7 / 2) =
      ⟨[.shift (-3, 0), .shift (3, 0), .scale (3 / 10) (3 / 10), .shift (-3, 0),
        .rotate (1 / 20) (-3, 0)]⟩ := by
  decide +kernel

/-- The tracked abscissa of `tangent` starts at `-2`, is `1 / 2` one second into its move (a
quarter of the clip under `Rate.thereAndBack`), is `3` at the middle of the clip, and is `-2`
again at the end. -/
theorem tangent_value :
    tangent.valueAt `x 0 = -2 ∧ tangent.valueAt `x (7 / 2) = 1 / 2 ∧
      tangent.valueAt `x (9 / 2) = 3 ∧ tangent.valueAt `x (13 / 2) = -2 := by
  decide +kernel

/-- The pause points of `pythagoras` are at 1 second and at 3 seconds. -/
theorem pythagoras_pauses :
    pythagoras.pauses.map (fun p => (p.1, p.2.1)) = [(`stated, 1), (`solved, 3)] := by
  decide +kernel

/-- The timeline of the key-frame motion `quarterTurn`, with a rest of one second before it and
a rest of half a second after it, tiles its cycle. The statement about the motion's own timeline
(`Plane.Motion.timeline_tiles`) is used as it is. -/
theorem quarterTurn_embedded_tiles :
    Anim.Timeline.Tiles 0 (quarterTurn.timeline.embed 1 (1 / 2)).segments.toList
      (quarterTurn.timeline.embed 1 (1 / 2)).cycle :=
  Anim.Timeline.embed_tiles _ _ _ quarterTurn.timeline_tiles.1

/-- The dots of `row` start a tenth of a second apart: the ratio `1 / 5` of a fade of half a
second. -/
theorem row_starts (i : Nat) (h : i < 5) :
    (Clip.lagStarts (1 / 5) 0 (dots.map (fadeIn (K := Rat))))[i]? =
      some ((0 : Rat) + (i : Rat) * (1 / 5 * (1 / 2))) :=
  Clip.lagStarts_uniform (1 / 5) 0 (1 / 2) (dots.map (fadeIn (K := Rat))) (by decide +kernel) i
    (by simpa [dots] using h)

/-! ### The form that the design does not take -/

namespace Builder

/-- A scene in the making. -/
structure Draft (K : Type) where
  /-- The elements of the stage so far. -/
  stage : List (Elem K) := []
  /-- The clips so far. -/
  play : List (Clip K) := []

/-- A block that makes a scene step by step. -/
abbrev SceneM (K : Type) := StateM (Draft K)

/-- Puts the element on the stage. -/
def add {K : Type} (e : Elem K) : SceneM K Unit :=
  modify fun d => { d with stage := d.stage ++ [e] }

/-- Plays the clip after the clips so far. -/
def play {K : Type} (c : Clip K) : SceneM K Unit :=
  modify fun d => { d with play := d.play ++ [c] }

/-- The scene of the block. -/
def scene {K : Type} (m : SceneM K Unit) : Scene K :=
  let d := (m.run {}).2
  { stage := d.stage, play := d.play }

/-- `squareToCircle` as a `do` block. -/
def squareToCircle : Scene Rat := scene do
  add <| rect (.pt (-1, -1)) (.pt (1, 1)) |>.named `shape
  play <| create `shape
  play <| morph `shape (circle (.pt (0, 0)) (.pt (1, 0)))
  play <| fadeOut `shape

/-- The `do` form has the stage and the times of the sample. -/
theorem squareToCircle_eq :
    squareToCircle.stage = Samples.squareToCircle.stage ∧
      squareToCircle.spans = Samples.squareToCircle.spans := by
  decide +kernel

end Builder

/-- The sample scenes by name. -/
def samples : List (String × Scene Rat) :=
  [("squareToCircle", squareToCircle), ("movingAround", movingAround),
    ("pythagoras", pythagoras), ("tangent", tangent), ("row", row), ("migration", migration)]

/-- The times at which a sample is checked: its start, its end and its pause points. The
pictures inside a morph and of a key-frame motion are `opaque` in the sketch, so the checks keep
to these times and to the scenes without them. -/
def checkTimes (s : Scene Rat) : List Rat := [0, s.dur] ++ s.pauses.map (·.2.1)

/-- The problems of the play `play` on the stage `stage`. -/
def problemsOf (stage : List (Elem Rat)) (play : List (Clip Rat)) : List Scene.Problem :=
  ({ stage, play } : Scene Rat).problems

/-- The checks. -/
def checks : Array (String × Bool) :=
  let sq : Elem Rat := rect (.pt (-1, -1)) (.pt (1, 1)) |>.named `sq
  let styleAt (s : Scene Rat) (t : Rat) (id : Lean.Name) : Option StyleDelta :=
    (((s.at t).resolve measure).mark? id).map (·.style)
  (samples.map fun (name, s) =>
    (s!"scene sketch: {name} has no problem, and its pictures at its start, its end and its \
        pause points resolve without a problem",
      s.problems.isEmpty && 0 < s.dur &&
        (checkTimes s).all fun t => ((s.at t).problems measure).isEmpty)).toArray ++
  #[("scene sketch: the durations of the samples come from their clips",
      samples.map (·.2.dur) == [5 / 2, 4, 3, 15 / 2, 14 / 5, 11 / 2]),
    ("scene sketch: the clips of a play tile it",
      row.spans == [(0, 9 / 10), (9 / 10, 19 / 10), (19 / 10, 14 / 5)]),
    ("scene sketch: a rate changes the progress and not the times",
      ({ tangent with play := tangent.play.map (·.rate .linear) } : Scene Rat).spans ==
        tangent.spans),
    ("scene sketch: `during` stretches a group of clips to a duration",
      ((lagged (1 / 5) (dots.map (fadeIn (K := Rat)))).during 9).dur == 9),
    ("scene sketch: the rates by name: smooth is exact and symmetric, there-and-back returns, \
        an overshoot passes the end, a CSS curve is not exact",
      Rate.smooth.eval (1 / 2) == 1 / 2 && Rate.smooth.eval (1 / 4) == 5 / 32 &&
        Rate.linear.eval (1 / 3) == 1 / 3 && Rate.thereAndBack.eval (1 / 2) == 1 &&
        Rate.thereAndBack.final == 0 && (Rate.overshoot).eval (7 / 10) == 11 / 10 &&
        (Rate.overshoot).final == 1 && Rate.smooth.exact && !Rate.standard.exact &&
        [Rate.smooth, .linear, .easeIn, .easeOut, .thereAndBack, .overshoot, .wiggle,
          .standard].all (·.wellFormed)),
    ("scene sketch: an object is not drawn before its entrance, and is drawn in part during it",
      (styleAt squareToCircle 0 `shape).bind (·.opacity) == some 0 &&
        (styleAt squareToCircle (1 / 2) `shape).bind (·.trim) == some (0, 1 / 2) &&
        (styleAt squareToCircle (1 / 2) `shape).bind (·.opacity) == none),
    ("scene sketch: a paint is a mixture of two roles of the theme at a rational fraction",
      (styleAt movingAround (3 / 2) `square).bind (·.stroke) ==
        some (.mix .ink (.accent 1) (1 / 2)) &&
        (styleAt movingAround 4 `square).bind (·.stroke) == some (.accent 1)),
    ("scene sketch: a dependent element is a function of the tracked value, and an element \
        placed beside it by name resolves",
      ((tangent.at (9 / 2)).resolve measure).center? `P ==
        some (.exact { world := (3, 9 / 4) }) &&
        (((tangent.at (9 / 2)).resolve measure).mark? `name).isSome),
    ("scene sketch: the camera's frame at a rational time is exact",
      (tangent.stateAt (5 / 2)).frame == { center := (-2, 1), height := 4 } &&
        (tangent.stateAt 2).frame == { center := (-1, 1 / 2), height := 16 / 3 }),
    ("scene sketch: a key-frame motion takes the time of its timeline with the seam cut",
      migration.cues.map (·.start) == [0, 1, 5] && migration.dur == 11 / 2),
    ("scene sketch: the illustrations of a scene are listed with their reasons",
      movingAround.inexact.isEmpty && row.inexact.isEmpty &&
        squareToCircle.inexact == [(1, `shape, [.between])] &&
        migration.inexact == [(0, `title, [.glyphs]), (1, `turn, [.keyFrames])] &&
        ({ movingAround with play := [turn `square (1 / 10) |>.rate .standard] } :
          Scene Rat).inexact == [(0, `square, [.spline, .center])]),
    ("scene sketch: an object that the stage does not have is reported",
      problemsOf [sq] [fadeIn `sq, fadeOut `circle] == [.unknownObject (1 / 2) `circle]),
    ("scene sketch: two acts on one property of one object at one time are reported, and a \
        turn with a slide is not",
      problemsOf [sq] [together [fade `sq (1 / 2), fadeOut `sq]] == [.overlap `sq .opacity 0] &&
        problemsOf [sq] [together [turn `sq (1 / 4), slide `sq (1, 0)]] == []),
    ("scene sketch: a rate whose knots are out of order is reported",
      problemsOf [sq] [slide `sq (1, 0) |>.rate ⟨[{ time := 1 / 2, value := 1 }]⟩] ==
        [.badRate 0]),
    ("scene sketch: a second pause point of one name is reported",
      problemsOf [sq] [pause `a, wait, pause `a] == [.duplicatePause `a]),
    ("scene sketch: a value that the scene does not track is reported",
      problemsOf [sq] [set `x 1] == [.unknownTracker 0 `x]),
    ("scene sketch: the slides of a scene are its pictures at its pause points",
      pythagoras.slides.map (fun sl => (sl.1, sl.2.1)) ==
        [(`stated, "The theorem of Pythagoras."),
          (`solved, "The same statement, solved for $c$.")] &&
        (pythagoras.slides.map fun sl => (sl.2.2.resolve measure).textOf? `eq) ==
          [some "$a^2 + b^2 = c^2$", some "$c = \\sqrt{a^2 + b^2}$"]),
    ("scene sketch: frame `i` of a baked output is the scene at `i / fps`",
      (row.frameTimes 10).length == 28 && (row.frameTimes 10)[3]? == some (3 / 10) &&
        decide (row.frame' 3 10 = row.at (3 / 10))),
    ("scene sketch: an embedded timeline has a rest before and a rest after, and the embedding \
        with no rests is the timeline",
      let tl := quarterTurn.timeline
      (tl.embed 1 (1 / 2)).segments.size == tl.segments.size + 2 &&
        (tl.embed 1 (1 / 2)).cycle == tl.cycle + 3 / 2 &&
        (tl.embed 0 0).segments.size == tl.segments.size)]

end PILeanTest.SceneSketch
