/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Proofs
import PILeanTest.Scenes

/-!
# Checks and statements of the scene core

The scenes of `PILeanTest.Scenes` have no problem, their pictures resolve and draw without an
error at their boundaries, and the rules of `docs/design/scenes.md` hold on them: times come
from the structure of the play, a rate changes the progress and never the times, an object is
absent before its entrance, a paint is a mixture of two roles of the theme, a reversed clip shows
its clip backward, and each kind of problem is reported.

The theorems state scenes: they are checked by the kernel, and the ones about every rational
time use the statements of `PILean.Scene.Proofs`.

## Main results

* `row_closes`, `spinningLine_closes`, `linkedDots_closes`: these scenes end as they start.
* `movingAround_pose`: the pose of the square of `movingAround`, half a second into its turn.
* `exactClock_minute`, `exactClock_hour`: at every rational time `t` of its twelve seconds, the
  long hand of `exactClock` has turned by `t / 12` of a turn clockwise, and the short hand by
  `t / 144`.
* `tour_exact`: at every rational time, the picture of `tour` has no floating part.
* `groupToTarget_arrives`: the third dot of the group ends on the target.
* `underHyperbola_area`: the rectangle of `rectangleUnderHyperbola` has the area 2 for every
  abscissa.
* `squareToCircle_morph_not_exact`: inside its morph, `squareToCircle` does not claim an exact
  picture.
* `movingAround_turn`: the pose of the square of `movingAround` at every rational time of its
  last clip, after three other clips.
* `minimumSeeker_rest`: where no clip runs, the picture of `minimumSeeker` does not change.
* `bounceOut_knots`: a rate of seven pieces has the value of each knot at its time.
* `tangent_value`, `pythagoras_pauses`, `row_starts`, `row_segments_tile`.

`printCost` measures the cost of `Scene.at` on a scene of 300 objects (`lake test --
--scene-cost`).

## Changes that the checks and the theorems catch

Each line is one change to a rule of the scene core (or of the two rules of the picture core that
this package fixed), made in a copy of the library, with what then fails: the build (a theorem of
`PILean.Scene.Proofs` or of this module no longer holds), or checks of this module and of
`PILeanTest.PictureRender.exactPlanChecks`. Of the 71 changes, 71 are caught.

* M01 Rate.lerpPairs: the point between two numbers is at the square of the fraction: the build
  (`PILean.Scene.Proofs`)
* M02 Rate.evalFrom: a piece is evaluated from the start of the clip, not from the knot before: the
  build (`PILean.Scene.Proofs`)
* M03 Rate.Piece.smooth: the default piece is of degree 4: the build (`PILean.Scene.Proofs`)
* M04 Rate.thereAndBack: the act is not undone at the end: the build (this module)
* M05 Rate.Piece.reversed: a polynomial piece is not run backward: 2 checks
* M06 Rate.reversedGo: the values are not measured from the end: the build (this module)
* M07 Rate.wellFormedFrom: two knots at one time are well formed: the build (`PILean.Scene.Proofs`)
* M08 Rate.exact: a spline piece is exact: the build (`PILean.Scene.Proofs`)
* M09 Rate.squish: the knots are not put between a and b: 2 checks
* M10 Rate.eval: the start of a clip is evaluated by its first piece: the build
  (`PILean.Scene.Proofs`)
* M11 Clip.dur: a negative duration is not counted as zero: the build (`PILean.Scene.Proofs`)
* M12 Clip.lagDur: the last clip of a lagged group may end after the group: the build
  (`PILean.Scene.Proofs`)
* M13 Clip.cuesSeq: the clips of a sequence start together: the build (`PILean.Scene.Proofs`)
* M14 Clip.cuesLag: a lagged start is by the ratio, not by the duration before: the build
  (`PILean.Scene.Proofs`)
* M15 Clip.cues: the repetitions of a clip start together: a check
* M16 Clip.during: a group is stretched by d, not to d: a check
* M17 Clip.rate: a rate changes the duration of an act: the build (`PILean.Scene.Proofs`)
* M18 Act.inverse?: the inverse of a slide is the slide: 2 checks
* M19 Clip.reverseSeq: the reverse of a sequence keeps its order: the build (`PILean.Scene.Proofs`)
* M20 Clip.reversePar: the reverses of clips together start together: the build
  (`PILean.Scene.Proofs`)
* M21 pushMove: a merged move that changes nothing is kept: the build (`PILean.Scene.Proofs`)
* M22 Move.merge?: two turns about one center multiply: the build (this module)
* M23 Move.steps: a scaling is about the origin: a check
* M24 Act.step: a turn is done in full from its start: the build (`PILean.Scene.Proofs`)
* M25 Act.step: the second coordinate of a slide is not at the progress: the build
  (`PILean.Scene.Proofs`)
* M26 Act.step: a fade out fades in: the build (this module)
* M27 Act.step: create draws the whole outline at once: 3 checks
* M28 Act.step: a paint is done in full from its start: a check
* M29 progress: a clip at its end is evaluated by its rate: the build (`PILean.Scene.Proofs`)
* M30 progress: a clip of no duration stays at progress 0: the build (`PILean.Scene.Proofs`)
* M31 Cue.applyTo: a cue at its start has not started: the build (`PILean.Scene.Proofs`)
* M32 insertCue: a cue goes before the cues of its start: the build (`PILean.Scene.Proofs`)
* M33 Scene.prepare: an object whose first act is an entrance is on the stage: the build (this
  module)
* M34 Delta.visible: a transparent object counts as drawn: the build (this module)
* M35 applyPose: the pose of an object is not applied: the build (`PILean.Scene.Proofs`)
* M36 poseXform: the moves are applied last first: a check
* M37 valueOf: a tracked value goes from 0, not from its present value: the build (this module)
* M38 CameraAct.apply: a pan is done in full in its first coordinate: 2 checks
* M39 Scene.basePicture: lengths on the page do not scale with the camera: a check
* M40 Scene.boundaries: times are not brought into the scene: the build (`PILean.Scene.Proofs`)
* M41 insertTime: a time already there is put in again: the build (`PILean.Scene.Proofs`)
* M42 Row.floatingAt: an illustration is floating at its start: the build (`PILean.Scene.Proofs`)
* M43 Cue.row?: a rate with a spline piece is exact: a check
* M44 Act.whys: a morph is exact: the build (this module)
* M45 Scene.standingAt: the clips that are illustrations are not counted: the build
  (`PILean.Scene.Proofs`)
* M46 exactAct: a turn is an exact move: the build (`PILean.Scene.Proofs`)
* M47 Scene.problems: overlaps are not reported: 2 checks
* M48 Scene.problems: a duration between -1 and 0 is not reported: a check
* M49 Scene.problems: two pause points of one name are not reported: a check
* M50 Scene.check: a loop with a cut that does not close is not reported: a check
* M51 Delta.trimmed: the fill does not come with the drawn outline: a check
* M52 paintStyle: a finished paint stays a mixture: a check
* M53 fadeElem: the opacity of the element itself is dropped: the build (`PILean.Scene.Proofs`)
* M54 Scene.frameTimes: frame i is at i seconds: a check
* M55 Scene.clampTime: a time before 0 is not brought into the scene: the build
  (`PILean.Scene.Proofs`)
* M56 Scene.cycle: the crossfade does not add to the cycle: a check
* M57 boxCenter?: the center of a box is its low corner: the build (this module)
* M58 morphElem: the shape before a morph does not fade out: a check
* M59 Path.rect: the corners are in the coordinates of the picture: a check
* M60 Scope.originProblems: an origin by name under a moving wrapper is no problem: a check
* M61 Scope.originProblems: an origin at a name that the picture does not have is no problem: a
  check
* M62 fadeDur: a fade takes one second: the build (this module)
* M63 indicate: the emphasis does not return: a check
* M64 growFrom: the object does not start small: a check
* M65 box: a corner of the rectangle is wrong: a check
* M66 Scene.problems: a camera that follows an object that is not there is no problem: a check
* M67 Act.step: appear does not put the object on the stage: a check
* M68 Act.step: the object that is replaced stays on the stage: a check
* M69 sortCues: the cues are not put in the order of their starts: the build (`PILean.Scene.Proofs`)
* M70 Delta.center: the center of an object does not move with its pose: a check
* M71 Act.step: a move along a path is not between its two fractions: a check
-/

namespace PILeanTest.SceneChecks

open PILean PILean.Picture PILean.Scene PILeanTest.Scenes

/-! ### Statements about the scenes -/

/-- The scene `row` ends as it starts: no dot is drawn at the start, and none at the end. So it
can loop with a cut. -/
theorem row_closes : row.Closes := by decide +kernel

/-- The scene `spinningLine` ends as it starts: its second clip is its first clip backward. -/
theorem spinningLine_closes : spinningLine.Closes := by decide +kernel

/-- The scene `linkedDots` ends as it starts. -/
theorem linkedDots_closes : linkedDots.Closes := by decide +kernel

/-- The pose of the square of `movingAround` at `7 / 2` seconds, half a second into its turn
under the default rate: the slide, the scaling about `(-3, 0)`, and a turn by half of a tenth of
a turn about `(-3, 0)`. -/
theorem movingAround_pose :
    movingAround.poseAt "square" (7 / 2) =
      [.shift (-3, 0), .scale (3 / 10) (-3, 0), .turn (1 / 20) (-3, 0)] := by
  decide +kernel

/-- The tracked abscissa of `tangent` starts at `-2`, is `1 / 2` one second into its move (a
quarter of the clip under `Rate.thereAndBack`), is `3` at the middle of the clip, and is `-2`
again at the end. -/
theorem tangent_value :
    tangent.valueAt "x" 0 = -2 ∧ tangent.valueAt "x" (7 / 2) = 1 / 2 ∧
      tangent.valueAt "x" (9 / 2) = 3 ∧ tangent.valueAt "x" (13 / 2) = -2 := by
  decide +kernel

/-- The pause points of `pythagoras` are at 1 second and at 3 seconds. -/
theorem pythagoras_pauses :
    pythagoras.pauses.map (fun p => (p.1, p.2.1)) = [("stated", 1), ("solved", 3)] := by
  decide +kernel

/-- The dots of `row` start a tenth of a second apart: the ratio `1 / 5` of a fade of half a
second. -/
theorem row_starts (i : Nat) (h : i < 5) :
    (Clip.lagStarts (1 / 5) 0 (dots.map (fadeIn (K := Rat))))[i]? =
      some ((0 : Rat) + (i : Rat) * (1 / 5 * (1 / 2))) :=
  Clip.lagStarts_uniform (1 / 5) 0 (1 / 2) (dots.map (fadeIn (K := Rat))) (by decide +kernel) i
    (by simpa [dots] using h)

/-- The segments of `row` are the spans between its boundaries, and they tile its `14 / 5`
seconds (`Scene.segments_tile`). -/
theorem row_segments_tile :
    row.boundaries = [0, 1 / 10, 1 / 5, 3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10, 4 / 5, 9 / 10,
      19 / 10, 2, 21 / 10, 11 / 5, 23 / 10, 12 / 5, 5 / 2, 13 / 5, 27 / 10, 14 / 5] ∧
      row.dur = 14 / 5 ∧ Tile 0 row.segments row.dur :=
  ⟨by decide +kernel, by decide +kernel, row.segments_tile⟩

/-- The long hand of `exactClock` at every rational time `t` of the twelve seconds: it has
turned by `t / 12` of a turn clockwise about the center. (At a time when that is a whole number
of turns, the pose has no move: `pushMove` keeps no move that changes nothing.) -/
theorem exactClock_minute (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 12) :
    exactClock.poseAt "minute" t = (pushMove (.turn (-1 * (t / 12)) (0, 0)) []).reverse := by
  have hd : exactClock.clampTime t = t := by
    have : exactClock.dur = 12 := by decide +kernel
    simp only [Scene.clampTime, this]; grind
  have hf : (exactClock.prepare.tracks.find? fun tr => "minute" == tr.name).map
      (fun tr => (tr.name, tr.present, tr.cues.map Cue.act?)) =
      some ("minute", true, [some ⟨0, "minute", .turn (-1) (some (0, 0)), 12, .linear⟩]) := by
    decide +kernel
  cases hc : exactClock.prepare.tracks.find? fun tr => "minute" == tr.name with
  | none => rw [hc] at hf; simp at hf
  | some tr =>
    rw [hc] at hf
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨hn, hp, hcues⟩ := hf
    rw [← hn] at hcues
    have hp' : progress 0 12 .linear t = t / 12 := by
      rw [progress_linear (by decide) h0 (by grind)]; grind
    rw [Scene.poseAt, exactClock.deltaAt_of_track "minute" t hc, hd, tr.at_single hcues h0,
      Act.step_pose_turn, hp']

/-- The short hand of `exactClock` at every rational time `t` of the twelve seconds: it has
turned by `t / 144` of a turn clockwise about the center. -/
theorem exactClock_hour (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 12) :
    exactClock.poseAt "hour" t = (pushMove (.turn (-1 / 12 * (t / 12)) (0, 0)) []).reverse := by
  have hd : exactClock.clampTime t = t := by
    have : exactClock.dur = 12 := by decide +kernel
    simp only [Scene.clampTime, this]; grind
  have hf : (exactClock.prepare.tracks.find? fun tr => "hour" == tr.name).map
      (fun tr => (tr.name, tr.present, tr.cues.map Cue.act?)) =
      some ("hour", true, [some ⟨0, "hour", .turn (-1 / 12) (some (0, 0)), 12, .linear⟩]) := by
    decide +kernel
  cases hc : exactClock.prepare.tracks.find? fun tr => "hour" == tr.name with
  | none => rw [hc] at hf; simp at hf
  | some tr =>
    rw [hc] at hf
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨hn, hp, hcues⟩ := hf
    rw [← hn] at hcues
    have hp' : progress 0 12 .linear t = t / 12 := by
      rw [progress_linear (by decide) h0 (by grind)]; grind
    rw [Scene.poseAt, exactClock.deltaAt_of_track "hour" t hc, hd, tr.at_single hcues h0,
      Act.step_pose_turn, hp']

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

/-- At every rational time, the picture of `tour` has no floating part: every mark is at exact
positions of the rationals (`Scene.at_inexact_nil`). -/
theorem tour_exact (t : Rat) : (tour.at t).inexact = [] :=
  at_inexact_nil tour rfl (by decide +kernel) t

/-- The third dot of the group of `groupToTarget` ends on the target. -/
theorem groupToTarget_arrives :
    (groupToTarget.at 2).plan.center? "group.d2" = some (.exact { world := target }) := by
  decide +kernel

/-- The rectangle of `rectangleUnderHyperbola` has the area 2 for every abscissa that is not
zero: its width times its height. -/
theorem underHyperbola_area (x : Rat) (hx : x ≠ 0) : x * (area / x) = area := by
  simp only [area]; grind

/-- The tracked abscissa of `minimumSeeker` ends at 0, where the parabola has its minimum: its
height is not less at any other abscissa. -/
theorem minimumSeeker_arrives :
    minimumSeeker.valueAt "x" 4 = 0 ∧ ∀ x : Rat, height 0 ≤ height x := by
  refine ⟨by decide +kernel, fun x => ?_⟩
  have h : 0 ≤ x * x := by
    rcases Rat.le_total (a := 0) (b := x) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind
  simp only [height]; grind

/-- Inside its morph, `squareToCircle` does not claim an exact picture: the clip is an
illustration there (`Scene.standingAt_of_floating`). -/
theorem squareToCircle_morph_not_exact : (squareToCircle.standingAt (3 / 2)).exact = false :=
  squareToCircle.standingAt_of_floating (3 / 2) ⟨1, 2, "shape", "morph", [.between], []⟩
    (by decide +kernel) (by decide +kernel)

/-- In the last half second of `minimumSeeker` no clip runs, so its picture does not change
(`Scene.at_rest`). -/
theorem minimumSeeker_rest (t : Rat) (h0 : 7 / 2 ≤ t) (h1 : t ≤ 4) :
    minimumSeeker.at t = minimumSeeker.at (7 / 2) :=
  minimumSeeker.at_rest (by decide +kernel) (by decide +kernel) h0 h1 fun q hq => by
    have h := List.all_eq_true.1 (by decide +kernel :
      minimumSeeker.cues.all (fun q => decide (q.stop ≤ 7 / 2 ∨ 4 < q.start)) = true) q hq
    simpa using h

/-- The rate `Rate.bounceOut` has the value of each of its seven knots at its time
(`Rate.eval_knot`). -/
theorem bounceOut_knots : ∀ k ∈ Rate.bounceOut.knots, Rate.bounceOut.eval k.time = k.value :=
  Rate.eval_knot (by decide +kernel) (by decide +kernel)

/-- The pose of the square of `movingAround` at every rational time `t` of its last clip: the slide
and the scaling of the clips before it, then the turn by `1 / 10` of a turn about `(-3, 0)` at the
progress of the default rate (`Scene.poseAt_split`). At `t = 3` the turn is by zero and the pose
has no turn (`pushMove`). -/
theorem movingAround_turn (t : Rat) (h3 : 3 ≤ t) (h4 : t ≤ 4) :
    movingAround.poseAt "square" t =
      (pushMove (.turn (1 / 10 * progress 3 1 .smooth t) (-3, 0))
        [.scale (3 / 10) (-3, 0), .shift (-3, 0)]).reverse := by
  have hd : movingAround.clampTime t = t := by
    have : movingAround.dur = 4 := by decide +kernel
    simp only [Scene.clampTime, this]; grind
  have hf : (movingAround.prepare.tracks.find? fun tr => "square" == tr.name).map
      (fun tr => (tr.name, tr.present, tr.cues.map Cue.act?)) =
      some ("square", true,
        [some ⟨0, "square", .slide (-3, 0), 1, .smooth⟩,
          some ⟨1, "square", .paint (.accent 1), 1, .smooth⟩,
          some ⟨2, "square", .scale (3 / 10) (some (-3, 0)), 1, .smooth⟩,
          some ⟨3, "square", .turn (1 / 10) (some (-3, 0)), 1, .smooth⟩]) := by
    decide +kernel
  have hc0 : (movingAround.prepare.tracks.find? fun tr => "square" == tr.name).map (·.center) =
      some (some (0, 0)) := by
    decide +kernel
  cases hc : movingAround.prepare.tracks.find? fun tr => "square" == tr.name with
  | none => rw [hc] at hf; simp at hf
  | some tr =>
    rw [hc] at hf hc0
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf hc0
    obtain ⟨hn, hp, hcues⟩ := hf
    have hs := Cue.eq_of_map_act? (as := [⟨0, "square", .slide (-3, 0), 1, .smooth⟩,
      ⟨1, "square", .paint (.accent 1), 1, .smooth⟩,
      ⟨2, "square", .scale (3 / 10) (some (-3, 0)), 1, .smooth⟩,
      ⟨3, "square", .turn (1 / 10) (some (-3, 0)), 1, .smooth⟩]) hcues
    simp only [List.map_cons, List.map_nil] at hs
    rw [movingAround.poseAt_split "square" t hc (pre := [_, _, _]) (post := []) hs
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp [ActCue.cue, Cue.stop, Clip.dur, hd] <;> grind)
      (by simp), hd, hn, hc0, hp]
    simp only [ActCue.cue]
    rw [Cue.applyTo_act _ _ _ _ _ h3, Act.step_pose_turn]
    have : (List.foldl
        (fun (δ : Delta Rat) (c : Cue Rat) => c.applyTo "square" (some (0, 0)) c.stop δ)
        ({} : Delta Rat) [⟨0, .act "square" (.slide (-3, 0)) 1 .smooth⟩,
          ⟨1, .act "square" (.paint (.accent 1)) 1 .smooth⟩,
          ⟨2, .act "square" (.scale (3 / 10) (some (-3, 0))) 1 .smooth⟩]).pose =
        ([.scale (3 / 10) (-3, 0), .shift (-3, 0)] : List (Move Rat)) := by decide +kernel
    rw [this]

/-! ### Checks -/

/-- The style of the mark `id` of the scene at the time `t`. -/
def styleAt (s : Scene Rat) (t : Rat) (id : String) : Option StyleDelta :=
  ((s.at t).plan.marks.find? (·.id == id)).map (·.style)

/-- The exact center of the node or coordinate `id` of the scene at the time `t`. -/
def centerAt (s : Scene Rat) (t : Rat) (id : String) : Option (Rat × Rat) :=
  match (s.at t).plan.center? id with
  | some (.exact p) => some p.world
  | _ => none

/-- The picture of the scene at the time `t` by one `Picture.modify` for each object: what the
one pass of `Scene.at` must give for a scene whose objects are elements of its stage. -/
def atByModify (s : Scene Rat) (t : Rat) : Picture Rat :=
  let st := s.stateAt t
  st.objs.foldl (fun pic (n, δ) => pic.modify n (δ.apply n))
    (s.basePicture (fun x => (st.values.lookup x).getD 0) st.frame)

/-- The times at which a scene is checked: its boundaries. -/
def checkTimes (s : Scene Rat) : List Rat := s.boundaries

/-- The problems of the play `play` on the stage `stage`. -/
def problemsOf (stage : List (Elem Rat)) (play : List (Clip Rat)) : List Scene.Problem :=
  ({ stage, play } : Scene Rat).check

/-- The rates by name. -/
def rates : List Rate :=
  [.smooth, .linear, .easeIn, .easeOut, .smoother, .smoothest, .powIn 3, .powOut 3, .rushInto,
    .rushFrom, .doubleSmooth, .thereAndBack, .thereAndBackWithPause, .overshoot, .wiggle,
    .runningStart, .lingering, .backIn, .backOut, .bounceOut, .standard,
    Rate.smooth.squish (1 / 4) (3 / 4), Rate.smooth.scaled (7 / 10)]

/-- The scene of one square and the play `play`. -/
def onSquare (play : List (Clip Rat)) : Scene Rat :=
  { stage := [box (-1, -1) (1, 1) |>.tint |>.named "sq"], play }

/-- The checks. -/
def checks : Array (String × Bool) :=
  let sq : Elem Rat := box (-1, -1) (1, 1) |>.named "sq"
  let twentieths : List Rat := (List.range 21).map fun (i : Nat) => (i : Rat) / 20
  (scenes.map fun (name, s) =>
    (s!"scene: {name} has no problem, and its pictures at its boundaries resolve and draw \
        without an error",
      s.check.isEmpty && 0 < s.dur &&
        (checkTimes s).all fun t =>
          (s.at t).problems.isEmpty && ((s.at t).drawing {}).errors.isEmpty)).toArray ++
  #[("scene: the durations of the scenes come from their clips",
      scenes.map (·.2.dur) == [5 / 2, 4, 3, 15 / 2, 14 / 5, 11 / 2, 11 / 2, 3, 2, 4, 4, 4, 12, 4]),
    ("scene: the clips of a play tile it",
      row.spans == [(0, 9 / 10), (9 / 10, 19 / 10), (19 / 10, 14 / 5)]),
    ("scene: a rate changes the progress and not the times",
      ({ tangent with play := tangent.play.map (·.rate .linear) } : Scene Rat).spans ==
        tangent.spans &&
        ({ tangent with play := tangent.play.map (·.rate .linear) } : Scene Rat).boundaries ==
          tangent.boundaries),
    ("scene: `during` stretches a group of clips to a duration, `speed` divides the durations, \
        and a repetition multiplies them",
      ((lagged (1 / 5) (dots.map (fadeIn (K := Rat)))).during 9).dur == 9 &&
        ((slide (K := Rat) "sq" (1, 0)).speed 4).dur == 1 / 4 &&
        ((seq [slide (K := Rat) "sq" (1, 0), wait (1 / 2)]).speed 2).dur == 3 / 4 &&
        ((slide (K := Rat) "sq" (1, 0)).repeated 3).dur == 3 &&
        (((slide (K := Rat) "sq" (1, 0)).repeated 3).cues 2).map (·.start) == [2, 3, 4]),
    ("scene: the starts of a lagged group are by the duration of the clip before",
      (row.cues.take 5).map (·.start) == [0, 1 / 10, 1 / 5, 3 / 10, 2 / 5] &&
        ((lagged (1 / 2) [slide (K := Rat) "a" (1, 0) |>.during 4, slide "b" (1, 0)]).cues
          0).map (·.start) == [0, 2]),
    ("scene: the rates by name: each is well formed, starts at 0, and has its stated values",
      rates.all (·.wellFormed) && rates.all (·.eval 0 == 0) &&
        Rate.smooth.eval (1 / 2) == 1 / 2 && Rate.smooth.eval (1 / 4) == 5 / 32 &&
        Rate.linear.eval (1 / 3) == 1 / 3 && Rate.easeIn.eval (1 / 2) == 1 / 4 &&
        Rate.easeOut.eval (1 / 2) == 3 / 4 && Rate.smoother.eval (1 / 2) == 1 / 2 &&
        Rate.smoother.eval (1 / 4) == 53 / 512 && Rate.thereAndBack.eval (1 / 2) == 1 &&
        Rate.thereAndBack.final == 0 && Rate.overshoot.eval (7 / 10) == 11 / 10 &&
        Rate.overshoot.final == 1 && Rate.wiggle.eval (3 / 4) == -1 &&
        Rate.bounceOut.eval (6 / 11) == 3 / 4 && Rate.rushInto.eval (1 / 2) == 5 / 16 &&
        (Rate.smooth.scaled (7 / 10)).final == 7 / 10 &&
        (Rate.smooth.squish (1 / 4) (3 / 4)).eval (1 / 8) == 0 &&
        (Rate.smooth.squish (1 / 4) (3 / 4)).eval (1 / 2) == 1 / 2 &&
        Rate.lingering.eval (9 / 10) == 1),
    ("scene: a polynomial rate is exact, and a CSS curve is not; its value is near the curve",
      (rates.filter (!·.exact)) == [Rate.standard] &&
        Rate.standard.eval (1 / 2) == 1 / 2 &&
        decide ((Rate.css (1 / 4) (1 / 10) (1 / 4) 1).eval (1 / 2) - 4 / 5 < 1 / 100) &&
        decide (4 / 5 - (Rate.css (1 / 4) (1 / 10) (1 / 4) 1).eval (1 / 2) < 1 / 100)),
    ("scene: a reversed rate is the rate backward from its end, at every twentieth",
      rates.all fun r => r.reversed.wellFormed &&
        twentieths.all fun x =>
          if r.exact then r.reversed.eval x == r.final - r.eval (1 - x)
          else decide (r.reversed.eval x - (r.final - r.eval (1 - x)) < 1 / 1000000) &&
            decide (r.final - r.eval (1 - x) - r.reversed.eval x < 1 / 1000000)),
    ("scene: an object is not drawn before its entrance, and is drawn in part during it",
      (styleAt squareToCircle 0 "shape").bind (·.opacity) == some 0 &&
        (styleAt squareToCircle (1 / 2) "shape").bind (·.trim) == some (0, 1 / 2) &&
        (styleAt squareToCircle (1 / 2) "shape").bind (·.opacity) == none &&
        (styleAt row 0 "dot3").bind (·.opacity) == some 0 &&
        (styleAt row (9 / 10) "dot3").bind (·.opacity) == none),
    ("scene: the fill of an outline that is being drawn has the opacity of the drawn fraction",
      (styleAt (onSquare [create "sq"]) (1 / 2) "sq").bind (·.fillOpacity) == some (1 / 2) &&
        (styleAt (onSquare [create "sq"]) 1 "sq").bind (·.fillOpacity) == none),
    ("scene: a paint is a mixture of two roles of the theme at a rational fraction",
      (styleAt movingAround (3 / 2) "square").bind (·.stroke) ==
        some (.mix .ink (.accent 1) (1 / 2)) &&
        (styleAt movingAround 4 "square").bind (·.stroke) == some (.accent 1) &&
        (styleAt movingAround 4 "square").bind (·.fill) == some (.flat (.accent 1))),
    ("scene: a dependent element is a function of the tracked value, and an element placed \
        beside it by name resolves",
      centerAt tangent (9 / 2) "P" == some (3, 9 / 4) &&
        ((tangent.at (9 / 2)).plan.marks.any (·.id == "name"))),
    ("scene: an element that names two objects follows them",
      centerAt linkedDots 2 "A" == some (-3, 2) && centerAt linkedDots 2 "B" == some (-1, -1) &&
        ((linkedDots.at 2).plan.pathOf? "link").map (·.coords.map LocOf.pos?) ==
          some [some { world := (-3, 2) }, some { world := (-1, -1) }]),
    ("scene: the camera's frame at a rational time is exact, and is the view of the picture",
      tangent.frameAt (5 / 2) == { center := (-2, 1), height := 4 } &&
        tangent.frameAt 2 == { center := (-1, 1 / 2), height := 16 / 3 } &&
        (tangent.at (5 / 2)).view == some ((-50 / 9, -1), (14 / 9, 3)) &&
        (tangent.at 0).scaleLengths),
    ("scene: a key-frame motion takes its own time, is absent before it, and is drawn in it",
      migration.cues.map (·.start) == [0, 1, 5] && migration.dur == 11 / 2 &&
        !(migration.at 0).ids.contains "turn" && (migration.at 3).ids.contains "turn" &&
        (migration.at 3).elems.getLast? == some ((quarterTurn.draw 2).named "turn") &&
        (migration.at 0).elems.getLast? == some (.scope { name := "turn", opacity := some 0 } [])),
    ("scene: the object of a custom clip is the function of the time in the clip",
      ((onSquare [custom "c" 2 fun t => dot at(t, 0)]).at (3 / 2)).find? "c" ==
        some ((dot at((3 / 2 : Rat), 0)).named "c")),
    ("scene: the illustrations of a scene are listed with their reasons",
      movingAround.inexact.isEmpty && row.inexact.isEmpty && exactClock.inexact.isEmpty &&
        squareToCircle.inexact == [(1, "shape", [.between])] &&
        migration.inexact == [(0, "title", [.glyphs]), (1, "turn", [.keyFrames])] &&
        dotOnShapes.inexact == [(1, "dot", [.length]), (3 / 2, "dot", [.length])] &&
        (onSquare [slide "sq" (1, 0) |>.rate .standard]).inexact == [(0, "sq", [.spline])]),
    ("scene: the table of the clips has one row for each leaf clip, with its times",
      movingAround.table.map (fun r => (r.start, r.stop, r.object, r.kind, r.exact)) ==
        [(0, 1, "square", "slide", true), (1, 2, "square", "paint", true),
          (2, 3, "square", "scale", true), (3, 4, "square", "turn", true)]),
    ("scene: inside a clip that is an illustration the scene does not claim an exact picture, \
        and at its ends it does",
      !(squareToCircle.standingAt (3 / 2)).exact && (squareToCircle.standingAt 1).exact &&
        (squareToCircle.standingAt 2).exact &&
        (squareToCircle.standingAt (3 / 2)).clips == [("shape", [.between])] &&
        (squareToCircle.standingAt (3 / 2)).picture.any
          (·.2.contains (.declared Scene.morphWhy))),
    ("scene: a turn that the field does not hold is a floating part of the picture, and the \
        scene does not claim an exact picture then",
      (movingAround.standingAt (7 / 2)).picture == [("square", [.turn])] &&
        !(movingAround.standingAt (7 / 2)).exact && (movingAround.standingAt (5 / 2)).exact &&
        (row.standingAt (7 / 5)).exact && !(row.standingAt 1).exact),
    ("scene: a key-frame motion is exact at its key frames and an illustration between them",
      (migration.floatingAt 2).isEmpty && (migration.floatingAt (5 / 2)) ==
        [("turn", [.keyFrames])]),
    ("scene: a scene of free paths under exact moves has no floating part at any checked time, \
        and a scene with a turn is not such a scene",
      tour.exactMoves && !movingAround.exactMoves && !tangent.exactMoves &&
        ((List.range 41).all fun (i : Nat) => (tour.at ((i : Rat) / 10)).inexact.isEmpty)),
    ("scene: an object that the stage does not have is reported",
      problemsOf [sq] [fadeIn "sq", fadeOut "circle"] == [.unknownObject (1 / 2) "circle"]),
    ("scene: two acts on one property of one object at one time are reported, and a turn with \
        a slide is not",
      problemsOf [sq] [together [fade "sq" (1 / 2), fadeOut "sq"]] == [.overlap "sq" .opacity 0] &&
        problemsOf [sq] [together [turn "sq" (1 / 4), slide "sq" (1, 0)]] == []),
    ("scene: a rate whose knots are out of order is reported",
      problemsOf [sq] [slide "sq" (1, 0) |>.rate ⟨[{ time := 1 / 2, value := 1 }]⟩] ==
        [.badRate 0]),
    ("scene: a negative duration is reported and counts as zero",
      problemsOf [sq] [slide "sq" (1, 0) |>.during (-1)] == [.negative 0] &&
        (slide (K := Rat) "sq" (1, 0) |>.during (-1)).dur == 0),
    ("scene: a second pause point of one name is reported",
      problemsOf [sq] [pause "a", wait, pause "a"] == [.duplicatePause "a"]),
    ("scene: a camera that follows an object that the scene does not have is reported",
      problemsOf [sq] [follow "circle"] == [.unknownObject 0 "circle"]),
    ("scene: an object that appears is absent before and on the stage after, and an object that \
        is replaced has left the stage",
      let s := onSquare [wait 1, appear "sq"]
      let r : Scene Rat :=
        { stage := [sq, circle at(0, 0) at(1, 0) |>.named "c"], play := [replace "sq" "c"] }
      (styleAt s (1 / 2) "sq").bind (·.opacity) == some 0 &&
        (styleAt s 2 "sq").bind (·.opacity) == none &&
        !(r.deltaAt "sq" 1).present && (r.deltaAt "c" 1).present),
    ("scene: a move along a part of a path goes between its two fractions of the length",
      let s : Scene Rat :=
        { stage := [circle at(0, 0) at(2, 0) |>.named "c", dot at(0, 0) |>.named "d"],
          play := [alongPart "d" "c" (1 / 4) (3 / 4) |>.rate .linear] }
      s.check.isEmpty && (s.deltaAt "d" (1 / 2)).place == some ("c", 1 / 2) &&
        (s.deltaAt "d" 1).place == some ("c", 3 / 4)),
    ("scene: a value that the scene does not track is reported",
      problemsOf [sq] [set "x" 1] == [.unknownTracker 0 "x"]),
    ("scene: the reverse of a clip that goes to a value from the present one is reported, and \
        so is a speed that is not positive",
      problemsOf [sq] [(fade "sq" (1 / 2)).reverse] == [.invalid 0 notReversible] &&
        problemsOf [sq] [(paint "sq" .highlight).reverse] == [.invalid 0 notReversible] &&
        (problemsOf [sq] [(slide "sq" (1, 0)).speed 0]).length == 1),
    ("scene: a turn that names no center, of an object whose coordinates give none, is \
        reported",
      problemsOf [draw (Path.start at(0, 0) |>.quadTo at(1, 2) at(2, 0)) |>.named "arc"]
        [turn "arc" (1 / 4)] == [.noCenter 0 "arc"] &&
        problemsOf [sq] [turn "sq" (1 / 4)] == []),
    ("scene: an act on a part of a text that is not a paint is reported",
      problemsOf [formula "eq" "a + b"] [slide (part "eq" "a") (1, 0)] ==
        [.partAct 0 "eq.a"] &&
        problemsOf [formula "eq" "a + b"] [paint (part "eq" "a") .highlight] == []),
    ("scene: a loop with a cut that does not end as it starts is reported",
      ({ stage := [sq], play := [slide "sq" (1, 0)], loop := some .cut } : Scene Rat).check ==
        [.notClosed] &&
        ({ stage := [sq], play := [slide "sq" (1, 0)],
           loop := some (.crossfade (1 / 2)) } : Scene Rat).check == []),
    ("scene: a paint of a part of a text is a change of style of that part",
      ((pythagoras.at 2).find? "eq").map (fun
        | .leaf (.node _ _ _ _ _ _ ps) => ps.map (·.1)
        | _ => []) == some ["c^2"]),
    ("scene: the slides of a scene are its pictures at its pause points",
      pythagoras.slides.map (fun sl => (sl.1, sl.2.1)) ==
        [("stated", "The theorem of Pythagoras."),
          ("solved", "The same statement, solved for $c$.")] &&
        (pythagoras.slides.map fun sl => sl.2.2.plan.textOf? "eq") ==
          [some "$a^2 + b^2 = c^2$", some "$c = \\sqrt{a^2 + b^2}$"]),
    ("scene: frame `i` of a baked output is the scene at `i / fps`, and the pictures of a \
        scene prepared once are its pictures",
      (row.frameTimes 10).length == 28 && (row.frameTimes 10)[3]? == some (3 / 10) &&
        decide (row.frame' 3 10 = row.at (3 / 10)) &&
        decide (movingAround.atAll [0, 1 / 2, 7 / 2, 9] =
          [0, 1 / 2, 7 / 2, 9].map movingAround.at)),
    ("scene: a crossfade adds its time to the cycle of a scene, and the frames cover the cycle",
      let s : Scene Rat := { onSquare [slide "sq" (1, 0)] with loop := some (.crossfade (1 / 2)) }
      s.dur == 1 && s.cycle == 3 / 2 && (s.frameTimes 10).length == 15 &&
        ({ s with loop := some .cut } : Scene Rat).cycle == 1),
    ("scene: inside a morph, the shape before it fades out as the shape after it fades in",
      (styleAt squareToCircle (5 / 4) "shape").bind (·.opacity) == some (27 / 32) &&
        (styleAt squareToCircle 2 "shape").bind (·.opacity) == none),
    ("scene: before its start a scene shows its first picture, and after its end its last",
      decide (movingAround.at (-1) = movingAround.at 0) &&
        decide (movingAround.at 9 = movingAround.at 4) &&
        decide (movingAround.at 3 ≠ movingAround.at 4)),
    ("scene: the one pass of the denotation gives the picture that one change of an element \
        for each object gives",
      [row, movingAround, tangent, linkedDots, groupToTarget, twoThemes].all fun s =>
        (checkTimes s ++ [s.dur / 3, s.dur * 5 / 7]).all fun t =>
          decide (s.at t = atByModify s t)),
    ("scene: the scenes that loop with a cut end as they start",
      decide row.Closes && decide spinningLine.Closes && decide linkedDots.Closes &&
        decide rectangleUnderHyperbola.Closes && !decide movingAround.Closes),
    ("scene: a clip and then its reverse show the clip backward: the pose at a time after the \
        middle is the pose at the mirrored time",
      let s := onSquare [seq [slide "sq" (2, 1), scaleAbout "sq" (2, 1) 3 |>.rate .easeIn,
        turnAbout "sq" (0, 0) (1 / 3), applyMatrix "sq" 1 1 0 2 |>.rate .overshoot],
        (seq [slide "sq" (2, 1), scaleAbout "sq" (2, 1) 3 |>.rate .easeIn,
          turnAbout "sq" (0, 0) (1 / 3), applyMatrix "sq" 1 1 0 2 |>.rate .overshoot]).reverse]
      s.check.isEmpty && s.dur == 8 && decide s.Closes &&
        ((List.range 33).all fun (i : Nat) =>
          decide (s.poseAt "sq" (4 + (i : Rat) / 8) = s.poseAt "sq" (4 - (i : Rat) / 8)))),
    ("scene: the reverse of a group runs its clips backward in time, and the reverse of an \
        entrance is the exit",
      let c : Clip Rat := lagged (1 / 4) [create "sq", slide "sq" (1, 0) |>.during 2]
      let s := onSquare [c, c.reverse]
      c.reverse.dur == c.dur && s.check.isEmpty && decide s.Closes &&
        ((List.range 19).all fun (i : Nat) =>
          let u := (i : Rat) / 8
          (styleAt s (c.dur + u) "sq").bind (·.trim) == (styleAt s (c.dur - u) "sq").bind (·.trim)
            && decide (s.poseAt "sq" (c.dur + u) = s.poseAt "sq" (c.dur - u)))),
    ("scene: an emphasis returns the object to its state",
      [indicate (K := Rat) "sq", wiggle "sq", pulse "sq", flash "sq"].all fun c =>
        let s := onSquare [c]
        s.check.isEmpty && decide (s.at 1 = s.at 0) && decide (s.at (1 / 4) ≠ s.at 0)),
    ("scene: the pose is drawn in its order: the corners of the square of `movingAround` after its \
        slide and its scaling about `(-3, 0)`",
      ((movingAround.at 3).plan.pathOf? "square").map (·.coords.map LocOf.pos?) ==
        some [some { world := (-33 / 10, -3 / 10) }, some { world := (-27 / 10, -3 / 10) },
          some { world := (-27 / 10, 3 / 10) }, some { world := (-33 / 10, 3 / 10) }]),
    ("scene: a turn and a scaling that name no center are about the center of the object, \
        moved with it",
      (onSquare [slide "sq" (4, 2), turn "sq" (1 / 4)]).poseAt "sq" 2 ==
        [.shift (4, 2), .turn (1 / 4) (4, 2)] &&
        (onSquare [scale "sq" 2]).poseAt "sq" 1 == [.scale 2 (0, 0)]),
    ("scene: moves of one kind about one center merge, and a move that changes nothing is not \
        kept",
      (onSquare [slide "sq" (1, 0), slide "sq" (0, 1)]).poseAt "sq" 2 == [.shift (1, 1)] &&
        (onSquare [turnAbout "sq" (0, 0) (1 / 2), turnAbout "sq" (0, 0) (1 / 2)]).poseAt "sq" 2
          == [] &&
        (onSquare [turnAbout "sq" (0, 0) (1 / 2), turnAbout "sq" (1, 0) (1 / 2)]).poseAt "sq" 2
          == [.turn (1 / 2) (0, 0), .turn (1 / 2) (1, 0)]),
    ("scene: an object that grows from a point is absent at the start and has no pose at the \
        end",
      let s := onSquare [growFrom "sq" (0, 0)]
      s.check.isEmpty && (styleAt s 0 "sq").bind (·.opacity) == some 0 &&
        s.poseAt "sq" (1 / 2) == [.scale (101 / 200) (0, 0)] && s.poseAt "sq" 1 == [] &&
        (styleAt s 1 "sq").bind (·.opacity) == none),
    ("scene: a trim goes from the drawn part to the part between two fractions of the outline, \
        and an object that shrinks to a point exits there",
      let s := onSquare [trim "sq" (1 / 4) (3 / 4) |>.rate .linear]
      let t := onSquare [shrinkTo "sq" (0, 0)]
      s.check.isEmpty && (styleAt s (1 / 2) "sq").bind (·.trim) == some (1 / 8, 7 / 8) &&
        (styleAt s 1 "sq").bind (·.trim) == some (1 / 4, 3 / 4) &&
        t.check.isEmpty && t.poseAt "sq" 1 == [.scale (1 / 100) (0, 0)] &&
        (styleAt t 1 "sq").bind (·.opacity) == some 0),
    ("scene: an object on a path has its origin at the fraction of the length of the path",
      centerAt dotOnShapes (2 : Rat) "dot" == some (0, 2) &&
        centerAt dotOnShapes (5 / 2 : Rat) "dot" == some (-2, 0) &&
        (dotOnShapes.deltaAt "dot" (9 / 4)).place == some ("circle", 3 / 8)),
    ("scene: a replacement ends with the other object in the place of the first",
      let s : Scene Rat :=
        { stage := [sq, circle at(0, 0) at(1, 0) |>.named "c"], play := [replace "sq" "c"] }
      s.check.isEmpty && (styleAt s 0 "c").bind (·.opacity) == some 0 &&
        (styleAt s 1 "sq").bind (·.opacity) == some 0 &&
        (styleAt s 1 "c").bind (·.opacity) == none &&
        (styleAt s (1 / 2) "c").bind (·.opacity) == some (1 / 2)),
    ("scene: the start and the end of every cue are boundaries of its scene",
      scenes.all fun (_, s) =>
        s.cues.all fun q => s.boundaries.contains q.start && s.boundaries.contains q.stop),
    ("scene: two acts on one property of one object at one time have a defined result: each goes \
        from the value that the acts before it leave at that time, in the order of the starts and \
        then of the play; the scene reports the overlap",
      let s := onSquare [together [fade "sq" (1 / 2) |>.during 2 |>.rate .linear,
        fadeOut "sq" |>.during 2 |>.rate .linear]]
      s.problems == [.overlap "sq" .opacity 0] &&
        (s.deltaAt "sq" 1).opacity == (1 + (1 / 2 - 1) * (1 / 2)) * (1 - 1 / 2) &&
        (s.deltaAt "sq" 2).opacity == 0),
    ("scene: a camera that follows is an illustration, and the scene core leaves its frame as it \
        is (the camera package gives it)",
      let s := onSquare [slide "sq" (2, 0), follow "sq"]
      s.table.map (·.whys) == [[], [.follow]] && s.frameAt (3 / 2) == s.frame &&
        !(s.standingAt (3 / 2)).exact),
    ("scene: the camera of `tangent` pans with its point: the abscissa of the center of the view \
        is the abscissa of the point at every eighth of a second of the pan",
      (List.range 33).all fun (i : Nat) =>
        let t : Rat := 5 / 2 + (i : Rat) / 8
        (centerAt tangent t "P").map (·.1) == some (tangent.frameAt t).center.1),
    ("scene: one scene draws in the light and in the dark theme, and the two differ",
      match (twoThemes.at 2).toSvg { theme := .light }, (twoThemes.at 2).toSvg { theme := .dark }
      with
      | .ok a, .ok b => a != b
      | _, _ => false)]

/-! ### The cost of the denotation -/

/-- A scene of `n` squares in rows of twenty. Each enters, slides, turns as it is painted, and
exits: five cues for each object, with lagged starts. -/
def crowd (n : Nat) : Scene Rat :=
  let names := (List.range n).map fun i => s!"b{i}"
  { title := "A crowd of squares"
    frame := { height := 24 }
    stage := names.zipIdx.map fun (name, i) =>
      let x : Rat := ((i % 20 : Nat) : Rat) - 10
      let y : Rat := ((i / 20 : Nat) : Rat) - 7
      box (x, y) (x + 3 / 5, y + 3 / 5) |>.tint |>.named name
    play :=
      [ lagged (1 / 50) (names.map fadeIn),
        together (names.map (slide · (1, 1 / 2))),
        lagged (1 / 50)
          (names.map fun name => together [turnAbout name (0, 0) (1 / 4), paint name (.accent 1)]),
        together (names.map fadeOut) ] }

/-- Prints the measured cost of `Scene.at` for a scene of 300 objects: the time to prepare the
scene, the time for a picture at each of 1000 times with the scene prepared once, the time for
`Scene.at` called at each of 100 times (the scene prepared each time), and, for comparison, the
time to resolve and to draw one of the pictures. -/
def printCost : IO Unit := do
  let s := crowd 300
  let t0 ← IO.monoNanosNow
  let p := s.prepare
  IO.println s!"scene: {p.tracks.length} objects, {s.cues.length} cues, {s.dur} s"
  let t1 ← IO.monoNanosNow
  let ts : List Rat := (List.range 1000).map fun (i : Nat) => s.dur * (i : Rat) / 1000
  let pics := s.atAll ts
  let wrapped := pics.foldl (fun acc pic => acc + (pic.elems.filter fun
    | .scope .. => true
    | _ => false).length) 0
  IO.println s!"1000 pictures, {wrapped} elements under a pose"
  let t2 ← IO.monoNanosNow
  let again := (ts.take 100).foldl (fun acc t => acc + (s.at t).elems.length) 0
  IO.println s!"100 pictures by `Scene.at`, {again} elements"
  let t3 ← IO.monoNanosNow
  let pic := s.at (s.dur * 3 / 5)
  IO.println s!"one picture: {pic.plan.marks.length} marks, {pic.inexact.length} floating"
  let t4 ← IO.monoNanosNow
  let d := pic.drawing {}
  IO.println s!"one drawing: {d.items.size} items, errors {d.errors}"
  let t5 ← IO.monoNanosNow
  let ms (a b : Nat) : Float := (b - a).toFloat / 1000000
  IO.println s!"prepare: {ms t0 t1} ms"
  IO.println s!"Scene.at, scene prepared once: {ms t1 t2 / 1000} ms for each picture"
  IO.println s!"Scene.at, scene prepared each time: {ms t2 t3 / 100} ms for each picture"
  IO.println s!"Picture.plan of one picture: {ms t3 t4} ms"
  IO.println s!"Picture.drawing of one picture: {ms t4 t5} ms"

end PILeanTest.SceneChecks
