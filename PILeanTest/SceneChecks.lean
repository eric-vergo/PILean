/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene
import PILeanTest.Scenes

/-!
# Checks of the scene core

The scenes of `PILeanTest.Scenes` have no problem, their pictures resolve and draw without an
error at their boundaries, and the rules of `docs/design/scenes.md` hold on them: times come
from the structure of the play, a rate changes the progress and never the times, an object is
absent before its entrance and keeps its pose when it is not drawn, a paint is a mixture of two
roles of the theme, a reversed clip shows its clip backward, a function of time is exact as its
value, a part of an outline is by length, a turn about the center uses the element as drawn,
and each kind of problem is reported. The checks named "review" test the findings of the review
of the scene core.

## Main definitions

* `checks`: the checks, by name.
* `crowd`, `printCost`: a scene of `n` objects, and the measured cost of its pictures.

`printCost` measures the cost of `Scene.at` on a scene of 300 objects (`lake test --
--scene-cost`).

## Changes that the checks catch

Each line is one change to a rule of the scene core or of the rules of the picture core that it
relies on, for which a check of this module or of `PILeanTest.PictureRender.exactPlanChecks` fails.

* M01 Rate.lerpPairs: the point between two numbers is at the square of the fraction
* M02 Rate.evalFrom: a piece is evaluated from the start of the clip, not from the knot before
* M03 Rate.Piece.smooth: the default piece is of degree 4
* M04 Rate.thereAndBack: the act is not undone at the end
* M05 Rate.Piece.reversed: a polynomial piece is not run backward
* M06 Rate.reversedGo: the values are not measured from the end
* M07 Rate.wellFormedFrom: two knots at one time are well formed
* M08 Rate.exact: a spline piece is exact
* M09 Rate.squish: the knots are not put between a and b
* M10 Rate.eval: the start of a clip is evaluated by its first piece
* M11 Clip.dur: a negative duration is not counted as zero
* M12 Clip.lagDur: the last clip of a lagged group may end after the group
* M13 Clip.cuesSeq: the clips of a sequence start together
* M14 Clip.cuesLag: a lagged start is by the ratio, not by the duration before
* M15 Clip.cues: the repetitions of a clip start together
* M16 Clip.during: a group is stretched by d, not to d
* M17 Clip.rate: a rate changes the duration of an act
* M18 Act.inverse?: the inverse of a slide is the slide
* M19 Clip.reverseSeq: the reverse of a sequence keeps its order
* M20 Clip.reversePar: the reverses of clips together start together
* M21 pushMove: a merged move that changes nothing is kept
* M22 Move.merge?: two turns about one center multiply
* M23 Move.steps: a scaling is about the origin
* M24 Act.step: a turn is done in full from its start
* M25 Act.step: the second coordinate of a slide is not at the progress
* M26 Act.step: a fade out fades in
* M27 Act.step: create draws the whole outline at once
* M28 Act.step: a paint is done in full from its start
* M30 progress: a clip of no duration stays at progress 0
* M31 Cue.applyTo: a cue at its start has not started
* M32 insertCue: a cue goes before the cues of its start
* M33 Scene.prepare: an object whose first act is an entrance is on the stage
* M34 Delta.visible: a transparent object counts as drawn
* M35 applyPose: the pose of an object is not applied
* M36 poseXform: the moves are applied last first
* M37 valueOf: a tracked value goes from 0, not from its present value
* M38 CameraAct.apply: a pan is done in full in its first coordinate
* M39 Scene.basePicture: lengths on the page do not scale with the camera
* M41 insertTime: a time already there is put in again
* M42 Row.floatingAt: an illustration is floating at its start
* M43 Cue.row?: a rate with a spline piece is exact
* M44 Act.whys: a morph is exact
* M45 Scene.standingAt: the clips that are illustrations are not counted
* M46 exactAct: a change into another element is an exact act
* M47 Scene.problems: overlaps are not reported
* M48 Scene.problems: a duration between -1 and 0 is not reported
* M49 Scene.problems: two pause points of one name are not reported
* M50 Scene.check: a loop with a cut that does not close is not reported
* M51 Delta.trimmed: the fill does not come with the drawn outline
* M52 paintStyle: a finished paint stays a mixture
* M53 fadeElem: the opacity of the element itself is dropped
* M54 Scene.frameTimes: frame i is at i seconds
* M55 Scene.clampTime: a time before 0 is not brought into the scene
* M56 Scene.cycle: the crossfade does not add to the cycle
* M57 boxCenter?: the center of a box is its low corner
* M58 morphElem: the fraction of the way is not that of the act
* M59 Path.rect: the corners are in the coordinates of the picture
* M60 Scope.stepProblems: an origin by name under a moving wrapper is no problem
* M61 Scope.stepProblems: an origin at a name that the picture does not have is no problem
* M62 fadeDur: a fade takes one second
* M63 indicate: the emphasis does not return
* M64 growFrom: the object does not start small
* M65 box: a corner of the rectangle is wrong
* M67 Act.step: appear does not put the object on the stage
* M68 Act.step: the object that is replaced stays on the stage
* M69 sortCues: the cues are not put in the order of their starts
* M70 Delta.center: the center of an object does not move with its pose
* M71 Act.step: a move along a path is not between its two fractions
* M72 Cue.row?: a part of an outline is exact whatever its lengths are
* M73 Scene.lengthsHeld: a change of shape does not count
* M74 Delta.apply: an object that is not drawn loses its pose
* M75 Track.ctr: the center ignores the element that replaced the object
* M76 Scene.prepare: the center of a dependent element is at other tracked values
* M77 boxPts?: a node placed by another anchor has its place as center
* M78 Scene.problems: a turn about the center while another turn runs is no problem
* M79 Scene.problems: a height of the camera that is not positive is no problem
* M80 Scene.problems: a zoom that is not positive is no problem
* M81 Scene.problems: an opacity outside [0, 1] is no problem
* M82 Scene.problems: a drawn part outside its range is no problem
* M84 Act.inverse?: an entrance under a rate that does not end at 1 is undone
* M85 Clip.reverse: an instant act is undone at the start of its reversed clip
* M86 runTogether: two instants at one time do not run together
* M87 related: a scope and an element inside it are not related
* M88 Cue.touches: a replacement does not touch the object that enters
* M89 Act.channel: a move along a path is on the pose
* M90 Scene.floatingAt: the seam of a crossfade is exact
* M91 Scene.frameTimes: a scene of no duration has no frame
* M92 Rate.squish: the start is not brought into [0, 1]
* M93 Cue.row?: the keys of a motion with no reason are kept
* M94 Cue.row?: the reasons of a motion are dropped
* M95 Coord.run: a corner of a name under a slanted map is no problem
* M96 Scene.problems: a key time of a motion outside the motion is no problem
* M97 Scene.problems: a frame that is not positive is no problem
* M98 Scene.turnsHeldAt: every turn counts as held
* M99 Move.held: every turn counts as held
* M101 keepsRatios: a scaling by two factors keeps the ratios of lengths
* M102 keepsRatios: every linear map keeps the ratios of lengths
* M103 keepsRatios: a similarity whose factor the field does not hold keeps the lengths in the field
* M104 heldOf: the transformations of the scopes and the wrappers do not count
* M105 heldOf: the leaf is read without the transformations around it
* M106 keepsRatios: a scaling by a factor and its negative does not keep the ratios
* M107 keepsRatios: a similarity that reflects does not keep the ratios
* M108 Scene.lengths: a custom clip and a motion do not change the lengths
* M110 Scene.lengths: an act that changes the shape does not change the lengths
* M111 Scene.lengths: a replacement changes the lengths of its target, not of the replaced object
* M109 Coord.run: a corner of a name under a quarter turn or a swap of the axes is no problem
* N01 Cue.row?: a custom clip is an illustration
* N02 Cue.row?: a tracked value under a spline rate is exact
* N03 Cue.row?: a camera move under a spline rate is exact
* N04 Act.whys: a replacement is exact
* N05 Rate.exact: one polynomial piece makes a rate exact
* N06 Act.whys: unwrite is exact
* N07 Scene.prepare: the cues are not sorted
* N08 sortCues: cues of one start in the reverse order of the play
* N09 Rate.evalFrom: a later piece is measured from the first knot's time
* N10 Rate.splineHalvings: three halvings
* N11 progress: the fraction of time is halved
* N12 Move.merge?: scalings about two centers merge
* N13 Move.merge?: matrices multiply in the other order
* N14 poseImage?: the moves map the center in the opposite order
* N15 pushMove: a move that changes nothing is kept after a move of another kind
* N16 Move.merge?: turns about two centers merge
* N17 runTogether: clips that touch run together
* N18 Scene.problems: a scaling about a missing center is not reported
* N19 fadeElem: the opacity of the element itself is dropped
-/

namespace PILeanTest.SceneChecks

open PILean PILean.Picture PILean.Scene PILeanTest.Scenes

/-! ### Checks -/

/-- The style of the mark `id` of the scene at the time `t`. -/
def styleAt (s : Scene Rat) (t : Rat) (id : String) : Option StyleDelta :=
  ((s.at t).plan.marks.find? (·.id == id)).map (·.style)

/-- The outlines that go to others in the picture of the scene at the time `t`: false and 0 for
one that leaves, true and the fraction of the way for one that enters. -/
def changesAt (s : Scene Rat) (t : Rat) : List (Bool × Rat) :=
  (s.at t).plan.groups.filterMap fun g =>
    match g.change with
    | some (.leave _) => some (false, 0)
    | some (.enter _ p _) => some (true, p)
    | _ => none

/-- The exact center of the node or coordinate `id` of the scene at the time `t`. -/
def centerAt (s : Scene Rat) (t : Rat) (id : String) : Option (Rat × Rat) :=
  match (s.at t).plan.center? id with
  | some (.exact p) => some p.world
  | _ => none

/-- The picture of the scene at the time `t` by one `Picture.modify` for each object: what the
one pass of `Scene.at` must give for a scene whose objects are elements of its stage. -/
def atByModify (s : Scene Rat) (t : Rat) : Picture Rat :=
  let st := s.stateAt t
  st.objs.foldl (fun pic (n, δ) => pic.modify n fun e => δ.apply n e)
    (s.basePicture (fun x => (st.values.lookup x).getD 0) st.frame)

/-- The times at which a scene is checked: its boundaries. -/
def checkTimes (s : Scene Rat) : List Rat := s.boundaries

/-- The problems of the play `play` on the stage `stage`. -/
def problemsOf (stage : List (Elem Rat)) (play : List (Clip Rat)) : List Scene.Problem :=
  ({ stage, play } : Scene Rat).check

/-- The share of each role in the ink: a mixture of mixtures as one list. -/
def shares (weight : Rat := 1) : Ink → List (Role × Rat)
  | .role r => [(r, weight)]
  | .rgba _ => []
  | .mix a b t => shares (weight * (1 - t)) a ++ shares (weight * t) b

/-- The sum of the differences between the shares of the roles in two inks. -/
def inkDistance (a b : Ink) : Rat :=
  let xs := shares 1 a ++ shares (-1) b
  (xs.map (·.1)).eraseDups.foldl (fun acc r =>
    let d := (xs.filter (·.1 == r)).foldl (fun acc x => acc + x.2) 0
    acc + max d (-d)) 0

/-- The inks that the object `id` shows at the time `t`: of its line, of its flat fill and of its
text, from its own style and the scopes around it; none for an object that is not drawn. -/
def inksAt (s : Scene Rat) (t : Rat) (id : String) : List Ink :=
  match styleAt s t id with
  | none => []
  | some st =>
    if st.opacity == some 0 then []
    else [st.stroke.getD .ink, match st.fill with
      | some (.flat i _) => i
      | _ => .page, st.textInk.getD .ink]

/-- The times at which an ink of an object `ids` jumps: at a boundary of the scene, the inks a
thousandth of a second before, at the boundary and a thousandth of a second after it are not near
each other. At a time at which the object is not drawn it has no ink to compare. -/
def inkJumps (s : Scene Rat) (ids : List String) : List (String × Rat) :=
  let near (x y : List Ink) : Bool :=
    (x.zip y).all fun (a, b) => inkDistance a b < 1 / 50
  ids.flatMap fun id => (s.boundaries.filter fun t =>
    let now := inksAt s t id
    !(near (inksAt s (t - 1 / 1000) id) now && near now (inksAt s (t + 1 / 1000) id))).map (id, ·)

/-- Scopes in scopes, one of them without a name, with a fill that the elements inherit and
elements with inks of their own. -/
def nested (play : List (Clip Rat)) : Scene Rat :=
  { stage :=
      [scope [scope [scope [box (0, 0) (1, 1) |>.named "a",
              box (2, 0) (3, 1) |>.accent 4 |>.paint (.flat (.accent 5)) |>.named "own",
              node "n" "text" |>.pos at(5, 0)] |>.named "s"],
            box (0, 2) (1, 3) |>.named "b"] |>.paint (.flat .faint) |>.named "g"]
    play }

/-- The rates by name. -/
def rates : List Rate :=
  [.smooth, .linear, .easeIn, .easeOut, .smoother, .smoothest, .powIn 3, .powOut 3, .rushInto,
    .rushFrom, .doubleSmooth, .thereAndBack, .thereAndBackWithPause, .overshoot, .wiggle,
    .runningStart, .lingering, .backIn, .backOut, .bounceOut, .standard,
    Rate.smooth.squish (1 / 4) (3 / 4), Rate.smooth.scaled (7 / 10)]

/-- The scene of one square and the play `play`. -/
def onSquare (play : List (Clip Rat)) : Scene Rat :=
  { stage := [box (-1, -1) (1, 1) |>.tint |>.named "sq"], play }

/-- A scene of `n` squares in rows of twenty. Each enters, slides, turns as it is painted, and
exits: five cues for each object, with lagged starts. With `drawn`, each square is drawn in
(`create`) and out (`uncreate`) instead of fading, so the table reads the lengths of each. -/
def crowd (n : Nat) (drawn : Bool := false) : Scene Rat :=
  let names := (List.range n).map fun i => s!"b{i}"
  { title := "A crowd of squares"
    frame := { height := 24 }
    stage := names.zipIdx.map fun (name, i) =>
      let x : Rat := ((i % 20 : Nat) : Rat) - 10
      let y : Rat := ((i / 20 : Nat) : Rat) - 7
      box (x, y) (x + 3 / 5, y + 3 / 5) |>.tint |>.named name
    play :=
      [ lagged (1 / 50) (names.map fun name => if drawn then create name else fadeIn name),
        together (names.map (slide · (1, 1 / 2))),
        lagged (1 / 50)
          (names.map fun name => together [turnAbout name (0, 0) (1 / 4), paint name (.accent 1)]),
        together (names.map fun name => if drawn then uncreate name else fadeOut name) ] }

/-- The checks of the values of the scenes at stated times. -/
def valueChecks : Array (String × Bool) :=
  let clock := (List.range 25).map fun (i : Nat) => (i : Rat) / 2
  #[("value: the pose of the square inside its turn",
      movingAround.poseAt "square" (7 / 2) ==
        [.shift (-3, 0), .scale (3 / 10) (-3, 0), .turn (1 / 20) (-3, 0)]),
    ("value: the tracked abscissa of the tangent",
      [0, 7 / 2, 9 / 2, 13 / 2].map (tangent.valueAt "x") == [-2, 1 / 2, 3, -2] &&
        minimumSeeker.valueAt "x" 4 == 0),
    ("value: the hands of the clock have turned by the fraction of the time",
      clock.all fun t =>
        exactClock.poseAt "minute" t == (pushMove (.turn (-1 * (t / 12)) (0, 0)) []).reverse &&
          exactClock.poseAt "hour" t ==
            (pushMove (.turn (-1 / 12 * (t / 12)) (0, 0)) []).reverse),
    ("value: a scene without a turn, and a scene at its quarter turns, have no floating part",
      (tour.boundaries ++ tour.boundaries.map (· + 1 / 7)).all
          (fun t => (tour.at t).inexact.isEmpty) &&
        [(0 : Rat), 2, 4].all (fun t => (spinningLine.at t).inexact.isEmpty) &&
        [(0 : Rat), 3, 6, 9, 12].all fun t =>
          !((exactClock.at t).inexact.map (·.1)).contains "minute"),
    ("value: the third dot of the group ends on the target",
      match (groupToTarget.at 2).plan.center? "group.d2" with
      | some (.exact p) => p.world == target
      | _ => false),
    ("value: the rectangle under the hyperbola has the area 2",
      [(0 : Rat), 1, 2, 3, 4].all fun t =>
        let plan := (rectangleUnderHyperbola.at t).plan
        match plan.center? "corner", (plan.pathOf? "rectangle").map (·.coords.map LocOf.pos?) with
        | some (.exact c), some [some p0, some p1, some p2, some p3] =>
          c.world.1 * c.world.2 == 2 && p0.world == (0, 0) && p1.world == (c.world.1, 0) &&
            p2.world == c.world && p3.world == (0, c.world.2)
        | _, _ => false),
    ("value: the dot that seeks the minimum is on the drawn graph",
      ((List.range 9).map fun (i : Nat) => (i : Rat) / 2).all fun t =>
        let plan := (minimumSeeker.at t).plan
        match plan.center? "P", (plan.pathOf? "graph").map (·.coords.map LocOf.pos?) with
        | some (.exact d), some [some a, some c, some b] =>
          let s := (d.world.1 + 4) / 8
          d.world == ((1 - s) * (1 - s) * a.world.1 + 2 * s * (1 - s) * c.world.1 +
              s * s * b.world.1,
            (1 - s) * (1 - s) * a.world.2 + 2 * s * (1 - s) * c.world.2 + s * s * b.world.2)
        | _, _ => false),
    ("value: the picture does not change while no clip runs",
      [(15 / 4 : Rat), 4].all fun t => decide (minimumSeeker.at t = minimumSeeker.at (7 / 2))),
    ("value: a rate has the value of each of its knots at its time",
      Rate.bounceOut.knots.all fun k => Rate.bounceOut.eval k.time == k.value)]

/-! ### Entrances and exits, slides, reverses, and what is exact -/

/-- A stage of a segment `w`, a square `a` about the origin and a square `b`. -/
def squares (play : List (Clip Rat)) : Scene Rat :=
  { stage := [segment at(-3, 2) at(3, 2) |>.named "w",
      box (-1, -1) (1, 1) |>.tint |>.named "a", box (2, 2) (3, 3) |>.named "b"], play }

/-- True if the scene has no problem and ends with the picture of its stage. -/
def endsAsStage (s : Scene Rat) : Bool :=
  s.check.isEmpty && s.at s.dur == ({ s with play := [] } : Scene Rat).at 0

/-- True if one of the problems of the scene, each in its sentence, has the text `part`, and the
writer of the web file refuses the scene with a text that has it too. -/
def reports (s : Scene Rat) (part : String) : Bool :=
  let has (t : String) : Bool := (t.splitOn part).length > 1
  s.check.any (fun p => has p.text) && match s.web with
    | .error e => has e
    | .ok _ => false

/-- An image of one pixel. -/
def pixel : Elem Rat :=
  raster (.pt (-1, -1)) (.pt (1, 1)) { width := 1, height := 1, rgba := ⟨#[200, 0, 0, 255]⟩ }
    |>.named "im"

/-- What stands on the stage before, during and after entrances and exits. -/
def presenceChecks : Array (String × Bool) :=
  let exits : List (String × Clip Rat) := [("fadeOut", fadeOut "a"), ("vanish", vanish "a"),
    ("uncreate", uncreate "a"), ("shrinkTo", shrinkTo "a" (2, 1)), ("unwrite", unwrite "a")]
  let entrances : List (String × Clip Rat) := [("fadeIn", fadeIn "a"), ("appear", appear "a"),
    ("create", create "a"), ("write", write "a"), ("borderThenFill", borderThenFill "a"),
    ("growFrom", growFrom "a" (2, 1)), ("spinIn", spinIn "a" (0, 0))]
  (exits.flatMap fun (x, out) => entrances.map fun (e, in_) =>
    (s!"scene: {e} brings back the whole object after {x}",
      -- two clips of no duration at one time are a problem
      (out.dur + in_.dur == 0 || endsAsStage (squares [out, in_])) &&
        endsAsStage (squares [out, wait 1, in_, wait 1]) &&
        !((squares [out, wait 1, in_]).deltaAt "a" (out.dur + 1 / 2)).visible)).toArray ++
  #[("scene: an entrance brings back the opacity and the drawn part that the object had",
      let s := squares [fade "a" (1 / 4), trim "a" 0 (1 / 2), fadeOut "a", appear "a", uncreate "a",
        fadeIn "a"]
      s.check.isEmpty && (s.deltaAt "a" s.dur).opacity == 1 / 4 &&
        (s.deltaAt "a" s.dur).trim == (0, 1 / 2)),
    ("scene: an object that exits twice, or gives its place to another one, comes back",
      endsAsStage (squares [vanish "a", wait 1, fadeOut "a", wait 1, appear "a"]) &&
        ((squares [replace "a" "b", wait 1, create "a"]).deltaAt "a" (7 / 2)).visible),
    ("scene: an object that is moved while it is shrunk comes back at the new place in its size",
      let s := squares [shrinkTo "a" (0, 0), slide "a" (1, 0), appear "a"]
      let q := squares [slide "a" (1, 0)]
      s.check.isEmpty && s.at s.dur == q.at q.dur),
    ("scene: the order of clips that start together does not matter for what stands before them",
      let both := [[slide "a" (3, 0), fadeIn "a"], [fadeIn "a", slide "a" (3, 0)]].map fun cs =>
        squares [wait 1, together cs]
      both.all fun s => s.check.isEmpty && !(s.deltaAt "a" (1 / 2)).visible &&
        (s.deltaAt "a" s.dur).visible),
    ("scene: an entrance and an exit of one object at the same time are reported",
      reports (squares [together [fadeOut "a", create "a"]]) "at the same time"),
    ("scene: a slide shows what the clips before its pause have made",
      let s := squares [pause "whole" "The square.", vanish "a", pause "gone" "No square.", wait 1]
      let start := (squares []).at 0
      let gone := s.at s.dur
      s.check.isEmpty && s.slides.map (·.2.2) == [start, gone] && start != gone),
    ("scene: a raster image fades and vanishes",
      let s : Scene Rat := { stage := [pixel], play := [fadeOut "im", wait 1, appear "im"] }
      let shown (t : Rat) : Bool := match (s.at t).drawing {} |>.toImage 1 with
        | .ok im =>
          let c := im.getpixel (im.width / 2) (im.height / 2)
          c.r > 150 && c.g < 50
        | .error _ => false
      s.check.isEmpty && shown 0 && !shown 1 && shown s.dur),
    ("scene: a paint, a drawing and a writing of a raster image are reported",
      [paint "im" (.accent 1), create "im", write "im"].all fun c =>
        reports { stage := [pixel], play := [c] } "raster image")]

/-- Reversed clips, and rates that go past an end. -/
def reverseChecks : Array (String × Bool) :=
  let back (c : Clip Rat) (before : List (Clip Rat) := []) : Bool :=
    let s := squares (before ++ [c, c.reverse, wait 1])
    let q := squares before
    s.check.isEmpty && s.at s.dur == q.at q.dur
  #[("scene: a move along a path and its reverse leave the object where it was",
      back (along "a" "w") && back (along "a" "w") [slide "a" (1, 0)] &&
        back (alongPart "a" "w" (1 / 4) (1 / 2)) [along "a" "w"]),
    ("scene: the reverse of an exit gives back the opacity, the drawn part and the size",
      back (fadeOut "a") [fade "a" (1 / 4)] && back (uncreate "a") [trim "a" 0 (1 / 2)] &&
        back (shrinkTo "a" (2, 2)) [slide "a" (1, 0)]),
    ("scene: a reversed zoom ends with the view before it, also under a rate that comes back",
      [Rate.smooth, .linear, .thereAndBack, Rate.linear.scaled (1 / 2)].all fun r =>
        let s := squares [zoom 3 |>.rate r, (zoom 3 |>.rate r).reverse]
        s.check.isEmpty && s.frameAt s.dur == s.frame),
    ("scene: the view keeps a positive height under a rate that goes past its end",
      let plays : List (Clip Rat) := [cameraTo (1, 0) 20 |>.rate (.overshoot 1),
        zoom (1 / 4) |>.rate (.overshoot (1 / 2)), zoom (1 / 100) |>.rate .overshoot,
        zoom 5 |>.rate .wiggle, cameraTo (0, 0) 1 |>.rate .wiggle]
      plays.all fun c =>
        let s := squares [c]
        (List.range 41).all fun (i : Nat) => 0 < (s.frameAt ((i : Rat) / 40)).height),
    ("scene: past its end a camera move goes on a little, and then comes to its frame",
      let s := squares [cameraTo (1, 0) 20 |>.rate (.overshoot (1 / 10))]
      let peak := (s.frameAt (7 / 10)).height
      20 < peak && peak < 25 && (s.frameAt 1).height == 20)]

/-- What is exact while a clip runs is exact after it, and else neither is. -/
def exactChecks : Array (String × Bool) :=
  let curve : Elem Rat := draw (Path.start at(-3, 0) |>.quadTo at(0, 4) at(3, 1)) |>.named "c"
  let circle : Elem Rat := disk at(0, 0) 2 |>.named "c"
  let on (e : Elem Rat) (play : List (Clip Rat)) : Scene Rat := { stage := [e], play }
  let exactAt (s : Scene Rat) (t : Rat) : Bool := (s.standingAt t).exact
  #[("scene: a curve drawn in part has the reason length during the clip and after it",
      [curve, circle].all fun e =>
        let a := on e [create "c" |>.rate .linear]
        let b := on e [trim "c" 0 (1 / 3), wait 1]
        !exactAt a (1 / 3) && !exactAt b 1 && !exactAt b 2 && exactAt b 0 && exactAt a 1 &&
          (b.standingAt 2).picture == [("c", [.length])]),
    ("scene: a line whose lengths the field holds is exact when it is drawn in part",
      let b := on (box (-1, -1) (1, 1) |>.named "c") [trim "c" 0 (1 / 3), wait 1]
      exactAt b 1 && exactAt b 2),
    ("scene: a line with rounded corners is not exact when it is drawn in part",
      let e := box (-2, -2) (2, 2) |>.rounded 60 |>.named "c"
      let s := on e [create "c", trim "c" 0 (1 / 8), wait 1]
      !exactAt s (1 / 2) && !exactAt s 2 && exactAt s 1),
    ("scene: an object on a path with rounded corners is on the drawn line, and not exact",
      let s : Scene Rat :=
        { stage := [box (-2, -2) (2, 2) |>.rounded 60 |>.named "a", dot at(0, 0) |>.named "p"]
          play := [along "p" "a" |>.rate .linear] }
      let place (t : Rat) : Float × Float :=
        let d := (s.at t).drawing {}
        match (d.items.find? (·.id == "p")).bind (·.center) with
        | some c => (c.x.abs / d.layout.unit, c.y.abs / d.layout.unit)
        | none => (9, 9)
      s.check.isEmpty && !exactAt s (1 / 4) && !exactAt s 1 &&
        (List.range 33).all fun i =>
          let (x, y) := place ((i : Rat) / 32)
          decide (max x y < 2.01) && decide (min x y < 1.9)),
    ("scene: a camera and a trail on a path with rounded corners are reported",
      let stage : List (Elem Rat) :=
        [box (-2, -2) (2, 2) |>.rounded 60 |>.named "a", dot at(0, 0) |>.named "p"]
      reports { stage, trails := [trail "p"], play := [along "p" "a"] } "rounded corners" &&
        reports { stage, play := [together [along "p" "a", follow "p"]] } "rounded corners")]

/-- Problems that a scene must report, each in a sentence. -/
def sentenceChecks : Array (String × Bool) :=
  let dots : List (Elem Rat) := [dot at(3, 2) |>.named "b", segment "b" at(0, 3) |>.named "s"]
  let tracked (derived : List ((String → Rat) → Elem Rat)) : Scene Rat :=
    { stage := [dot at(0, 0) |>.named "o"], trackers := [("x", 0)], derived, play := [set "x" 1] }
  #[("scene: a clip of an object that the scene does not have is told in a sentence",
      reports (squares [slide "zz" (1, 0)]) "the scene names \"zz\", and no object has this name"),
    ("scene: a loop that does not close is told in a sentence",
      reports { squares [slide "a" (1, 0)] with loop := some .cut } "loops with a cut"),
    ("scene: no refusal has the name of a constructor",
      match (squares [slide "zz" (1, 0), wait (-1), together [fade "a" 0, fade "a" 1]]).web with
      | .error e => (e.splitOn "Problem").length == 1 && (e.splitOn "opacity").length > 1
      | .ok _ => false),
    ("scene: negative waits and lags are reported",
      reports (squares [slide "a" (1, 0), wait (-3)]) "negative duration" &&
        reports (squares [lagged (-1 / 2) [fadeOut "a", fadeOut "b"]]) "lag"),
    ("scene: two changes of one tracked value at one time, and two values of one name, are \
        reported",
      reports { squares [together [set "x" 1, set "x" 3]] with trackers := [("x", 0)] }
          "two changes of the tracked value" &&
        reports { squares [set "x" 1] with trackers := [("x", 0), ("x", 2)] }
          "two tracked values" &&
        ({ squares [set "x" 1, set "x" 3] with trackers := [("x", 0)] } : Scene Rat).check.isEmpty),
    ("scene: a morph that takes the end of a segment away is reported, with the clip that did it",
      reports { stage := dots, play := [morph "b" (box (-4, 0) (-2, 2)), wait 1] } "morph" &&
        ({ stage := dots, play := [morph "b" (dot at(1, 1)), wait 1] } : Scene Rat).check.isEmpty),
    ("scene: a name that is missing for some values of a tracked value is reported",
      let missing := tracked [fun v => if 1 / 2 < v "x" && v "x" < 3 / 4 then dot at(1, 1)
          else dot at(1, 1) |>.named "p", fun _ => segment "p" at(0, 0)]
      reports missing "p"),
    ("scene: a value that is not tracked, read for some values of another one, is reported",
      reports (tracked [fun v => if 1 / 4 < v "x" && v "x" < 3 / 4 then dot (.pt (v "xx", 0))
        else dot at(1, 1)]) "does not track"),
    ("scene: a line that has no length at any time is reported, and one that has none at the ends \
        of the scene is not",
      let line (play : List (Clip Rat)) : Scene Rat :=
        { stage := [dot at(0, 0) |>.named "p", dot at(0, 0) |>.named "q", segment "p" "q"], play }
      reports (line [slide "p" (1, 0), slide "q" (1, 0)]) "at every time" == false &&
        reports (line [together [slide "p" (1, 0), slide "q" (1, 0)]]) "at every time" &&
        reports (line [wait 1]) "at every time" &&
        (line [slide "p" (1, 0), slide "p" (-1, 0)]).check.isEmpty &&
        (tracked [fun v => segment at(0, 0) (.pt (v "x", 0))]).check.isEmpty),
    ("scene: a round cap on a closed path is no fault when a clip draws a part of the path, and \
        one that is never seen is reported",
      let ring (play : List (Clip Rat)) : Scene Rat :=
        { stage := [circle at(0, 0) at(1, 0) |>.cap .round |>.width 6 |>.named "c"], play }
      [create "c", uncreate "c", passingFlash "c", trim "c" 0 (1 / 2)].all (fun a =>
          (ring [a, wait 1]).check.isEmpty && (ring [wait 1, a]).web.isOk) &&
        -- the same in a group, and only for the object that flashes
        { ring [passingFlash "g"] with
          stage := [scope (ring []).stage |>.named "g"] }.check.isEmpty &&
        reports { ring [passingFlash "d"] with
          stage := (ring []).stage ++ [dot at(0, 0) |>.named "d"] } "the ends of a line" &&
        reports (ring [wait 1]) "the ends of a line" &&
        reports (ring [slide "c" (1, 0)]) "at every time" && !(ring [slide "c" (1, 0)]).web.isOk &&
        -- a fault that no clip takes away is told at each time as before
        reports { ring [create "c"] with stage := [circle at(0, 0) at(1, 0) |>.bend |>.named "c"] }
          "bend"),
    ("scene: an arrow between two nodes that overlap all the time is refused by each writer, and \
        one between nodes that move apart is not",
      let nodes (play : List (Clip Rat)) : Scene Rat :=
        { stage := [box (-1, -1) (1, 1) |>.named "f", node "m" "$A$" |>.pos at(0, 0),
            node "n" "$B$" |>.pos at(1 / 20, 0), arrow "m" "n"], play }
      let still := nodes [turn "f" (1 / 4), pause "end"]
      let refuses {α : Type} (r : Except String α) : Bool := match r with
        | .error e => (e.splitOn "overlap").length > 1
        | .ok _ => false
      refuses still.web && refuses (still.toGif { fps := some 2 }) && refuses still.slideDrawings &&
        (nodes [slide "n" (3, 0)]).web.isOk),
    ("scene: the durations that the guide names",
      let durs (cs : List (Clip Rat)) : List Rat := dedup (cs.map (·.dur))
      durs [create "a", uncreate "a", write "a", unwrite "a", growArrow "a", growFrom "a" (0, 0),
        shrinkTo "a" (0, 0), spinIn "a" (0, 0), slide "a" (1, 0), turn "a" 1,
        turnAbout "a" (0, 0) 1, scale "a" 2, scaleAbout "a" (0, 0) 2, applyMatrix "a" 1 0 0 1,
        along "a" "w",
        alongPart "a" "w" 0 1, trim "a" 0 1, paint "a" (.accent 1), morph "a" (dot at(0, 0)),
        replace "a" "b", copyTo "a" "b", matchTo "a" "x", indicate "a", wiggle "a", pulse "a",
        flash "a", blink "a", focusOn "a", passingFlash "a", set "x" 1, cameraTo (0, 0) 1,
        pan (1, 0), zoom 2, follow "a", wait] == [1] &&
      durs [fadeIn "a", fadeOut "a", fade "a" 1] == [1 / 2] &&
      durs [borderThenFill "a", circumscribe "a", wave "a", broadcast "a"] == [2] &&
      durs [appear "a", vanish "a", become "a" (dot at(0, 0)), toLayer "a" .foreground,
        pause "p" ""] == [0])]
where
  /-- The numbers without repeats. -/
  dedup (xs : List Rat) : List Rat :=
    xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The checks. -/
def checks : Array (String × Bool) :=
  let sq : Elem Rat := box (-1, -1) (1, 1) |>.named "sq"
  let twentieths : List Rat := (List.range 21).map fun (i : Nat) => (i : Rat) / 20
  valueChecks ++ presenceChecks ++ reverseChecks ++ exactChecks ++ sentenceChecks ++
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
        dotOnShapes.inexact ==
          [(0, "circle", [.length]), (1, "dot", [.length]), (3 / 2, "dot", [.length])] &&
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
      tour.exactMoves && movingAround.exactMoves && !movingAround.turnsHeldAt (7 / 2) &&
        movingAround.turnsHeldAt 3 && !tangent.exactMoves &&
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
      problemsOf [sq] [follow "circle"] ==
        [.unknownObject 0 "circle"]),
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
    ("scene: an act that a part of a text does not take is reported, and a paint and a move are \
        not",
      problemsOf [formula "eq" "a + b"] [morph (part "eq" "a") (box (0, 0) (1, 1))] ==
        [.partAct 0 "eq.a"] &&
        problemsOf [formula "eq" "a + b"] [paint (part "eq" "a") .highlight] == [] &&
        problemsOf [formula "eq" "a + b"] [slide (part "eq" "a") (1, 0)] == []),
    ("scene: a loop with a cut that does not end as it starts is reported, and so is a crossfade \
        that takes no time",
      ({ stage := [sq], play := [slide "sq" (1, 0)], loop := some .cut } : Scene Rat).check ==
        [.notClosed] &&
        [0, -1 / 2].all (fun d =>
          ({ stage := [sq], play := [slide "sq" (1, 0)],
             loop := some (.crossfade d) } : Scene Rat).check ==
            [.badValue 1 "the length of the crossfade of the loop"]) &&
        ({ stage := [sq], play := [slide "sq" (1, 0)],
           loop := some (.crossfade (1 / 2)) } : Scene Rat).check == []),
    ("scene: a paint of a part of a text is a change of style of that part",
      let s : Scene Rat :=
        { stage := [formula "eq" "a + b"], play := [paint (part "eq" "a") .highlight] }
      ((s.at 1).find? "eq").map (fun
        | .leaf (.node _ _ _ _ _ _ ps) => ps.map (·.1)
        | _ => []) == some ["a"]),
    ("scene: the slides of a scene are its pictures at its pause points",
      pythagoras.slides.map (fun sl => (sl.1, sl.2.1)) ==
        [("stated", "The theorem of Pythagoras."),
          ("solved", "The same statement, solved for $a^2$.")] &&
        (pythagoras.slides.map fun sl => sl.2.2.plan.textOf? "eq") ==
          [some "$a^2 + b^2 = c^2$", some "$a^2 = c^2 - b^2$"]),
    ("scene: frame `i` of a baked output is the scene at `i / fps`, and the pictures of a \
        scene prepared once are its pictures",
      (row.frameTimes 10).length == 33 && (row.frameTimes 10)[3]? == some (3 / 10) &&
        decide (row.frame' 3 10 = row.at (3 / 10)) &&
        decide (movingAround.atAll [0, 1 / 2, 7 / 2, 9] =
          [0, 1 / 2, 7 / 2, 9].map movingAround.at)),
    ("scene: the last frame of a scene without a loop is its last picture, at a frame rate that \
        divides its duration and at one that does not",
      let s : Scene Rat := onSquare [slide "sq" (1, 0)]
      [1, 3, 10].all (fun fps => s.frameCount fps == fps + 1) &&
        ({ s with play := [slide "sq" (1, 0) |>.during (5 / 4)] } : Scene Rat).frameCount 3 == 5 &&
        [s, { s with play := [slide "sq" (1, 0) |>.during (5 / 4)] }].all fun s =>
          [1, 3, 10].all fun fps =>
            ((s.frameTimes fps).getLast?.map fun t => decide (s.at t = s.at s.dur)) == some true &&
              (s.frameTimes fps).length == s.frameCount fps),
    ("scene: a loop with a cut has no frame at its end, where it starts again",
      let s : Scene Rat := { onSquare [slide "sq" (1, 0)] with loop := some .cut }
      s.frameCount 10 == 10 && ({ s with play := [] } : Scene Rat).frameCount 10 == 1),
    ("scene: a crossfade adds its time to the cycle of a scene, and the frames cover the cycle",
      let s : Scene Rat := { onSquare [slide "sq" (1, 0)] with loop := some (.crossfade (1 / 2)) }
      s.dur == 1 && s.cycle == 3 / 2 && (s.frameTimes 10).length == 15 &&
        ({ s with loop := some .cut } : Scene Rat).cycle == 1),
    ("scene: inside a morph, the shape before it goes to the shape after it, and neither fades",
      changesAt squareToCircle (5 / 4) == [(false, 0), (true, 5 / 32)] &&
        (styleAt squareToCircle (5 / 4) "shape").bind (·.opacity) == none &&
        changesAt squareToCircle 2 == [] &&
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
    ("scene: the scenes that loop with a cut end as they start, and a scene whose objects end \
        turned does not, though none of them is drawn at its ends",
      scenes.all (fun (_, s) => s.loop != some .cut || decide s.Closes) &&
        decide spinningLine.Closes && decide linkedDots.Closes &&
        decide rectangleUnderHyperbola.Closes && !decide movingAround.Closes &&
        !decide row.Closes && row.loop == some (.crossfade (1 / 2))),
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
        changesAt s 0 == [] && changesAt s 1 == [] &&
        changesAt s (1 / 2) == [(false, 0), (true, 1 / 2)]),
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
    ("scene: a camera that follows, an inset and a camera move of the inset are drawn: none is a \
        problem, and a camera that follows a slide is exact",
      let s := onSquare [slide "sq" (2, 0), follow "sq"]
      let i : Scene Rat :=
        { onSquare [(zoom 2).inView "zoomed"] with
          insets := [inset "zoomed" (0, 0) 2 (0, 0) (1 / 3, 1 / 3)] }
      s.problems == [] && s.table.map (·.whys) == [[], []] && i.problems == []),
    ("scene: the camera of `tangent` pans with its point: the abscissa of the center of the view \
        is the abscissa of the point at every eighth of a second of the pan",
      (List.range 33).all fun (i : Nat) =>
        let t : Rat := 5 / 2 + (i : Rat) / 8
        (centerAt tangent t "P").map (·.1) == some (tangent.frameAt t).center.1),
    -- the findings of the review of the scene core, each a check that failed on the reviewed head
    ("review H1: a function of time is exact as the value that it gives, whether it is a custom \
        clip, a dependent element of a tracked value or a key-frame motion with no reason; a \
        motion that gives the reason `keyFrames` is exact at its key frames only",
      let w (t : Rat) : Elem Rat := dot (.pt (t, t * t * t - t)) |>.named "w"
      let c : Scene Rat := { play := [custom "w" 1 w] }
      let d : Scene Rat :=
        { trackers := [("t", 0)], derived := [fun v => w (v "t")], play := [set "t" 1 |>.rate .linear] }
      let m : Scene Rat := { play := [motion "w" { dur := 1, keys := [1 / 2], draw := w }] }
      let k : Scene Rat :=
        { play := [motion "w" { dur := 1, keys := [1 / 2], draw := w, between := [.keyFrames] }] }
      c.inexact.isEmpty && d.inexact.isEmpty && m.inexact.isEmpty &&
        m.table.map (·.keys) == [[]] && k.table.map (·.keys) == [[1 / 2]] &&
        decide (c.at (1 / 3) = d.at (1 / 3)) && (c.standingAt (1 / 3)).exact &&
        (d.standingAt (1 / 3)).exact && (k.standingAt (1 / 2)).exact &&
        !(k.standingAt (1 / 3)).exact),
    ("review H2: a part of an outline or a place on a path is by length: exact on straight paths \
        whose lengths the field holds, the reason `length` on curves, on a side of length √2, and \
        after a linear map",
      let tri : Scene Rat :=
        { stage := [polygon [at(0, 0), at(1, 0), at(0, 1)] |>.named "t"], play := [create "t"] }
      let circ : Scene Rat := { stage := [circle at(0, 0) at(1, 0) |>.named "c"], play := [create "c"] }
      let line : Scene Rat :=
        { stage := [segment at(0, 0) at(4, 0) |>.named "s", dot at(0, 0) |>.named "d"],
          play := [alongPart "d" "s" 0 (1 / 2)] }
      (onSquare [create "sq"]).inexact.isEmpty && tri.inexact == [(0, "t", [.length])] &&
        circ.inexact == [(0, "c", [.length])] && line.inexact.isEmpty &&
        (line.standingAt (1 / 2)).exact &&
        (onSquare [applyMatrix "sq" 1 0 1 1, uncreate "sq"]).inexact == [(1, "sq", [.length])]),
    ("review H3: an object that is not drawn keeps its pose: a segment drawn from it by name does \
        not jump when it fades out",
      let s : Scene Rat :=
        { stage := [dot at(-3, -1) |>.named "A", dot at(3, -1) |>.named "B",
            segment "A" "B" |>.named "link"],
          play := [slide "A" (0, 3), fadeOut "A" |>.rate .linear] }
      let ends (t : Rat) := ((s.at t).plan.pathOf? "link").map (·.coords.map LocOf.pos?)
      ends 1 == ends (3 / 2) && ends 2 == some [some { world := (-3, 2) }, some { world := (3, -1) }]),
    ("review H4: a turn about the center of an object uses the shape as it is drawn: a dependent \
        element at the tracked value of that time, the element that `become` put in",
      let f9 : Scene Rat :=
        { trackers := [("x", 0)],
          derived := [fun v => segment (.pt (v "x", 0)) (.pt (v "x" + 2, 0)) |>.named "L"],
          play := [set "x" 4, turn "L" (1 / 4)] }
      f9.problems.isEmpty && f9.poseAt "L" 2 == [.turn (1 / 4) (5, 0)] &&
        (onSquare [become "sq" (box (4, 4) (6, 6)), turn "sq" (1 / 4)]).poseAt "sq" 1 ==
          [.turn (1 / 4) (5, 5)]),
    ("review H4: a turn or a scaling about the center of a node placed by another anchor, or while \
        another turn of the object runs, has no exact center and is reported",
      ({ stage := [node "n" "W" |>.pos at(0, 0) .south], play := [turn "n" (1 / 2)] } :
          Scene Rat).problems == [.noCenter 0 "n"] &&
        (onSquare [together [turnAbout "sq" (5, 0) (1 / 4), turn "sq" (1 / 4)]]).problems ==
          [.noCenter 0 "sq"] &&
        (onSquare [together [turnAbout "sq" (5, 0) (1 / 4), scale "sq" 2]]).problems ==
          [.noCenter 0 "sq"] &&
        (onSquare [turnAbout "sq" (5, 0) (1 / 4), turn "sq" (1 / 4)]).problems.isEmpty),
    ("review M5: a height of the camera, a zoom or a frame that is not positive is reported",
      (onSquare [cameraTo (1, 1) 0]).problems == [.badValue 0 "a height of the camera"] &&
        (onSquare [zoom 0]).problems == [.badValue 0 "a zoom"] &&
        (onSquare [zoom (-1)]).problems == [.badValue 0 "a zoom"] &&
        ({ onSquare [] with frame := { aspect := 0 } } : Scene Rat).problems ==
          [.badValue 0 "the height or the aspect of the frame of the camera"] &&
        (onSquare [zoom 2, cameraTo (1, 1) 2]).problems.isEmpty),
    ("review M6: a move along a path, an entrance or an exit under a rate that does not end at 1 \
        has no reverse; a move under such a rate has one; an instant act is undone at the end of \
        its reversed clip",
      let c : Clip Rat := create "sq" |>.rate (Rate.smooth.scaled (1 / 2))
      let m : Clip Rat := slide "sq" (2, 0) |>.rate (Rate.smooth.scaled (1 / 2))
      let v : Clip Rat := vanish "sq" |>.during 1
      (onSquare [c, c.reverse]).problems == [.invalid 1 notReversibleInPart] &&
        (onSquare [m, m.reverse]).problems.isEmpty && decide (onSquare [m, m.reverse]).Closes &&
        (onSquare [v, v.reverse]).problems.isEmpty &&
        !((onSquare [v, v.reverse]).deltaAt "sq" (3 / 2)).present &&
        ((onSquare [v, v.reverse]).deltaAt "sq" 2).present),
    ("review M7: acts on one property at one time are reported: a replacement and a fade of the \
        object that enters, two changes into other elements, a paint of a scope and of an element \
        in it, two moves along paths",
      let two : List (Elem Rat) := [box (-1, -1) (1, 1) |>.named "sq", circle at(0, 0) at(1, 0) |>.named "b"]
      ({ stage := two, play := [together [replace "sq" "b", fadeOut "b" |>.during 1]] } :
          Scene Rat).problems == [.overlap "b" .opacity 0] &&
        (onSquare [together [become "sq" (circle at(0, 0) at(1, 0)), become "sq" (box (0, 0) (3, 3))]]).problems
          == [.overlap "sq" .shape 0] &&
        ({ stage := [scope [dot at(0, 0) |>.named "d"] |>.named "g"],
           play := [together [paint "g" (.accent 1), paint "g.d" (.accent 2)]] } :
          Scene Rat).problems == [.overlap "g" .paint 0] &&
        ({ stage := [segment at(0, 0) at(4, 0) |>.named "s", dot at(0, 0) |>.named "d"],
           play := [together [alongPart "d" "s" 0 1, alongPart "d" "s" 1 0]] } :
          Scene Rat).problems == [.overlap "d" .place 0]),
    ("review M7: clips that only touch do not overlap, in either order, and an instant act at the \
        end of a clip touches it",
      (onSquare [fade "sq" (1 / 2), fadeOut "sq"]).problems.isEmpty &&
        (onSquare [fadeOut "sq", fade "sq" (1 / 2)]).problems.isEmpty &&
        (onSquare [lagged 1 [fadeOut "sq", fadeIn "sq"]]).problems.isEmpty &&
        (onSquare [paint "sq" (.accent 1), become "sq" (box (0, 0) (1, 1)), morph "sq" (box (0, 0) (2, 2))]).problems.isEmpty &&
        (onSquare [together [morph "sq" (box (0, 0) (2, 2)), seq [wait (1 / 2), become "sq" (box (0, 0) (1, 1))]]]).problems
          == [.overlap "sq" .shape (1 / 2)]),
    ("review M11: an opacity, a drawn part or a fraction of a path outside its range is reported",
      (onSquare [fade "sq" 3]).problems == [.badValue 0 "an opacity"] &&
        (onSquare [trim "sq" (3 / 4) (1 / 4)]).problems == [.badValue 0 "a drawn part"] &&
        ({ stage := [segment at(0, 0) at(4, 0) |>.named "s", dot at(0, 0) |>.named "d"],
           play := [alongPart "d" "s" 0 2] } : Scene Rat).problems ==
          [.badValue 0 "a fraction of a path"] &&
        (onSquare [motion "m" { dur := 1, keys := [2], draw := fun _ => dot at(0, 0) }]).problems
          == [.badValue 0 "a key time of a motion"]),
    ("review LOW: a scene of no duration has one frame; a time in the seam of a crossfade is not \
        claimed exact; squish brings its fractions into [0, 1]",
      ({ onSquare [] with } : Scene Rat).frameTimes == [0] &&
        !(({ onSquare [slide "sq" (1, 0)] with loop := some (.crossfade 1) } : Scene Rat).standingAt
          (3 / 2)).exact &&
        (({ onSquare [slide "sq" (1, 0)] with loop := some (.crossfade 1) } : Scene Rat).standingAt
          (1 / 2)).exact &&
        Rate.thereAndBack.squish (-1 / 4) (1 / 2) == Rate.thereAndBack.squish 0 (1 / 2)),
    ("review N02 N03 N04 N06: a tracked value and a camera move under a CSS rate, a replacement \
        and an exit by unwriting are illustrations",
      ({ trackers := [("x", 0)], play := [set "x" 1 |>.rate .standard] } : Scene Rat).inexact ==
          [(0, "x", [.spline])] &&
        (onSquare [pan (1, 0) |>.rate .standard]).inexact == [(0, "", [.spline])] &&
        ({ stage := [sq, circle at(0, 0) at(1, 0) |>.named "b"], play := [replace "sq" "b"] } :
          Scene Rat).inexact == [(0, "sq", [.between])] &&
        ({ stage := [formula "eq" "a"], play := [unwrite "eq"] } : Scene Rat).inexact ==
          [(0, "eq", [.glyphs])]),
    ("review N07: when the order of the play is not the order of the starts, the moves of a pose \
        are in the order of the starts",
      let ord := onSquare [together [seq [wait 1, turnAbout "sq" (2, 0) (1 / 4)],
        slide "sq" (1, 0) |>.during 3]]
      ord.cues.map (·.start) == [1, 0] && ord.poseAt "sq" 3 == [.shift (1, 0), .turn (1 / 4) (2, 0)]),
    ("review N12 N13 N14: scalings about two centers stay two moves, matrices compose in the order \
        of time, and the center of an object moves with its pose in that order",
      (onSquare [scaleAbout "sq" (0, 0) 2, scaleAbout "sq" (1, 0) 3]).poseAt "sq" 2 ==
          [.scale 2 (0, 0), .scale 3 (1, 0)] &&
        (onSquare [applyMatrix "sq" 1 0 1 1, applyMatrix "sq" 2 0 0 1]).poseAt "sq" 2 ==
          [.matrix 2 0 2 1] &&
        (onSquare [slide "sq" (4, 2), scaleAbout "sq" (0, 0) 2, turn "sq" (1 / 4)]).poseAt "sq" 3 ==
          [.shift (4, 2), .scale 2 (0, 0), .turn (1 / 4) (8, 4)]),
    ("review 10: a paint of a formula paints its text, which has the ink of the theme before \
        and after a change into a formula without a paint",
      (styleAt pythagoras (1 / 2) "eq").bind (·.textInk) == none &&
        (styleAt pythagoras 2 "eq").bind (·.textInk) == some (.role .highlight) &&
        (styleAt pythagoras 3 "eq").bind (·.textInk) == none),
    ("table: a rate with a polynomial piece and a CSS piece is not exact",
      !(⟨[{ time := 1 / 3, value := 1 / 2, piece := .poly [0, 1] },
          { time := 1, value := 1, piece := .spline (1 / 4) 0 (3 / 4) 1 }]⟩ : Rate).exact &&
        !(⟨[{ time := 1 / 3, value := 1 / 2, piece := .spline (1 / 4) 0 (3 / 4) 1 },
          { time := 1, value := 1, piece := .poly [0, 1] }]⟩ : Rate).exact),
    ("table: a rate with two knots at one time is not well formed and is reported",
      problemsOf [sq] [slide "sq" (1, 0) |>.rate ⟨[{ time := 1 / 2, value := 1 },
        { time := 1 / 2, value := 1 / 2 }, { time := 1, value := 1 }]⟩] == [.badRate 0]),
    ("table: the reverse of clips together that move other objects ends them together, seen \
        backward; clips together that move one object have no reverse",
      let c : Clip Rat := together [slide "sq" (2, 0) |>.during 2, scaleAbout "b" (0, 0) 2]
      let s : Scene Rat := { stage := [sq, box (2, 2) (3, 3) |>.named "b"], play := [c, c.reverse] }
      let d : Clip Rat := together [slide "sq" (2, 0) |>.during 2, scaleAbout "sq" (0, 0) 2]
      s.check.isEmpty &&
        ((List.range 17).all fun (i : Nat) =>
          decide (s.poseAt "sq" (2 + (i : Rat) / 8) = s.poseAt "sq" (2 - (i : Rat) / 8)) &&
          decide (s.poseAt "b" (2 + (i : Rat) / 8) = s.poseAt "b" (2 - (i : Rat) / 8))) &&
        (onSquare [d, d.reverse]).problems == [.invalid 2 notReversibleTogether] &&
        (onSquare [lagged 1 [slide "sq" (1, 0), turn "sq" (1 / 4)],
          (lagged 1 [slide "sq" (1, 0), turn "sq" (1 / 4)]).reverse]).problems.isEmpty),
    ("table: an object that has faded out is not drawn; the boundaries of every scene increase \
        strictly; a change into another element is not an exact move; a time before the start \
        gives the picture of the start, an entrance at 0 included",
      !(row.deltaAt "dot0" row.dur).visible && (row.deltaAt "dot0" 1).visible &&
        (scenes.all fun (_, s) => decide (s.boundaries.Pairwise (· < ·))) &&
        !(onSquare [become "sq" (box (0, 0) (1, 1))]).exactMoves &&
        decide ((onSquare [appear "sq"]).at (-1) = (onSquare [appear "sq"]).at 0) &&
        decide ((onSquare [appear "sq"]).at (-1) ≠ ({ stage := [sq], play := [] } : Scene Rat).at 0)),
    ("review A: a part of an outline and a place on a path are by length when a transformation \
        around the path in the stage does not keep the ratios of lengths by a factor that the \
        field holds (a shear, a scaling by two factors, a similarity of factor √2), in the table \
        and in the standing alike; a translation, a scaling by one factor, a turn, a reflection \
        and a similarity of factor 5, turning or reflecting, keep them exact",
      let bent : Elem Rat := polyline [at(0, 0), at(1, 0), at(1, 1)]
      let created (f : Elem Rat → Elem Rat) : Scene Rat :=
        { stage := [f bent |>.named "p"], play := [create "p" |>.rate .linear] }
      let inScope (f : Elem Rat → Elem Rat) : Scene Rat :=
        { stage := [f (scope [bent |>.named "p"]) |>.named "g"],
          play := [create "g.p" |>.rate .linear] }
      let moved (f : Elem Rat → Elem Rat) : Scene Rat :=
        { stage := [f bent |>.named "p", dot at(0, 0) |>.named "d"],
          play := [along "d" "p" |>.rate .linear] }
      let agrees (s : Scene Rat) (exact : Bool) : Bool :=
        s.problems.isEmpty && s.table.all (·.exact == exact) &&
          (s.floatingAt (1 / 2)).isEmpty == exact
      agrees (created (·.matrix 1 0 1 1)) false && agrees (inScope (·.scaleXY 1 2)) false &&
        ((created (·.matrix 1 0 1 1)).standingAt 0).exact &&
        !((created (·.matrix 1 0 1 1)).standingAt (1 / 2)).exact &&
        agrees (moved (·.matrix 1 0 1 1)) false &&
        !((moved (·.matrix 1 0 1 1)).standingAt (1 / 2)).exact &&
        agrees (created (·.scaleXY 2 1)) false && agrees (created (·.matrix 1 1 (-1) 1)) false &&
        agrees (created id) true && agrees (created (·.shift (1, 1))) true &&
        agrees (created (·.scale 2)) true && agrees (created (·.scaleXY 2 (-2))) true &&
        agrees (created (·.rotate (1 / 4))) true && agrees (created (·.reflect (0, 0) (1, 1))) true &&
        agrees (created (·.matrix 3 4 (-4) 3)) true && agrees (created (·.matrix 3 4 4 (-3))) true &&
        agrees (inScope (·.scale 3)) true &&
        agrees (moved (·.scale 2)) true),
    ("table: a part of an outline after a clip that changes the shape of the object (a custom \
        clip, a morph, a linear map) is by length; the target of a replacement only fades in, and \
        its lengths stay held",
      let two : List (Elem Rat) := [box (-1, -1) (1, 1) |>.named "a", box (2, 2) (3, 3) |>.named "b"]
      let after (c : Clip Rat) : Scene Rat :=
        { stage := two, play := [c, create "a", create "b"] }
      let lens (s : Scene Rat) : List (List Why) :=
        (s.table.filter fun r => r.kind == "create").map (·.whys)
      lens (after (custom "a" 1 fun _ => box (0, 0) (1, 1))) == [[.length], []] &&
        lens (after (morph "a" (circle at(0, 0) at(1, 0)))) == [[.length], []] &&
        lens (after (applyMatrix "a" 1 0 0 1)) == [[.length], []] &&
        lens (after (replace "a" "b")) == [[.length], []] &&
        lens (after (wait 1)) == [[], []]),
    ("review B: the table of a scene whose objects are drawn in and out reads the lengths once: \
        it agrees with `Scene.lengthsHeld` object by object",
      let s := crowd 12 (drawn := true)
      s.table.length == 60 && s.table.all (·.exact) &&
        (s.table.filter fun r => r.kind == "create" || r.kind == "uncreate").all fun r =>
          s.lengthsHeld r.object r.stop),
    ("review N18: a scaling that names no center, of an object whose coordinates give none, is \
        reported",
      problemsOf [draw (Path.start at(0, 0) |>.quadTo at(1, 2) at(2, 0)) |>.named "arc"]
        [scale "arc" 2] == [.noCenter 0 "arc"]),
    ("review M53: a fade multiplies the opacity of the element itself",
      let s : Scene Rat :=
        { stage := [box (-1, -1) (1, 1) |>.opacity (1 / 2) |>.named "sq"],
          play := [fadeOut "sq" |>.rate .linear] }
      (styleAt s (1 / 8) "sq").bind (·.opacity) == some (3 / 8)),
    ("review 16: an object that vanishes is not drawn after, a change of layer is in the style, and \
        a zoom divides the height of the frame",
      (styleAt (onSquare [wait 1, vanish "sq"]) (1 / 2) "sq").bind (·.opacity) == none &&
        (styleAt (onSquare [wait 1, vanish "sq"]) 2 "sq").bind (·.opacity) == some 0 &&
        (styleAt (onSquare [toLayer "sq" .foreground]) 0 "sq").bind (·.layer) == some .foreground &&
        (onSquare [zoom 2 |>.rate .linear]).frameAt (1 / 2) == { height := 16 / 3 } &&
        (onSquare [zoom 2]).frameAt 1 == { height := 4 }),
    ("scene: a paint of an element starts from the ink that the element shows, also after a paint \
        of the scope around it: just before, at the start and just after, no ink jumps",
      let ids := ["g.s.a", "g.s.own", "g.s.n", "g.b"]
      let still (play : List (Clip Rat)) : Bool :=
        (nested play).check.isEmpty && inkJumps (nested play) ids == []
      still [paint "g.s" (.accent 3), paint "g.s.a" (.accent 1)] &&
        still [paint "g" (.accent 3), paint "g.s.a" (.accent 1), paint "g.s.n" (.accent 2)] &&
        still [paint "g" (.accent 3), paint "g.s" (.accent 1), paint "g.s.a" (.accent 2),
          paint "g.b" .ink, paint "g.s" (.accent 4), paint "g" .faint] &&
        still [paint "g.s.a" (.accent 1), paint "g" (.accent 3), paint "g.s.a" (.accent 3),
          paint "g.s.own" (.accent 3)] &&
        still [paint "g" (.accent 3), indicate "g.s.a", flash "g.s.n", flash "g.s",
          paint "g.s.a" (.accent 1) |>.rate (Rate.smooth.scaled (1 / 2)), paint "g" .ink]),
    ("scene: an element that enters, fades, leaves or is painted back after a paint of the scope \
        around it keeps the ink that it shows",
      let ids := ["g.s.a", "g.s.own", "g.s.n"]
      let still (play : List (Clip Rat)) : Bool :=
        (nested play).check.isEmpty && inkJumps (nested play) ids == []
      still [paint "g" (.accent 3), fade "g.s.a" (1 / 2), paint "g.s.a" (.accent 1), fadeOut "g.s.a",
          fade "g.s.a" 1, paint "g.s.a" (.accent 3)] &&
        still [fadeOut "g.s.a", paint "g" (.accent 3), fade "g.s.a" 1, paint "g.s.a" (.accent 1)] &&
        inksAt (nested [paint "g" (.accent 3), fadeIn "g.s.a", paint "g.s.a" (.accent 1)])
          (5 / 4) "g.s.a" == [.accent 3, .accent 3, .accent 3] &&
        ids.all (fun id => (inksAt (nested []) 0 id).length == 3) &&
        inkJumps (nested [paint "g" (.accent 3), appear "g.s.a", paint "g.s.a" (.accent 1),
          vanish "g.s.a", appear "g.s.a"]) ids == []),
    ("scene: halfway in a paint after a paint of the scope, the ink is the mixture of the two; an \
        ink of the element itself goes before that of the scopes, and an element that was painted \
        does not take a later paint of its scope",
      let s := nested [paint "g" (.accent 3), paint "g.s.a" (.accent 1), paint "g.s.own" (.accent 2),
        paint "g.s" .faint]
      let half (a b : Ink) : Ink := .mix a b (1 / 2)
      let line := half (.accent 3) (.accent 1)
      inksAt s (3 / 2) "g.s.a" == [line, line, line] &&
        inksAt s (5 / 2) "g.s.own" == [half (.accent 4) (.accent 2), half (.accent 5) (.accent 2),
          half (.accent 3) (.accent 2)] &&
        inksAt s 4 "g.s.a" == [.accent 1, .accent 1, .accent 1] &&
        inksAt s 4 "g.s.n" == [.faint, .faint, .faint] &&
        inksAt s 4 "g.b" == [.accent 3, .accent 3, .accent 3]),
    ("scene: one scene draws in the light and in the dark theme, and the two differ",
      match (twoThemes.at 2).toSvg { theme := .light }, (twoThemes.at 2).toSvg { theme := .dark }
      with
      | .ok a, .ok b => a != b
      | _, _ => false)]

/-! ### The cost of the denotation -/

/-- Prints the measured cost of `Scene.at` for a scene of 300 objects: the time to prepare the
scene, the time for a picture at each of 1000 times with the scene prepared once, the time for
`Scene.at` called at each of 100 times (the scene prepared each time), for comparison the time to
resolve and to draw one of the pictures, and the time for the boundaries, the problems and the
standing at one time; then the time for the table and the standing of the same scene with its
objects drawn in and out. -/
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
  IO.println s!"boundaries {s.boundaries.length}"
  let t6 ← IO.monoNanosNow
  IO.println s!"problems {s.problems.length}"
  let t7 ← IO.monoNanosNow
  IO.println s!"standing exact at the middle: {(s.standingAt (s.dur / 2)).exact}"
  let t8 ← IO.monoNanosNow
  let ms (a b : Nat) : Float := (b - a).toFloat / 1000000
  IO.println s!"prepare: {ms t0 t1} ms"
  IO.println s!"Scene.at, scene prepared once: {ms t1 t2 / 1000} ms for each picture"
  IO.println s!"Scene.at, scene prepared each time: {ms t2 t3 / 100} ms for each picture"
  IO.println s!"Picture.plan of one picture: {ms t3 t4} ms"
  IO.println s!"Picture.drawing of one picture: {ms t4 t5} ms"
  IO.println s!"Scene.boundaries: {ms t5 t6} ms"
  IO.println s!"Scene.problems: {ms t6 t7} ms"
  IO.println s!"Scene.standingAt (one time): {ms t7 t8} ms"
  let w := crowd 300 (drawn := true)
  let t9 ← IO.monoNanosNow
  IO.println s!"drawn in and out: table of {w.table.length} rows"
  let t10 ← IO.monoNanosNow
  IO.println s!"drawn in and out: standing exact at the middle: {(w.standingAt (w.dur / 2)).exact}"
  let t11 ← IO.monoNanosNow
  IO.println s!"Scene.table, drawn in and out: {ms t9 t10} ms"
  IO.println s!"Scene.standingAt (one time), drawn in and out: {ms t10 t11} ms"

end PILeanTest.SceneChecks
