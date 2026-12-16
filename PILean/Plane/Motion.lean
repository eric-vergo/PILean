/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import PILean.Plane.Graph
import PILean.Anim.Smil

/-!
# Motions of plane figures

A `Motion` is a looping animation of a plane figure given by exact *key frames*. The key frames
are a list of `Figure`s, and key `k` is the picture at rest `k`. For each step between two
consecutive keys, the motion tells what moves (`MotionStep`, `Move`).
An *actor* is a top-level item of the key figures that carries an id (`Item.actor`, the same as
`Item.withId`). An actor turns about a center by an exact fraction of a full turn, or slides
along a vector. It can also appear, vanish, or change its shape (a morph).
Between the keys, the browser turns or slides the drawn items. `PILean.Plane.MotionPlan` writes
the SMIL animations, and draws the same motion as baked frames. The pipeline of the plane
figures draws the key frames themselves.

This module holds the model and its checks.

* **One view.** The keys are drawn in one frame (`commonViewWith`), so nothing changes scale
  during the loop. A key with a frame of its own is a problem.
  The frame holds the keys and what their turns sweep (`Motion.sweptItems`). That is, each
  turning actor is drawn at the start and end of its turn, and at 96 steps a full turn between.
  It is also drawn where each of its points is farthest on its circle. Thus nothing turns out of
  the picture.
* **Kept label placements.** An automatic label (`Placement.auto`, `across`) of an actor is placed
  on the first key where the actor appears. It keeps that placement on each later key
  (`Motion.resolved`), so that it follows the moves of the actor. The key figures with these
  placements are the stills (`Motion.keyFigure`), and they pass the layout checks on each key.
* **The arrival check.** It compares the actor in key `k`, carried by the declared turn or slide,
  with the actor in key `k + 1`.
  * The turn or slide is applied in floating point to the page points that fix the drawing
    (`anchors`). These are a point, the ends of a segment, and the center of a circle. They are
    also the vertices of a polygon, the ends of an arc, and the point of a label.
  * The two actors must have the same leaves in order, of the same kinds, looks, texts,
    placements and metadata (`leafKey`). Their radii and all anchors must agree to
    `arrivalTolerance` (0.01 px).
  * The check does not determine the direction or the number of revolutions of a turn. For a turn
    by `1/5`, `6/5` and `-4/5` also arrive. A turn by a whole turn or more is an error, unless the
    step sets `allowFullTurns`.
  * The check says nothing about what the turn leaves the same. Examples are a disk centered on
    the center of the turn, and a whole turn. A note says so.
  * The check does not tell a slide from a turn with the same end points. For a single point and
    an angle that is not a whole turn, the center is determined.
  * A polygon whose vertex list is the same after a symmetry turn is refused. The next key must
    list the turned vertices in the turned order.
  * A move that misses its key is an error, and is not animated as that move.
* **The animation must agree with the stills.** Take the middle of the rest of each key, that is,
  of its last part, after its fades. There, the whole baked drawing must be the still of the key, to
  the rest tolerance (`restProblems`, 0.05 px). The baked drawing is each path and each text, in
  order. This
  bounds what the tolerance of each step can add up to along a chain. It also finds a wrong
  counter-rotation or stacking order.
* **What a key says of itself.** A key can rest as long as it says, and fade actors in or out
  during its rest, each in a window of the rest. It can also be a key that the motion goes through
  but that is not a still (`MotionKey`, `Motion.keyOptions`). An appearance or a disappearance can
  run in a window of its step (`MotionStep.windows`). The figure of a key is the picture at the
  end of its rest.
  `Motion.keyRestProblems` and `Motion.stepProblems` check these rules:
  * A rest is longer than zero.
  * An actor that appears during the rest on key `k` is in key `k` and not in key `k - 1`. An
    actor that vanishes is the other way round. Neither actor moves in the step before the rest.
  * There is one fade or window for each actor.
  * Windows are inside their rest or step, and end after they start.
  * The rest continues after its last fade.
  * The windows of one rest are apart or the same.
  * A window is only on an appearance or a disappearance, in a step not sampled for a morph.
  * The poster is a still.
* **Labels and markers stay upright.** Their point follows the turns, but they are not turned
  themselves. The anchors of a label and of a point are their points, and their look is compared
  unchanged.
* **What changes without a move.** An item without an id that differs between two consecutive
  keys crossfades, with a note. The actors below are an error under `CheckLevel.fail` (the
  default), and `Motion.svg?` then writes nothing. Under `warn`, they are a crossfade with a note.
  * an actor that differs without a declared move
  * an actor that leaves without `vanish`, or comes without `appear`
  * an actor that has a morph that cannot be interpolated.

## Main definitions

* `Move`, `MotionStep`, `MotionStep.idle`, `Motion`, `Item.actor`, `Plane.Exact.turnAbout`,
  `Plane.Exact.slideFromTo`.
* `Window`, `WindowEdge`, `Fade`, `MotionKey`, `Motion.keyOption`, `Motion.isStill`,
  `Motion.stillKeys`, `Motion.restPacing`, `Motion.restFadeOf`: what a key says of itself.
* `Motion.WellFormed` (decidable), `Motion.animSteps`, `MotionKeys`, `Motion.keysOf`,
  `Motion.resolved`, `Motion.keyFigure`.
* `Geom.turnAbout`, `Item.turnAbout`, `sweepAngles`, `Motion.sweptItems`: what a turn sweeps.
* `MotionVersion`, `Motion.continuation`, `Motion.versions`: the layers of a motion. A layer is
  an actor for as long as its steps carry it. A layer is also an item without an id, for as long
  as the keys draw it the same.
* `mergeOrder`, `inOrder`: one drawing order for the layers of all keys.
* `anchors`, `leafKey`, `Move.pageAffine`, `arrival`, `Motion.stepProblems`,
  `Motion.keyRestProblems`, `Motion.keyProblemsOn`, `Motion.keyProblems`. `Motion.problems`, with
  the rest check, `Motion.checkMessages` and `Motion.problemsFail` are in
  `PILean.Plane.MotionOutput`.
* `Motion.turnsOf`, `Motion.turnSum`, `Motion.keyAngle`.

## Main results

* `Motion.keyAngle_eq`: `Motion.keyAngle` is minus 360 times the exact sum of the turns of an
  actor before key `k`. It is a function of the model, which the writer does not call. The angle
  by which the writer turns each link is that of `PILean.Plane.linkOf_turn`.
* `Motion.timeline_keys`: the timeline of a well-formed motion has as many keys as the motion.
-/

namespace PILean.Plane

open Canvas

/-! ### The model -/

/-- What an actor does in a step. -/
inductive Move where
  /-- A turn about `centre` (world coordinates) by `turns` of a full turn, counterclockwise in the
  figure's coordinates (`1/5` is 72°). -/
  | turn (centre : Point) (turns : Rat)
  /-- A slide along the world vector `v`. -/
  | slide (v : Point)
  /-- An appearance: the actor is in the next key and not in this one. It fades in. -/
  | appear
  /-- A disappearance: the actor is in this key and not in the next. It fades out. -/
  | vanish
  /-- A change of shape: the drawing of the actor changes between the two keys, for example a disk
  whose radius changes. The browser interpolates the path data. When they cannot be
  interpolated, the two drawings crossfade. -/
  | morph
  deriving Inhabited, Repr

/-- The move in words. -/
def Move.name : Move → String
  | .turn .. => "turn" | .slide _ => "slide" | .appear => "appearance"
  | .vanish => "disappearance" | .morph => "morph"

/-- The item as an actor of a motion: the item with the id `id` (`Item.withId`). -/
def Item.actor (id : String) (it : Item) : Item := it.withId id

/-- One end of the part of a step or of a rest in which a fade runs (`Window`). -/
inductive WindowEdge where
  /-- The fraction `q` of the step's (or the rest's) time. -/
  | frac (q : Rat)
  /-- `s` seconds after the step (or the rest) starts. -/
  | after (s : Rat)
  /-- `s` seconds before the step (or the rest) ends. -/
  | before (s : Rat)
  deriving Inhabited, Repr, DecidableEq

/-- The part of a step or of a rest in which a fade runs, from `start` to `stop`: the whole of it
by default. -/
structure Window where
  /-- Where the fade starts. -/
  start : WindowEdge := .frac 0
  /-- Where the fade ends. -/
  stop : WindowEdge := .frac 1
  deriving Inhabited, Repr, DecidableEq

namespace Window

/-- The whole step, or the whole rest. -/
def whole : Window := {}

/-- The first `s` seconds. -/
def first (s : Rat) : Window := { stop := .after s }

/-- The last `s` seconds. -/
def last (s : Rat) : Window := { start := .before s }

/-- From `a` to `b` seconds after the start. -/
def seconds (a b : Rat) : Window := { start := .after a, stop := .after b }

/-- From the fraction `a` to the fraction `b` of the time. -/
def fractions (a b : Rat) : Window := { start := .frac a, stop := .frac b }

/-- The edge as a fraction of a time `dur` seconds long. -/
def _root_.PILean.Plane.WindowEdge.fracOf (dur : Rat) : WindowEdge → Rat
  | .frac q => q
  | .after s => s / dur
  | .before s => 1 - s / dur

/-- True if an edge is given in seconds. -/
def _root_.PILean.Plane.WindowEdge.inSeconds : WindowEdge → Bool
  | .frac _ => false
  | _ => true

/-- The window as fractions of a time `dur` seconds long: where it starts and where it ends. -/
def fracs (w : Window) (dur : Rat) : Rat × Rat := (w.start.fracOf dur, w.stop.fracOf dur)

/-- What is wrong with the window in a time `dur` seconds long, as the end of a sentence. `what`
names the time: `the step` or `the rest`. The fault is one of these:

* an edge in seconds in a time of no length
* an edge outside the time
* an end not after the start.

The result is `none` when the window is a part of the time. -/
def problem? (w : Window) (dur : Rat) (what : String) : Option String :=
  if !(dur > 0) && (w.start.inSeconds || w.stop.inSeconds) then
    some s!"is given in seconds, but {what} takes no time"
  else
    let (a, b) := w.fracs dur
    if a < 0 || b > 1 then
      some s!"runs outside {what} (from {a} to {b} of its time)"
    else if !(a < b) then some s!"ends where it starts or before (from {a} to {b} of its time)"
    else none

end Window

/-- What an actor does during the rest on a key. It appears, that is, it is in the key and not in
the key before. Or it vanishes, that is, it is in the key before and not in this key. -/
inductive Fade where
  /-- It fades in. -/
  | appear
  /-- It fades out. -/
  | vanish
  deriving Inhabited, Repr, DecidableEq

/-- The fade in words. -/
def Fade.name : Fade → String
  | .appear => "appearance"
  | .vanish => "disappearance"

/-- What a key frame says of itself, where it is not the default of the motion. This is the
length of its rest, and a flag that tells if it is a still. It also has the actors that appear or
vanish during its rest.

The figure of a key is the picture at the end of its rest, after its fades.

* An actor that appears during the rest on key `k` is in key `k`, and not in key `k - 1`.
* An actor that vanishes is in key `k - 1`, and not in key `k`.
* The step before the rest arrives at key `k` without the first actor and with the second actor.
  The second actor is drawn as key `k - 1` draws it.

Each key takes part in the motion and its checks. A key that is not a still (`still := false`) is
not written as a still and is not listed with the stills. It is not counted in their numbering,
and does not have to have a caption. -/
structure MotionKey where
  /-- The rest on the key, in seconds, where it is not the pacing's (`Anim.Pacing.restOf`). -/
  rest : Option Rat := none
  /-- True if the key is a still (the default). -/
  still : Bool := true
  /-- The actors that appear or vanish during the rest on the key, each in its window of the
  rest. The rest must continue after the last of them ends, with the key shown still. -/
  fades : Array (String × Fade × Window) := #[]
  deriving Inhabited

/-- A step between two consecutive key frames. It has the moves of its actors, and a flag that
tells if anything moves. It also has its duration and easing, when they are not those of the
pacing. -/
structure MotionStep where
  /-- The actors (by id) and their moves. An actor not named does not move. -/
  moves : Array (String × Move) := #[]
  /-- The part of the step in which the appearance or disappearance of an actor runs, where it is
  not the whole step. It is the id of the actor and its window. The fade is eased as that part of
  the step is. -/
  windows : Array (String × Window) := #[]
  /-- `idle` for a step in which nothing moves (it takes the pacing's `idle` time). -/
  kind : Anim.StepKind := .move
  /-- The duration in seconds. By default, it is the duration of the pacing for the longest kind of
  move that the step has. -/
  duration : Option Rat := none
  /-- The easing. By default, it is the easing of the pacing, and none for an idle step. -/
  easing : Option Anim.Easing := none
  /-- True if the step can turn an actor by a whole turn or more (`|turns| ≥ 1`). Without it, such
  a turn is an error, because the arrival check cannot see whole turns. -/
  allowFullTurns : Bool := false
  deriving Inhabited

/-- A step in which nothing moves. -/
def MotionStep.idle : MotionStep := { kind := .idle }

/-- A motion of a plane figure through exact key frames (see the module docstring). -/
structure Motion where
  /-- The key frames: key `k` is the picture at rest `k`. -/
  keys : Array Figure
  /-- One caption for each key, the text alternative of the stills. It is written without a
  counter, because a page shows each caption as `Step 3 of 5: …`. -/
  captions : Array String := #[]
  /-- The steps, one fewer than the keys. -/
  steps : Array MotionStep := #[]
  /-- Figures between two keys for a morph. `between j q` is the picture at the fraction `q` of
  step `j`, if the author has it exactly. The morphing actors are read from it. -/
  between : Nat → Rat → Option Figure := fun _ _ => none
  /-- How many intervals a morph with `between` is sampled in. -/
  morphSamples : Nat := 16
  /-- The number of intervals in which the morph of step `j` is sampled, where it is not
  `morphSamples`. A picture of panels sets it, so that its panels sample a step in the same way.
  -/
  stepSamples : Nat → Option Nat := fun _ => none
  /-- The durations, easing and seam. -/
  pacing : Anim.Pacing := {}
  /-- The title and description of the whole picture. -/
  info : ShapeInfo := {}
  /-- How the problems of the motion (`Motion.problems`) apply when it is rendered: by default an
  error stops the rendering (`Motion.svg?` refuses to write the motion). -/
  checks : CheckLevel := .fail
  /-- The key shown as the still, under reduced motion and as the poster. It must be a still. -/
  poster : Nat := 0
  /-- A prefix for each id, each reference to an id, and each `data-pilean-actor` of the SVG of the
  motion. Thus one page can have more than one picture inline. It is none when empty. -/
  idPrefix : String := ""
  /-- What each key says of itself (`MotionKey`): empty, or one for each key. When empty, each
  key is a still that rests as the pacing says, without fades. -/
  keyOptions : Array MotionKey := #[]
  deriving Inhabited

namespace Exact

variable {α : Type} [PILean.Exact.PlanePoint α]

/-- A turn about the exact point `c` by `turns` of a full turn, counterclockwise. -/
def turnAbout (c : α) (turns : Rat) : Move := .turn (PILean.Exact.PlanePoint.toPoint c) turns

/-- A slide that carries the exact point `p` to the exact point `q`. -/
def slideFromTo (p q : α) : Move :=
  .slide (PILean.Exact.PlanePoint.toPoint q - PILean.Exact.PlanePoint.toPoint p)

end Exact

/-! ### Well-formedness and timing -/

namespace Motion

variable (m : Motion)

/-- The property that the motion has one more key than steps, and a caption for each key. Its
poster is among the keys, and it has the options of no key or of each key. -/
def WellFormed : Prop :=
  m.keys.size = m.steps.size + 1 ∧ m.captions.size = m.keys.size ∧ m.poster < m.keys.size ∧
    (m.keyOptions.size = 0 ∨ m.keyOptions.size = m.keys.size)

/-- Whether a motion is well formed is decided by a comparison of its sizes. -/
instance : Decidable m.WellFormed := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The options of key `k` (`MotionKey`, or the defaults when the motion gives none). -/
def keyOption (k : Nat) : MotionKey := m.keyOptions.getD k {}

/-- True if key `k` is a still. -/
def isStill (k : Nat) : Bool := (m.keyOption k).still

/-- The keys that are stills, in order: those written and listed as stills. -/
def stillKeys : Array Nat := (Array.range m.keys.size).filter m.isStill

/-- The pacing of the motion's timeline: its pacing, with the rest of every key that gives its own
(`MotionKey.rest`) in `Anim.Pacing.holds`. -/
def restPacing : Anim.Pacing :=
  if m.keyOptions.all (·.rest.isNone) then m.pacing
  else { m.pacing with holds := (Array.range m.keys.size).map fun k =>
    ((m.keyOptions[k]?).bind (·.rest)).orElse fun _ => (m.pacing.holds[k]?).join }

/-- The fade of the actor `id` during the rest on key `k`, if it has one: the first the key
declares. -/
def restFadeOf (k : Nat) (id : String) : Option (Fade × Window) :=
  ((m.keyOption k).fades.find? (·.1 == id)).map (·.2)

/-- The timing of a step.

* An idle step takes the `idle` time of the pacing, unless it gives its own time. It is not
  eased.
* A step that moves takes its own duration, or the duration of the pacing for the longest of
  its kinds of move. The kinds are turns, slides and fades. A morph counts as a slide, and a step
  with no moves counts as a fade. The step is eased with its own easing or that of the pacing.
-/
def animStep (p : Anim.Pacing) (s : MotionStep) : Anim.Step :=
  match s.kind with
  | .idle => { kind := .idle, dur := s.duration.getD p.idle, easing := s.easing.getD .linear }
  | .move =>
    let durs := s.moves.map fun (_, mv) => match mv with
      | .turn .. => p.turn | .slide _ | .morph => p.slide | .appear | .vanish => p.fade
    { dur := s.duration.getD (if durs.isEmpty then p.fade else durs.foldl max 0),
      easing := s.easing.getD p.easing }

/-- The steps of the motion's timeline. -/
def animSteps : Array Anim.Step := m.steps.map (animStep m.pacing)

/-- The timeline of a well-formed motion has as many keys as the motion. -/
theorem timeline_keys (h : m.WellFormed) :
    (Anim.Timeline.build m.animSteps m.restPacing).keys = m.keys.size := by
  simp [Anim.Timeline.build, animSteps, h.1]

/-! ### Turns -/

/-- The move of the actor `id` in step `j`, if it has one. -/
def moveOf (j : Nat) (id : String) : Option Move :=
  (m.steps[j]?.bind fun s => s.moves.find? (·.1 == id)).map (·.2)

/-- The turn of the actor `id` in each step, as an exact fraction of a full turn. It is `0` in
the steps where the actor does not turn. -/
def turnsOf (id : String) : Array Rat :=
  (Array.range m.steps.size).map fun j => match m.moveOf j id with
    | some (.turn _ q) => q
    | _ => 0

/-- The exact sum of the turns of the actor `id` before key `k`. -/
def turnSum (id : String) (k : Nat) : Rat := ((m.turnsOf id).toList.take k).foldr (· + ·) 0

/-- The angle in degrees by which the actor `id` has turned at key `k`, in the measure of SVG.
This measure is clockwise on the page, whose `y` points down. The angle is
`Anim.Smil.turnAngles` of its turns, negated. It is a function of the model, which the writer
does not call. The writer turns each link by `pageDegrees` (see `PILean.Plane.linkOf_turn`). -/
def keyAngle (id : String) (k : Nat) : Float := Anim.Smil.turnAngles ((m.turnsOf id).map (-·)) k

private theorem foldr_neg (l : List Rat) :
    (l.map (-·)).foldr (· + ·) 0 = -(l.foldr (· + ·) 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih]; grind

/-- The angle of the groups of a turning actor at key `k` is minus 360 times the exact sum of its
turns before key `k`. Counterclockwise in the figure is clockwise in the measure of SVG. -/
theorem keyAngle_eq (id : String) (k : Nat) :
    m.keyAngle id k = Exact.toFloat (-(360 * m.turnSum id k)) := by
  simp only [keyAngle, Anim.Smil.turnAngles, turnSum, Array.toList_map, ← List.map_take,
    foldr_neg]
  congr 1
  grind

end Motion

/-! ### Actors and the drawing of the keys -/

/-- The metadata of an item. -/
def Item.info : Item → ShapeInfo
  | .shape _ _ i | .group _ i => i

/-- The id of an actor: the item's id, if it has one. -/
def Item.actorId? (it : Item) : Option String :=
  if it.info.id.isEmpty then none else some it.info.id

/-- The top-level item of `fig` that is the actor `id`. -/
def Figure.actor? (fig : Figure) (id : String) : Option Item :=
  fig.items.find? (·.actorId? == some id)

/-- True if `fig` has the actor `id`. -/
def Figure.hasActor (fig : Figure) (id : String) : Bool := (fig.actor? id).isSome

/-- The text mode of a figure's SVG. -/
def Figure.svgMode (fig : Figure) : TextMode :=
  .forSvg fig.style.text fig.style.fontFamily fig.textAsShapes

/-- An item drawn in an environment, as SVG text (to compare two drawings). -/
def itemText (e : Env) (mode : TextMode) (it : Item) : String :=
  String.join ((Shape.group (drawItem e it)).render mode |>.toList.map (Svg.render 0))

/-- The words `Item.incident` adds to a title for the record `r`: `on the window`. -/
def incidenceWords (r : Incidence × String) : String := s!"{r.1.text} {r.2}"

/-- The title without the words that the records `recs` added to it, removed in the reverse order
of their recording. `Item.incident` appends `, words` to a title, or makes them the title of an
item that had none. -/
def baseTitle (recs : Array (Incidence × String)) (title : String) : String :=
  recs.toList.reverse.foldl (init := title) fun t r =>
    let w := incidenceWords r
    if t == w then ""
    else if t.endsWith (", " ++ w) then (t.dropEnd (w.length + 2)).toString
    else t

/-- The item without its recorded incidences (`Item.incident`). The looks have no records, and the
titles have no words of them. The title of a group loses the words of the records of its first
leaf, which `Item.incident` on the group recorded in each leaf. The records describe a key, not
the drawing. Thus an actor whose records change from key to key is the same actor. -/
def Item.baseForm : Item → Item
  | .shape g l i =>
    .shape g { l with incidences := #[] } { i with title := baseTitle l.incidences i.title }
  | .group xs i =>
    let recs := ((Item.group xs i).leaves[0]?).map (·.look.incidences) |>.getD #[]
    .group (xs.attach.map fun ⟨x, _⟩ => Item.baseForm x)
      { i with title := baseTitle recs i.title }

/-- The incidence records of an item's leaves, as text (to tell whether they change). -/
def Item.recordsText (it : Item) : String := reprStr (it.leaves.map (·.look.incidences))

/-- An item drawn in an environment without its recorded incidences (`Item.baseForm`), as SVG text:
two keys draw an item alike when these agree. -/
def baseText (e : Env) (mode : TextMode) (it : Item) : String := itemText e mode it.baseForm

/-- The placements (side and offset) for the automatic labels of `orig`, in order. Each label
takes the placement of the label at the same position among the leaves of `first`, when there is
one. `first` is the item as placed on the first key where it appears. If not, the label takes
the placement from `here`, the item as placed on its own key. -/
def keptPicks (orig first here : Item) : List (Placement × Float) :=
  let fl := first.leaves
  let hl := here.leaves
  (orig.leaves.mapIdx fun i lf => (i, lf)).toList.filterMap fun (i, lf) =>
    if !lf.isAuto then none
    else
      let pick := fun (l? : Option Leaf) => l?.bind fun l => match l.geom with
        | .label _ _ q (some off) => some (q, off)
        | _ => none
      (pick fl[i]?).orElse fun _ => pick hl[i]?

/-- The first of the figures that has the actor `id`. -/
def firstKeyIn (figs : Array Figure) (id : String) : Option Nat :=
  (List.range figs.size).find? fun k => (figs.getD k default).hasActor id

/-- The item `it` of key `k`, with its automatic labels placed. They are placed as on its own key
(`here`). For an actor seen on an earlier key, they are placed as on the first key that has it.
`viewed` gives the keys in one view, and `placed` gives them with each key placed by itself. -/
def keepItemIn (viewed placed : Array Figure) (k : Nat) (it here : Item) : Item :=
  match it.actorId? with
  | none => here
  | some id =>
    match firstKeyIn viewed id with
    | some a =>
      if a < k then
        match (placed.getD a default).actor? id with
        | some first => (it.replaceAuto.run' (keptPicks it first here))
        | none => here
      else here
    | none => here

/-! ### What a turn sweeps -/

/-- The point `p` turned about `c` by the angle `a` (radians, counterclockwise in the figure). -/
def turnPointAbout (c : Point) (a : Float) (p : Point) : Point :=
  let d := p - c
  ⟨c.x + d.x * a.cos - d.y * a.sin, c.y + d.x * a.sin + d.y * a.cos⟩

/-- The element turned about `c` by the angle `a` in the coordinates of the figure. Its points are
turned, and its angles and directions are turned with them. The point of a label is turned, but
the label itself stays upright. -/
def Geom.turnAbout (c : Point) (a : Float) : Geom → Geom
  | .point p => .point (turnPointAbout c a p)
  | .segment p q => .segment (turnPointAbout c a p) (turnPointAbout c a q)
  | .line p q => .line (turnPointAbout c a p) (turnPointAbout c a q)
  | .ray p q => .ray (turnPointAbout c a p) (turnPointAbout c a q)
  | .arrow p q => .arrow (turnPointAbout c a p) (turnPointAbout c a q)
  | .circle o r => .circle (turnPointAbout c a o) r
  | .disk o r => .disk (turnPointAbout c a o) r
  | .arc o r θ₀ θ₁ => .arc (turnPointAbout c a o) r (θ₀ + a) (θ₁ + a)
  | .sector o r θ₀ θ₁ => .sector (turnPointAbout c a o) r (θ₀ + a) (θ₁ + a)
  | .polygon vs => .polygon (vs.map (turnPointAbout c a))
  | .polyline vs => .polyline (vs.map (turnPointAbout c a))
  | .angleMark o θ₀ θ₁ r => .angleMark (turnPointAbout c a o) (θ₀ + a) (θ₁ + a) r
  | .label s p pl off => .label s (turnPointAbout c a p) pl off
  | .tick p dir len => .tick (turnPointAbout c a p) (turnPointAbout ⟨0, 0⟩ a dir) len
  | .disks op c₁ r₁ c₂ r₂ => .disks op (turnPointAbout c a c₁) r₁ (turnPointAbout c a c₂) r₂

/-- The points of an element whose turn moves its extremes. These are the point of a point or of
a label, and the ends of a segment. They are also the center of a circle, disk, arc, sector or
angle mark, and the vertices of a polygon or polyline. The last are the point of a tick, and the
centers of a region of disks. -/
def Geom.keyPoints : Geom → Array Point
  | .point p | .label _ p _ _ | .tick p _ _ => #[p]
  | .segment p q | .line p q | .ray p q | .arrow p q => #[p, q]
  | .circle o _ | .disk o _ | .arc o _ _ _ | .sector o _ _ _ | .angleMark o _ _ _ => #[o]
  | .polygon vs | .polyline vs => vs
  | .disks _ c₁ _ c₂ _ => #[c₁, c₂]

/-- The item turned about `c` by the angle `a` (`Geom.turnAbout` on every element). -/
def Item.turnAbout (c : Point) (a : Float) : Item → Item
  | .shape g l i => .shape (g.turnAbout c a) l i
  | .group xs i => .group (xs.attach.map fun ⟨x, _⟩ => Item.turnAbout c a x) i

/-- The angles (radians) at which the item `it`, turned about `c` through the angle `sweep`, is
drawn to bound what the turn sweeps.

* These are the start and the end, and 96 steps a full turn between them.
* Take each point of each element (`Geom.keyPoints`) on its circle about `c`. The angles also
  include those at which the point is farthest left, right, up or down. An extreme of the swept
  drawing is at one of these angles, for each element but an arc. The dense steps bound the extremes
  of an arc.
-/
def sweepAngles (c : Point) (sweep : Float) (it : Item) : Array Float :=
  let n := max 8 ((sweep.abs / (2 * pi) * 96).ceil.toUInt64.toNat)
  let steady := (Array.range (n + 1)).map fun k => sweep * k.toFloat / n.toFloat
  let twoPi := 2 * pi
  let extremes := (it.leaves.flatMap (·.geom.keyPoints)).flatMap fun p =>
    let φ := Float.atan2 (p.y - c.y) (p.x - c.x)
    (#[0, pi / 2, pi, 3 * pi / 2] : Array Float).filterMap fun t =>
      let up := (t - φ) - twoPi * ((t - φ) / twoPi).floor
      let δ := if sweep ≥ 0 then up else up - twoPi
      if (sweep ≥ 0 && δ ≤ sweep) || (sweep < 0 && δ ≥ sweep) then some δ else none
  steady ++ extremes

namespace Motion

/-- What the turns of the motion sweep. For each turn of an actor in step `j`, this is the actor
as key `j` draws it. The actor is turned to each of its sweep angles (`sweepAngles`). The one view
of the motion includes them (`keysOf`), so that nothing turns out of the picture. Slides stay in the
hull of their keys. The figures of a sampled morph are drawn at the extents of its keys and its
samples. -/
def sweptItems (m : Motion) : Array Item :=
  (m.steps.mapIdx fun j s => (j, s)).flatMap fun (j, s) =>
    s.moves.flatMap fun (id, mv) => match mv, (m.keys.getD j default).actor? id with
      | .turn c q, some it =>
        let sweep := 2 * pi * Exact.toFloat q
        (sweepAngles c sweep it).map (it.turnAbout c ·)
      | _, _ => #[]

end Motion

/-- The keys of a motion as drawn, computed one time.

* They are in one view: `commonViewWith` the items that its turns sweep (`Motion.sweptItems`).
* `placed` has the automatic labels of each key placed on that key.
* `figs` has the keys as drawn. The automatic labels of an actor are placed on the first key
  where it appears, and kept on the later keys.
* It also has the drawing environment and the SVG text mode of key `0`.
-/
structure MotionKeys where
  /-- The keys in one view. -/
  viewed : Array Figure
  /-- The keys in one view, their automatic labels placed each on its own. -/
  placed : Array Figure
  /-- The keys as drawn. -/
  figs : Array Figure
  /-- The drawing environment: key `0`'s frame and style. -/
  env : Env
  /-- The text mode of the SVG: key `0`'s. -/
  mode : TextMode

instance : Inhabited MotionKeys :=
  ⟨{ viewed := #[], placed := #[], figs := #[], env := default, mode := .native "" }⟩

/-- Key `k` as drawn. -/
def MotionKeys.figure (K : MotionKeys) (k : Nat) : Figure := K.figs.getD k default

namespace Motion

variable (m : Motion)

/-- The keys of the motion as drawn (see `MotionKeys`). -/
def keysOf : MotionKeys :=
  let viewed := commonViewWith m.keys m.sweptItems
  let placed := viewed.map (·.autoPlaced)
  let figs := viewed.mapIdx fun k fig =>
    let here := placed.getD k fig
    let items := fig.items.mapIdx fun i it => keepItemIn viewed placed k it (here.items.getD i it)
    { here with items }
  let k0 := figs.getD 0 default
  { viewed, placed, figs, env := k0.env, mode := k0.svgMode }

/-- The key figures as drawn, in one view, with their automatic labels placed. The labels of an
actor are placed on the first key where it appears, and kept on the later keys. -/
def resolved : Array Figure := m.keysOf.figs

/-- Key `k` as a still: the figure `resolved` gives, drawn by the plane figures' pipeline
(`Figure.toSvg`, `Figure.toPng`). -/
def keyFigure (k : Nat) : Figure := m.resolved.getD k default

/-- The drawing environment of the motion: the frame and style of key `0`. -/
def env : Env := m.keysOf.env

/-- The text mode of the motion's SVG: key `0`'s. -/
def mode : TextMode := m.keysOf.mode

/-- The figure at the fraction `q` of step `j` for a morph (`between`), in the view of the keys.
Its automatic labels are placed as on the keys. -/
def betweenFigure (K : MotionKeys) (j : Nat) (q : Rat) : Option Figure :=
  (m.between j q).map fun f =>
    let k0 := K.figure 0
    let v : Figure :=
      { f with view := k0.view, height := k0.height, padding := k0.padding, width := k0.width }
    let here := v.autoPlaced
    let items := v.items.mapIdx fun i it =>
      keepItemIn K.viewed K.placed (j + 1) it (here.items.getD i it)
    { here with items }

/-- The number of intervals the morph of step `j` is sampled in: `stepSamples j`, or
`morphSamples`. -/
def morphSamplesOf (j : Nat) : Nat := (m.stepSamples j).getD m.morphSamples

/-- The figures that a morph in step `j` goes through, when `between` gives all of them. These
are key `j`, the figures at `i / n` for `0 < i < n` (`n = morphSamplesOf j`), and key `j + 1`. -/
def morphFigures (K : MotionKeys) (j : Nat) : Option (Array Figure) :=
  let n := m.morphSamplesOf j
  if n < 2 then none
  else do
    let inner ← (List.range (n - 1)).toArray.mapM fun i =>
      m.betweenFigure K j ((i + 1 : Nat) / n)
    return #[K.figure j] ++ inner ++ #[K.figure (j + 1)]

end Motion

/-! ### Anchors and honest arrival -/

/-- The page points that fix where an element is drawn. These are:

* the point of a point or of a label
* the ends of a segment (a line, a ray, an arrow)
* the center of a circle or a disk
* the center and the ends of an arc or a sector
* the vertices of a polygon or a polyline
* the center and the ends of an angle mark
* the point of a tick and a point along it
* the centers of a region of disks.
-/
def anchors (f : Frame) (st : Style) : Geom → Array Point
  | .point p | .label _ p _ _ => #[f.toScreen p]
  | .segment a b | .line a b | .ray a b | .arrow a b => #[f.toScreen a, f.toScreen b]
  | .circle c _ | .disk c _ => #[f.toScreen c]
  | .arc c r θ₀ θ₁ | .sector c r θ₀ θ₁ =>
    #[f.toScreen c, f.toScreen (c + polar r θ₀), f.toScreen (c + polar r θ₁)]
  | .polygon vs | .polyline vs => vs.map f.toScreen
  | .angleMark c θ₀ θ₁ radius =>
    let q := f.toScreen c
    let r := radius.getD st.plane.angleRadius
    let toward := fun (θ : Float) => q + r * (⟨θ.cos, -θ.sin⟩ : Point)
    #[q, toward θ₀, toward θ₁]
  | .tick p dir _ =>
    let q := f.toScreen p
    #[q, q + (8 : Float) * unitOf (f.toScreen (p + dir) - q)]
  | .disks _ c₁ _ c₂ _ => #[f.toScreen c₁, f.toScreen c₂]

/-- The lengths on the page that a move must keep: the radii of circles, disks, arcs, sectors and
regions of disks. -/
def measures (f : Frame) : Geom → Array Float
  | .circle _ r | .disk _ r | .arc _ r _ _ | .sector _ r _ _ => #[f.scale * r]
  | .disks _ _ r₁ _ r₂ => #[f.scale * r₁, f.scale * r₂]
  | _ => #[]

/-- All that a turn or a slide keeps of an element, as text. This is its kind, the number of its
vertices, and the sweep of an arc. It is also the text, placement and offset of a label, the
length of a tick, and the operation of a region. -/
def geomKey : Geom → String
  | .point _ => "point"
  | .segment .. => "segment"
  | .line .. => "line"
  | .ray .. => "ray"
  | .arrow .. => "arrow"
  | .circle .. => "circle"
  | .disk .. => "disk"
  | .arc _ _ θ₀ θ₁ => s!"arc {fmtNum (θ₁ - θ₀) 9}"
  | .sector _ _ θ₀ θ₁ => s!"sector {fmtNum (θ₁ - θ₀) 9}"
  | .polygon vs => s!"polygon {vs.size}"
  | .polyline vs => s!"polyline {vs.size}"
  | .angleMark _ θ₀ θ₁ r => s!"angle mark {fmtNum (θ₁ - θ₀) 9} {reprStr r}"
  | .label s _ pl off => s!"label {reprStr s} {reprStr pl} {reprStr off}"
  | .tick _ _ len => s!"tick {reprStr len}"
  | .disks op .. => s!"disks {reprStr op}"

/-- All that a turn or a slide keeps of a leaf (`geomKey`, its look and metadata). This excludes
its recorded incidences and their words in its title, which describe a key (`baseTitle`). -/
def leafKey (lf : Leaf) : String :=
  let look := { lf.look with incidences := #[] }
  let info := { lf.info with title := baseTitle lf.look.incidences lf.info.title }
  s!"{geomKey lf.geom} {reprStr look} {reprStr info}"

/-- True if an element is drawn upright whatever its actor's turns: a label or a point's marker
(its point rides the turns). -/
def Geom.upright : Geom → Bool
  | .label .. | .point _ => true
  | _ => false

/-- True if an element is drawn to the edge of the page (a line or a ray). For such an element,
a turn or slide of its drawing does not give the drawing of the turned or slid element. -/
def Geom.clipped : Geom → Bool
  | .line .. | .ray .. => true
  | _ => false

/-- The rotation by `deg` degrees about the page point `c`, as SVG's `rotate(deg cx cy)`
(clockwise on the page). -/
def rotAbout (c : Point) (deg : Float) : Affine :=
  (Affine.translate c.x c.y).comp ((Affine.rotate (deg * pi / 180)).comp
    (Affine.translate (-c.x) (-c.y)))

/-- The angle in degrees on the page (SVG's measure) of a counterclockwise turn by `q` of a full
turn in the figure. -/
def pageDegrees (q : Rat) : Float := Exact.toFloat (-(360 * q))

/-- The whole of a move on the page, through the frame `f`. For a turn, it is a turn about the
page position of the center. For a slide, it is a slide by the page image of the vector. For the
other moves, it is nothing. -/
def Move.pageAffine (f : Frame) : Move → Affine
  | .turn c q => rotAbout (f.toScreen c) (pageDegrees q)
  | .slide v => Affine.translate (f.scale * v.x) (-(f.scale * v.y))
  | _ => Affine.id

/-- How far a drawing can arrive from the next key (pixels). -/
def arrivalTolerance : Float := 0.01

/-- Checks if the drawing of item `a`, carried by the page transform `t`, arrives on the drawing of
item `b`. The result is `none` when it does, or else what is wrong. The leaves must agree in all
that a move keeps (`leafKey`, `measures`). Each anchor of `a` carried by `t` must be at most
`arrivalTolerance` from the anchor of `b`. -/
def arrival (f : Frame) (st : Style) (t : Affine) (a b : Item) : Option String := Id.run do
  let la := a.leaves
  let lb := b.leaves
  if la.size != lb.size then
    return some s!"its drawing has {la.size} elements in one key and {lb.size} in the next"
  let mut worst : Float := 0
  for (i, x, y) in (la.zip lb).mapIdx fun i (x, y) => (i, x, y) do
    if leafKey x != leafKey y then
      return some s!"its element {i} differs in more than its position"
    let ma := measures f x.geom
    let mb := measures f y.geom
    if ma.size != mb.size || (ma.zip mb).any fun (u, v) => !((u - v).abs ≤ arrivalTolerance) then
      return some s!"its element {i} changes its radius"
    let pa := anchors f st x.geom
    let pb := anchors f st y.geom
    if pa.size != pb.size then return some s!"its element {i} changes its number of points"
    for (p, q) in pa.zip pb do
      let d := (t.apply p).dist q
      if !(d ≤ worst) then worst := d
  if worst ≤ arrivalTolerance then return none
  return some s!"it lands {fmtNum worst 3} px from its drawing in the next key"

/-! ### Interpolation of drawings -/

/-- True if two node trees are the same, at most `fuel` deep, except for the path data of their
`path` elements, which can be interpolated (`interpolable`). A morph between them is an
`animate` of `d` on each path. -/
def onlyPathsDiffer : Nat → Svg.Node → Svg.Node → Bool
  | 0, _, _ => false
  | _, .text a, .text b => a == b
  | fuel + 1, .element n as cs, .element n' bs ds =>
    n == n' && as.size == bs.size &&
      (as.zip bs).all (fun ((k, v), (k', v')) =>
        k == k' && (v == v' || (k == "d" && n == "path" && interpolable #[v, v']))) &&
      cs.size == ds.size && (cs.zip ds).all fun (c, d) => onlyPathsDiffer fuel c d
  | _, _, _ => false

/-- The nodes of an item drawn in an environment. -/
def itemNodes (e : Env) (mode : TextMode) (it : Item) : Array Svg.Node :=
  (Shape.group (drawItem e it)).render mode

/-- True if the drawings of items can be interpolated one into the next (`onlyPathsDiffer`), and
the items have the same structure (the same number of leaves). -/
def interpolableItems (e : Env) (mode : TextMode) (its : Array Item) : Bool :=
  match its[0]? with
  | none => false
  | some a =>
    let na := itemNodes e mode a
    its.all fun b =>
      let nb := itemNodes e mode b
      b.leaves.size == a.leaves.size && nb.size == na.size &&
        (na.zip nb).all fun (x, y) => onlyPathsDiffer 256 x y

/-! ### Layers -/

namespace Motion

variable (m : Motion)

/-- True if step `j` declares a morph. -/
def morphsIn (j : Nat) : Bool :=
  (m.steps.getD j {}).moves.any fun (_, mv) => match mv with | .morph => true | _ => false

/-- The number of intervals step `j` is divided into: `morphSamplesOf j` for a morph with figures
between its keys (`morphFigures`), else one. -/
def samplesOf (K : MotionKeys) (j : Nat) : Nat :=
  if m.morphsIn j && (m.morphFigures K j).isSome then m.morphSamplesOf j else 1

end Motion

/-- A part of the motion drawn by one item. This is an actor, from the key where it appears, for
as long as its steps carry it (see the module docstring). Or it is an item without an id, for as
long as the keys draw it the same. -/
structure MotionVersion where
  /-- The id of the actor, or `none` for an item without an id. -/
  actor : Option String
  /-- The first key that shows it. -/
  first : Nat
  /-- The item at each key that shows it, from `first` on. -/
  items : Array Item
  /-- The turn, slide or morph of each step it takes part in (`none`: unchanged). -/
  moves : Array (Option Move) := #[]
  /-- The items a sampled morph passes through, by step (both keys included). -/
  samples : Array (Nat × Array Item) := #[]
  deriving Inhabited

namespace MotionVersion

variable (v : MotionVersion)

/-- The last key that shows it. -/
def last : Nat := v.first + v.items.size - 1

/-- True if key `k` shows it. -/
def visible (k : Nat) : Bool := v.first ≤ k && k ≤ v.last

/-- True if a move is a turn or a slide. -/
def isRigid : Option Move → Bool
  | some (.turn ..) | some (.slide _) => true
  | _ => false

/-- The key after its last morph (its first key when it has none): from there on its drawing is
fixed and only moved. -/
def fixedFrom : Nat :=
  match (v.moves.mapIdx fun i mv => (i, mv)).toList.reverse.find? fun (_, mv) =>
      match mv with | some .morph => true | _ => false with
  | some (i, _) => v.first + i + 1
  | none => v.first

/-- Its item at key `k`, at most `fixedFrom`. -/
def itemAtKey (k : Nat) : Item :=
  let k' := min (max k v.first) v.fixedFrom
  v.items.getD (k' - v.first) (v.items.getD 0 default)

end MotionVersion

namespace Motion

variable (m : Motion)

/-- The items a morph of the actor `id` in step `j` passes through, when `between` gives all of
them with the actor. -/
def morphItems (K : MotionKeys) (j : Nat) (id : String) : Option (Array Item) :=
  (m.morphFigures K j).bind (·.mapM (·.actor? id))

/-- How the layer `v` continues to the item `it` of key `j + 1`, if it does. It is one of these:

* a turn or a slide declared for its actor that carries its drawing onto `it` (`arrival`). A
  turn or slide that does not do this starts a new layer, and is an error of `stepProblems`.
* a morph declared for it, before any turn or slide, that can be interpolated. It has its samples
  when the step is sampled.
* nothing, when the two keys draw the item the same.
-/
def continuation (K : MotionKeys) (e : Env) (j : Nat) (v : MotionVersion) (it : Item) :
    Option (Option Move × Option (Array Item)) :=
  let prev := v.items.back?.getD it
  let lands := fun (mv : Move) => (arrival e.frame e.style (mv.pageAffine e.frame) prev it).isNone
  match v.actor.bind (m.moveOf j) with
  | some (.turn c q) => if lands (.turn c q) then some (some (.turn c q), none) else none
  | some (.slide w) => if lands (.slide w) then some (some (.slide w), none) else none
  | some .morph =>
    if v.moves.any MotionVersion.isRigid then none
    else
      let its := if m.samplesOf K j > 1 then v.actor.bind (m.morphItems K j)
        else some #[prev, it]
      match its with
      | some its =>
        if interpolableItems e K.mode its then
          some (some .morph, if its.size > 2 then some its else none)
        else none
      | none => none
  | _ => if baseText e K.mode prev == baseText e K.mode it then some (none, none) else none

/-- The layers of the motion in the environment `e`, and for each key the layers it shows, in its
drawing order (see the module docstring). -/
def versions (K : MotionKeys) (e : Env) : Array MotionVersion × Array (Array Nat) := Id.run do
  let keys := K.figs
  let mut vs : Array MotionVersion := #[]
  let mut perKey : Array (Array Nat) := #[]
  let mut prev : Array Nat := #[]
  for (k, fig) in keys.mapIdx fun k fig => (k, fig) do
    let mut order : Array Nat := #[]
    for it in fig.items do
      -- a layer shown on the key before, not yet continued on this key
      let candidates := prev.filter fun vi =>
        let v := vs.getD vi default
        v.last + 1 == k && v.actor == it.actorId? && !order.contains vi
      let cont := if k == 0 then none else candidates.findSome? fun vi =>
        (m.continuation K e (k - 1) (vs.getD vi default) it).map (vi, ·)
      match cont with
      | some (vi, mv, smp) =>
        vs := vs.modify vi fun v =>
          let samples := match smp with
            | some its => v.samples.push (k - 1, its)
            | none => v.samples
          { v with items := v.items.push it, moves := v.moves.push mv, samples }
        order := order.push vi
      | none =>
        vs := vs.push { actor := it.actorId?, first := k, items := #[it] }
        order := order.push (vs.size - 1)
    perKey := perKey.push order
    prev := order
  return (vs, perKey)

end Motion

/-- The layers of all keys in one drawing order. The layers of each key are in its order. A layer
not seen before is placed after the layer before it in its key (at the start for the first).
`Motion.keyProblems` reports a key whose order disagrees with this order. -/
def mergeOrder (perKey : Array (Array Nat)) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for seq in perKey do
    let mut cursor : Nat := 0
    for x in seq do
      match out.idxOf? x with
      | some i => cursor := i + 1
      | none =>
        out := out.insertIdxIfInBounds cursor x
        cursor := cursor + 1
  return out

/-- True if the layers `seq` of a key come in the order `order` has them. -/
def inOrder (order seq : Array Nat) : Bool :=
  let pos := seq.filterMap (order.idxOf? ·)
  pos.size == seq.size && (pos.toList.zip pos.toList.tail).all fun (a, b) => a < b

/-! ### Problems -/

/-- How serious a problem of a motion is. -/
inductive MotionSeverity where
  /-- The motion is wrong: a build warns, or stops under `CheckLevel.fail`. -/
  | error
  /-- Something that an author must know (a crossfade where nothing was declared). It never stops
  a build. -/
  | note
  deriving BEq, Inhabited, Repr

/-- A problem of a motion. -/
structure MotionProblem where
  /-- How serious it is. -/
  severity : MotionSeverity
  /-- What is wrong, in words. -/
  message : String
  deriving Inhabited, Repr

namespace Motion

variable (m : Motion)

/-- The actors of a key that do not move in a step, drawn differently in its two keys. -/
private def changed (K : MotionKeys) (j : Nat) : Array String :=
  let a := K.figure j
  let b := K.figure (j + 1)
  (a.items.filterMap Item.actorId?).filter fun id =>
    match a.actor? id, b.actor? id with
    | some x, some y =>
      (m.moveOf j id).isNone && baseText K.env K.mode x != baseText K.env K.mode y
    | _, _ => false

/-- Two counts of drawings of the items without an id, with their repetitions. The first counts
the drawings of key `j` that key `j + 1` does not have. The second counts the reverse. -/
def staticChanges (K : MotionKeys) (j : Nat) : Nat × Nat :=
  let texts := fun (fig : Figure) =>
    (fig.items.filter (·.actorId?.isNone)).map (baseText K.env K.mode)
  let a := texts (K.figure j)
  let b := texts (K.figure (j + 1))
  let missing := fun (xs ys : Array String) => Id.run do
    let mut left := ys
    let mut n := 0
    for x in xs do
      match left.idxOf? x with
      | some i => left := left.eraseIdx! i
      | none => n := n + 1
    return n
  (missing a b, missing b a)

/-- The duration of the first segment of kind `k` of the timeline `tl` (`0` when it has none). -/
def _root_.PILean.Plane.kindDur (tl : Anim.Timeline) (k : Anim.SegKind) : Rat :=
  ((tl.segments.find? (·.kind = k)).map (·.dur)).getD 0

/-- The problems of one step (see the module docstring), `j` from key `j` to key `j + 1`. `vs`
gives the layers of the motion (`versions`). Its windows are resolved on the timeline `base`. -/
def stepProblems (K : MotionKeys) (vs : Array MotionVersion) (base : Anim.Timeline) (j : Nat) :
    Array MotionProblem := Id.run do
  let mut out : Array MotionProblem := #[]
  let err := fun (s : String) => ({ severity := .error, message := s } : MotionProblem)
  let note := fun (s : String) => ({ severity := .note, message := s } : MotionProblem)
  -- what crossfades for an actor: an error under `fail`, a note otherwise
  let actorFade := fun (s : String) =>
    ({ severity := if m.checks == .fail then .error else .note, message := s } : MotionProblem)
  let e := K.env
  let st := e.style
  let a := K.figure j
  let b := K.figure (j + 1)
  let s := m.steps.getD j {}
  let name := s!"step {j + 1} (key {j} to key {j + 1})"
  if s.kind == .idle && !s.moves.isEmpty then
    out := out.push (err s!"{name} is idle but declares moves")
  let mut seen : Array String := #[]
  for (id, _) in s.moves do
    if seen.contains id then out := out.push (err s!"{name}: {id} has more than one move")
    seen := seen.push id
  for (id, mv) in s.moves do
    let inA := a.actor? id
    let inB := b.actor? id
    match mv with
    | .appear =>
      if inA.isSome then out := out.push (err s!"{name}: {id} appears but is already in key {j}")
      if inB.isNone then out := out.push (err s!"{name}: {id} appears but is not in key {j + 1}")
    | .vanish =>
      if inA.isNone then out := out.push (err s!"{name}: {id} vanishes but is not in key {j}")
      if inB.isSome then
        out := out.push (err s!"{name}: {id} vanishes but is still in key {j + 1}")
    | .morph =>
      match inA, inB with
      | some _, some _ =>
        if !vs.any fun v => v.actor == some id && v.visible j && v.visible (j + 1) then
          out := out.push (actorFade s!"{name}: the morph of {id} cannot be interpolated (its \
            drawings differ in more than their path data, a figure between its keys lacks it, or \
            it comes after a turn or a slide); it would be crossfaded")
      | _, _ => out := out.push (err s!"{name}: {id} morphs but is not in both keys")
    | .turn c _ | .slide c =>
      match inA, inB with
      | some x, some y =>
        if !c.isFinite then
          out := out.push (err s!"{name}: the {mv.name} of {id} has a number that is not finite")
        else if x.leaves.any (·.geom.clipped) then
          out := out.push (err s!"{name}: {id} has a line or a ray, which is drawn to the edge of \
            the page and cannot {mv.name}; draw a segment")
        else
          match arrival e.frame st (mv.pageAffine e.frame) x y with
          | some why =>
            out := out.push (err s!"{name}: the {mv.name} of {id} does not carry key {j} onto \
              key {j + 1}: {why}")
          | none =>
            -- a move the check cannot see; not reported for what sits on the centre of a turn
            -- (the centre of a rigid body and a disk about it): under a turn that is not a
            -- whole one, only what has every anchor on the centre is drawn alike
            let atCentre := match mv with
              | .turn c _ =>
                (x.leaves.flatMap fun lf => anchors e.frame st lf.geom).all
                  (·.dist (e.frame.toScreen c) ≤ arrivalTolerance)
              | _ => false
            if (arrival e.frame st Affine.id x y).isNone && !atCentre then
              out := out.push (note s!"{name}: {id} is drawn alike before and after its \
                {mv.name}, so the arrival check cannot see the {mv.name}")
        if let .turn _ q := mv then
          if (q ≥ 1 || q ≤ -1) && !s.allowFullTurns then
            out := out.push (err s!"{name}: the turn of {id} is a whole turn or more, which the \
              arrival check cannot see; set allowFullTurns on the step if it is meant")
      | none, _ => out := out.push (err s!"{name}: {id} has a {mv.name} but is not in key {j}")
      | _, none =>
        out := out.push (err s!"{name}: {id} has a {mv.name} but is not in key {j + 1}")
  let dur := kindDur base (.move j)
  let mut windowed : Array String := #[]
  for (id, w) in s.windows do
    if windowed.contains id then
      out := out.push (err s!"{name}: {id} has more than one window; an actor's fade runs in one \
        part of the step")
    windowed := windowed.push id
    match s.moves.find? (·.1 == id) with
    | none => out := out.push (err s!"{name}: {id} has a window but no move in the step")
    | some (_, .appear) | some (_, .vanish) => pure ()
    | some (_, mv) =>
      out := out.push (err s!"{name}: the {mv.name} of {id} has a window; only an appearance or a \
        disappearance runs in part of a step (a turn, a slide or a morph runs through the whole \
        step, on the step's easing)")
    if let some why := w.problem? dur "the step" then
      out := out.push (err s!"{name}: the window of {id} {why}")
  if !s.windows.isEmpty && m.samplesOf K j > 1 then
    out := out.push (err s!"{name}: a morph sampled with figures between its keys \
      (`Motion.between`) cannot share its step with a fade in part of the step; the fades run \
      through the whole step")
  for id in m.changed K j do
    out := out.push (actorFade s!"{name}: {id} changes without a declared move; it would be \
      crossfaded")
  for id in a.items.filterMap Item.actorId? do
    if !b.hasActor id && (m.moveOf j id).isNone &&
        !(m.restFadeOf (j + 1) id).any (·.1 == .vanish) then
      out := out.push (actorFade s!"{name}: {id} leaves without a declared disappearance; it \
        would fade out")
  for id in b.items.filterMap Item.actorId? do
    if !a.hasActor id && (m.moveOf j id).isNone &&
        !(m.restFadeOf (j + 1) id).any (·.1 == .appear) then
      out := out.push (actorFade s!"{name}: {id} comes without a declared appearance; it would \
        fade in")
  let (gone, come) := staticChanges K j
  if gone + come > 0 then
    out := out.push (note s!"{name}: {gone} items without an id fade out and {come} fade in")
  return out

/-- The least time (seconds) that a key whose rest has fades is shown still after its last fade.
This is long enough for the browser checks to read it, also when they run free. In WebKit, the
jitter of the readings was measured at 36 ms. A rest is read free-running only when its still
part is longer than twice that plus 20 ms (`tools/webkit/webkit_check.py`). -/
def _root_.PILean.Plane.minStillPart : Rat := 1 / 10

/-- The problems of the rest on key `k`, with its windows resolved on the timeline `base`. These
are:

* a rest of its own that is not longer than zero
* an actor that fades more than one time in it
* an actor that appears but is not in key `k`, or is already in key `k - 1`
* an actor that vanishes but is not in key `k - 1`, or is still in key `k`
* an actor that vanishes on key `0`, which no key comes before
* an actor that also moves in the step before the rest
* a window outside the rest
* fades that run to the end of the rest, so that the key is never shown still, or is shown still
  for less than `minStillPart`
* windows that overlap but are not the same.
-/
def keyRestProblems (base : Anim.Timeline) (k : Nat) : Array MotionProblem := Id.run do
  let err := fun (s : String) => ({ severity := .error, message := s } : MotionProblem)
  let o := m.keyOption k
  let mut out : Array MotionProblem := #[]
  if let some r := o.rest then
    if !(r > 0) then
      out := out.push (err s!"key {k}: its rest ({r} s) is not longer than zero; a key is shown, \
        and checked, in the middle of its rest")
  let name := s!"the rest on key {k}"
  let here := m.keys.getD k default
  let before := if k = 0 then none else m.keys[k - 1]?
  let dur := kindDur base (.rest k)
  let mut seen : Array String := #[]
  let mut spans : Array (String × Rat × Rat) := #[]
  for (id, f, w) in o.fades do
    if seen.contains id then
      out := out.push (err s!"{name}: {id} fades more than once; an actor's fade runs in one part \
        of the rest")
    seen := seen.push id
    match f with
    | .appear =>
      if !here.hasActor id then
        out := out.push (err s!"{name}: {id} appears but is not in key {k}")
      if before.any (·.hasActor id) then
        out := out.push (err s!"{name}: {id} appears but is already in key {k - 1}")
    | .vanish =>
      match before with
      | none => out := out.push (err s!"{name}: {id} vanishes, but no key before key 0 shows it")
      | some b =>
        if !b.hasActor id then
          out := out.push (err s!"{name}: {id} vanishes but is not in key {k - 1}")
      if here.hasActor id then
        out := out.push (err s!"{name}: {id} vanishes but is still in key {k}")
    if k > 0 then
      if let some mv := m.moveOf (k - 1) id then
        out := out.push (err s!"{name}: {id} fades during the rest and also has a {mv.name} in \
          step {k} (key {k - 1} to key {k}); an actor that fades during a rest does not move in \
          the step before it")
    match w.problem? dur "the rest" with
    | some why => out := out.push (err s!"{name}: the window of the {f.name} of {id} {why}")
    | none => spans := spans.push (id, w.fracs dur)
  if spans.any (fun (_, _, b) => b ≥ 1) then
    out := out.push (err s!"{name}: its fades run to its end, so key {k} is never shown still; \
      end them before the rest ends")
  else if !spans.isEmpty then
    let still := dur * (1 - spans.foldl (fun m (_, _, b) => max m b) 0)
    if still < minStillPart then
      out := out.push (err s!"{name}: after its last fade key {k} is shown still for {still} s, \
        less than {minStillPart} s; end the fades earlier or make the rest longer")
  for (x, a, b) in spans do
    for (y, c, d) in spans do
      if x < y && a < d && c < b && !(a == c && b == d) then
        out := out.push (err s!"{name}: the windows of {x} and {y} overlap without being the \
          same; fades in one rest run one after another, or together")
  return out

/-- Render a resolved key's labels with the given style. Native SVG also needs the outlined
version for the baked image. The comparison includes the text anchor, the baseline, the
italic transform and the actual glyph paths. Check the rest of the layout with that style,
including any stroke and marker defaults that the items leave to the style. -/
private def keyAppearance (fig : Figure) (native : Bool) (st : Style) :
    Array String × Array String :=
  -- The mode check guarantees outlines on both sides if the still requires paths. Apply
  -- the still's clearance policy to the two drawings, even for a native-capable engine.
  let engine := { st.text with native := fig.style.text.native }
  let key := { fig with style := { st with text := engine } }
  let e := key.env
  let labels := key.leaves.flatMap fun lf =>
    if lf.geom matches .label .. then
      let item := Item.shape lf.geom lf.look {}
      let paths := itemText e (.shapes st.text) item
      if native then #[paths, itemText e (.native st.fontFamily) item] else #[paths]
    else #[]
  (labels, (problemsOf key).map (·.message))

/-- Shared styles give the same drawing and checks without a second layout. Distinct styles
can agree on the items that occur in this key, even when their engines have different ids. -/
private def keyStyleAgrees (fig : Figure) (native : Bool) (a b : Style) : Bool :=
  withPtrEq a b (fun _ => keyAppearance fig native a == keyAppearance fig native b)
    (by intro h; subst b; exact beq_self_eq_true _)

/-- The problems of the motion that its keys and steps show, with its windows resolved on the
timeline `base`. `Motion.problems` adds the checks of its layout against the stills. These are
the problems:

* The motion is not well formed (`WellFormed`).
* Keys are drawn in different frames or mix native SVG text and outlines.
* The style of key zero changes a label or the layout checks of another key.
* Actor ids are not unique in a key.
* The layout problems of each key as drawn (`resolved`, `Figure.problems`).
* A key draws its layers in another order than the motion (`mergeOrder`).
* A title or description is empty. The picture has `role="img"`.
* The poster is not a still, or a key that is not a still has a caption.
* The problems of each rest (`keyRestProblems`) and of each step (`stepProblems`).
-/
def keyProblemsOn (base : Anim.Timeline) : Array MotionProblem := Id.run do
  let err := fun (s : String) => ({ severity := .error, message := s } : MotionProblem)
  if !decide m.WellFormed then
    let mut out := #[]
    if m.keys.size != m.steps.size + 1 then
      out := out.push (err s!"the motion has {m.keys.size} keys and {m.steps.size} steps; it \
        needs one key more than steps")
    if m.captions.size != m.keys.size then
      out := out.push (err s!"the motion has {m.captions.size} captions for {m.keys.size} keys")
    if !(m.poster < m.keys.size) then
      out := out.push (err s!"the poster is key {m.poster}, which the motion does not have")
    if m.keyOptions.size != 0 && m.keyOptions.size != m.keys.size then
      out := out.push (err s!"the motion gives the options of {m.keyOptions.size} keys; it has \
        {m.keys.size}")
    return out
  let mut out : Array MotionProblem := #[]
  let K := m.keysOf
  let f0 := K.env.frame
  for k in [0:m.keys.size] do
    let fig := K.figure k
    if fig.frame != f0 then
      out := out.push (err s!"key {k} is drawn in another frame than key 0 (a view of its own)")
    -- The writer and baker use key zero throughout. A path-only clearance in a later key
    -- cannot justify a native text node in the animation.
    if (K.mode matches .native _) != (fig.svgMode matches .native _) then
      out := out.push (err s!"key {k} and key 0 mix SVG text and outlines. Use one text \
        engine and set textAsShapes to true on every key.")
    else if !keyStyleAgrees fig (K.mode matches .native _) K.env.style fig.style then
      out := out.push (err s!"key {k} has different label output or layout problems with the \
        style of key 0. Use the same text engine and drawing defaults on every key.")
    let mut seen : Array String := #[]
    for id in fig.items.filterMap Item.actorId? do
      if seen.contains id then out := out.push (err s!"key {k} has two actors with the id {id}")
      seen := seen.push id
    for p in fig.problems do
      out := out.push (err s!"key {k}: {p.message}")
  let strict := fun (s : String) =>
    ({ severity := if m.checks == .fail then .error else .note, message := s } : MotionProblem)
  if m.info.title.isEmpty then
    out := out.push (strict "the motion has no title (its picture has role=\"img\")")
  if m.info.description.isEmpty && m.captions.all (·.isEmpty) then
    out := out.push (strict "the motion has neither a description nor captions (its picture has \
      role=\"img\")")
  if !m.isStill m.poster then
    out := out.push (err s!"the poster is key {m.poster}, which is not a still; the poster is one \
      of the stills")
  for k in [0:m.keys.size] do
    if !m.isStill k && !(m.captions.getD k "").isEmpty then
      out := out.push { severity := .note, message := s!"key {k} is not a still; its caption is \
        not shown" }
    out := out ++ m.keyRestProblems base k
  let (vs, perKey) := m.versions K K.env
  let order := mergeOrder perKey
  for (k, seq) in perKey.mapIdx fun k seq => (k, seq) do
    if !inOrder order seq then
      out := out.push (err s!"key {k} draws its items in another order (one above another) than \
        the earlier keys; the motion cannot show both orders")
  for j in [0:m.steps.size] do
    out := out ++ m.stepProblems K vs base j
  return out

/-- The problems of the motion that its keys and steps show (`keyProblemsOn`), on its own
timeline. -/
def keyProblems : Array MotionProblem :=
  m.keyProblemsOn (Anim.Timeline.build m.animSteps m.restPacing)

end Motion

end PILean.Plane
