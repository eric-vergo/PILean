/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Marks
import PILean.Scene.Clip
import PILean.Scene.Effect

/-!
# The denotation of a scene

`Scene.at : Scene K → Rat → Picture K` is the picture of the scene at each rational time, in
seconds. Every output of a scene (a web file, baked frames, a video, slides) is this function at
some times, drawn by the picture core. The definition uses the arithmetic of the field and of the
rationals only: no floating point, no well-founded recursion. So the kernel evaluates it.

## How the picture at a time is made

1. The cues of the scene (`Clip.cues`) are put in the order of their starts (`sortCues`).
2. Each object that a cue names has a track: its cues, the center of its element (computed once
   for an element of the stage, at the tracked values for a dependent element), and whether it
   is on the stage at the start (`Scene.prepare`). This does not depend on the time: a baker
   prepares a scene once.
3. At the time `t`, the tracked values are made first, then the cues of a track that have
   started change the object's `Delta` in order, each at the progress of its clip
   (`Cue.applyTo`, `progress`, `Act.step`). A turn or a scaling about the center of its object
   takes the center of the element as it is then (`Track.ctr`). The camera, and the camera of each
   inset, is made the same way (`cameraOf`); one that follows an object has the place of the
   object in the world as its center (`Prepared.centerAt`).
4. A trail is made from the cues that move its point: each move traces a segment, an arc or a
   part of a path, or is sampled (`Prepared.stretch`, `Prepared.trace`).
5. The picture is the stage and the dependent elements at the tracked values, with each trail
   before the element of its object, with the region of the camera as its view and one second view
   for each inset, and each object changed by its `Delta` (`Delta.apply`) in one pass
   (`Elem.applyAt`).

A part of a text has a track for each text that its node has (`PartTrack`). An act on a part
belongs to the text that the node has when the act starts, and changes the picture only while the
node has this text: a new text is as it is written.

One rule holds for all entrances and exits. An exit takes the object from what it shows to nothing,
and an entrance takes it from nothing to what it showed before (`Gone`, `Delta.entered`): its
opacity, its drawn part, its writing and its size, whatever the kinds of the two are. An object that
no exit has changed enters as the acts have left it.

An object of which nothing is drawn (absent, transparent, or with an empty drawn part) stays an
element of the picture with opacity 0, with its shape, its pose and its place: its names stay
where they are, so an element drawn from them does not move when the object exits.

## Main definitions

* `Move`, `pushMove`, `Move.steps`, `poseImage?`, `applyPose`: the pose of an object as exact
  moves.
* `Delta`, `Act.step`, `Delta.apply`: what the acts have done to an object, and the element that
  results.
* `progress`, `Cue.applyTo`, `sortCues`, `Track`, `Prepared`, `Scene.prepare`.
* `Scene.dur`, `Scene.cues`, `Scene.spans`, `Scene.pauses`, `Scene.boundaries`.
* `TextChange`, `textChanges`, `eraOf`, `PartTrack`: the texts of a node, and what is done to the
  parts of each.
* `Scene.stateAt`, `Scene.at`, `Scene.partAt`, `Scene.poseAt`, `Scene.valueAt`, `Scene.frameAt`,
  `Scene.slides`, `Scene.frameCount`, `Scene.frameTimes`, `Scene.frame'`, `Scene.Closes`.
* `Camera`, `cameraOf`, `Scene.cameraAt`: the view of the scene and of its insets, also while a
  camera follows an object.
* `Watch`, `Prepared.carry`, `Prepared.spotAt`, `Scene.centerAt`: the place of an object in the
  world.
* `Stretch`, `Prepared.trace`, `Prepared.trailAt`: trails.
* `Scene.Problem`, `Problem.text`, `Scene.problems`, `Scene.check`: what a scene must not do.
* `Scene.Row`, `Scene.table`, `Scene.inexact`, `Scene.Standing`, `Scene.standingAt`: what is
  exact and what is an illustration, clip by clip and time by time; `Scene.lengthsHeld` and
  `Scene.lengths` for parts of outlines and places on paths.
* `Scene.exactMoves`, `Scene.turnsHeldAt`: the scenes and the times for which the marks of the
  paths stay in the field. The end of a line that is drawn in part is not covered.
-/

namespace PILean

namespace Scene

open Picture Vec

variable {K : Type}

/-! ### Poses -/

/-- One exact move of an object: a step of its pose with its parameters in the field. -/
inductive Move (K : Type) where
  /-- A translation by `v`. -/
  | shift (v : K × K)
  /-- A turn by `q` of a full turn about `c`. -/
  | turn (q : Turn) (c : K × K)
  /-- A scaling by `k` about `c`. -/
  | scale (k : K) (c : K × K)
  /-- The linear map with the matrix `(a c; b d)`. -/
  | matrix (a b c d : K)
  deriving DecidableEq, Repr

section Pose

variable [Scalar K]

/-- True if the move changes nothing: a translation by zero, a whole number of turns, a scaling
by one, the identity matrix. -/
def Move.trivial : Move K → Bool
  | .shift v => Scalar.isZero v.1 && Scalar.isZero v.2
  | .turn q _ => q.den == 1
  | .scale k _ => keq k one
  | .matrix a b c d => keq a one && Scalar.isZero b && Scalar.isZero c && keq d one

/-- The move `m`, then the move `n`, as one move, when they are of one kind (and about one
center): translations add, turns add, scalings multiply, and matrices multiply. -/
def Move.merge? : Move K → Move K → Option (Move K)
  | .shift v, .shift w => some (.shift (vadd v w))
  | .turn q c, .turn r c' => if veq c c' then some (.turn (q + r) c) else none
  | .scale k c, .scale l c' => if veq c c' then some (.scale (k * l) c) else none
  | .matrix a b c d, .matrix a' b' c' d' =>
    some (.matrix (a' * a + c' * b) (b' * a + d' * b) (a' * c + c' * d) (b' * c + d' * d))
  | _, _ => none

/-- The pose `pose` (its moves, the last first) with the move `m` after it. A move of the kind of
the last one is merged with it, and a move that changes nothing is not kept: so a turn and the
opposite turn leave no trace, and a scene that undoes its moves ends as it starts. -/
def pushMove (m : Move K) : List (Move K) → List (Move K)
  | [] => if m.trivial then [] else [m]
  | l :: rest =>
    match l.merge? m with
    | some x => if x.trivial then rest else x :: rest
    | none => if m.trivial then l :: rest else m :: l :: rest

/-- The steps of a transformation of the picture core that make the move. -/
def Move.steps : Move K → List (Xform.Step K)
  | .shift v => [.shift v]
  | .turn q c => [.rotate q c]
  | .scale k c => [.shift (vneg c), .scale k k, .shift c]
  | .matrix a b c d => [.matrix a b c d]

/-- The image of the point `x` under the move, when the field holds it: `none` for a turn about
another point by a turn whose direction the field does not hold. -/
def Move.image? (m : Move K) (x : K × K) : Option (K × K) :=
  match m with
  | .shift v => some (vadd x v)
  | .turn q c =>
    if veq c x then some x
    else (Scalar.unit? (K := K) q).map fun u =>
      let d := vsub x c
      vadd c (u.1 * d.1 - u.2 * d.2, u.2 * d.1 + u.1 * d.2)
  | .scale k c => some (vadd c (vsmul k (vsub x c)))
  | .matrix a b c d => some (a * x.1 + c * x.2, b * x.1 + d * x.2)

/-- The image of the point `x` under the pose (its moves, the last first). -/
def poseImage? (pose : List (Move K)) (x : K × K) : Option (K × K) :=
  pose.foldr (fun m acc => acc.bind m.image?) (some x)

/-- The transformation of the picture core of a pose (its moves, the last first). -/
def poseXform (pose : List (Move K)) : Xform K := ⟨pose.reverse.flatMap Move.steps⟩

/-! ### Lengths under a transformation -/

/-- True if the step keeps the ratios of lengths, by a factor that the field holds: a translation,
a turn, a reflection, a placing at a coordinate, a scaling by one factor along both axes (up to a
sign), and a linear map that is a similarity whose factor, the square root of `a² + b²`, the field
holds. Under such a step, the point at a fraction of the length of a path goes to the point at
that fraction of the length of its image; a shear or a scaling by two factors moves it. -/
def keepsRatios : Xform.Step K → Bool
  | .scale sx sy => Scalar.isZero (sx - sy) || Scalar.isZero (sx + sy)
  | .matrix a b c d =>
    ((Scalar.isZero (a - d) && Scalar.isZero (b + c)) ||
      (Scalar.isZero (a + d) && Scalar.isZero (b - c))) &&
      (Scalar.sqrt? (a * a + b * b)).isSome
  | _ => true

/-! ### The center of an object -/

/-- Points whose box is the box of the segments, when the segments are straight lines between
points, or one circle about a point through a point beside it or above it. -/
def segsPts? (ss : List (Seg (Coord K))) : Option (List (K × K)) :=
  match ss with
  | [.circle o c _] =>
    match coordPt? o, coordPt? c with
    | some o, some c =>
      let d := vsub c o
      if Scalar.isZero d.2 then some [vsub o (d.1, d.1), vadd o (d.1, d.1)]
      else if Scalar.isZero d.1 then some [vsub o (d.2, d.2), vadd o (d.2, d.2)]
      else none
    | _, _ => none
  | ss => if ss.any Seg.curved then none else coordPts? (ss.flatMap Seg.coords)

mutual

/-- Points whose box is the box of the element, when its coordinates give them: a node placed
by its center or a named coordinate at a point, a path of straight lines between points, a
circle, a scope without a transformation of such elements. A node placed by another anchor has
none: its center depends on the measure of its text. -/
def boxPts? : Elem K → Option (List (K × K))
  | .leaf (.node _ pos _ a ..) => if a == .center then (coordPt? pos).map ([·]) else none
  | .leaf (.coord _ c) => (coordPt? c).map ([·])
  | .leaf (.path _ (.segs ss _) ..) => segsPts? ss
  | .leaf _ => none
  | .scope s body => if s.xform.steps.isEmpty then boxPtsList? body else none

/-- The points of the elements together. -/
def boxPtsList? : List (Elem K) → Option (List (K × K))
  | [] => some []
  | e :: es =>
    match boxPts? e, boxPtsList? es with
    | some p, some ps => some (p ++ ps)
    | _, _ => none

end

/-- The center of the box of the points. -/
def boxCenter? : List (K × K) → Option (K × K)
  | [] => none
  | p :: ps =>
    let lo (a b : K) : K := if klt b a then b else a
    let hi (a b : K) : K := if klt a b then b else a
    let (l, h) := ps.foldl (fun (l, h) q => ((lo l.1 q.1, lo l.2 q.2), (hi h.1 q.1, hi h.2 q.2)))
      (p, p)
    some (vsmul (Scalar.ofRat (1 / 2)) (vadd l h))

/-- The center of an object on the stage, in the field: the center of its box, when its
coordinates give the box (`boxPts?`). A turn or a scaling that names no center is about this
point, moved with the object. -/
def centerOf? (e : Elem K) : Option (K × K) := (boxPts? e).bind boxCenter?

end Pose

/-! ### The state of an object -/

/-- What the acts have done to the look of an object: its paints, its opacity and its drawn part. -/
structure ActedLook where
  /-- The paints so far (`Delta.paints`). -/
  paints : List (Role × Rat) := []
  /-- The opacity, as a factor of the object's own. -/
  opacity : Rat := 1
  /-- The drawn part of the outline. -/
  trim : Rat × Rat := (0, 1)
  deriving DecidableEq, Repr

/-- What the acts of an object have taken away so that nothing of it is drawn (an exit, a fade to
0), or have shrunk for an exit: what the object had before, each with the end of the clip that took
it. The next entrance gives it back (`Delta.entered`). -/
structure Gone (K : Type) where
  /-- The opacity before it went to 0. -/
  opacity : Option (Rat × Rat) := none
  /-- The drawn part of the outline before nothing of it was drawn. -/
  trim : Option ((Rat × Rat) × Rat) := none
  /-- True if a formula was unwritten. -/
  written : Option (Unit × Rat) := none
  /-- The pose without the scaling of an exit (`Act.shrink`). -/
  pose : Option (List (Move K) × Rat) := none

/-- What the acts have done to an object at a time. -/
structure Delta (K : Type) where
  /-- True if the object is on the stage. -/
  present : Bool := true
  /-- The element that replaces the object's own, after `become`, a finished morph, a motion or
  a custom clip. -/
  shape : Option (Elem K) := none
  /-- The target of a morph that runs, its progress, and how the shapes between are made. -/
  morph : Option (Elem K × Rat × Morphing) := none
  /-- The source of the formula after `matchTo` has ended. -/
  text : Option String := none
  /-- The number of changes of the text that have ended: the states of the parts of a text belong to
  the text of one such number (`PartTrack.era`). -/
  era : Nat := 0
  /-- The source that the formula changes to, the progress of the change, its keys and its
  turn. -/
  textTo : Option (String × Rat × List (String × String) × Turn) := none
  /-- The replacements that run and that the object leaves, by their keys: those of copies first, so
  that the object is still there for them when another replacement takes it. -/
  leaves : List String := []
  /-- The replacement that runs and by which the object enters: its key, its progress, and how the
  shapes between are made. -/
  enters : Option (String × Rat × Morphing) := none
  /-- The progress of the writing of a formula that is not written in full. -/
  written : Option Rat := none
  /-- The pose: the moves so far, the last first (`pushMove`). -/
  pose : List (Move K) := []
  /-- The named path and the fraction of its length at which the origin of the object is put,
  after the moves of the pose. -/
  place : Option (String × Rat) := none
  /-- The moves along paths, the last first: the path, the two fractions of its length, and the
  place that the object had before (`Act.offPath`). -/
  came : List (String × Rat × Rat × Option (String × Rat)) := []
  /-- What the last exits took away. -/
  gone : Gone K := {}
  /-- The opacity, as a factor of the object's own. -/
  opacity : Rat := 1
  /-- The drawn part of the outline, as two fractions of its length. -/
  trim : Rat × Rat := (0, 1)
  /-- The paints so far: each role with the fraction of the way to it. -/
  paints : List (Role × Rat) := []
  /-- The layer, when an act set it. -/
  layer : Option Layer := none
  /-- The opacity of the fill, while a `borderThenFill` or its reverse gives it apart from the drawn
  part of the outline. -/
  fill : Option Rat := none
  /-- The effects that run, each with its progress. -/
  effects : List (Effect × Rat) := []
  /-- While a morph or a matching morph runs, the look of the shape that it goes to, when that is
  not the look of the shape that it leaves (`Track.settled`). -/
  next : Option ActedLook := none

/-- The look of the object in the state. -/
def Delta.look (δ : Delta K) : ActedLook := ⟨δ.paints, δ.opacity, δ.trim⟩

/-- The state with another look. -/
def Delta.withLook (δ : Delta K) (l : ActedLook) : Delta K :=
  { δ with paints := l.paints, opacity := l.opacity, trim := l.trim }

/-- The look that a new shape starts from, when the shape before it has the look `l`: as it is
written. An object of which nothing is drawn does not come back by a change of its shape. -/
def ActedLook.renewed (l : ActedLook) : ActedLook :=
  { opacity := if l.opacity == 0 then 0 else 1
    trim := if l.trim.1 == l.trim.2 then l.trim else (0, 1) }

/-- True if something of the object is drawn: it is on the stage, not transparent, a part of its
outline is drawn, and its writing has started. -/
def Delta.visible (δ : Delta K) : Bool :=
  δ.present && δ.opacity != 0 && δ.trim.1 != δ.trim.2 && δ.written != some 0

/-- What is in `o`, when it was taken away by the time `t`; else `x`. -/
def Gone.back {α : Type} (t : Rat) (o : Option (α × Rat)) (x : α) : α :=
  match o with
  | some (y, u) => if u ≤ t then y else x
  | none => x

/-- The state at the start `t` of an entrance: the object is on the stage, and it has again what the
exits before `t` took away, whatever their kinds were. The entrance then goes from nothing to this
state. -/
def Delta.entered (t : Rat) (δ : Delta K) : Delta K :=
  let g := δ.gone
  { δ with
    present := true
    opacity := Gone.back t g.opacity δ.opacity
    trim := Gone.back t g.trim δ.trim
    written := if g.written.any (·.2 ≤ t) then none else δ.written
    pose := Gone.back t g.pose δ.pose
    gone :=
      { opacity := g.opacity.filter (t < ·.2), trim := g.trim.filter (t < ·.2)
        written := g.written.filter (t < ·.2), pose := g.pose.filter (t < ·.2) } }

/-- The state `δ` after the act `a`, whose clip ends at `stop`, from the state `was`, with what the
act has taken away (`Delta.gone`). -/
def Delta.noted (δ : Delta K) (a : Act K) (stop : Rat) (was : Delta K) : Delta K :=
  let g := was.gone
  -- `x` is what there was, `full` what there is when no act set it; what was gone already stays so
  let take {α : Type} (now before : Bool) (o : Option (α × Rat)) (x full : α) :
      Option (α × Rat) :=
    if !now then none else if before then o.or (some (full, stop)) else some (x, stop)
  { δ with
    gone :=
      { opacity := take (δ.opacity == 0) (was.opacity == 0) g.opacity was.opacity 1
        trim := take (δ.trim.1 == δ.trim.2) (was.trim.1 == was.trim.2) g.trim was.trim (0, 1)
        written := take (δ.written == some 0) (was.written == some 0) g.written () ()
        pose := match a with
          | .shrink .. => some ((g.pose.map (·.1)).getD was.pose, stop)
          | _ => δ.gone.pose } }

section Acts

variable [Scalar K]

/-- The center of an act on the object whose center on the stage is `c₀` and whose state is `δ`:
the center that the act gives, or `c₀` moved by the pose so far. When the field does not hold
the moved center, it is `c₀` (the origin for no `c₀`), and `Scene.problems` reports the act. -/
def Delta.center (δ : Delta K) (c₀ : Option (K × K)) (own : Option (K × K)) : K × K :=
  own.getD ((c₀.bind (poseImage? δ.pose)).getD (c₀.getD origin))

/-- The state with the move that `m` gives after its pose, and after the pose that the object has
again when an exit has shrunk it. -/
def Delta.move (δ : Delta K) (m : Delta K → Move K) : Delta K :=
  { δ with
    pose := pushMove (m δ) δ.pose
    gone.pose := δ.gone.pose.map fun (ps, t) => (pushMove (m { δ with pose := ps }) ps, t) }

/-- The state of an object after the act `a` at the progress `p`, from the state `δ`; `c₀` is
the center of the object on the stage. An entrance goes from nothing to what `δ` has, and an exit
from what `δ` has to nothing. The target of a replacement is changed by `Act.stepOther`. -/
def Act.step (c₀ : Option (K × K)) (a : Act K) (p : Rat) (δ : Delta K) : Delta K :=
  let ofRat : Rat → K := Scalar.ofRat
  match a with
  | .turn q c => δ.move fun δ => .turn (q * p) (δ.center c₀ c)
  | .slide v => δ.move fun _ => .shift (ofRat p * v.1, ofRat p * v.2)
  | .scale k c => δ.move fun δ => .scale (ofRat (1 + (k - 1) * p)) (δ.center c₀ c)
  | .apply a b c d =>
    δ.move fun _ => .matrix (ofRat (1 - p) + ofRat p * a) (ofRat p * b) (ofRat p * c)
      (ofRat (1 - p) + ofRat p * d)
  | .shrink k c => { δ with pose := pushMove (.scale (ofRat (1 + (k - 1) * p)) c) δ.pose }
  | .grow k c =>
    { δ with
      pose := pushMove (.scale (ofRat (k + (1 - k) * p)) c) ((δ.gone.pose.map (·.1)).getD δ.pose)
      gone.pose := none }
  | .along path lo hi back =>
    { δ with place := some (path, lo + (hi - lo) * p)
             came := if back then δ.came else (path, lo, hi, δ.place) :: δ.came }
  | .offPath path lo hi =>
    match δ.came with
    | (q, x, y, before) :: rest =>
      if q == path && x == lo && y == hi then { δ with place := before, came := rest } else δ
    | [] => δ
  | .fade to => { δ with opacity := δ.opacity + (to - δ.opacity) * p }
  | .fadeIn => { δ with present := true, opacity := δ.opacity * p }
  | .fadeOut => { δ with opacity := δ.opacity * (1 - p) }
  | .trim lo hi =>
    { δ with trim := (δ.trim.1 + (lo - δ.trim.1) * p, δ.trim.2 + (hi - δ.trim.2) * p) }
  | .create =>
    { δ with present := true, trim := (δ.trim.1, δ.trim.1 + (δ.trim.2 - δ.trim.1) * p) }
  | .uncreate => { δ with trim := (δ.trim.1, δ.trim.1 + (δ.trim.2 - δ.trim.1) * (1 - p)) }
  | .borderThenFill =>
    { δ with present := true
             trim := (δ.trim.1, δ.trim.1 + (δ.trim.2 - δ.trim.1) * min 1 (2 * p))
             fill := if p == 1 then none
               else some ((δ.trim.2 - δ.trim.1) * max 0 (2 * p - 1)) }
  | .fillThenBorder =>
    { δ with trim := (δ.trim.1, δ.trim.1 + (δ.trim.2 - δ.trim.1) * min 1 (2 * (1 - p)))
             fill := if p == 0 || p == 1 then none
               else some ((δ.trim.2 - δ.trim.1) * max 0 (1 - 2 * p)) }
  | .effect e => if p == 0 || p == 1 then δ else { δ with effects := δ.effects ++ [(e, p)] }
  | .write => { δ with present := true, written := if p == 1 then none else some p }
  | .unwrite => { δ with written := some (1 - p) }
  | .morph to how =>
    if p == 0 then δ
    else if p == 1 then { δ with shape := some to, morph := none, text := none, era := δ.era + 1 }
    else { δ with morph := some (to, p, how) }
  | .replace b how =>
    if p == 0 then δ
    else if p == 1 then
      if how.copy then δ else { δ with present := false, opacity := 0 }
    else { δ with leaves := if how.copy then b :: δ.leaves else δ.leaves ++ [b] }
  | .paint role => if p == 0 then δ else { δ with paints := δ.paints ++ [(role, p)] }
  | .setZ l => { δ with layer := some l }
  | .become e => { δ with shape := some e, morph := none, text := none, era := δ.era + 1 }
  | .appear => { δ with present := true }
  | .vanish => { δ with present := false }
  | .matchTo tex keys q =>
    if p == 0 then δ
    else if p == 1 then { δ with text := some tex, era := δ.era + 1, textTo := none }
    else { δ with textTo := some (tex, p, keys, q) }

end Acts

/-- The zoom at the progress `p` of a camera move from the zoom `a` to the zoom `b`, two positive
numbers: linear between the two, and past an end, where a rate goes too far, positive too. Where the
line would come down to 0, it is the height of the view that goes on at its speed. -/
def zoomBetween (a b p : Rat) : Rat :=
  if p < 0 && a < b then a / (1 - (b - a) / a * p)
  else if 1 < p && b < a then b / (1 + (a - b) / b * (p - 1))
  else a + (b - a) * p

/-- The frame after the camera act at the progress `p`. The height stays positive under every rate
(`zoomBetween`). The center of a camera that follows an object is given by the object (`cameraOf`),
so the frame is unchanged here. -/
def CameraAct.apply (a : CameraAct) (p : Rat) (f : Frame) : Frame :=
  match a with
  | .to c h =>
    let zoom := zoomBetween (1 / f.height) (1 / h) p
    { f with center := (f.center.1 + p * (c.1 - f.center.1), f.center.2 + p * (c.2 - f.center.2))
             height := if zoom = 0 then f.height else 1 / zoom }
  | .pan v => { f with center := (f.center.1 + p * v.1, f.center.2 + p * v.2) }
  | .zoom k =>
    let zoom := zoomBetween 1 k p
    if zoom = 0 then f else { f with height := f.height / zoom }
  | .follow _ => f

/-- The progress at the time `t` of a clip that starts at `start`, lasts `dur` seconds and has
the rate `rate`. A clip of no duration, and a clip that has ended, is at its final progress. -/
def progress (start dur : Rat) (rate : Rate) (t : Rat) : Rat :=
  if dur ≤ 0 then rate.final
  else if start + dur ≤ t then rate.final
  else rate.eval ((t - start) / dur)

/-! ### Cues and tracks -/

/-- The names of the objects that the cue changes. -/
def Cue.names (c : Cue K) : List String :=
  match c.clip with
  | .act n (.replace b _) _ _ => [n, b]
  | .act n _ _ _ | .motion n _ | .custom n _ _ => [n]
  | _ => []

/-- A cue that is an act on an object, as data that two cues are compared by. -/
structure ActCue (K : Type) where
  /-- The start, in seconds. -/
  start : Rat
  /-- The object. -/
  target : String
  /-- The act. -/
  act : Act K
  /-- The duration that the clip names. -/
  dur : Rat
  /-- The rate. -/
  rate : Rate
  deriving DecidableEq, Repr

/-- The cue of an act on an object. -/
def ActCue.cue (a : ActCue K) : Cue K := ⟨a.start, .act a.target a.act a.dur a.rate⟩

/-- The state of the object `n` after the act `a` of another object at the progress `p`, from the
state `δ`: the target of a replacement enters. -/
def Act.stepOther (n : String) (a : Act K) (p : Rat) (δ : Delta K) : Delta K :=
  match a with
  | .replace b how =>
    if b != n then δ
    else if p == 0 || p == 1 then { δ with present := true, opacity := δ.opacity * p }
    else { δ with present := true, enters := some (b, p, how) }
  | _ => δ

/-- The state of the object `n` after the cue at the time `t`, from the state `δ`; `ctr δ` is
the center of the object's shape in the state `δ`, before its pose. A cue that has not started,
and a cue of another object, changes nothing. An entrance, the target of a replacement, a motion and
a custom clip start from the whole object (`Delta.entered`). -/
def Cue.applyTo [Scalar K] (n : String) (ctr : Delta K → Option (K × K)) (t : Rat) (c : Cue K)
    (δ : Delta K) : Delta K :=
  if t < c.start then δ
  else match c.clip with
    | .act m a d r =>
      let p := progress c.start d r t
      if m == n then
        let δ := if a.enters then δ.entered c.start else δ
        (a.step (ctr δ) p δ).noted a c.stop δ
      else match a with
        | .replace b _ =>
          if b == n then
            let δ := δ.entered c.start
            (a.stepOther n p δ).noted a c.stop δ
          else δ
        | _ => δ
    | .custom m d f =>
      if m == n then
        { δ.entered c.start with
          text := none, era := δ.era + 1, shape := some (f (min (t - c.start) (max d 0))) }
      else δ
    | .motion m e =>
      if m == n then
        { δ.entered c.start with
          text := none, era := δ.era + 1
          shape := some (e.draw (min (t - c.start) (max e.dur 0))) }
      else δ
    | _ => δ

/-- The cue put into a list ordered by start, after the cues that do not start later. -/
def insertCue (c : Cue K) : List (Cue K) → List (Cue K)
  | [] => [c]
  | d :: ds => if c.start < d.start then c :: d :: ds else d :: insertCue c ds

/-- The cues in the order of their starts; cues of one start keep their order. -/
def sortCues (cs : List (Cue K)) : List (Cue K) := cs.foldl (fun acc c => insertCue c acc) []

/-- The track of an object: what the scene does to it, whatever the time is. -/
structure Track (K : Type) where
  /-- The id of the object. -/
  name : String
  /-- The center of the element of the stage of the object (`centerOf?`), computed once. -/
  center : Option (K × K) := none
  /-- For a dependent element, the center of the element at the tracked values; `none` for an
  element of the stage and for the object of a motion or a custom clip. -/
  centerAt : Option ((String → Rat) → Option (K × K)) := none
  /-- True if the object is on the stage at the start. -/
  present : Bool := true
  /-- The cues that change the object, in the order of their starts. -/
  cues : List (Cue K) := []

mutual

/-- The objects of the element (element number `i` of the scope at `w`): its named leaves and
its named scopes, each with its id. -/
def targetsOf (w : Where) (i : Nat) : Elem K → List (String × Elem K)
  | .leaf l => if validSegment l.name then [(w.idOf l.name i, .leaf l)] else []
  | .scope s body =>
    (if validSegment s.name then [(w.idOf s.name i, .scope s body)] else []) ++
      match w.depth with
      | 0 => []
      | _ + 1 => targetsList (w.enter s.name i) 0 body

/-- The objects of the elements, numbered from `i`. -/
def targetsList (w : Where) (i : Nat) : List (Elem K) → List (String × Elem K)
  | [] => []
  | e :: es => targetsOf w i e ++ targetsList w (i + 1) es

end

mutual

/-- The element with the id `id` inside the element (element number `i` of the scope at `w`), and
the scopes around it, the innermost first, each with its id (`""` for a scope without a name). -/
def placeOf (id : String) (w : Where) (i : Nat) :
    Elem K → Option (Elem K × List (String × Scope K))
  | .leaf l =>
    if validSegment l.name && w.idOf l.name i == id then some (.leaf l, []) else none
  | .scope s body =>
    if validSegment s.name && w.idOf s.name i == id then some (.scope s body, [])
    else match w.depth with
      | 0 => none
      | _ + 1 =>
        (placeOfList id (w.enter s.name i) 0 body).map fun (e, around) =>
          (e, around ++ [(if validSegment s.name then w.idOf s.name i else "", s)])

/-- The first element with the id `id` in the elements, numbered from `i` (`placeOf`). -/
def placeOfList (id : String) (w : Where) (i : Nat) :
    List (Elem K) → Option (Elem K × List (String × Scope K))
  | [] => none
  | e :: es =>
    match placeOf id w i e with
    | some r => some r
    | none => placeOfList id w (i + 1) es

end

/-- An object whose place in the world the scene reads. -/
structure Watch (K : Type) where
  /-- The track of the object. -/
  track : Track K
  /-- The element of the object at the tracked values. -/
  elem : (String → Rat) → Option (Elem K)
  /-- The scopes around the object at the tracked values, the innermost first: the track of each,
  and its transformation, with the full ids of the names in it. -/
  around : (String → Rat) → List (Track K × Xform K)
  /-- The number of the first scopes of `around` that are wrappers of the object: they move the
  whole element, its ends that are given by names too. -/
  wraps : (String → Rat) → Nat := fun _ => 0
  /-- The full id of a name that the element of the object uses, for the id of the named scope in
  which it uses it. -/
  refer : String → String → String := fun _ n => n
  /-- The ids of the elements that the coordinates of the object, of what replaces it and of the
  scopes around it name. -/
  refs : List String := []

/-- The coordinate with `f` applied to each name. -/
def renameCoord (f : String → String) : Coord K → Coord K
  | .pt p => .pt p
  | .anchor n a => .anchor (f n) a
  | .border n c => .border (f n) (renameCoord f c)
  | .shift c v => .shift (renameCoord f c) v
  | .nudge c d => .nudge (renameCoord f c) d
  | .between a b t => .between (renameCoord f a) (renameCoord f b) t
  | .corner a b => .corner (renameCoord f a) (renameCoord f b)
  | .polar c r t => .polar (renameCoord f c) r t
  | .foot p a b => .foot (renameCoord f p) (renameCoord f a) (renameCoord f b)
  | .lineMeet a b c d =>
    .lineMeet (renameCoord f a) (renameCoord f b) (renameCoord f c) (renameCoord f d)
  | .meet p q k => .meet (f p) (f q) k
  | .along p t => .along (f p) t

/-- The steps with `f` applied to each name. -/
def renameSteps (f : String → String) (ss : List (Xform.Step K)) : List (Xform.Step K) :=
  ss.map fun
    | .origin c => .origin (renameCoord f c)
    | s => s

/-- The id of the named scope around the element with the id `id` (`""` at the top). -/
def scopeOf (id : String) : String := ".".intercalate (segmentsOf id).dropLast

/-- The element of `ids` that the name `n` stands for in the scope with the id `scope`: the name
under the innermost scope around that declares it, as in the picture core; `n` when no element has
the name. `fuel` bounds the depth of the scopes. -/
def referIn (ids : List String) : Nat → String → String → String
  | 0, _, n => n
  | fuel + 1, scope, n =>
    if scope.isEmpty then n
    else if ids.contains (scope ++ "." ++ n) then scope ++ "." ++ n
    else referIn ids fuel (scopeOf scope) n

/-- The list without the names that come again. -/
def dedupNames : List String → List String → List String
  | [], acc => acc.reverse
  | x :: xs, acc => dedupNames xs (if acc.contains x then acc else x :: acc)

/-- The id of the node and the name of the part, for the id `id` of a part of the text of a node
(`node.part`): the longest node that `known` has (`Picture.partSplits`). -/
def splitPart (known : String → Bool) (id : String) : Option (String × String) :=
  (partSplits id).find? fun p => known p.1

/-! ### The texts of a node -/

/-- The text and the style of a node, with the changes around it that a modifier made. -/
def nodeText? : Elem K → Option (String × StyleDelta)
  | .leaf (.node _ _ t _ st ..) => some (t, st)
  | .scope { wrapper := true, style, .. } [e] =>
    (nodeText? e).map fun (t, st) => (t, st.over style)
  | _ => none

/-- True if the cue can move its object, or give it another center. -/
def Cue.moves (c : Cue K) : Bool :=
  match c.clip with
  | .act _ a _ _ => a.channel == .pose || a.channel == .place || a.channel == .shape
  | .motion .. | .custom .. => true
  | _ => false

/-- True if the cue is an entrance of an object that a cue of `all` shrinks for an exit: the object
is then at its size again at the start of the cue. -/
def Cue.regrows (all : List (Cue K)) (c : Cue K) : Bool :=
  let shrunk (n : String) : Bool := all.any fun q => match q.clip with
    | .act m (.shrink ..) _ _ => m == n
    | _ => false
  match c.clip with
  | .act _ (.replace b _) _ _ => shrunk b
  | .act n a _ _ => a.enters && shrunk n
  | _ => false

/-- True if the cue can move its object, or give it another center, in a scene with the cues
`all`. -/
def Cue.stirs (all : List (Cue K)) (c : Cue K) : Bool := c.moves || c.regrows all

/-- The names of `start`, and the names of all that decides their places: the elements that they
name, the scopes around them, and the paths on which a clip puts them, `fuel` steps far. -/
def reach (sorted : List (Cue K)) (watches : List (Watch K)) (v : String → Rat) :
    Nat → List String → List String
  | 0, names => names
  | fuel + 1, names =>
    let next := dedupNames (names ++ names.flatMap fun n =>
      let own := match watches.find? (·.track.name == n) with
        | some w => w.refs ++ (w.around v).filterMap fun (tr, _) =>
            if tr.name.isEmpty then none else some tr.name
        | none => []
      own ++ sorted.filterMap fun c =>
        match c.clip with
        | .act m (.along p ..) _ _ => if m == n then some p else none
        | _ => none) []
    if next.length == names.length then names else reach sorted watches v fuel next

/-- The cues of `sorted` that can move a point of the object of the watch `w`: the moves of all that
decides its place (`reach`), and the changes of the tracked values when a dependent element is among
it. `start` gives the tracked values at the start. -/
def stirring (sorted : List (Cue K)) (watches : List (Watch K)) (start : String → Rat)
    (w : Watch K) : List (Cue K) :=
  let all := reach sorted watches start (watches.length + 1) [w.track.name]
  let depends := watches.any fun w => w.track.centerAt.isSome && all.contains w.track.name
  sorted.filter fun c =>
    (c.stirs sorted && c.names.any (all.contains ·)) ||
      match c.clip with
      | .set .. => depends
      | _ => false

/-- A clip that gives an object another text for good: a matching morph, a morph, `become`, a
motion or a custom clip. -/
structure TextChange where
  /-- The start of the clip. -/
  start : Rat
  /-- The time from which on the object has the new text. -/
  stop : Rat
  /-- The number of the cue in the list of cues. -/
  index : Nat
  /-- The new text: `some none` when the object has no text then, and `none` when a motion or a
  custom clip draws the object, whose text is not looked for. -/
  text : Option (Option String)

/-- The changes of the text of the object `n` by the cues, in order. A clip whose rate comes back to
the start changes nothing for good. -/
def textChanges (cs : List (Cue K)) (n : String) : List TextChange :=
  cs.zipIdx.filterMap fun (c, index) =>
    let change (stop : Rat) (text : Option (Option String)) : Option TextChange :=
      some { start := c.start, stop, index, text }
    match c.clip with
    | .act m a _ r =>
      if m == n && r.final == 1 then
        match a with
        | .matchTo tex _ _ => change c.stop (some (some ("$" ++ tex ++ "$")))
        | .morph e _ | .become e => change c.stop (some ((nodeText? e).map (·.1)))
        | _ => none
      else none
    | .motion m _ | .custom m _ _ => if m == n then change c.start none else none
    | _ => none

/-- The number of the changes that come before the cue `c`, which has the number `index` in the same
list of cues: those that have ended when it starts. An act on a part of a text is on the text of
this number. -/
def eraOf (changes : List TextChange) (c : Cue K) (index : Nat) : Nat :=
  (changes.filter fun ch => ch.stop ≤ c.start && (ch.start < c.start || ch.index < index)).length

/-- True if the object `n` is on the stage before its cues `cues`, in the order of their starts:
among those that start first, none is one by which it enters, or an exit comes before that one in
the play. The order of clips that start together does not matter otherwise. -/
def presentBefore (n : String) (cues : List (Cue K)) : Bool :=
  let first := cues.takeWhile fun c => some c.start == cues.head?.map (·.start)
  let decides : Cue K → Option Bool := fun c => match c.clip with
    | .act m a _ _ =>
      if m != n || a.enters then some false else if a.exits then some true else none
    | .motion .. | .custom .. => some false
    | _ => none
  (first.findSome? decides).getD true

/-- What the scene does to a part of a text of a node, while the node has that text. The text of the
number `era` is the one after so many changes (`textChanges`). -/
structure PartTrack (K : Type) where
  /-- The id of the node. -/
  node : String
  /-- The name of the part in the text. -/
  part : String
  /-- The number of the text. -/
  era : Nat
  /-- The time from which on the node has the text. -/
  since : Rat
  /-- The track, under the id of the part, with the cues that start while the node has the text. -/
  track : Track K

/-- A scene made ready for its pictures: everything that does not depend on the time. -/
structure Prepared (K : Type) where
  /-- The duration of the play. -/
  dur : Rat
  /-- The track of each object that a cue names, in the order of the first cue. The parts of texts
  are in `parts`. -/
  tracks : List (Track K)
  /-- The tracked values: the name, the value at the start, and the cues that change it. -/
  values : List (String × Rat × List (Cue K))
  /-- The cues of the scene's camera, in order. -/
  camera : List (Cue K)
  /-- The insets: the name, the frame at the start, and the cues of its camera, in order. -/
  insets : List (String × Frame × List (Cue K)) := []
  /-- The objects whose places the scene reads: those that a camera follows or that have a trail,
  the paths on which a clip puts an object, and the elements that the coordinates of these name.
  Empty for a scene without such a camera and without a trail. -/
  watches : List (Watch K) := []
  /-- The trails: each with the cues that can move its point, in order, and the number of the
  element of the stage before which it is drawn. -/
  trails : List (Trail K × List (Cue K) × Nat) := []
  /-- The objects of motions and of custom clips that the stage does not have: each is an
  element of its own after the stage, empty until its clip starts. -/
  extras : List String
  /-- The parts of texts of nodes that a cue names (a name that no element has and that is under
  the id of an element), for each text of the node. -/
  parts : List (PartTrack K)
  /-- The beginning of the names of the coordinates in a trail: no name of the scene is this with a
  number after it. -/
  helper : String := "p"

end Scene

namespace Scene

open Picture Vec

section Times

variable {K : Type} (s : Scene K)

/-- The play as one clip. -/
def clip : Clip K := .seq s.play

/-- The duration of the play, in seconds. -/
def dur : Rat := s.clip.dur

/-- The length of one cycle of the scene: the play, and the crossfade of its seam. -/
def cycle : Rat :=
  match s.loop with
  | some (.crossfade d) => s.dur + max d 0
  | _ => s.dur

/-- The cues of the scene, in the order of the play. -/
def cues : List (Cue K) := s.clip.cues 0

/-- The start and the end of each clip of the play. -/
def spans : List (Rat × Rat) := Clip.spansSeq 0 s.play

/-- The pause points: the name, the time and the caption of each, in order. -/
def pauses : List (String × Rat × String) :=
  s.cues.filterMap fun c =>
    match c.clip with
    | .pause n caption => some (n, c.start, caption)
    | _ => none

/-- The time `t` brought into the scene: at least 0 and at most its duration. -/
def clampTime (t : Rat) : Rat := max 0 (min t s.dur)

/-- The time `x` put into the increasing list of times, once. -/
def insertTime (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertTime x ys

/-- The times `xs` brought into `[0, d]` and put into the list `[0, d]`, in increasing order,
each once. -/
def boundariesOf (d : Rat) (xs : List Rat) : List Rat :=
  xs.foldl (fun acc x => insertTime (max 0 (min x d)) acc) (insertTime d [0])

/-- The boundaries of the scene: 0, its duration, and the start and the end of every cue, in
increasing order, each once. Between two neighbors no clip starts and none ends. The duration
is computed once. -/
def boundaries : List Rat := boundariesOf s.dur (s.cues.flatMap fun q => [q.start, q.stop])

/-- The spans between the neighbors of an increasing list of times. -/
def spansOf : List Rat → List (Rat × Rat)
  | a :: b :: rest => (a, b) :: spansOf (b :: rest)
  | _ => []

/-- The segments of the scene: the spans between its boundaries. -/
def segments : List (Rat × Rat) := spansOf s.boundaries

/-- The number of the frames of a baked output at `fps` frames per second. A scene with a loop has a
frame `i` for each time `i / fps` before the end of the cycle, and at least one. A scene without a
loop has one more, whose time is the end of the play or less than a frame after it, so that a file
that plays once stops on the last picture. A scene of no duration has one frame. -/
def frameCount (fps : Nat := s.fps) : Nat :=
  let n := (s.cycle * (max fps 1 : Nat)).ceil.toNat
  if s.loop.isSome then max 1 n else n + 1

/-- The times of the frames of a baked output at `fps` frames per second: `i / fps` for each frame
`i` (`Scene.frameCount`). `Scene.at` gives the last picture at a time after the end of the play, so
the last frame of a scene without a loop is that picture. -/
def frameTimes (fps : Nat := s.fps) : List Rat :=
  (List.range (s.frameCount fps)).map fun i : Nat => (i : Rat) / (max fps 1 : Nat)

end Times

section Denotation

variable {K : Type} [Scalar K] (s : Scene K)

/-- The picture of the scene before any act: the stage and the dependent elements at the tracked
values `v`, with the frame `f` as the view. Lengths on the page scale with the view, so that
strokes scale with the zoom of the camera. -/
def basePicture (v : String → Rat) (f : Frame) : Picture K :=
  let ((x₀, y₀), (x₁, y₁)) := f.box
  { elems := s.stage ++ s.derived.map (· v)
    styles := s.styles
    shapes := s.shapes
    pics := s.pics
    width := s.width
    view := some ((Scalar.ofRat x₀, Scalar.ofRat y₀), (Scalar.ofRat x₁, Scalar.ofRat y₁))
    scaleLengths := true
    moment := true
    title := s.title
    description := s.description }

/-- The objects of the scene, each with its element at the start: the named elements of its
stage and of its dependent elements, and its trails and its insets (as empty scopes). -/
def targets : List (String × Elem K) :=
  let v (x : String) : Rat := (s.trackers.lookup x).getD 0
  targetsList {} 0 (s.stage ++ s.derived.map (· v)) ++
    s.trails.map (fun tr => (tr.name, .scope { name := tr.name } [])) ++
    s.insets.map fun i => (i.name, .scope { name := i.name } [])

/-- The scene made ready for the cues `cues`, which are those of its play or some of them: the cues
in the order of their starts, by object, by tracked value and for the camera. An object whose first
cue in the play is an entrance, the target of a replacement, and the object of a motion or of a
custom clip are not on the stage at the start (`presentBefore`). -/
def prepareFor (cues : List (Cue K)) : Prepared K :=
  let sorted := sortCues cues
  let play := sortCues s.cues
  let startsOn (n : String) : Bool := presentBefore n (play.filter fun c => c.names.contains n)
  let targets := s.targets
  let onStage := targetsList {} 0 s.stage
  let partOf (n : String) : Option (String × String) :=
    if (targets.lookup n).isSome then none
    else splitPart (fun m => (targets.lookup m).isSome) n
  let names := dedupNames (play.flatMap Cue.names) []
  let track (n : String) : Track K :=
    let cues := sorted.filter fun c => c.names.contains n
    let present := startsOn n
    let (center, centerAt) : Option (K × K) × Option ((String → Rat) → Option (K × K)) :=
      match onStage.lookup n with
      | some e => (centerOf? e, none)
      | none => (none, some fun v =>
          ((targetsList {} 0 (s.stage ++ s.derived.map (· v))).lookup n).bind centerOf?)
    { name := n, center, centerAt, present, cues }
  let start (x : String) : Rat := (s.trackers.lookup x).getD 0
  let ids := targets.map (·.1)
  let refer := referIn ids maxDepth
  let watch (n : String) : Watch K :=
    let read (r : Option (Elem K × List (String × Scope K))) :=
      let scopes := (r.map (·.2)).getD []
      (r.map (·.1),
        scopes.zipIdx.map fun ((m, sc), i) =>
          let outside := ((scopes.drop (i + 1)).find? fun q => !q.1.isEmpty).elim "" (·.1)
          ((if m.isEmpty then { name := m } else track m : Track K),
            (⟨renameSteps (refer outside) sc.xform.steps⟩ : Xform K)),
        (scopes.takeWhile (·.2.wrapper)).length)
    let tr := track n
    let shapes : List (Elem K) := tr.cues.filterMap fun c =>
      match c.clip with
      | .act _ (.become e) _ _ | .act _ (.morph e _) _ _ => some e
      | _ => none
    let refs (q : Option (Elem K) × List (Track K × Xform K) × Nat) : List String :=
      let used := usedNamesList (scopeOf n) (q.1.toList ++ shapes)
      dedupNames (used.map (fun (m, k) => refer m k) ++
        q.2.1.flatMap fun (_, x) => usedNames.stepNames x.steps) []
    match placeOfList n {} 0 s.stage with
    | some r =>
      let q := read (some r)
      { track := tr, elem := fun _ => q.1, around := fun _ => q.2.1, wraps := fun _ => q.2.2
        refer, refs := refs q }
    | none =>
      let find (v : String → Rat) := read (placeOfList n {} 0 (s.derived.map (· v)))
      { track := tr, elem := fun v => (find v).1, around := fun v => (find v).2.1
        wraps := fun v => (find v).2.2, refer, refs := refs (find start) }
  let followed := sorted.filterMap fun c =>
    match c.clip with
    | .camera _ (.follow n) _ _ => some n
    | _ => none
  let paths := sorted.filterMap fun c =>
    match c.clip with
    | .act _ (.along p ..) _ _ => some p
    | _ => none
  let read := followed ++ s.trails.map (·.of)
  -- the elements that the coordinates of the watched objects name, and those of these
  let rec named : Nat → List String → List (Watch K) → List (Watch K)
    | 0, _, ws => ws
    | fuel + 1, new, ws =>
      if new.isEmpty then ws
      else
        let more := new.map watch
        let ws := ws ++ more
        named fuel ((dedupNames (more.flatMap (·.refs)) []).filter fun n =>
          ids.contains n && !ws.any (·.track.name == n)) ws
  let watches := if read.isEmpty then [] else named ids.length (dedupNames (read ++ paths) []) []
  let base := s.stage ++ s.derived.map (· start)
  let trails := s.trails.map fun tr =>
    let index := (base.zipIdx.find? fun (e, i) =>
      (targetsOf {} i e).any (·.1 == tr.of)).map (·.2)
    (tr, ((watches.find? (·.track.name == tr.of)).map fun w =>
      stirring sorted watches start w).getD [], index.getD base.length)
  let partTracks (n node part : String) : List (PartTrack K) :=
    let changes := textChanges sorted node
    (List.range (changes.length + 1)).filterMap fun era =>
      let cues := (sorted.zipIdx.filter fun (c, i) =>
        c.names.contains n && eraOf changes c i == era).map (·.1)
      if cues.isEmpty then none
      else some
        { node, part, era
          since := match era with
            | 0 => 0
            | k + 1 => (changes[k]?.map (·.stop)).getD 0
          -- the pose of a part of a text is about the center of the part; a text that takes the
          -- place of another one is there as it is written
          track := { name := n, center := some origin, cues,
                     present := era != 0 || startsOn n } }
  { dur := s.dur
    tracks := (names.filter fun n => (partOf n).isNone).map track
    values := s.trackers.map fun (x, v) =>
      (x, v, sorted.filter fun c =>
        match c.clip with
        | .set y .. => y == x
        | _ => false)
    camera := sorted.filter fun c =>
      match c.clip with
      | .camera v .. => v == ""
      | _ => false
    insets := s.insets.map fun i =>
      (i.name, i.source, sorted.filter fun c =>
        match c.clip with
        | .camera v .. => v == i.name
        | _ => false)
    watches, trails
    extras := dedupNames (play.filterMap fun c =>
      match c.clip with
      | .motion n _ | .custom n _ _ => if (targets.lookup n).isSome then none else some n
      | _ => none) []
    parts := names.flatMap fun n =>
      match partOf n with
      | some (node, part) => partTracks n node part
      | none => []
    helper :=
      let segments := if s.trails.isEmpty then [] else ids.flatMap segmentsOf
      freshName "p" (fun pre => segments.any (numbered pre)) segments.length }

/-- The scene made ready: its cues in the order of their starts, by object, by tracked value and
for the camera. -/
def prepare : Prepared K := s.prepareFor s.cues

/-- The pause points in order, each with the scene made ready for its picture: without the clips
that come after the pause in the play and start at its time. `prep` is `s.prepare`, which is taken
when there is no such clip. -/
def pausePrepared (prep : Prepared K) : List ((String × Rat × String) × Prepared K) :=
  let cues := s.cues.zipIdx
  cues.filterMap fun (c, i) =>
    match c.clip with
    | .pause n caption =>
      let after : Cue K × Nat → Bool := fun (q, j) =>
        i < j && q.start == c.start && match q.clip with
          | .pause .. => false
          | _ => true
      some ((n, c.start, caption),
        if cues.any after then s.prepareFor ((cues.filter (!after ·)).map (·.1)) else prep)
    | _ => none

end Denotation

/-- A camera at a time: its frame, and what the frame does not say when the camera has followed an
object. The center of the view is `frame.center`, plus `offset` when there is one. -/
structure Camera (K : Type) where
  /-- The frame. Its center is the rational value of the center of the view (`Near.rat`). -/
  frame : Frame := {}
  /-- What the center of the view has more than `frame.center`, in the field, when it is not
  zero. -/
  offset : Option (K × K) := none
  /-- True if the center is only near the center of the object that the camera followed, which the
  field does not hold. -/
  near : Bool := false
  deriving DecidableEq, Repr

/-- The state of a part of a text of a node at a time. -/
structure PartState (K : Type) where
  /-- The id of the part. -/
  id : String
  /-- The id of the node. -/
  node : String
  /-- The name of the part in the text. -/
  part : String
  /-- The number of the text (`PartTrack.era`): the state is that of a part of the node when the
  node has this text (`Delta.era`). -/
  era : Nat
  /-- What was done to the part. -/
  delta : Delta K

/-- The state of a scene at a time. -/
structure State (K : Type) where
  /-- The objects that a clip names, each with what was done to it. -/
  objs : List (String × Delta K) := []
  /-- The tracked values. -/
  values : List (String × Rat) := []
  /-- The camera. -/
  camera : Camera K := {}
  /-- The objects that are elements of their own after the stage (`Prepared.extras`). -/
  extras : List String := []
  /-- The parts of texts of nodes that a cue names, for each text (`Prepared.parts`). -/
  parts : List (PartState K) := []
  /-- The cameras of the insets, by name. -/
  insets : List (String × Camera K) := []
  /-- The trails: each with its name and the number of the element before which it is drawn. -/
  trails : List (Nat × String × Elem K) := []

/-- The frame of the camera of the state. -/
def State.frame {K : Type} (st : State K) : Frame := st.camera.frame

section Apply

variable {K : Type} [Scalar K]

/-- The center of the object of the track in the state `δ`, at the tracked values `v`, before its
pose: the center of the element that replaced it, or of its own element at those values
(`centerOf?`). -/
def Track.ctr (tr : Track K) (v : String → Rat) (δ : Delta K) : Option (K × K) :=
  match δ.shape, tr.centerAt with
  | some e, _ => centerOf? e
  | none, some f => f v
  | none, none => tr.center

/-- What the cues `cs` make of the state `δ` of the object of the track at the time `t`. -/
def Track.after (tr : Track K) (v : String → Rat) (t : Rat) (cs : List (Cue K)) (δ : Delta K) :
    Delta K :=
  cs.foldl (fun δ c => c.applyTo tr.name (tr.ctr v) t δ) δ

/-- The progress of the cue at the time `t`, when it is a morph or a matching morph of the object
`n` that has started. -/
def Cue.reshapes? (c : Cue K) (n : String) (t : Rat) : Option Rat :=
  if t < c.start then none
  else match c.clip with
    | .act m (.morph ..) d r | .act m (.matchTo ..) d r =>
      if m == n then some (progress c.start d r t) else none
    | _ => none

/-- The look of the new shape that the cue `c`, number `index` of the track, gives: that of the cues
which have not ended when `c` starts, on the shape as it is written. The cues that have ended by
then are acts on the shape before. An act of the same start that comes after `c` in the play, or
that takes time, is on both shapes. -/
def Track.newLook (tr : Track K) (v : String → Rat) (t : Rat) (c : Cue K) (index : Nat) :
    ActedLook :=
  let ended : Cue K × Nat → Bool := fun (d, i) =>
    d.stop ≤ c.start && (d.start < c.start || i < index)
  let δ := tr.after v t ((tr.cues.zipIdx.filter ended).map (·.1)) { present := tr.present }
  -- the next entrance shows the new shape as it is written
  let δ : Delta K :=
    { δ.withLook δ.look.renewed with
      gone.opacity := δ.gone.opacity.map fun (_, t) => (1, t)
      gone.trim := δ.gone.trim.map fun (_, t) => ((0, 1), t) }
  (tr.after v t ((tr.cues.zipIdx.filter (!ended ·)).map (·.1)) δ).look

/-- The state `δ` with the look that the morphs of the object leave: after a morph the object has
the new shape as it is written, and what acts did to the look of the shape before is gone. While a
morph runs, the shape that it leaves keeps its look, so that the object starts as it stood, and the
new shape has its own (`Delta.next`). -/
def Track.settled (tr : Track K) (v : String → Rat) (t : Rat) (δ : Delta K) : Delta K :=
  let changes := tr.cues.zipIdx.filterMap fun (c, i) => (c.reshapes? tr.name t).map (c, i, ·)
  let last (ok : Rat → Bool) : Option ActedLook :=
    (changes.filter (ok ·.2.2)).getLast?.map fun (c, i, _) => tr.newLook v t c i
  let δ := match last (· == 1) with
    | some l => δ.withLook l
    | none => δ
  { δ with next := (last fun p => p != 0 && p != 1).filter (· != δ.look) }

/-- The state of the object of the track at the time `t`, at the tracked values `v` of that
time. -/
def Track.at (tr : Track K) (v : String → Rat) (t : Rat) : Delta K :=
  tr.settled v t (tr.after v t tr.cues { present := tr.present })

/-- The value at the time `t` of a tracked value that starts at `v` and that the cues `cs`
change, in order: each goes from the present value to its target. -/
def valueOf (v : Rat) (cs : List (Cue K)) (t : Rat) : Rat :=
  cs.foldl (fun cur c =>
    if t < c.start then cur
    else match c.clip with
      | .set _ to d r => cur + (to - cur) * progress c.start d r t
      | _ => cur) v

/-- The frame at the time `t` of a camera that starts at `f` and that the cues `cs` move. -/
def frameOf (f : Frame) (cs : List (Cue K)) (t : Rat) : Frame :=
  cs.foldl (fun f c =>
    if t < c.start then f
    else match c.clip with
      | .camera _ a d r => a.apply (progress c.start d r t) f
      | _ => f) f

/-- The camera after an act that does not follow an object, at the progress `p`: a move to a frame
leaves the offset of the center behind as the center goes there. -/
def Camera.act (a : CameraAct) (p : Rat) (c : Camera K) : Camera K :=
  let c' := { c with frame := a.apply p c.frame }
  match a with
  | .to .. =>
    if p == 1 then { c' with offset := none, near := false }
    else { c' with offset := c.offset.map (vsmul (Scalar.ofRat (1 - p))) }
  | _ => c'

/-- The center of the view of the camera, in the field. -/
def Camera.center (c : Camera K) : K × K :=
  let r : K × K := (Scalar.ofRat c.frame.center.1, Scalar.ofRat c.frame.center.2)
  match c.offset with
  | none => r
  | some d => vadd r d

/-- The camera with the center of its view at the point `x`. -/
def Camera.look (x : Spot K) (c : Camera K) : Camera K :=
  let r := Near.ratPoint x.point
  let d := vsub x.point (Scalar.ofRat r.1, Scalar.ofRat r.2)
  { frame := { c.frame with center := r }
    offset := if Scalar.isZero d.1 && Scalar.isZero d.2 then none else some d
    near := x.near }

/-- The camera at the time `t`, from the camera `f`, after the cues `cs`, in order. `seek n u` is
the center of the object `n` at the time `u`: a camera that follows `n` has it as its center at
every time of the clip, and after the clip the one of its end. An object without a center leaves
the camera as it is (`Scene.problems` reports it). -/
def cameraOf (seek : String → Rat → Option (Spot K)) (f : Camera K) (cs : List (Cue K)) (t : Rat) :
    Camera K :=
  cs.foldl (fun f c =>
    if t < c.start then f
    else match c.clip with
      | .camera _ (.follow n) _ _ =>
        match seek n (min t c.stop) with
        | some x => f.look x
        | none => f
      | .camera _ a d r => f.act a (progress c.start d r t)
      | _ => f) f

/-- The region that the camera shows, as two corners in the field. -/
def Camera.view (c : Camera K) : (K × K) × (K × K) :=
  let ((x₀, y₀), (x₁, y₁)) := c.frame.box
  let lo : K × K := (Scalar.ofRat x₀, Scalar.ofRat y₀)
  let hi : K × K := (Scalar.ofRat x₁, Scalar.ofRat y₁)
  match c.offset with
  | none => (lo, hi)
  | some d => (vadd lo d, vadd hi d)

/-- The element inside its wrappers, with the steps of the wrappers. -/
def unwrap : Elem K → Elem K × List (Xform.Step K)
  | .scope s [e] =>
    if s.wrapper then let (e, ss) := unwrap e; (e, ss ++ s.xform.steps) else (.scope s [e], [])
  | e => (e, [])

/-- The element with the opacity `o` as a factor of its own: of a leaf in its style, of a scope
as one whole. A raster image has no style, and is in a scope of the opacity. -/
def fadeElem (o : Rat) (e : Elem K) : Elem K :=
  e.onElement fun
    | .leaf (.raster n lo hi image) =>
      .scope { opacity := some o, wrapper := true } [.leaf (.raster n lo hi image)]
    | .leaf l =>
      .leaf (Elem.mapStyle.go (fun st => { st with opacity := some (o * st.opacity.getD 1) }) l)
    | .scope sc body => .scope { sc with opacity := some (o * sc.opacity.getD 1) } body

/-- The node with the text `tex`, in mathematics mode, and without styles of parts: they are those
of the text before. -/
def withText (tex : String) (e : Elem K) : Elem K :=
  e.onElement fun
    | .leaf (.node n pos _ a st ls _) => .leaf (.node n pos ("$" ++ tex ++ "$") a st ls)
    | e => e

/-- The style with the paints applied to its line, its flat fill and its text. What the style does
not set is what the object shows from the style `around` of the scopes around it; the ink of a
line and of a text that neither sets is the ink of the theme. -/
def paintStyle (paints : List (Role × Rat)) (st : StyleDelta) (around : StyleDelta := {}) :
    StyleDelta :=
  let mix (i : Ink) : Ink :=
    paints.foldl (fun i (r, p) => if p == 1 then .role r else .mix i (.role r) p) i
  { st with
    stroke := some (mix ((st.stroke.or around.stroke).getD .ink))
    fill := (st.fill.or around.fill).map fun
      | .flat i solid => .flat (mix i) solid
      | f => f
    textInk := some (mix ((st.textInk.or around.textInk).getD .ink))
    general := true }

/-- The reason that the picture core lists for the elements inside a morph. -/
def morphWhy : String := "the shapes between the two ends of a morph"

/-- The reason that the picture core lists for a formula that is being written. -/
def writeWhy : String := "the strokes of a formula that is being written"

/-- The element between `a` and `b` at the fraction `p` of a morph, declared an illustration: the
renderer draws the shapes between the two outlines, as `how` says. `key` names the change, and
`name` is the name of a scope for the names inside `b`. -/
def morphElem (key name : String) (a b : Elem K) (p : Rat) (how : Morphing) : Elem K :=
  .scope { illustration := some morphWhy }
    [.scope { change := some (.leave key) } [a],
      .scope { name, change := some (.enter key p how) } [b]]

/-- The last part of an id: the name of the element in its scope. -/
def lastSegment (id : String) : String := ((partSplits id).head?.map (·.2)).getD id

/-- The element under the pose `pose` (its moves, the last first), with its origin then put at
the place `place` on a named path. The moves are the steps of one transformation of the element,
and the place is the last step: so the moves of an object that is on a path are in the
object's own coordinates, about its origin on the path. -/
def applyPose (pose : List (Move K)) (place : Option (String × Rat)) (e : Elem K) : Elem K :=
  match place with
  | none => if pose.isEmpty then e else e.xform (poseXform pose)
  | some (path, t) => e.xform ⟨(poseXform pose).steps ++ [.origin (.along path t)]⟩

/-- The element with the paints of the state, in scopes that give it the style `around`. -/
def Delta.painted (δ : Delta K) (e : Elem K) (around : StyleDelta := {}) : Elem K :=
  if δ.paints.isEmpty then e else e.mapStyle (paintStyle δ.paints · around)

/-- The element with the drawn part of its outline as the state has it; its fill has the
opacity of the drawn fraction, or the one that the state gives. -/
def Delta.trimmed (δ : Delta K) (e : Elem K) : Elem K :=
  if δ.trim == (0, 1) && δ.fill.isNone then e
  else e.mapStyle fun st =>
    { st with trim := some δ.trim
              fillOpacity := some (δ.fill.getD (δ.trim.2 - δ.trim.1) * st.fillOpacity.getD 1)
              general := true }

/-- The element on the layer of the state; a raster image, which has no style, in a scope on it. -/
def Delta.layered (δ : Delta K) (e : Elem K) : Elem K :=
  match δ.layer with
  | some l => match (unwrap e).1 with
    | .leaf (.raster ..) => .scope { style := { layer := some l }, wrapper := true } [e]
    | _ => e.mapStyle fun st => { st with layer := some l }
  | none => e

/-- The element at the opacity of the state. -/
def Delta.faded (δ : Delta K) (e : Elem K) : Elem K :=
  if δ.opacity == 1 then e else fadeElem δ.opacity e

/-- The element with the shape that replaced the object `id` and the text that it has, with no
change that runs: what the names of an object that is not drawn give. -/
def Delta.shaped (id : String) (δ : Delta K) (e : Elem K) : Elem K :=
  let e := match δ.shape with
    | some sh => sh.named (lastSegment id)
    | none => e
  match δ.text with
  | some tex => withText tex e
  | none => e

/-! ### Parts of texts -/

/-- The style that a part of a text has from the state `δ` of the part: its paints over the ink
`ink` of the text, and its opacity as a factor of the opacity `o` of the text. -/
def Delta.partStyle (δ : Delta K) (ink : Ink) (o : Rat) : StyleDelta :=
  { textInk := if δ.paints.isEmpty then none
      else (paintStyle δ.paints { textInk := some ink }).textInk
    textOpacity :=
      let q := if δ.present then δ.opacity else 0
      if q == 1 then none else some (q * o) }

/-- The change of a part of a text beyond its style, from its state: its pose about its center,
and the fraction of it that is written. -/
def Delta.partChange? (δ : Delta K) : Option (PartChange K) :=
  let written := δ.written.or (if δ.trim == (0, 1) then none else some (δ.trim.2 - δ.trim.1))
  if δ.pose.isEmpty && written.isNone then none else some { pose := poseXform δ.pose, written }

/-- The node with the states `ps` of the parts of its text, each under the name of the part. `around`
is the style that the node has from the scopes around it. The renderer reports a part that the text
does not have. -/
def withParts (ps : List (String × Delta K)) (around : StyleDelta) (e : Elem K) : Elem K :=
  if ps.isEmpty then e
  else match nodeText? e with
    | none => e
    | some (_, st) =>
      let ink := (st.textInk.or around.textInk).getD .ink
      let styles := (ps.map fun (n, δ) => (n, δ.partStyle ink (st.textOpacity.getD 1))).filter
        fun (_, d) => d.textInk.isSome || d.textOpacity.isSome
      let changes := ps.filterMap fun (n, δ) => δ.partChange?.map (n, ·)
      let e := if styles.isEmpty then e
        else e.onElement fun
          | .leaf (.node n c t a st ls own) => .leaf (.node n c t a st ls (own ++ styles))
          | e => e
      if changes.isEmpty then e
      else .scope { change := some (.parts changes), wrapper := true } [e]

/-! ### The element of an object -/

/-- What an object has beside its own state: the states of the parts of its text, the style that
it has from the scopes around it, and the end of the names that a change needs. -/
structure Beside (K : Type) where
  /-- The parts of the text that the object has, each by its name in the text. -/
  parts : List (String × Delta K) := []
  /-- The style that the scopes around the object give it, as they are painted. -/
  around : StyleDelta := {}
  /-- What is put after the name of an object for the names inside its new shape, while both shapes
  are drawn: no object of the picture has a name that ends so (`freshEnd`). -/
  fresh : String := "'"

/-- The element with the paints, the drawn part and the layer of the state, in scopes that give it
the style `around`. -/
def Delta.dressed (δ : Delta K) (e : Elem K) (around : StyleDelta := {}) : Elem K :=
  δ.layered (δ.trimmed (δ.painted e around))

/-- True if a change runs whose two shapes have two looks: each then has its own opacity. -/
def Delta.twoLooks (δ : Delta K) : Bool :=
  δ.next.isSome && (δ.morph.isSome || δ.textTo.isSome)

/-- The new shape `e` of a change that runs, with its look, in scopes that give it the style
`around`. -/
def Delta.arriving (δ : Delta K) (e : Elem K) (around : StyleDelta := {}) : Elem K :=
  match δ.next with
  | some l => let δ := δ.withLook l; δ.faded (δ.dressed e around)
  | none => δ.dressed e around

/-- The element of the object `id` with its shape, its text and its parts, and with the change of
its shape or of its text that runs. The shape that the object leaves has the paints, the
opacity and the drawn part of the state and the states of its parts, and the new one has its own
(`Delta.next`): the change blends the one into the other. The layer is that of both, and so are the
waves. -/
def Delta.reshape (id : String) (δ : Delta K) (by_ : Beside K) (e : Elem K) : Elem K :=
  let own := δ.shaped id e
  let wave := withWaves δ.effects
  let a := withParts by_.parts by_.around (δ.dressed (wave own) by_.around)
  let a := if δ.twoLooks then δ.faded a else a
  let name := lastSegment id ++ by_.fresh
  let e := match δ.textTo with
    | some (tex, p, keys, q) =>
      morphElem (id ++ " text") name a (δ.arriving (wave ((withText tex own).named "")) by_.around) p
        { kind := .formula keys, turn := q }
    | none =>
      match δ.morph with
      | some (to, p, how) =>
        morphElem (id ++ " shape") name a (δ.arriving (wave (to.named "")) by_.around) p how
      | none => a
  match δ.written with
  | some p => .scope { change := some (.write p), wrapper := true } [e]
  | none => e

/-- The element inside the replacements that run: the object leaves some, and enters by one. The
key of a replacement is the object that enters, which only one replacement at a time has. -/
def Delta.replaced (δ : Delta K) (e : Elem K) : Elem K :=
  let e := match δ.enters with
    | some (key, p, how) => .scope { change := some (.enter key p how), wrapper := true } [e]
    | none => e
  δ.leaves.foldl (fun e key => .scope { change := some (.leave key), wrapper := true } [e]) e

/-- The element `e` of the object with the id `id`, as the acts have left it: its shape, its
paints, its drawn part, its layer and its opacity, then its pose and its place, and the
replacements that run. An object of which nothing is drawn keeps its shape, its pose and its place
at opacity 0: the names that it gives stay where they are, so an element drawn from them does not
jump when the object exits. The paints start from the style that the scopes around the object give
it (`Beside.around`). What the effects draw comes after the element, in a scope of its own
(`withEffects`); a wave changes the shape. -/
def Delta.apply (id : String) (δ : Delta K) (e : Elem K) (by_ : Beside K := {}) : Elem K :=
  withEffects (lastSegment id) δ.effects (applyPose δ.pose δ.place)
    (withWaves δ.effects (δ.shaped id e)) <|
  if !δ.visible then applyPose δ.pose δ.place (fadeElem 0 (δ.shaped id e))
  else
    let e := δ.reshape id by_ e
    δ.replaced (applyPose δ.pose δ.place (if δ.twoLooks then e else δ.faded e))

mutual

/-- The element (element number `i` of the scope at `w`) with each named element inside it, and
itself, changed by the function that `look` gives for its id. `around` is the style that the
scopes around the element give it, as they are painted (`paints` gives the paints of an id): the
function takes it. -/
def Elem.applyAt (look : String → Option (StyleDelta → Elem K → Elem K))
    (paints : String → List (Role × Rat)) (w : Where) (around : StyleDelta) (i : Nat) :
    Elem K → Elem K
  | .leaf l =>
    if validSegment l.name then
      match look (w.idOf l.name i) with
      | some f => f around (.leaf l)
      | none => .leaf l
    else .leaf l
  | .scope sc body =>
    let ps := if validSegment sc.name then paints (w.idOf sc.name i) else []
    let own := if ps.isEmpty then sc.style else paintStyle ps sc.style around
    let inner : Elem K := match w.depth with
      | 0 => .scope sc body
      | _ + 1 =>
        .scope sc (Elem.applyListAt look paints (w.enter sc.name i) (own.over around) 0 body)
    if validSegment sc.name then
      match look (w.idOf sc.name i) with
      | some f => f around inner
      | none => inner
    else inner

/-- The elements, numbered from `i`, each changed (`Elem.applyAt`). -/
def Elem.applyListAt (look : String → Option (StyleDelta → Elem K → Elem K))
    (paints : String → List (Role × Rat)) (w : Where) (around : StyleDelta) (i : Nat) :
    List (Elem K) → List (Elem K)
  | [] => []
  | e :: es =>
    Elem.applyAt look paints w around i e :: Elem.applyListAt look paints w around (i + 1) es

end

/-- The tracked values of the prepared scene at the time `t`, as a function (0 for a name that is
not tracked). -/
def Prepared.valueFn (p : Prepared K) (t : Rat) : String → Rat :=
  let values := p.values.map fun (x, v, cs) => (x, valueOf v cs t)
  fun x => (values.lookup x).getD 0

/-! ### The place of an object in the world -/

/-- The step of the place of the state, when the object is on a path. -/
def Delta.placeSteps (δ : Delta K) : List (Xform.Step K) :=
  match δ.place with
  | some (path, f) => [.origin (.along path f)]
  | none => []

/-- The steps of the pose and of the place of the state, as `applyPose` has them. -/
def Delta.moveSteps (δ : Delta K) : List (Xform.Step K) :=
  (poseXform δ.pose).steps ++ δ.placeSteps

/-- The steps that carry a point of the coordinates of the object of the watch to the world, at the
tracked values `v` and the time `t`: its moves, then for each scope around it the transformation
and the moves of the scope. -/
def Watch.steps (w : Watch K) (v : String → Rat) (t : Rat) : List (Xform.Step K) :=
  (w.track.at v t).moveSteps ++
    (w.around v).flatMap fun (tr, x) => x.steps ++ (tr.at v t).moveSteps

/-- The element of the object of the watch at the tracked values `v` and the time `t`: the one that
replaced it, or its own. -/
def Watch.elemAt (w : Watch K) (v : String → Rat) (t : Rat) : Option (Elem K) :=
  (w.track.at v t).shape.or (w.elem v)

/-- The steps of the scopes that the author made around the object of the watch, without those of
its wrappers and, for an object that is not a scope, without its own moves: a place that the object
takes from a name is not in the coordinates of these scopes, and the other steps move it with the
object, as in the picture core (`Ctx.named`). -/
def Watch.outer (w : Watch K) (v : String → Rat) (t : Rat) : List (Xform.Step K) :=
  match (w.elemAt v t).map fun e => (unwrap e).1 with
  | some (.scope ..) => w.steps v t
  | _ => ((w.around v).drop (w.wraps v)).flatMap fun (tr, x) => x.steps ++ (tr.at v t).moveSteps

/-- True if the steps take circles to circles: each is a turn, a translation, a reflection, a
placing or a scaling by one factor (up to a sign), or a matrix of these. -/
def keepsCircles (ss : List (Xform.Step K)) : Bool :=
  ss.all fun
    | .scale sx sy => Scalar.isZero (sx - sy) || Scalar.isZero (sx + sy)
    | .matrix a b c d => (Scalar.isZero (a - d) && Scalar.isZero (b + c)) ||
      (Scalar.isZero (a + d) && Scalar.isZero (b - c))
    | _ => true

/-- True if the steps turn the plane over. -/
def turnsOver (ss : List (Xform.Step K)) : Bool :=
  ss.foldl (fun over s => over != match s with
    | .scale sx sy => Scalar.pos sx != Scalar.pos sy
    | .reflect .. => true
    | .matrix a b c d => !Scalar.pos (a * d - b * c)
    | _ => false) false

/-- The segment with its arcs the other way round. -/
def otherWay {C : Type} : Seg C → Seg C
  | .arc o c ccw => .arc o c (!ccw)
  | .arcBy o s => .arcBy o (-s)
  | .circle o c ccw => .circle o c (!ccw)
  | .bend c by_ => .bend c (-by_)
  | s => s

mutual

/-- The place in the world of the coordinate `c` at the tracked values `v` and the time `t`: the
steps `full` carry the coordinates of `c` to the world, and `outer` are those of them that do not
move a place that a name gives (`Watch.outer`). The names of `c` are full ids. A place that the
field holds is exact; one that needs a direction, a square root or a length that the field does not
hold is a rational point near it. `none` for a coordinate that depends on the outline or on the size
of a node, and for a name of an element without a place. References are followed `fuel` deep. -/
def Prepared.place (p : Prepared K) (v : String → Rat) (t : Rat) :
    Nat → List (Xform.Step K) → List (Xform.Step K) → Coord K → Option (Spot K)
  | 0, _, _, _ => none
  | fuel + 1, full, outer, c =>
    (p.inside v t fuel full outer c).bind
      (Near.carryBy (fun rest c => p.place v t fuel rest rest c) full)

/-- The place of the coordinate `c` in the coordinates in which it is given (`Prepared.place`). -/
def Prepared.inside (p : Prepared K) (v : String → Rat) (t : Rat) :
    Nat → List (Xform.Step K) → List (Xform.Step K) → Coord K → Option (Spot K)
  | 0, _, _, _ => none
  | fuel + 1, full, outer, c =>
    let sub := p.inside v t fuel full outer
    let world := p.place v t fuel full outer
    let back (ss : List (Xform.Step K)) :=
      Near.uncarryBy (fun rest c => p.place v t fuel rest rest c) ss
    match c with
    | .pt q => some ⟨q, false⟩
    | .anchor n a => (p.anchorAt v t fuel n (some a)).bind (back outer)
    | .border n _ => (p.anchorAt v t fuel n none).bind (back outer)
    | .shift c d => (sub c).map fun x => { x with point := vadd x.point d }
    | .nudge c d => if d == (0, 0) then sub c else none
    | .between a b r =>
      match sub a, sub b with
      | some x, some y => some ⟨vlerp x.point y.point r, x.near || y.near⟩
      | _, _ => none
    | .corner a b =>
      -- the axes are those of the page
      match world a, world b with
      | some x, some y => back full ⟨(x.point.1, y.point.2), x.near || y.near⟩
      | _, _ => none
    | .polar c r q => (sub c).map fun x =>
      let y := Near.rotate q origin (r, zero)
      ⟨vadd x.point y.point, x.near || y.near⟩
    | .foot q a b =>
      match world q, world a, world b with
      | some x, some a, some b =>
        (Geo.foot? x.point a.point b.point).bind fun f => back full ⟨f, x.near || a.near || b.near⟩
      | _, _, _ => none
    | .lineMeet a b c d =>
      match sub a, sub b, sub c, sub d with
      | some a, some b, some c, some d =>
        (Geo.lineMeet? a.point b.point c.point d.point).map
          (⟨·, a.near || b.near || c.near || d.near⟩)
      | _, _, _, _ => none
    | .meet a b k => (p.meetAt v t fuel a b k).bind (back outer)
    | .along path r => (p.alongAt v t fuel path r).bind (back outer)

/-- The place in the world of the anchor `a` of the watched object `n` (any anchor of a named
coordinate; of a node, the one by which it is placed; `none` for the end of a line at its
border). -/
def Prepared.anchorAt (p : Prepared K) (v : String → Rat) (t : Rat) :
    Nat → String → Option Anchor → Option (Spot K)
  | 0, _, _ => none
  | fuel + 1, n, a =>
    (p.watches.find? (·.track.name == n)).bind fun w => (w.elemAt v t).bind fun e =>
      let (e, ss) := unwrap e
      let place (c : Coord K) := p.place v t fuel (ss ++ w.steps v t) (w.outer v t)
        (renameCoord (w.refer (scopeOf n)) c)
      match e with
      | .leaf (.coord _ c) => place c
      | .leaf (.node _ pos _ b ..) => if a == some b then place pos else none
      | _ => none

/-- The path of the watched object `n` in its own coordinates, and the steps that carry it to the
world; of an object with the outline of another one, that one's. -/
def Prepared.outlineAt (p : Prepared K) (v : String → Rat) (t : Rat) :
    Nat → String → Option (Picture.Path (Spot K) × List (Xform.Step K))
  | 0, _ => none
  | fuel + 1, n =>
    (p.watches.find? (·.track.name == n)).bind fun w => (w.elemAt v t).bind fun e =>
      let (e, ss) := unwrap e
      let full := ss ++ w.steps v t
      let outer := w.outer v t
      match e with
      | .leaf (.path _ (.ofName m) ..) => p.outlineAt v t fuel (w.refer (scopeOf n) m)
      | .leaf (.path _ o ..) =>
        (o.traverse fun c =>
          p.inside v t fuel full outer (renameCoord (w.refer (scopeOf n)) c)).map (·, full)
      | _ => none

/-- The place in the world at the fraction `r` of the length of the watched path `path`. -/
def Prepared.alongAt (p : Prepared K) (v : String → Rat) (t : Rat) :
    Nat → String → Rat → Option (Spot K)
  | 0, _, _ => none
  | fuel + 1, path, r =>
    (p.outlineAt v t fuel path).bind fun (o, ss) =>
      let carry := Near.carryBy (fun rest c => p.place v t fuel rest rest c) ss
      let near := o.coords.any (·.near)
      let o := o.map (·.point)
      match if ss.all keepsRatios then o.pointAt? r else none with
      | some y => carry ⟨y, near⟩
      | none =>
        match o with
        | .segs q _ =>
          let image (y : K × K) : K × K := ((carry ⟨y, true⟩).map (·.point)).getD y
          (Near.pointAt (Near.pieces q origin origin) image r).map (⟨·, true⟩)
        | _ => none

/-- The meeting point number `k` in the world of the watched paths `a` and `b`, in the order of `a`.
-/
def Prepared.meetAt (p : Prepared K) (v : String → Rat) (t : Rat) :
    Nat → String → String → Nat → Option (Spot K)
  | 0, _, _, _ => none
  | fuel + 1, a, b, k =>
    match p.outlineAt v t fuel a, p.outlineAt v t fuel b with
    | some (x, sx), some (y, sy) =>
      let carry (ss : List (Xform.Step K)) :=
        Near.carryBy (fun rest c => p.place v t fuel rest rest c) ss
      -- the path in the world, when it is straight or its arcs stay arcs
      let world (o : Picture.Path (Spot K)) (ss : List (Xform.Step K)) :
          Option (Picture.Path (Spot K)) :=
        match o with
        | .segs q r =>
          if q.any Seg.curved && !keepsCircles ss then none
          else (Picture.Path.segs (if turnsOver ss then q.map otherWay else q) r).traverse
            (carry ss)
        | _ => none
      let num (q : Spot K) : Near.Num × Near.Num :=
        (Scalar.ofRat (Near.rat q.point.1), Scalar.ofRat (Near.rat q.point.2))
      let ofNum (q : Near.Num × Near.Num) : K × K := (Scalar.ofRat q.1.val, Scalar.ofRat q.2.val)
      let algebra : Option (List (Spot K)) :=
        match world x sx, world y sy with
        | some x, some y =>
          let held := if x.coords.any (·.near) || y.coords.any (·.near) then none
            else (x.map (·.point)).meets? (y.map (·.point))
          match held with
          | some ps => some (ps.map (⟨·, false⟩))
          | none => ((x.map num).meets? (y.map num)).map fun ps => ps.map fun q => ⟨ofNum q, true⟩
        | _, _ => none
      match algebra with
      | some ps => ps[k]?
      | none =>
        let arcs (o : Picture.Path (Spot K)) (ss : List (Xform.Step K)) : Near.Arcs :=
          match o with
          | .segs q _ => Near.arcsOf (q.map (·.map (·.point))) fun y =>
              ((carry ss ⟨y, true⟩).map (·.point)).getD origin
          | _ => []
        (Near.meets (arcs x sx) (arcs y sy))[k]?.map fun q =>
          ⟨(Scalar.ofRat q.1, Scalar.ofRat q.2), true⟩
    | _, _ => none

end

/-- The depth to which the references of a coordinate are followed. -/
def Prepared.depth : Nat := 48

/-- The point `x` carried by the steps, at the tracked values `v` and the time `t`
(`Near.carryBy`). -/
def Prepared.carry (p : Prepared K) (v : String → Rat) (t : Rat) :
    List (Xform.Step K) → Spot K → Option (Spot K) :=
  Near.carryBy fun rest c => p.place v t Prepared.depth rest rest c

mutual

/-- Points whose box has the center of the box of the element, in the coordinates around it: the
places of the coordinates of a node placed by its center, of a named coordinate, and of a path of
straight lines, and two corners of the square around a circle, also inside scopes. The steps `full`
carry the coordinates around the element to the world (`Prepared.place`), and `scope` is the id of
the named scope around it. -/
def Prepared.boxSpots (p : Prepared K) (w : Watch K) (v : String → Rat) (t : Rat)
    (full outer : List (Xform.Step K)) (scope : String) : Elem K → Option (List (Spot K))
  | .leaf l =>
    let spot (c : Coord K) : Option (Spot K) :=
      p.inside v t Prepared.depth full outer (renameCoord (w.refer scope) c)
    match l with
    | .node _ pos _ a .. => if a == .center then (spot pos).map ([·]) else none
    | .coord _ c => (spot c).map ([·])
    | .path _ (.segs [.circle o c _] _) .. =>
      match spot o, spot c with
      | some o, some c =>
        let d := vsub c.point o.point
        let q := vnormSq d
        let (r, near) : K × Bool :=
          if Scalar.isZero d.1 then (d.2, false)
          else if Scalar.isZero d.2 then (d.1, false)
          else match Scalar.sqrt? q with
            | some r => (r, false)
            | none => (Scalar.ofRat (Near.sqrt (Near.rat q)), true)
        some [⟨vsub o.point (r, r), o.near || c.near || near⟩,
          ⟨vadd o.point (r, r), o.near || c.near || near⟩]
      | _, _ => none
    | .path _ (.segs ss _) .. =>
      if ss.any Seg.curved then none else Impl.traverseList spot (ss.flatMap Seg.coords)
    | _ => none
  | .scope s body =>
    let inner := s.xform.steps ++ full
    (p.boxSpotsList w v t inner (if s.wrapper then outer else inner)
        (if validSegment s.name then joinId scope s.name else scope) body).bind
      (Impl.traverseList (p.carry v t s.xform.steps))

/-- The points of the elements together (`Prepared.boxSpots`). -/
def Prepared.boxSpotsList (p : Prepared K) (w : Watch K) (v : String → Rat) (t : Rat)
    (full outer : List (Xform.Step K)) (scope : String) : List (Elem K) → Option (List (Spot K))
  | [] => some []
  | e :: es =>
    match p.boxSpots w v t full outer scope e, p.boxSpotsList w v t full outer scope es with
    | some x, some xs => some (x ++ xs)
    | _, _ => none

end

/-- The center that the coordinates of the object of the watch hold by themselves (`Track.ctr`).
`none` also for an object with a corner of two points, which is by the axes of the page, when a step
that carries the object to the world does not keep these axes. -/
def Watch.ctr (w : Watch K) (v : String → Rat) (t : Rat) : Option (K × K) :=
  let keepsAxes : Xform.Step K → Bool
    | .shift _ | .scale .. | .origin _ => true
    | _ => false
  if (w.elemAt v t).any cornered && !(w.steps v t).all keepsAxes then none
  else w.track.ctr v (w.track.at v t)

/-- The center of the object of the watch `w` in its own coordinates, at the tracked values `v` and
the time `t`: the one that its coordinates hold (`Track.ctr`), or the center of the box of the
places of its coordinates (`Prepared.boxSpots`). A circle alone has its center, whatever its radius
is. -/
def Prepared.middle (p : Prepared K) (w : Watch K) (v : String → Rat) (t : Rat) : Option (Spot K) :=
  match w.ctr v t with
  | some x => some ⟨x, false⟩
  | none =>
    (w.elemAt v t).bind fun e =>
      let (full, outer) := (w.steps v t, w.outer v t)
      match e with
      | .leaf (.path _ (.segs [.circle o _ _] _) ..) =>
        p.inside v t Prepared.depth full outer (renameCoord (w.refer (scopeOf w.track.name)) o)
      | e => (p.boxSpots w v t full outer (scopeOf w.track.name) e).bind fun xs =>
        (boxCenter? (xs.map (·.point))).map fun x => ⟨x, xs.any (·.near)⟩

/-- The place in the world, at the time `t`, of the point `point` of the object of the watch `w`
(`none`: its center). -/
def Prepared.spotAt (p : Prepared K) (w : Watch K) (point : Option (K × K)) (t : Rat) :
    Option (Spot K) :=
  let v := p.valueFn t
  let x : Option (Spot K) := match point with
    | some x => some ⟨x, false⟩
    | none => p.middle w v t
  x.bind (p.carry v t (w.steps v t))

/-- The center in the world, at the time `t`, of the watched object `n`. -/
def Prepared.centerAt (p : Prepared K) (n : String) (t : Rat) : Option (Spot K) :=
  (p.watches.find? (·.track.name == n)).bind fun w => p.spotAt w none t

/-! ### Trails -/

/-- The reason that the picture core lists for a trail with sampled parts. -/
def trailWhy : String := "a trail drawn through places at sample times"

/-- The track with the cues that start before the time `t` only. -/
def Track.before (tr : Track K) (t : Rat) : Track K :=
  { tr with cues := tr.cues.filter (·.start < t) }

/-- The watch with the cues that start before the time `t` only. -/
def Watch.before (w : Watch K) (t : Rat) : Watch K :=
  { w with track := w.track.before t
           around := fun v => (w.around v).map fun (tr, x) => (tr.before t, x) }

/-- The prepared scene with the cues that start before the time `t` only. At `t` it gives the
places that the clips before `t` leave: a clip without a duration at `t` is not in them. -/
def Prepared.before (p : Prepared K) (t : Rat) : Prepared K :=
  { p with
    values := p.values.map fun (x, v, cs) => (x, v, cs.filter (·.start < t))
    watches := p.watches.map (·.before t) }

/-- The last time up to `t` at which one of the cues runs or ends (0 for none): from then to `t`
nothing moves. -/
def movedUntil (cs : List (Cue K)) (t : Rat) : Rat :=
  cs.foldl (fun m c => if t < c.start then m else max m (min t c.stop)) 0

/-- True if the progress of the rate goes one way in the piece at the fraction `x` of its time: the
coefficients of the piece do not decrease. -/
def Rate.oneWay (r : Rate) (x : Rat) : Bool :=
  match r.knots.find? fun k => x < k.time with
  | none => true
  | some k =>
    let ys := match k.piece with
      | .poly ys => 0 :: ys ++ [1]
      | .spline _ y₁ _ y₂ => [0, y₁, y₂, 1]
    (ys.zip ys.tail).all fun (a, b) => a ≤ b

/-- What a point does between two times between which one clip at most moves it and no knot of its
rate lies. -/
inductive Stretch (K : Type) where
  /-- It stays. -/
  | still
  /-- It goes along a straight segment. -/
  | line
  /-- It goes along the arc about the center through the turn. -/
  | arc (center : K × K) (sweep : Turn)
  /-- It goes along the named path, shifted by the vector, between two fractions of its length. -/
  | part (path : String) (shift : K × K) (lo hi : Rat)
  /-- It goes in another way. -/
  | sampled
  deriving DecidableEq, Repr

/-- True if the step takes an arc to an arc of the same turn. -/
def keepsArcs : Xform.Step K → Bool
  | .shift _ | .rotate .. => true
  | .scale sx sy => Scalar.isZero (sx - sy) && Scalar.pos sx
  | _ => false

/-- True if nothing moves the path `path` in the scene, so that it is where it was at every time:
nothing moves the path, an element that its coordinates name, or a scope around one of these
(`reach`), and none of them depends on a tracked value. -/
def Prepared.fixed (p : Prepared K) (path : String) : Bool :=
  let cues := p.tracks.flatMap (·.cues)
  let quiet (tr : Track K) : Bool := tr.cues.all (!·.stirs cues)
  p.watches.any (·.track.name == path) &&
    (reach cues p.watches (fun _ => 0) (p.watches.length + 1) [path]).all fun n =>
      match p.watches.find? (·.track.name == n) with
      | none => ((p.tracks.find? (·.name == n)).map quiet).getD true
      | some q => q.track.centerAt.isNone && quiet q.track &&
          (q.around fun _ => 0).all fun (tr, _) => quiet tr

/-- The parts of the watched path `path` that are its subpaths, each with the fractions of the
length of the path at its start and at its end, and whether the field holds these: the place at a
fraction of the length goes through the subpaths in order. -/
def Prepared.legs (p : Prepared K) (v : String → Rat) (t : Rat) (path : String) :
    List (List (Seg (K × K)) × Rat × Rat) × Bool :=
  match p.outlineAt v t Prepared.depth path with
  | none => ([], false)
  | some (o, ss) =>
    let near := o.coords.any (·.near)
    let o := o.map (·.point)
    let held : Option (List Rat) :=
      if near || !ss.all keepsRatios then none
      else o.lengths?.bind fun ls =>
        let total := ls.foldl (fun x l => x + l.straight) (zero : K)
        if Scalar.isZero total then none
        else Impl.traverseList (fun l =>
          let q := Near.rat (l.straight / total)
          if l.arcs.isEmpty && keq (Scalar.ofRat q) (l.straight / total) then some q else none) ls
    let image (y : K × K) : K × K := ((p.carry v t ss ⟨y, true⟩).map (·.point)).getD y
    let shares : List Rat := held.getD <|
      let ls := o.subpaths.map fun q => (Near.pieces q origin origin).foldl (fun acc q =>
        acc + ((q.measure image).getLast?.getD 0)) 0
      let total := ls.foldl (· + ·) 0
      ls.map fun l => if total = 0 then 0 else l / total
    let ends := shares.foldl (fun (acc : List (Rat × Rat) × Rat) l =>
      (acc.1 ++ [(acc.2, acc.2 + l)], acc.2 + l)) ([], 0)
    ((o.subpaths.zip ends.1), held.isSome)

/-- The number of the subpath on which the object of the watch is, when a clip has put it on a path.
-/
def Prepared.legAt (p : Prepared K) (w : Watch K) (v : String → Rat) (t : Rat) : Nat :=
  match (w.track.at v t).place with
  | none => 0
  | some (path, f) =>
    let subpaths := match p.outlineAt v t Prepared.depth path with
      | some (o, _) => o.subpaths.length
      | none => 0
    if subpaths ≤ 1 then 0 else ((p.legs v t path).1.takeWhile fun l => l.2.2 < f).length

/-- What the point `point` of the object of the watch `w` does from the time `a` to the time `b`,
between which the cues of `cues` neither start nor end. A clip that moves the point alone, after
every move that has ended, traces a segment, an arc or a part of a path: the scopes around the
object keep a segment straight, and keep an arc when they turn, shift and scale it. A point whose
place depends on other elements, and a point that is on a path inside a scope that moves, is
sampled. -/
def Prepared.stretch (p : Prepared K) (w : Watch K) (point : Option (K × K)) (cues : List (Cue K))
    (a b : Rat) : Stretch K :=
  let all := p.tracks.flatMap (·.cues)
  -- an entrance that brings an object back in its size does it at its start
  match cues.filter fun c => c.start < b && a < c.stop && !c.regrows all with
  | [] => .still
  | [c] =>
    match c.clip with
    | .act n act d r =>
      let v := p.valueFn a
      let levels := (w.track, ({} : Xform K)) :: w.around v
      match levels.dropWhile fun l => l.1.name != n with
      | [] => .sampled
      | (tr, _) :: above =>
        let last := ((tr.cues.filter fun q => q.moves && q.start < b).getLast?.map fun q =>
          decide (a < q.stop)).getD false
        let own := n == w.track.name
        let δ := tr.at v a
        let up := above.flatMap fun (tr, x) => x.steps ++ (tr.at v a).moveSteps
        let (lo, hi) := (progress c.start d r a, progress c.start d r b)
        let onPath := (levels.takeWhile fun l => l.1.name != n).any fun l =>
          (l.1.at v a).place.isSome
        let m := (a + b) / 2
        let free := (point.or (w.ctr v a)).isSome && (point.or (w.ctr (p.valueFn m) m)).isSome
        if !last || !r.oneWay ((a - c.start) / d) || onPath || !free then .sampled
        else match act with
          | .slide _ | .apply .. | .scale _ (some _) | .shrink .. | .grow .. => .line
          | .scale _ none => if own && point.isNone then .still else .line
          | .turn q center =>
            if own && point.isNone && center.isNone then .still
            else if !up.all keepsArcs then .sampled
            else
              match p.carry v a (δ.placeSteps ++ up) ⟨δ.center (tr.ctr v δ) center, false⟩ with
              | some ⟨o, false⟩ => .arc o (q * (hi - lo))
              | _ => .sampled
          | .along path x y _ =>
            match (point.or (tr.ctr v δ)).bind fun m =>
                p.carry v a (poseXform δ.pose).steps ⟨m, false⟩ with
            | some ⟨m, false⟩ =>
              if own && up.isEmpty && p.fixed path then
                .part path m (x + (y - x) * lo) (x + (y - x) * hi)
              else .sampled
            | _ => .sampled
          | _ => .sampled
    | _ => .sampled
  | _ => .sampled

/-- A trail that is being made. -/
structure Tracing (K : Type) where
  /-- The segments since the last part of a named path, the last first. -/
  segs : List (Seg (Coord K)) := []
  /-- The named coordinates of the places that the field does not hold, the last first. -/
  coords : List (Elem K) := []
  /-- The paths before these segments, the last first. -/
  paths : List (Elem K) := []
  /-- True if the pen is where the point is. -/
  down : Bool := false
  /-- True if a part is sampled, or a place is only near the place of the point. -/
  loose : Bool := false

/-- The path of the segments of a trail that is being made, if it has any. -/
def Tracing.lines {K : Type} (s : Tracing K) : List (Elem K) :=
  if s.segs.isEmpty then [] else [.leaf (.path "" (.segs s.segs.reverse))]

/-- The place of the point `point` of the object of the watch `w` at the time `t`, as a coordinate
of a trail, for `p` with the cues to read at `t`. A place that the field holds is a point. Another
one is a named coordinate under the moves of the object, so that the picture core places it as it
places the object; where this needs the place of another element that moves, or a path under a scope
that moves, it is a rational point near it. `pre` begins the name. -/
def Prepared.trailPoint (p : Prepared K) (w : Watch K) (point : Option (K × K)) (pre : String)
    (t : Rat) (s : Tracing K) : Coord K × Tracing K :=
  let v := p.valueFn t
  let δ := w.track.at v t
  match p.spotAt w point t with
  | none => (.pt origin, { s with loose := true })
  | some ⟨x, false⟩ => (.pt x, s)
  | some ⟨x, true⟩ =>
    let around := (w.around v).map fun (tr, x) => (tr.at v t, x)
    let places := (δ :: around.map (·.1)).filterMap (·.place)
    let plain := around.all fun (δ, x) => x.steps.isEmpty && δ.pose.isEmpty
    let origins := around.any fun (_, x) => x.steps.any fun
      | .origin _ => true
      | _ => false
    let held := (point.or (w.ctr v t)).isSome && !origins &&
      (places.isEmpty || (plain && places.all fun (path, _) => p.fixed path))
    if held then
      let name := s!"{pre}{s.coords.length}"
      let e : Elem K := applyPose δ.pose δ.place
        (.leaf (.coord name (.pt ((point.or (w.ctr v t)).getD origin))))
      let e := around.foldl (fun e (δ, x) => applyPose δ.pose δ.place (e.xform x)) e
      (.anchor name .center, { s with coords := e :: s.coords })
    else (.pt x, { s with loose := true })

/-- True if a clip of `cues` that starts at the time `t` puts the point `point` of the object of the
watch `w` at another place than the one it has just before `t`: a move along a path, or an entrance
that brings the object back in its size. -/
def Prepared.jumpsAt (p : Prepared K) (w : Watch K) (point : Option (K × K)) (cues : List (Cue K))
    (t : Rat) : Bool :=
  (cues.any fun c => c.start == t && match c.clip with
    | .act _ (.along ..) _ _ => true
    | .act _ a _ _ => a.enters
    | _ => false) &&
  match (p.before t).spotAt (w.before t) point t, p.spotAt w point t with
  | some x, some y =>
    if x.near || y.near then
      decide (1 / 10 ^ 12 < Near.dist (Near.ratPoint x.point) (Near.ratPoint y.point))
    else !(keq x.point.1 y.point.1 && keq x.point.2 y.point.2)
  | _, _ => false

/-- The trail of the point `point` of the object of the watch `w` from the time `a` to the time
`b`, with `samples` places a second where it is sampled: the elements, and whether a part is
sampled. `pre` begins the names of its coordinates. -/
def Prepared.trace (p : Prepared K) (w : Watch K) (point : Option (K × K)) (cues : List (Cue K))
    (samples : Nat) (pre : String) (a b : Rat) : List (Elem K) × Bool :=
  let cues := cues.filter fun c => c.start ≤ b && a ≤ c.stop
  let knots (c : Cue K) : List Rat :=
    match c.clip with
    | .act _ _ d r | .set _ _ d r => r.knots.map fun k => c.start + k.time * max d 0
    | _ => []
  let times := (cues.flatMap fun c => c.start :: c.stop :: knots c).filter fun t => a < t && t < b
  let spans := spansOf (times.foldl (fun acc t => insertTime t acc) (insertTime b [a]))
  let ending (t : Rat) (s : Tracing K) := (p.before t).trailPoint (w.before t) point pre t s
  let start (a : Rat) (s : Tracing K) : Tracing K :=
    if s.down then s
    else
      let (c, s) := p.trailPoint w point pre a s
      { s with segs := .move c :: s.segs, down := true }
  let lineTo (s : Tracing K) (cs : Coord K × Tracing K) : Tracing K :=
    { cs.2 with segs := .line cs.1 :: s.segs }
  let sampled (a b : Rat) (s : Tracing K) : Tracing K :=
    let n : Rat := ((max samples 1 : Nat) : Rat)
    let first := (a * n).floor + 1
    let count := ((b * n).ceil - first).toNat
    let leg (t : Rat) : Nat := p.legAt w (p.valueFn t) t
    let place (t : Rat) (s : Tracing K) := p.trailPoint w point pre t s
    let moveTo (s : Tracing K) (cs : Coord K × Tracing K) : Tracing K :=
      { cs.2 with segs := .move cs.1 :: s.segs }
    -- a place that jumps to another subpath of its path starts a new line: the time `t` of the
    -- number `k` of the subpath, after the time `t₀` of the number `k₀`, with the jump between two
    -- times that are found by halvings
    let next (acc : Tracing K × Rat × Nat) (t : Rat) (k : Nat)
        (last : Tracing K → Coord K × Tracing K) : Tracing K × Rat × Nat :=
      let (s, t₀, k₀) := acc
      if k == k₀ then (lineTo s (last s), t, k)
      else
        let (x, y) := (List.range 12).foldl (fun (x, y) _ =>
          let m := (x + y) / 2
          if leg m == k₀ then (m, y) else (x, m)) (t₀, t)
        let s := lineTo s (place x s)
        let s := moveTo s (place y s)
        (lineTo s (last s), t, k)
    let acc := (List.range count).foldl (fun (acc : Tracing K × Rat × Nat) (i : Nat) =>
      let t : Rat := ((first + i : Int) : Rat) / n
      next acc t (leg t) (place t)) (start a s, a, leg a)
    let q := p.before b
    let (s, _) := next acc b (q.legAt (w.before b) (q.valueFn b) b) (ending b)
    { s with loose := true }
  let out := spans.foldl (fun s (a, b) =>
    -- a clip without a duration can move the point from one place to another, and so can the start
    -- of a clip along a path
    let s : Tracing K := if s.down && ((cues.any fun c => c.start == a && c.stop == a) ||
        p.jumpsAt w point cues a) then { s with down := false } else s
    let start (s : Tracing K) := start a s
    match p.stretch w point cues a b with
    | .still => s
    | .line => let s := start s; lineTo s (ending b s)
    | .arc o sweep => let s := start s; { s with segs := .arcBy (.pt o) sweep :: s.segs }
    | .part path m lo hi =>
      let (lo, hi) := (min lo hi, max lo hi)
      let style (lo hi : Rat) : StyleDelta := { trim := some (lo, hi), stroked := some true }
      let v := p.valueFn a
      let (legs, held) := p.legs v a path
      let shifted := !(Scalar.isZero m.1 && Scalar.isZero m.2)
      let parts : Option (List (Elem K) × Bool) :=
        if legs.length ≤ 1 && !shifted then
          some ([.leaf (.path "" (.ofName path) (style lo hi))], false)
        else (p.outlineAt v a Prepared.depth path).map fun (o, ss) =>
          let under (q : Picture.Path (K × K)) (st : StyleDelta) : Elem K :=
            .scope { xform := ⟨ss ++ [.shift m]⟩ } [.leaf (.path "" (q.map .pt) st)]
          let near := o.coords.any (·.near)
          if legs.length ≤ 1 then ([under (o.map (·.point)) (style lo hi)], near)
          else
            (legs.filterMap fun (q, x, y) =>
              if y ≤ lo || hi ≤ x then none
              else some (under (.segs q) (style (max 0 ((lo - x) / (y - x)))
                (min 1 ((hi - x) / (y - x))))), near || !held)
      match parts with
      | some (es, loose) =>
        { s with paths := es.reverse ++ s.lines ++ s.paths, segs := [], down := false
                 loose := s.loose || loose }
      | none => sampled a b s
    | .sampled => sampled a b s) ({} : Tracing K)
  (out.coords.reverse ++ (out.lines ++ out.paths).reverse, out.loose)

/-- The style of the line of the trail. When the style names no join, the joins are round: the end
of the line then goes around a corner without a point that comes at one moment. When it names no cap
and the trail does not fade, the ends are round, which closes the joint of two parts that meet. -/
def Trail.line {K : Type} (tr : Trail K) : StyleDelta :=
  { tr.style with
    cap := if tr.fade.isNone then some (tr.style.cap.getD .round) else tr.style.cap
    join := some (tr.style.join.getD .round)
    general := true }

/-- The trail at the time `t`, as a scope with its name: what the point has traced up to `t`, or,
for a trail that fades, what it has traced in the last `fade` seconds, in parts of equal times, the
oldest first, each at the opacity of its middle. `cues` are the cues that can move the point. -/
def Prepared.trailAt (p : Prepared K) (tr : Trail K) (cues : List (Cue K)) (t : Rat) : Elem K :=
  let ending := min (tr.stop.getD t) t
  let body : List (Elem K) × Bool :=
    match p.watches.find? (·.track.name == tr.of) with
    | none => ([], false)
    | some w =>
      let from_ (pre : String) (a b : Rat) : List (Elem K) × Bool :=
        if b ≤ a then ([], false) else p.trace w tr.point cues tr.samples pre a b
      match tr.fade with
      | none => from_ p.helper tr.start (movedUntil cues ending)
      | some d =>
        let n := max tr.steps 1
        (List.range n).foldl (fun acc j =>
          -- part `i` is `i` parts older than the present
          let i := n - 1 - j
          let old (k : Nat) : Rat := t - d * (k : Rat) / (n : Rat)
          let (es, loose) :=
            from_ s!"{p.helper}{i}_" (max tr.start (old (i + 1))) (min ending (old i))
          if es.isEmpty then acc
          else
            (acc.1 ++ [.scope { opacity := some (1 - ((i : Rat) + 1 / 2) / (n : Rat)) } es],
              acc.2 || loose)) (([], false) : List (Elem K) × Bool)
  .scope { name := tr.name, style := tr.line
           illustration := if body.2 then some trailWhy else none } body.1

omit [Scalar K] in
/-- The elements `es` with each trail before the element of its number. -/
def withTrails (trails : List (Nat × String × Elem K)) (es : List (Elem K)) : List (Elem K) :=
  if trails.isEmpty then es
  else
    es.zipIdx.flatMap (fun (e, i) =>
      (trails.filter (·.1 == i)).map (·.2.2) ++ [e]) ++
      (trails.filter fun t => es.length ≤ t.1).map (·.2.2)

/-- The state of the prepared scene at the time `t` of the scene, for a camera whose frame
starts as `frame`. -/
def Prepared.stateAt (p : Prepared K) (frame : Frame) (t : Rat) : State K :=
  let v := p.valueFn t
  { objs := p.tracks.map fun tr => (tr.name, tr.at v t)
    parts := p.parts.map fun q =>
      { id := q.track.name, node := q.node, part := q.part, era := q.era
        delta := if t < q.since then {} else q.track.at v t }
    values := p.values.map fun (x, v, cs) => (x, valueOf v cs t)
    camera := cameraOf p.centerAt { frame } p.camera t
    extras := p.extras
    insets := p.insets.map fun (n, f, cs) => (n, cameraOf p.centerAt { frame := f } cs t)
    trails := p.trails.map fun (tr, cues, i) => (i, tr.name, p.trailAt tr cues t) }

/-- The end of names that no object of the picture has: one `'` more than any of their names has at
its end. Only a change that runs needs it. -/
def freshEnd (objs : List (String × Delta K)) (pic : Picture K) : String :=
  if objs.any fun (_, δ) => δ.morph.isSome || δ.textTo.isSome then
    let marks (n : String) : Nat := (n.toList.reverse.takeWhile (· == '\'')).length
    String.ofList (List.replicate
      ((targetsList {} 0 pic.elems).foldl (fun k (n, _) => max k (marks n)) 0 + 1) '\'')
  else "'"

/-- The picture `pic` with each object changed by its state (`Delta.apply`), and the texts of the
nodes by the states of the parts of the texts that the nodes have. -/
def applyDeltas (objs : List (String × Delta K)) (parts : List (PartState K))
    (pic : Picture K) : Picture K :=
  let fresh := freshEnd objs pic
  let paints (id : String) : List (Role × Rat) := ((objs.lookup id).map (·.paints)).getD []
  let look (id : String) : Option (StyleDelta → Elem K → Elem K) :=
    match objs.lookup id, parts.filter (·.node == id) with
    | none, [] => none
    | some δ, [] => some fun around e => δ.apply id e { around, fresh }
    | δ?, ps =>
      let δ := δ?.getD {}
      let mine := (ps.filter (·.era == δ.era)).map fun p => (p.part, p.delta)
      some fun around e => δ.apply id e { parts := mine, around, fresh }
  { pic with elems := Elem.applyListAt look paints {} {} 0 pic.elems }

end Apply

section Denotation

variable {K : Type} [Scalar K] (s : Scene K)

/-- The state of the scene at the time `t`: for each object, each tracked value and the camera,
the cues that have started, applied in the order of their starts. A time before 0 gives the
first state, and a time after the end gives the last. -/
def stateAt (t : Rat) : State K := s.prepare.stateAt s.frame (s.clampTime t)

/-- The second view of the picture that the inset `i` is when its camera is `c` and its state is
`δ`, for a scene whose own view is `zoom` times as high as at the start; `none` when the inset is
not drawn. Its state gives its opacity and the colors of its borders. -/
def Inset.lens (i : Inset) (c : Camera K) (δ : Delta K) (zoom : Rat) : Option (Lens K) :=
  if !δ.visible then none
  else
    let paint (st : StyleDelta) : StyleDelta :=
      if δ.paints.isEmpty then st else paintStyle δ.paints st
    some
      { name := i.name, view := c.view, lo := i.lo, hi := i.hi, border := paint i.border
        region := i.region.map paint
        -- the lengths of the picture scale with the scene's own view
        marks := i.marks.map (· * zoom), opacity := δ.opacity }

/-- The picture of the scene in the state `st`: the stage and the dependent elements at the
tracked values, each trail before the element that holds its object, then an empty element for
each object of a motion or of a custom clip that the stage does not have, with each object changed
by its state; its view is that of the camera, and each inset that is on the page is a second view of
it (`Inset.lens`). The objects fixed to the page are drawn in the view of the start. -/
def pictureOf (st : State K) : Picture K :=
  let base := s.basePicture (fun x => (st.values.lookup x).getD 0) st.frame
  applyDeltas st.objs st.parts
    { base with
      elems := withTrails st.trails base.elems ++ st.extras.map fun n => .scope { name := n } []
      view := some st.camera.view
      lenses := s.insets.filterMap fun i => (st.insets.lookup i.name).bind fun c =>
        i.lens c ((st.objs.lookup i.name).getD {}) (st.frame.height / s.frame.height)
      pinned := if s.pinned.isEmpty then none
        else some { ids := s.pinned, view := ({ frame := s.frame } : Camera K).view } }

/-- The picture of the scene at the time `t`, in seconds: the denotation of the scene. Every
output is this function at some times. A time before 0 gives the first picture, and a time after
the end gives the last. -/
def «at» (t : Rat) : Picture K := s.pictureOf (s.stateAt t)

/-- The pictures of the scene at the times `ts`, with the scene prepared once: what a baker
calls. It is `ts.map s.at`. -/
def atAll (ts : List Rat) : List (Picture K) :=
  let p := s.prepare
  let d := s.dur
  ts.map fun t => s.pictureOf (p.stateAt s.frame (max 0 (min t d)))

/-- The tracked value `x` at the time `t` (0 for a name that is not tracked). -/
def valueAt (x : String) (t : Rat) : Rat := ((s.stateAt t).values.lookup x).getD 0

/-- The state of the object `n` at the time `t` (the state of an object that no clip names for
another name). -/
def deltaAt (n : String) (t : Rat) : Delta K := ((s.stateAt t).objs.lookup n).getD {}

/-- The state of the part `n` of a text of a node at the time `t`: what the acts that started since
the node has its text have done to the part. -/
def partAt (n : String) (t : Rat) : Delta K :=
  let st := s.stateAt t
  ((st.parts.find? fun p => p.id == n &&
    p.era == ((st.objs.lookup p.node).getD {}).era).map (·.delta)).getD {}

/-- The pose of the object `n` at the time `t`: its moves in order, the first move first. Each
move has its parameters in the field, and they are rational functions of `t` under exact
rates. -/
def poseAt (n : String) (t : Rat) : List (Move K) := (s.deltaAt n t).pose.reverse

/-- The frame of the camera at the time `t`. -/
def frameAt (t : Rat) : Frame := (s.stateAt t).frame

/-- The camera of the view `view` at the time `t` (`""`: the scene's own; else that of the inset
with this name). -/
def cameraAt (t : Rat) (view : String := "") : Camera K :=
  let st := s.stateAt t
  if view.isEmpty then st.camera else (st.insets.lookup view).getD {}

/-- The center of the object `n` in the world as it is drawn at the time `t`, for an object that a
camera of the scene follows or that has a trail. -/
def centerAt (n : String) (t : Rat) : Option (Spot K) := s.prepare.centerAt n (s.clampTime t)

/-- The slides: the name, the caption and the picture of each pause point. The picture is what the
clips that stand before the pause in the play have made: a clip that starts at the time of the pause
and comes after it is not in it. -/
def slides : List (String × String × Picture K) :=
  (s.pausePrepared s.prepare).map fun ((n, t, caption), p) =>
    (n, caption, s.pictureOf (p.stateAt s.frame t))

/-- The picture of frame `i` of a baked output: the scene at the time `i / fps`. -/
def frame' (i : Nat) (fps : Nat := s.fps) : Picture K := s.at ((i : Rat) / max fps 1)

/-- The property that the scene ends as it starts: its last picture is its first picture. A scene
with this property can loop with a cut. -/
def Closes : Prop := s.at s.dur = s.at 0

instance [DecidableEq K] : Decidable s.Closes := inferInstanceAs (Decidable (_ = _))

end Denotation

/-! ### Problems -/

/-- A problem of a scene. A scene with a problem is not written. -/
inductive Problem where
  /-- A clip at the time `at_` names an object that the stage does not have. -/
  | unknownObject (at_ : Rat) (n : String)
  /-- A clip at the time `at_` names a value that the scene does not track. -/
  | unknownTracker (at_ : Rat) (x : String)
  /-- A clip at the time `at_` has a negative duration. -/
  | negative (at_ : Rat)
  /-- A clip at the time `at_` has a rate whose knots are not in order or do not end at 1. -/
  | badRate (at_ : Rat)
  /-- Two clips change one property of the object `n` at one time. -/
  | overlap (n : String) (c : Channel) (at_ : Rat)
  /-- Two pause points have the name. -/
  | duplicatePause (n : String)
  /-- A clip at the time `at_` that a combinator could not make, or that its object cannot do, with
  the reason. -/
  | invalid (at_ : Rat) (why : String)
  /-- A turn or a scaling at the time `at_` names no center, and the coordinates of the object `n`
  do not give one in the field; or a camera follows `n` or `n` has a trail from the time `at_`, and
  its coordinates do not give its place; or `n` is a path without places on which such an object
  is. -/
  | noCenter (at_ : Rat) (n : String)
  /-- An act at the time `at_` on the part `n` of the text of a node that a part does not take
  (`Act.onPart`). -/
  | partAct (at_ : Rat) (n : String)
  /-- A value of a clip at the time `at_` is outside its range: `what` says which. -/
  | badValue (at_ : Rat) (what : String)
  /-- A clip at the time `at_`, or the scene, asks for something that is not drawn: `what` says
  what. The scene core draws every clip, so it reports none; a writer that does not write a clip
  can. -/
  | notBuilt (at_ : Rat) (what : String)
  /-- The picture of the scene at the time `at_` has a problem (`Picture.problems`), which `what`
  tells. -/
  | picture (at_ : Rat) (what : String)
  /-- The scene loops with a cut and does not end as it starts. -/
  | notClosed
  deriving DecidableEq, Repr

/-- The property of an object in words, as what two clips change. -/
def Channel.text : Channel → String
  | .pose => "the pose" | .place => "the place on a path" | .opacity => "the opacity"
  | .trim => "the drawn part" | .shape => "the shape" | .paint => "the color"
  | .layer => "the layer" | .presence => "the presence on the stage" | .effect => "the effect"

/-- The problem in a sentence, with its time: what every writer answers for a scene that it does not
write. -/
def Problem.text : Problem → String
  | .unknownObject t n => s!"at {t} s: the scene names \"{n}\", and no object has this name"
  | .unknownTracker t x =>
    s!"at {t} s: a clip changes the tracked value \"{x}\", and the scene has no value of this \
      name"
  | .negative t => s!"at {t} s: a clip has a negative duration"
  | .badRate t =>
    s!"at {t} s: the rate of a clip has knots whose times do not increase from 0 to 1"
  | .overlap n .presence t =>
    s!"at {t} s: two clips bring \"{n}\" on the stage or take it off at the same time"
  | .overlap n c t => s!"at {t} s: two clips change {c.text} of \"{n}\" at the same time"
  | .duplicatePause n => s!"two pause points have the name \"{n}\""
  | .invalid t why => s!"at {t} s: the scene cannot play this clip: {why}"
  | .noCenter t n =>
    s!"at {t} s: the coordinates of \"{n}\" do not give the center or the place that a clip, a \
      camera or a trail needs"
  | .partAct t n => s!"at {t} s: a clip does with \"{n}\" what a part of a text cannot do"
  | .badValue t what => s!"at {t} s: outside the allowed range: {what}"
  | .notBuilt t what => s!"at {t} s: not drawn: {what}"
  | .picture t what => s!"the picture at {t} s cannot be drawn: {what}"
  | .notClosed => "the scene loops with a cut, and its last picture is not its first one"

/-- What a writer answers for a scene with the problems `ps`: at most eight of them, each in a
sentence. -/
def refusalText (ps : List Problem) : String :=
  "the scene is not written: " ++ "; ".intercalate ((ps.take 8).map Problem.text) ++
    if ps.length > 8 then s!"; and {ps.length - 8} more" else ""

section Checks

variable {K : Type} [Scalar K]

/-- The ids that a clip of the scene can name: its objects, and the objects of its motions and
custom clips. -/
def objects (s : Scene K) : List String :=
  s.targets.map (·.1) ++
    s.cues.filterMap fun c =>
      match c.clip with
      | .motion n _ | .custom n _ _ => some n
      | _ => none

/-- The properties of objects that a cue changes: the property of its act (and, for a
replacement, the opacity of the object that enters), and the shape of the object of a key-frame
motion or of a custom clip. -/
def Cue.touches (c : Cue K) : List (String × Channel) :=
  match c.clip with
  | .act n a _ _ =>
    match a with
    | .replace b how => if how.copy then [(b, .opacity)] else [(n, a.channel), (b, .opacity)]
    -- the end of a move back along a path, at the time of the end of that move
    | .offPath .. => []
    | _ => [(n, a.channel)]
  | .motion n _ | .custom n _ _ => [(n, .shape)]
  | _ => []

/-- The objects that the cue brings on the stage. -/
def Cue.brings (c : Cue K) : List String :=
  match c.clip with
  | .act _ (.replace b _) _ _ => [b]
  | .act n a _ _ => if a.enters then [n] else []
  | _ => []

/-- The objects that the cue takes off the stage. -/
def Cue.takes (c : Cue K) : List String :=
  match c.clip with
  | .act n a _ _ => if a.exits then [n] else []
  | _ => []

/-- True if a part of the text of a node can do the act: a paint, a fade, an entrance, an exit, a
slide, a turn and a scaling about the center of the part, the writing. -/
def Act.onPart : Act K → Bool
  | .paint _ | .fade _ | .fadeIn | .fadeOut | .appear | .vanish | .slide _ | .turn _ none
  | .scale _ none | .write | .unwrite | .create | .uncreate => true
  | _ => false

/-- True if the change of `n` and the change of `n'` on the channel `ch` reach one element: the
same object, or, for a channel that a scope passes to its elements (paint, trim, layer, shape),
a scope and an element inside it. -/
def related (ch : Channel) (n n' : String) : Bool :=
  n == n' ||
    ((ch == .paint || ch == .trim || ch == .layer || ch == .shape) &&
      (n'.startsWith (n ++ ".") || n.startsWith (n' ++ ".")))

/-- True if the clip from `a` to `b` and the clip from `a'` to `b'` run at one time: their times
share more than a point, or one takes no time and is at the time of the other, inside it or at
the same instant. Clips that only touch (one ends where the other starts) do not. -/
def runTogether (a b a' b' : Rat) : Bool :=
  (a < b' && a' < b) || (a == b && a' == b' && a == a') || (a == b && a' < a && a < b') ||
    (a' == b' && a < a' && a' < b)

/-- True if two camera moves that run together are no single move: one sets the center, or the
height, that the other one changes. Two pans, two zooms, and a pan and a zoom compose; a camera that
follows an object can zoom. -/
def CameraAct.against : CameraAct → CameraAct → Bool
  | .follow _, .zoom _ | .zoom _, .follow _ => false
  | .follow _, _ | _, .follow _ | .to .., _ | _, .to .. => true
  | _, _ => false

/-- The reason of the problem of two camera moves of the view `view` that do not go together. -/
def cameraConflict (view : String) : String :=
  s!"two moves of the camera of {if view.isEmpty then "the scene" else s!"the inset {view}"} at \
    one time, of which one sets what the other one changes"

/-- The reason of the problem of a clip that an inset cannot do. -/
def insetAct : String :=
  "an inset can enter, fade, be painted and leave, and its camera can move; it has no other clip"

/-- True if an inset can do the act: an act on its opacity, on whether it is on the page, or on the
color of its borders. -/
def Act.onInset {K : Type} (a : Act K) : Bool :=
  a.channel == .opacity || a.channel == .presence || a.channel == .paint

/-- The reason of the problem of a clip that a raster image cannot do. -/
def rasterAct : String :=
  "a raster image has no outline to draw, no color to change and no text to write"

/-- The ids of the paths of the scene whose corners are rounded at the start (`roundsCorners`). -/
def rounds (s : Scene K) : List String :=
  let plan := (s.basePicture (fun x => (s.trackers.lookup x).getD 0) s.frame).plan
  plan.marks.filterMap fun mk => match mk.shape with
    | .path q => if roundsCorners mk.style q then some mk.id else none
    | _ => none

/-- The reason of the problem of a camera or a trail that reads the place of an object on a path
with rounded corners: the line there is that of the renderer. -/
def roundedAlong : String :=
  "a move along a path with rounded corners, of an object that a camera follows or that has a trail"

/-- The reason of the problem of two changes of the tracked value `x`. -/
def trackerConflict (x : String) : String :=
  s!"two changes of the tracked value \"{x}\" at the same time"

/-- The problems of the scene. A part of the text of a node is named under its node, and is a part
of the text that the node has when the act starts; one that this text does not have
(`Picture.hasPart`), as a run of terms or an occurrence too many, is an unknown object. The
typesetter gives the parts, so the drawing can still find that a text does not have one. -/
def problems (s : Scene K) : List Problem :=
  let objs := s.objects
  let prep := s.prepare
  let known (n : String) : Bool := objs.contains n
  let cs := s.cues
  let partOf (n : String) : Option (String × String) := if known n then none else splitPart known n
  -- the text that an object has when the cue `c` of the number `i` starts: `some none` for an
  -- object without a text, and `none` when that is not known
  let textAt (n : String) (c : Cue K) (i : Nat) : Option (Option String) :=
    let changes := textChanges cs n
    match eraOf changes c i with
    | 0 => (s.targets.lookup n).map fun e => (nodeText? e).map (·.1)
    | k + 1 => (changes[k]?.map (·.text)).getD none
  let hasPartAt (n part : String) (c : Cue K) (i : Nat) : Bool :=
    match textAt n c i with
    | none => true
    | some none => false
    | some (some text) => hasPart text part
  let unit01 (x : Rat) : Bool := 0 ≤ x && x ≤ 1
  let durRate (c : Cue K) (d : Rat) (r : Rate) : List Problem :=
    (if d < 0 then [.negative c.start] else []) ++
      (if r.wellFormed then [] else [.badRate c.start])
  let valuesAt (t : Rat) (x : String) : Rat :=
    ((prep.values.map fun (y, v, qs) => (y, valueOf v qs t)).lookup x).getD 0
  let turnsWith (i : Nat) (n : String) (c : Cue K) : Bool :=
    cs.zipIdx.any fun (c', j) => j != i && match c'.clip with
      | .act m (.turn ..) _ _ => m == n && runTogether c.start c.stop c'.start c'.stop
      | _ => false
  let placed (n : String) (point : Option (K × K)) (t : Rat) : Bool :=
    ((prep.watches.find? (·.track.name == n)).bind fun w => prep.spotAt w point t).isSome
  -- of an object without a place at `t`, the path on which it is, when that has no places
  let unplaced (n : String) (t : Rat) : String :=
    match (prep.watches.find? (·.track.name == n)).bind fun w =>
        (w.track.at (prep.valueFn t) t).place with
    | some (path, f) =>
      if (prep.alongAt (prep.valueFn t) t Prepared.depth path f).isSome then n else path
    | none => n
  -- an object that is a raster image when a clip starts at `t`
  let raster (n : String) (t : Rat) : Bool :=
    ((s.targets.lookup n).any fun e => match (unwrap e).1 with
      | .leaf (.raster ..) => true
      | _ => false) &&
    !cs.any fun c => c.start ≤ t && match c.clip with
      | .act m a _ _ => m == n && a.channel == .shape
      | .motion m _ | .custom m _ _ => m == n
      | _ => false
  let rounds := if prep.watches.isEmpty then [] else s.rounds
  let scene : List Problem :=
    (s.clip.faults 0).map (fun
      | (t, .wait) => .negative t
      | (t, .lag) => .badValue t "the ratio of the lag of a group of clips, which is negative") ++
    (s.trackers.zipIdx.filterMap fun ((x, _), k) =>
      if ((s.trackers.take k).lookup x).isSome then
        some (.badValue 0 s!"two tracked values with the one name \"{x}\"") else none) ++
    (if 0 < s.frame.height && 0 < s.frame.aspect then []
      else [.badValue 0 "the height or the aspect of the frame of the camera"]) ++
    (match s.loop with
      | some (.crossfade d) =>
        if 0 < d then [] else [.badValue s.dur "the length of the crossfade of the loop"]
      | _ => []) ++
    s.insets.zipIdx.flatMap (fun (i, k) =>
      let bad (b : Bool) (what : String) : List Problem :=
        if b then [.badValue 0 s!"{what} of the inset {i.name}"] else []
      let box := unit01 i.lo.1 && unit01 i.lo.2 && unit01 i.hi.1 && unit01 i.hi.2 &&
        decide (i.lo.1 < i.hi.1) && decide (i.lo.2 < i.hi.2)
      bad (!validSegment i.name || (s.insets.take k).any (·.name == i.name) ||
          s.insets.countP (·.name == i.name) < objs.count i.name) "the name" ++
        bad (!box) "the box" ++ bad (!(0 < i.source.height)) "the height" ++
        bad (box && i.source.aspect != i.boxAspect s.frame.aspect) "the aspect" ++
        bad (i.marks.any (· ≤ 0)) "the lengths of the marks") ++
    s.pinned.flatMap (fun n =>
      if !known n then [.unknownObject 0 n]
      else if s.insets.any (·.name == n) then [.badValue 0 s!"the inset {n} fixed to the page"]
      else []) ++
    s.trails.zipIdx.flatMap fun (tr, k) =>
      let bad (b : Bool) (what : String) : List Problem :=
        if b then [.badValue tr.start s!"{what} of the trail {tr.name}"] else []
      let taken := objs.filter (· == tr.name)
      bad (!validSegment tr.name || (s.trails.take k).any (·.name == tr.name) || 1 < taken.length)
          "the name" ++
        bad (tr.start < 0 || tr.stop.any (· < tr.start)) "the times" ++
        bad (tr.fade.any (· ≤ 0) || tr.steps == 0 || tr.samples == 0) "the parts" ++
        (if !known tr.of then [.unknownObject tr.start tr.of]
          else if tr.of == tr.name then [.badValue tr.start s!"the object of the trail {tr.name}"]
          else if placed tr.of tr.point (s.clampTime tr.start) then []
          else [.noCenter tr.start (unplaced tr.of (s.clampTime tr.start))])
  let perCue := cs.zipIdx.flatMap fun (c, i) =>
    match c.clip with
    | .act n a d r =>
      (if known n then []
        else match partOf n with
          | some (node, part) =>
            if !hasPartAt node part c i then [.unknownObject c.start n]
            else if a.onPart then [] else [.partAct c.start n]
          | none => [.unknownObject c.start n]) ++
      (if s.insets.any (·.name == n) && !a.onInset then [.invalid c.start insetAct] else []) ++
      (if (a.channel == .paint || a.channel == .trim) && raster n c.start then
        [.invalid c.start rasterAct] else []) ++
      (match a with
        | .replace b _ => if known b then [] else [.unknownObject c.start b]
        | .matchTo tex keys _ =>
          if textAt n c i == some none then
            [.badValue c.start s!"a matching morph of {n}, which is not a formula"]
          else keys.flatMap fun (x, y) =>
            (if hasPartAt n x c i then [] else
              [.badValue c.start s!"a key of a matching morph: {x} is no part of the formula"]) ++
            (if hasPart ("$" ++ tex ++ "$") y then [] else
              [.badValue c.start s!"a key of a matching morph: {y} is no part of the new formula"])
        | .along p lo hi _ =>
          (if known p then [] else [.unknownObject c.start p]) ++
            (if unit01 lo && unit01 hi then [] else [.badValue c.start "a fraction of a path"]) ++
            (if prep.watches.any (·.track.name == n) && rounds.contains p then
              [.invalid c.start roundedAlong] else [])
        | .turn _ none | .scale _ none =>
          let tr := ((prep.tracks.find? (·.name == n)).orElse fun _ =>
            (prep.parts.find? fun q => q.track.name == n &&
              q.era == eraOf (textChanges cs q.node) c i).map (·.track)).getD { name := n }
          let δ := tr.at (valuesAt c.start) c.start
          if ((tr.ctr (valuesAt c.start) δ).bind (poseImage? δ.pose)).isSome && !turnsWith i n c
          then [] else [.noCenter c.start n]
        | .effect e => match e.problem? with
          | some what => [.badValue c.start what]
          | none => []
        | .fade to => if unit01 to then [] else [.badValue c.start "an opacity"]
        | .trim lo hi =>
          if 0 ≤ lo && lo ≤ hi && hi ≤ 1 then [] else [.badValue c.start "a drawn part"]
        | _ => []) ++ durRate c d r
    | .set x _ d r =>
      (if (s.trackers.lookup x).isSome then [] else [.unknownTracker c.start x]) ++ durRate c d r
    | .camera v a d r =>
      (if v == "" || s.insets.any (·.name == v) then [] else [.unknownObject c.start v]) ++
      (match a with
        | .follow n =>
          if !known n then [.unknownObject c.start n]
          else match [c.start, c.stop].find? fun t => !placed n none t with
            | some t => [.noCenter c.start (unplaced n t)]
            | none => []
        | .to _ h => if 0 < h then [] else [.badValue c.start "a height of the camera"]
        | .zoom k => if 0 < k then [] else [.badValue c.start "a zoom"]
        | .pan _ => []) ++ durRate c d r
    | .custom n d _ =>
      (if s.insets.any (·.name == n) then [.invalid c.start insetAct] else []) ++
        (if d < 0 then [.negative c.start] else [])
    | .motion n m =>
      (if s.insets.any (·.name == n) then [.invalid c.start insetAct] else []) ++
      (if m.dur < 0 then [.negative c.start] else []) ++
        (if m.keys.all fun k => 0 ≤ k && k ≤ m.dur then []
          else [.badValue c.start "a key time of a motion"])
    | .invalid why _ => [.invalid c.start why]
    | _ => []
  let acts : List (String × Channel × Rat × Rat) := cs.flatMap fun c =>
    (c.touches.filter fun x => x.2 != .pose && x.2 != .effect).map fun (n, ch) =>
      (n, ch, c.start, c.stop)
  let overlaps := acts.zipIdx.flatMap fun ((n, ch, a, b), i) =>
    (acts.drop (i + 1)).filterMap fun (n', ch', a', b') =>
      if ch == ch' && related ch n n' && runTogether a b a' b' then
        some (.overlap n ch (max a a'))
      else none
  -- an entrance and an exit of one object that run together by two properties
  let crossings := cs.zipIdx.flatMap fun (c, i) => (cs.drop (i + 1)).flatMap fun c' =>
    if !runTogether c.start c.stop c'.start c'.stop then [] else
      (c.brings.filter c'.takes.contains ++ c.takes.filter c'.brings.contains).filterMap fun n =>
        if c.touches.any fun x => x.1 == n && c'.touches.contains x then none
        else some (.overlap n .presence (max c.start c'.start))
  -- two changes of one tracked value
  let sets : List (String × Rat × Rat) := cs.filterMap fun c =>
    match c.clip with
    | .set x .. => some (x, c.start, c.stop)
    | _ => none
  let values := sets.zipIdx.flatMap fun ((x, a, b), i) =>
    (sets.drop (i + 1)).filterMap fun (y, a', b') =>
      if x == y && runTogether a b a' b' then
        some (.invalid (max a a') (trackerConflict x))
      else none
  -- two moves of one camera that run together and change the same of its center and its height
  let views : List (String × CameraAct × Rat × Rat) := cs.filterMap fun c =>
    match c.clip with
    | .camera v a _ _ => some (v, a, c.start, c.stop)
    | _ => none
  let cameras := views.zipIdx.flatMap fun ((v, x, a, b), i) =>
    (views.drop (i + 1)).filterMap fun (v', y, a', b') =>
      if v == v' && x.against y && runTogether a b a' b' then
        some (.invalid (max a a') (cameraConflict v))
      else none
  let names := s.pauses.map (·.1)
  let dups := (names.zipIdx.filter fun (n, i) => (names.take i).contains n).map
    fun (n, _) => Problem.duplicatePause n
  scene ++ perCue ++ overlaps ++ crossings ++ values ++ cameras ++ dups

/-- True if the clip changes the shape of its object. -/
def Cue.reshapes (c : Cue K) : Bool :=
  match c.clip with
  | .act _ a _ _ => a.channel == .shape
  | .motion .. | .custom .. => true
  | _ => false

/-- The times at which `Scene.check` looks at the pictures of the scene: the start, the end and, for
each clip that gives an object another shape or moves it along a path, its start, its end and the
times in quarters between them; in a scene with dependent elements also the ends and each 24th of
the time of every change of a tracked value. A problem that comes and goes between two of these
times is not seen. -/
def checkTimes (s : Scene K) : List Rat :=
  let parts (c : Cue K) (n : Nat) : List Rat :=
    (List.range (n + 1)).map fun (k : Nat) => c.start + (c.stop - c.start) * (k : Rat) / (n : Rat)
  boundariesOf s.dur (s.cues.flatMap fun c =>
    if c.reshapes then parts c 4
    else match c.clip with
      | .act _ (.along ..) _ _ => parts c 4
      | .set .. => if s.derived.isEmpty then [] else parts c 24
      | _ => [])

/-- The problems of the dependent elements that read a value that the scene does not track, such as
a `readout` of a misspelled name: such a value is 0 at every time. An element reads one when it is
another one for other values of the names that are not tracked, at one of the times
`Scene.checkTimes`. -/
def untracked [DecidableEq K] (s : Scene K) : List Problem :=
  if s.derived.isEmpty then [] else
  let states := s.checkTimes.map fun t =>
    (t, s.trackers.map fun (x, v) => (x, valueOf v (sortCues (s.cues.filter fun c =>
      match c.clip with
      | .set y .. => y == x
      | _ => false)) t))
  s.derived.zipIdx.filterMap fun (e, i) =>
    let reads := states.find? fun (_, values) =>
      let at_ (other : Rat) : Elem K := e fun x => (values.lookup x).getD other
      [(1 : Rat), -17 / 3].any fun other => at_ 0 ≠ at_ other
    reads.map fun (t, _) =>
      let name := ((targetsList {} 0 [e fun _ => 0]).head?.map (·.1)).getD s!"number {i}"
      .badValue t s!"a value that the scene does not track, in the dependent element {name}"

/-- The problems of the pictures of the scene (`Picture.problems`) at the times `Scene.checkTimes`,
each at the first time at which it is found: an element that refers to a name that no element has
then, or to an object that a clip has made into one that has no such point. The clip is named. -/
def pictureProblems (s : Scene K) : List Problem :=
  let p := s.prepare
  let found := s.checkTimes.foldl (fun (seen : List (Picture.Problem × Rat × String)) t =>
    let pic := s.pictureOf (p.stateAt s.frame t)
    pic.problems.foldl (fun seen q =>
      if seen.any (·.1 == q) then seen else seen ++ [(q, t, q.textWith pic.describe)]) seen) []
  found.map fun (q, t, text) =>
    let cause : String := match q with
      | .wrongKind _ r _ | .unknownName _ r =>
        let made := s.cues.filter fun c => c.start ≤ t && c.reshapes && c.names.contains r
        match made.getLast? with
        | some c =>
          let kind := match c.clip with
            | .act _ a _ _ => a.kind
            | .motion .. => "key-frame motion"
            | _ => "function of time"
          s!" (the clip \"{kind}\" that starts at {c.start} s changes {r})"
        | none => ""
      | _ => ""
    .picture t (text ++ cause)

/-- The faults that `faults` finds in a picture of the scene at every time of a list: the start, the
end, and the quarters and one more time inside each clip. `faults` gets each picture as a still one
(`Picture.moment` is false), so it finds the elements that draw nothing in it. What moves can draw
nothing at some time; what draws nothing at all of these times is no moment of a movement. The list
is read only as far as a fault is left, so a scene without one costs one picture.

A passing flash draws a part of the lines of its object in the style of the object. A change of the
ends of these lines, such as a round cap on a circle, is thus seen in the flash, and no fault of
the object (`Elem.markGeneralAt`). -/
def lasting {α : Type} [BEq α] (s : Scene K) (faults : Picture K → List α) : List α :=
  let p := s.prepare
  let flashed := s.cues.filterMap fun c => match c.clip with
    | .act n (.effect (.passingFlash ..)) .. => some n
    | _ => none
  let at_ (t : Rat) : List α :=
    let pic := s.pictureOf (p.stateAt s.frame t)
    faults { pic with moment := false, elems := Elem.markGeneralAtList flashed "" pic.elems }
  let inside : List Rat := [1 / 4, 3 / 11, 1 / 2, 3 / 4]
  let times := s.dur :: s.cues.flatMap fun c =>
    inside.map fun x => c.start + (c.stop - c.start) * x
  times.foldl (init := at_ 0) fun left t =>
    if left.isEmpty then left else
      let now := at_ t
      left.filter now.contains

/-- The faults of the elements that no time of the scene takes away, whatever moves: a path that has
no length, an angle with a side that is a point, or a change of the ends of a line that never has
one (a round cap on a circle of which no clip draws a part), at every time at which `Scene.lasting`
looks. -/
def neverDrawn (s : Scene K) : List Problem :=
  let found := s.lasting fun pic => pic.problems.filterMap fun q => match q with
    | .degenerate .. | .misused .. => some (q, q.textWith pic.describe)
    | _ => none
  found.map fun (_, text) => .picture 0 (text ++ " (at every time of the scene)")

/-- The problems of the scene, those of dependent elements that read a value that the scene does not
track, those of its pictures, the faults of an element at every time (`Scene.neverDrawn`), and
the problem of a loop with a cut that does not close. The pictures and the dependent elements are
looked at at chosen times (`Scene.checkTimes`, `Scene.lasting`), the pictures only when nothing else
is wrong. -/
def check [DecidableEq K] (s : Scene K) : List Problem :=
  let ps := s.problems ++ s.untracked
  let shown := if ps.isEmpty then s.pictureProblems else []
  ps ++ shown ++ (if ps.isEmpty && shown.isEmpty then s.neverDrawn else []) ++
    if s.loop = some .cut ∧ ¬ s.Closes then [.notClosed] else []

/-! ### What is exact and what is an illustration -/

/-- A row of the table of the clips of a scene: one leaf clip with its times, its object, its
kind, and the reasons that it is an illustration between its ends (none: the clip is exact). -/
structure Row where
  /-- The start, in seconds. -/
  start : Rat
  /-- The end, in seconds. -/
  stop : Rat
  /-- The object, the tracked value or the view. -/
  object : String
  /-- The kind of the clip. -/
  kind : String
  /-- The reasons that the clip is an illustration. -/
  whys : List Why := []
  /-- The times inside the clip at which its picture is exact whatever the reasons are: the key
  frames of a key-frame motion. -/
  keys : List Rat := []
  deriving DecidableEq, Repr

/-- True if the clip is exact: at every rational time, what it has done is a value with
parameters in the field. -/
def Row.exact (r : Row) : Bool := r.whys.isEmpty

/-- True if the clip of the row is an illustration at the time `t`: it has a reason, and `t` is
strictly inside it and is not one of its exact times. At its start and at its end every clip is
exact. -/
def Row.floatingAt (r : Row) (t : Rat) : Bool :=
  !r.whys.isEmpty && r.start < t && t < r.stop && !r.keys.contains t

/-- True if the outline of the element is one path of straight segments between points whose
lengths the field holds: the point at every rational fraction of its length is then exact in the
coordinates of the element. The line of a path with rounded corners is not made of these segments.
`Scene.lengthsHeld` asks in addition that the transformations around it keep the ratios of
lengths. -/
def Elem.lengthsHeld : Elem K → Bool
  | .leaf (.path _ p st _) =>
    if roundsCorners st p then false
    else match p.traverse coordPt? with
    | some q =>
      match q.lengths? with
      | some ls => ls.all (·.arcs.isEmpty)
      | none => false
    | none => false
  | _ => false

/-- True if the act changes the shape or the lengths of its object: a morph, a replacement, a
change into another element, a change of text, a linear map, a wave. -/
def Act.changesLengths {K : Type} : Act K → Bool
  | .morph .. | .replace .. | .become _ | .matchTo .. | .apply .. | .effect (.wave ..) => true
  | _ => false

mutual

/-- The objects of the element (element number `i` of the scope at `w`), as `targetsOf` lists
them, each with `true` when its lengths are field values where it is drawn: it is one path of
straight segments whose lengths the field holds (`Elem.lengthsHeld`), and every step of the scopes
and the wrappers around it keeps the ratios of lengths (`keepsRatios`) and none rounds its corners.
`kept` is true when the scopes around the element do so. -/
def heldOf (w : Where) (i : Nat) (kept : Bool) : Elem K → List (String × Bool)
  | .leaf l =>
    if validSegment l.name then [(w.idOf l.name i, kept && Elem.lengthsHeld (.leaf l))] else []
  | .scope s body =>
    (if validSegment s.name then [(w.idOf s.name i, false)] else []) ++
      match w.depth with
      | 0 => []
      | _ + 1 => heldList (w.enter s.name i) 0
        (kept && s.xform.steps.all keepsRatios && (s.style.rounded.getD 0) == 0) body

/-- The objects of the elements, numbered from `i`, as `heldOf` gives them. -/
def heldList (w : Where) (i : Nat) (kept : Bool) : List (Elem K) → List (String × Bool)
  | [] => []
  | e :: es => heldOf w i kept e ++ heldList w (i + 1) kept es

end

/-- What `Scene.lengthsHeld` reads of a scene, computed once for all its objects: the objects of
the stage whose lengths are field values where they are drawn, and the clips that change the
shape or the lengths of an object. -/
structure Lengths where
  /-- The objects of the stage whose lengths are field values where they are drawn
  (`heldList`). -/
  held : List String
  /-- The start of each clip that changes the shape or the lengths of an object, with the
  object. -/
  changes : List (Rat × String)

/-- What `Scene.lengthsHeld` reads of the scene. The target of a replacement only fades in: its
lengths do not change. -/
def lengths (s : Scene K) : Lengths where
  held :=
    let held := ((heldList {} 0 true s.stage).filter (·.2)).map (·.1)
    -- a named style of the scene can round corners too
    if s.styles.isEmpty then held else held.filter (!s.rounds.contains ·)
  changes := s.cues.filterMap fun c =>
    match c.clip with
    | .act m a _ _ => if a.changesLengths then some (c.start, m) else none
    | .motion m _ | .custom m _ _ => some (c.start, m)
    | _ => none

/-- True if the lengths of the object `n` are field values where it is drawn, up to the time
`upTo`, by what `Scene.lengths` gives. -/
def Lengths.at (l : Lengths) (n : String) (upTo : Rat) : Bool :=
  l.held.contains n &&
    !l.changes.any fun (t, m) => t < upTo && (m == n || n.startsWith (m ++ "."))

/-- True if the lengths of the object `n` of the stage are field values where it is drawn, up to
the time `upTo`: its element is one path of straight segments whose lengths the field holds
(`Elem.lengthsHeld`), every step of the scopes and the wrappers around it keeps the ratios of
lengths by a factor that the field holds (`keepsRatios`), and no clip that starts before `upTo`
changes the shape or the lengths of it or of a scope around it. The moves of the scene (turns,
slides, scalings by one factor) and the camera keep the ratios of lengths. -/
def lengthsHeld (s : Scene K) (n : String) (upTo : Rat) : Bool := s.lengths.at n upTo

/-- True if the field holds the center of the watched object `n` at every rational time from `from_`
to `upTo`, by the clips that start before that time: every turn of the object about a given center,
and every turn of a scope around it, is one that the field holds and has ended when the camera
starts to follow (`from_`); a place on a path is on a path whose lengths the field holds; every rate
is exact. When a clip gives the object another shape, or a function draws the object, the field must
hold its center at the start, at the end and at the times between them at which the rule looks (each
24th of the time). A center that the coordinates of the object take from other elements is held when
the field holds it at `from_` and nothing that decides it moves up to `upTo`, or when each of these
elements is a point of the same kind and the coordinate needs no direction, length or root (`fuel`
such steps). The rule can miss a center that the field holds (a turn about the place of the object
itself after a change of its shape), never the other way. -/
def steadyFrom (p : Prepared K) (l : Lengths) (from_ upTo : Rat) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, n =>
    match p.watches.find? (·.track.name == n) with
    | none => false
    | some w =>
      let v := p.valueFn from_
      let around := w.around v
      let reshaped := w.track.cues.any fun c => c.start < upTo && c.reshapes
      let calm (own : Bool) (c : Cue K) : Bool :=
        upTo ≤ c.start || match c.clip with
          | .act m (.turn q center) _ r => (own && m == n && center.isNone && !reshaped) ||
            (r.exact && c.stop ≤ from_ && (Scalar.unit? (K := K) (q * r.final)).isSome)
          | .act m (.along path ..) _ r => m == n && r.exact && l.at path upTo && p.fixed path
          | .act _ _ _ r => !c.moves || r.exact
          | _ => true
      let moves := w.track.cues.all (calm true) &&
        around.all fun (tr, x) => tr.cues.all (calm false) && x.steps.all fun
          | .rotate q _ => (Scalar.unit? (K := K) q).isSome
          | .origin c => (coordPt? c).isSome
          | _ => true
      -- the center of each new shape, and the one that a function gives
      let changes := (w.track.cues ++ around.flatMap (·.1.cues)).filter fun c =>
        c.reshapes && c.start ≤ upTo && from_ < c.stop + (if c.start = c.stop then 1 else 0)
      let drawn := changes.any (fun c => match c.clip with
          | .motion .. | .custom .. => true
          | _ => false) ||
        (w.track.centerAt.isSome && p.values.any fun (_, _, cs) => cs.any fun c =>
          c.start ≤ upTo && from_ ≤ c.stop)
      let looks := changes.flatMap (fun c => [c.start, c.stop]) ++
        if drawn then (List.range 25).map fun (k : Nat) => from_ + (upTo - from_) * (k : Rat) / 24
        else []
      let seen := (looks.filter fun t => from_ ≤ t && t ≤ upTo).all fun t =>
        (p.spotAt w none t).any (!·.near)
      if (w.ctr v from_).isSome then
        -- the steps that a cue adds can turn the axes of a corner
        moves && seen && (!(w.elemAt v from_).any cornered || w.track.cues.all fun c =>
          upTo ≤ c.start || !c.moves || c.stop ≤ from_)
      else
        let held := match p.spotAt w none from_ with
          | some x => !x.near
          | none => false
        -- nothing that decides the place changes
        let all := p.tracks.flatMap (·.cues)
        let names := reach all p.watches v (p.watches.length + 1) [n]
        let quiet (c : Cue K) : Bool := upTo ≤ c.start || c.stop ≤ from_
        let still := (p.watches.all fun q => !names.contains q.track.name ||
            (q.track.cues.all (fun c => !c.stirs all || quiet c) &&
              (q.around v).all fun (tr, _) => tr.cues.all fun c => !c.stirs all || quiet c)) &&
          ((p.watches.all fun q => !names.contains q.track.name || q.track.centerAt.isNone) ||
            p.values.all fun (_, _, cs) => cs.all quiet)
        let rec affine : Coord K → Bool
          | .pt _ => true
          | .anchor m _ => steadyFrom p l from_ upTo fuel (w.refer (scopeOf n) m)
          | .shift c _ => affine c
          | .between a b _ => affine a && affine b
          | .lineMeet a b c d => affine a && affine b && affine c && affine d
          | _ => false
        let point : Bool := match (w.elemAt v from_).map unwrap with
          | some (.leaf (.coord _ c), []) => affine c
          | some (.leaf (.node _ c _ a ..), []) => a == .center && affine c
          | _ => false
        held && (still || (moves && !reshaped && w.track.centerAt.isNone && point))

/-- True if the field holds the center of the watched object `n` at every rational time from `from_`
to `upTo` (`steadyFrom`). -/
def steadyIn (p : Prepared K) (l : Lengths) (n : String) (from_ upTo : Rat) : Bool :=
  steadyFrom p l from_ upTo 8 n

/-- The row of a cue, when its clip does something; `held n u` is true when the lengths of the
outline of the object `n` are field values where it is drawn, up to the time `u`
(`Scene.lengthsHeld`), and `steady n a b` when the field holds the center of the object `n` at every
time from `a` to `b` (`steadyIn`). A part of an outline and a place on a path are by length: they
have the reason `length` unless the lengths are held. A custom clip
and a key-frame motion are functions of time: exact, except for the reasons that the motion gives
for its drawing between its key frames, and then exact at its key frames. `part n` is true when
`n` is a part of the text of a node: the typesetter gives the place of a part, so an act that moves
or writes one has the reason `glyphs`. -/
def Cue.row? (held : String → Rat → Bool) (steady : String → Rat → Rat → Bool) (c : Cue K)
    (part : String → Bool := fun _ => false) : Option Row :=
  let spline (r : Rate) : List Why := if r.exact then [] else [.spline]
  match c.clip with
  | .act n a _ r =>
    let len : List Why := match a with
      | .create | .uncreate | .borderThenFill | .fillThenBorder =>
        if part n then [.glyphs] else if held n c.stop then [] else [.length]
      | .trim .. => if held n c.stop then [] else [.length]
      | .turn .. | .slide _ | .scale .. | .shrink .. | .grow .. => if part n then [.glyphs] else []
      | .along p .. => if held p c.stop then [] else [.length]
      | _ => []
    some ⟨c.start, c.stop, n, a.kind, spline r ++ a.whys ++ len, []⟩
  | .set x _ _ r => some ⟨c.start, c.stop, x, "tracked value", spline r, []⟩
  | .camera v (.follow n) _ _ =>
    some ⟨c.start, c.stop, v, "camera follows",
      if steady n c.start c.stop then [] else [.follow], []⟩
  | .camera v _ _ r => some ⟨c.start, c.stop, v, "camera", spline r, []⟩
  | .custom n _ _ => some ⟨c.start, c.stop, n, "function of time", [], []⟩
  | .motion n m =>
    some ⟨c.start, c.stop, n, "key-frame motion", m.between,
      if m.between.isEmpty then [] else m.keys.map (c.start + ·)⟩
  | _ => none

/-- The table of the clips of the scene, in the order of the play: each leaf clip with its times
and with what it is, exact or an illustration with its reasons. -/
def table (s : Scene K) : List Row :=
  let l := s.lengths
  let p := s.prepare
  let objs := s.objects
  let part (n : String) : Bool :=
    !objs.contains n && (splitPart objs.contains n).isSome
  s.cues.filterMap fun c => Cue.row? l.at (steadyIn p l) c part

/-- The illustrations of the scene: for each clip that is one, its start, its object and the
reasons. -/
def inexact (s : Scene K) : List (Rat × String × List Why) :=
  (s.table.filter (!·.exact)).map fun r => (r.start, r.object, r.whys)

/-- What can be said of the picture of a scene at a time: the floating parts that the picture
core finds in the picture itself, and the clips that are illustrations at that time. -/
structure Standing where
  /-- The floating parts of the picture (`Picture.inexact`). -/
  picture : List (String × List Reason) := []
  /-- The clips that are illustrations at the time, each with its object and its reasons. -/
  clips : List (String × List Why) := []
  deriving DecidableEq, Repr

/-- True if the picture at the time is exact: the picture core finds no floating part in it, and
no clip is an illustration then. -/
def Standing.exact (st : Standing) : Bool := st.picture.isEmpty && st.clips.isEmpty

/-- The clips of the scene that are illustrations at the time `t`; the views whose center is only
near the center of the object that their camera follows, or followed last (`Camera.near`); and the
seam of a loop with a crossfade when `t` is inside it. In the seam the writers fade the last picture
out and then the first one in, while `Scene.at t` is the last picture. -/
def floatingAt (s : Scene K) (t : Rat) : List (String × List Why) :=
  let d := s.dur
  let t' := max 0 (min t d)
  let seam : List (String × List Why) := match s.loop with
    | some (.crossfade c) => if d < t && t < d + c then [("seam", [.seam])] else []
    | _ => []
  let rows := (s.table.filter (·.floatingAt t')).map fun r => (r.object, r.whys)
  -- a camera whose center is only near the object that it follows, or followed last
  let st := s.stateAt t'
  let near := (("", st.camera) :: st.insets).filterMap fun (v, c) =>
    if c.near && !rows.contains (v, [.follow]) then some (v, [Why.follow]) else none
  rows ++ near ++ seam

/-- The standing of the picture of the scene at the time `t`. A scene claims that its picture at
`t` is exact only when this is exact. -/
def standingAt (s : Scene K) (t : Rat) : Standing :=
  { picture := (s.at t).inexact, clips := s.floatingAt t }

/-! ### Scenes of free paths under exact moves -/

/-- True if the segment is of a free path: a move, a line or a curve through points that the
author gives. -/
def freeSeg : Seg (Coord K) → Bool
  | .move (.pt _) | .line (.pt _) | .quad (.pt _) (.pt _) | .cubic (.pt _) (.pt _) (.pt _)
  | .conic (.pt _) (.pt _) _ | .close => true
  | _ => false

/-- True if the leaf is a free path: a path of free segments, with no label and no
decoration. -/
def freeLeaf : Leaf K → Bool
  | .path _ (.segs ss _) st [] => ss.all freeSeg && st.decoration.isNone
  | _ => false

/-- True if the element is a free path. -/
def freeElem : Elem K → Bool
  | .leaf l => freeLeaf l
  | .scope .. => false

/-- True if the act is a move or a change of style whose parameters are in the field: under it,
the marks of a free path stay in the field when every turn of the pose is held by the field
(`Scene.turnsHeldAt`). -/
def exactAct : Act K → Bool
  | .turn .. | .slide _ | .scale .. | .apply .. | .shrink .. | .grow .. | .fade _ | .fadeIn
  | .fadeOut | .trim ..
  | .create | .uncreate | .borderThenFill | .fillThenBorder | .paint _ | .setZ _
  | .appear | .vanish => true
  | _ => false

/-- True if the cue is of an exact act. -/
def exactCue (c : Cue K) : Bool :=
  match c.clip with
  | .act _ a _ _ => exactAct a
  | .motion .. | .custom .. => false
  | _ => true

/-- True if the scene is of free paths under exact moves: its stage is a list of free paths, it has
no dependent element, no trail, no named style and no small picture, and every cue of an object is a
turn, a slide, a scaling, a linear map, a fade, a trim, a paint, a change of layer, an entrance or
an exit. For a given scene, `decide` checks it. -/
def exactMoves (s : Scene K) : Bool :=
  s.stage.all freeElem && s.derived.isEmpty && s.trails.isEmpty &&
    s.styles.isEmpty && s.pics.isEmpty &&
    s.prepare.extras.isEmpty && s.prepare.parts.isEmpty &&
    s.prepare.tracks.all fun tr => tr.cues.all exactCue

/-- True if the field holds the move: a turn whose direction it holds (`Scalar.unit?`), and every
translation, scaling and linear map. -/
def Move.held : Move K → Bool
  | .turn q _ => (Scalar.unit? (K := K) q).isSome
  | _ => true

/-- True if, at the time `t`, the field holds every move of the pose of every object of the scene:
then the picture core places its marks at exact positions. Over the rationals, a turn is held at
the times when it is a whole number of quarter turns. -/
def turnsHeldAt (s : Scene K) (t : Rat) : Bool :=
  (s.stateAt t).objs.all fun (_, δ) => δ.pose.all Move.held

end Checks

end Scene

end PILean
