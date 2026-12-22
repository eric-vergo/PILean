/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Marks
import PILean.Scene.Clip

/-!
# The denotation of a scene

`Scene.at : Scene K → Rat → Picture K` is the picture of the scene at each rational time, in
seconds. Every output of a scene (a web file, baked frames, a video, slides) is this function at
some times, drawn by the picture core. The definition uses the arithmetic of the field and of the
rationals only: no floating point, no well-founded recursion. So the kernel evaluates it, and a
theorem can state the picture of a scene at a time.

## How the picture at a time is made

1. The cues of the scene (`Clip.cues`) are put in the order of their starts (`sortCues`).
2. Each object that a cue names has a track: its cues, the center of its element (computed once
   for an element of the stage, at the tracked values for a dependent element), and whether it
   is on the stage at the start (`Scene.prepare`). This does not depend on the time: a baker
   prepares a scene once.
3. At the time `t`, the tracked values are made first, then the cues of a track that have
   started change the object's `Delta` in order, each at the progress of its clip
   (`Cue.applyTo`, `progress`, `Act.step`). A turn or a scaling about the center of its object
   takes the center of the element as it is then (`Track.ctr`). The camera's frame is made the
   same way.
4. The picture is the stage and the dependent elements at the tracked values, with the frame as
   its view, and each object changed by its `Delta` (`Delta.apply`) in one pass
   (`Elem.applyAt`).

A part of a text has a track for each text that its node has (`PartTrack`). An act on a part
belongs to the text that the node has when the act starts, and changes the picture only while the
node has this text: a new text is as it is written.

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
  `Scene.slides`, `Scene.frameTimes`, `Scene.frame'`, `Scene.Closes`.
* `Scene.Problem`, `Scene.problems`: what a scene must not do; `Problem.notBuilt` covers what the
  scene core does not draw yet (a camera that follows, insets).
* `Scene.Row`, `Scene.table`, `Scene.inexact`, `Scene.Standing`, `Scene.standingAt`: what is
  exact and what is an illustration, clip by clip and time by time; `Scene.lengthsHeld` and
  `Scene.lengths` for parts of outlines and places on paths.
* `Scene.exactMoves`, `Scene.turnsHeldAt`: the scenes and the times of `Scene.at_inexact_nil`.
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

/-! ### The center of an object -/

/-- The point of a coordinate that is given by points alone. -/
def coordPt? : Coord K → Option (K × K)
  | .pt p => some p
  | .shift c v => (coordPt? c).map (vadd · v)
  | .corner a b =>
    match coordPt? a, coordPt? b with
    | some p, some q => some (p.1, q.2)
    | _, _ => none
  | .between a b t =>
    match coordPt? a, coordPt? b with
    | some p, some q => some (vlerp p q t)
    | _, _ => none
  | _ => none

/-- The points of a list of coordinates that are all given by points. -/
def coordPts? : List (Coord K) → Option (List (K × K))
  | [] => some []
  | c :: cs =>
    match coordPt? c, coordPts? cs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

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
  /-- The opacity, as a factor of the object's own. -/
  opacity : Rat := 1
  /-- The drawn part of the outline, as two fractions of its length. -/
  trim : Rat × Rat := (0, 1)
  /-- The paints so far: each role with the fraction of the way to it. -/
  paints : List (Role × Rat) := []
  /-- The layer, when an act set it. -/
  layer : Option Layer := none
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

section Acts

variable [Scalar K]

/-- The delta with the move `m` after its pose. -/
def Delta.move (δ : Delta K) (m : Move K) : Delta K := { δ with pose := pushMove m δ.pose }

/-- The center of an act on the object whose center on the stage is `c₀` and whose state is `δ`:
the center that the act gives, or `c₀` moved by the pose so far. When the field does not hold
the moved center, it is `c₀` (the origin for no `c₀`), and `Scene.problems` reports the act. -/
def Delta.center (δ : Delta K) (c₀ : Option (K × K)) (own : Option (K × K)) : K × K :=
  own.getD ((c₀.bind (poseImage? δ.pose)).getD (c₀.getD origin))

/-- The state of an object after the act `a` at the progress `p`, from the state `δ`; `c₀` is
the center of the object on the stage. The target of a replacement is changed by `Act.stepOther`. -/
def Act.step (c₀ : Option (K × K)) (a : Act K) (p : Rat) (δ : Delta K) : Delta K :=
  let ofRat : Rat → K := Scalar.ofRat
  match a with
  | .turn q c => δ.move (.turn (q * p) (δ.center c₀ c))
  | .slide v => δ.move (.shift (ofRat p * v.1, ofRat p * v.2))
  | .scale k c => δ.move (.scale (ofRat (1 + (k - 1) * p)) (δ.center c₀ c))
  | .apply a b c d =>
    δ.move (.matrix (ofRat (1 - p) + ofRat p * a) (ofRat p * b) (ofRat p * c)
      (ofRat (1 - p) + ofRat p * d))
  | .along path lo hi => { δ with place := some (path, lo + (hi - lo) * p) }
  | .fade to => { δ with opacity := δ.opacity + (to - δ.opacity) * p }
  | .fadeIn => { δ with present := true, opacity := p }
  | .fadeOut => { δ with opacity := δ.opacity * (1 - p) }
  | .trim lo hi =>
    { δ with trim := (δ.trim.1 + (lo - δ.trim.1) * p, δ.trim.2 + (hi - δ.trim.2) * p) }
  | .create => { δ with present := true, trim := (0, p) }
  | .uncreate => { δ with trim := (δ.trim.1, δ.trim.1 + (δ.trim.2 - δ.trim.1) * (1 - p)) }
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

/-- The frame after the camera act at the progress `p`. A camera that follows an object leaves
the frame as it is here: the camera package gives it. -/
def CameraAct.apply (a : CameraAct) (p : Rat) (f : Frame) : Frame :=
  match a with
  | .to c h =>
    let zoom := (1 - p) / f.height + p / h
    { f with center := (f.center.1 + p * (c.1 - f.center.1), f.center.2 + p * (c.2 - f.center.2))
             height := if zoom = 0 then f.height else 1 / zoom }
  | .pan v => { f with center := (f.center.1 + p * v.1, f.center.2 + p * v.2) }
  | .zoom k => if 1 + (k - 1) * p = 0 then f else { f with height := f.height / (1 + (k - 1) * p) }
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

/-- The cue as an act on an object, when it is one. -/
def Cue.act? (c : Cue K) : Option (ActCue K) :=
  match c.clip with
  | .act m a d r => some ⟨c.start, m, a, d, r⟩
  | _ => none

/-- The cue of an act on an object. -/
def ActCue.cue (a : ActCue K) : Cue K := ⟨a.start, .act a.target a.act a.dur a.rate⟩

/-- The state of the object `n` after the act `a` of another object at the progress `p`, from the
state `δ`: the target of a replacement enters. -/
def Act.stepOther (n : String) (a : Act K) (p : Rat) (δ : Delta K) : Delta K :=
  match a with
  | .replace b how =>
    if b != n then δ
    else if p == 0 || p == 1 then { δ with present := true, opacity := p }
    else { δ with present := true, opacity := 1, enters := some (b, p, how) }
  | _ => δ

/-- The state of the object `n` after the cue at the time `t`, from the state `δ`; `ctr δ` is
the center of the object's shape in the state `δ`, before its pose. A cue that has not started,
and a cue of another object, changes nothing. -/
def Cue.applyTo [Scalar K] (n : String) (ctr : Delta K → Option (K × K)) (t : Rat) (c : Cue K)
    (δ : Delta K) : Delta K :=
  if t < c.start then δ
  else match c.clip with
    | .act m a d r =>
      let p := progress c.start d r t
      if m == n then a.step (ctr δ) p δ
      else a.stepOther n p δ
    | .custom m d f =>
      if m == n then
        { δ with present := true, text := none, era := δ.era + 1,
                 shape := some (f (min (t - c.start) (max d 0))) }
      else δ
    | .motion m e =>
      if m == n then
        { δ with present := true, text := none, era := δ.era + 1,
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

/-- True if the object `n` is on the stage before its cues `cues`: its first cue is not one by which
it enters. -/
def presentBefore (n : String) (cues : List (Cue K)) : Bool :=
  match (cues.head?.map (·.clip) : Option (Clip K)) with
  | some (.act m a _ _) => m == n && !a.enters
  | some (.motion ..) | some (.custom ..) => false
  | _ => true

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
  /-- The objects of motions and of custom clips that the stage does not have: each is an
  element of its own after the stage, empty until its clip starts. -/
  extras : List String
  /-- The parts of texts of nodes that a cue names (a name that no element has and that is under
  the id of an element), for each text of the node. -/
  parts : List (PartTrack K)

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

/-- The times of the frames of a baked output at `fps` frames per second: `i / fps` for each
frame `i` that starts before the end of the cycle, and at least the frame at 0 (a scene of no
duration has one frame). -/
def frameTimes (fps : Nat := s.fps) : List Rat :=
  let f := max fps 1
  (List.range (max 1 (s.cycle * f).ceil.toNat)).map fun i : Nat => (i : Rat) / (f : Rat)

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
    title := s.title
    description := s.description }

/-- The objects of the scene, each with its element at the start: the named elements of its
stage and of its dependent elements. -/
def targets : List (String × Elem K) :=
  let v (x : String) : Rat := (s.trackers.lookup x).getD 0
  targetsList {} 0 (s.stage ++ s.derived.map (· v))

/-- The scene made ready: its cues in the order of their starts, by object, by tracked value and
for the camera. An object whose first cue is an entrance, the target of a replacement, and the
object of a motion or of a custom clip are not on the stage at the start. -/
def prepare : Prepared K :=
  let sorted := sortCues s.cues
  let targets := s.targets
  let onStage := targetsList {} 0 s.stage
  let partOf (n : String) : Option (String × String) :=
    if (targets.lookup n).isSome then none
    else splitPart (fun m => (targets.lookup m).isSome) n
  let names := dedupNames (sorted.flatMap Cue.names) []
  let track (n : String) : Track K :=
    let cues := sorted.filter fun c => c.names.contains n
    let present := presentBefore n cues
    let (center, centerAt) : Option (K × K) × Option ((String → Rat) → Option (K × K)) :=
      match onStage.lookup n with
      | some e => (centerOf? e, none)
      | none => (none, some fun v =>
          ((targetsList {} 0 (s.stage ++ s.derived.map (· v))).lookup n).bind centerOf?)
    { name := n, center, centerAt, present, cues }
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
                     present := era != 0 || presentBefore n cues } }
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
    extras := dedupNames (sorted.filterMap fun c =>
      match c.clip with
      | .motion n _ | .custom n _ _ => if (targets.lookup n).isSome then none else some n
      | _ => none) []
    parts := names.flatMap fun n =>
      match partOf n with
      | some (node, part) => partTracks n node part
      | none => [] }

end Denotation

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
  /-- The frame of the camera. -/
  frame : Frame := {}
  /-- The objects that are elements of their own after the stage (`Prepared.extras`). -/
  extras : List String := []
  /-- The parts of texts of nodes that a cue names, for each text (`Prepared.parts`). -/
  parts : List (PartState K) := []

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
  (tr.after v t ((tr.cues.zipIdx.filter (!ended ·)).map (·.1)) (δ.withLook δ.look.renewed)).look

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

/-- The element with the opacity `o` as a factor of its own: of a leaf in its style, of a scope
as one whole. -/
def fadeElem (o : Rat) (e : Elem K) : Elem K :=
  e.onElement fun
    | .leaf l =>
      .leaf (Elem.mapStyle.go (fun st => { st with opacity := some (o * st.opacity.getD 1) }) l)
    | .scope sc body => .scope { sc with opacity := some (o * sc.opacity.getD 1) } body

/-- The node with the text `tex`, in mathematics mode, and without styles of parts: they are those
of the text before. -/
def withText (tex : String) (e : Elem K) : Elem K :=
  e.onElement fun
    | .leaf (.node n pos _ a st ls _) => .leaf (.node n pos ("$" ++ tex ++ "$") a st ls)
    | e => e

/-- The style with the paints applied to its line, its flat fill and its text (the ink of a line
and of a text that the style does not set is the ink of the theme). -/
def paintStyle (paints : List (Role × Rat)) (st : StyleDelta) : StyleDelta :=
  let mix (i : Ink) : Ink :=
    paints.foldl (fun i (r, p) => if p == 1 then .role r else .mix i (.role r) p) i
  { st with
    stroke := some (mix (st.stroke.getD .ink))
    fill := st.fill.map fun
      | .flat i solid => .flat (mix i) solid
      | f => f
    textInk := some (mix (st.textInk.getD .ink)) }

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

/-- The element with the paints of the state. -/
def Delta.painted (δ : Delta K) (e : Elem K) : Elem K :=
  if δ.paints.isEmpty then e else e.mapStyle (paintStyle δ.paints)

/-- The element with the drawn part of its outline as the state has it; its fill has the
opacity of the drawn fraction. -/
def Delta.trimmed (δ : Delta K) (e : Elem K) : Elem K :=
  if δ.trim == (0, 1) then e
  else e.mapStyle fun st =>
    { st with trim := some δ.trim
              fillOpacity := some ((δ.trim.2 - δ.trim.1) * st.fillOpacity.getD 1) }

/-- The element on the layer of the state. -/
def Delta.layered (δ : Delta K) (e : Elem K) : Elem K :=
  match δ.layer with
  | some l => e.mapStyle fun st => { st with layer := some l }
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

/-- The node with the states `ps` of the parts of its text, each under the name of the part. `ink`
is the ink that the text has from the scopes around the node. The renderer reports a part that the
text does not have. -/
def withParts (ps : List (String × Delta K)) (ink : Option Ink) (e : Elem K) : Elem K :=
  if ps.isEmpty then e
  else match nodeText? e with
    | none => e
    | some (_, st) =>
      let ink := (st.textInk.or ink).getD .ink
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

/-- What an object has beside its own state: the states of the parts of its text, the ink that its
text has from the scopes around it, and the end of the names that a change needs. -/
structure Beside (K : Type) where
  /-- The parts of the text that the object has, each by its name in the text. -/
  parts : List (String × Delta K) := []
  /-- The ink of the scopes. -/
  ink : Option Ink := none
  /-- What is put after the name of an object for the names inside its new shape, while both shapes
  are drawn: no object of the picture has a name that ends so (`freshEnd`). -/
  fresh : String := "'"

/-- The element with the paints, the drawn part and the layer of the state. -/
def Delta.dressed (δ : Delta K) (e : Elem K) : Elem K := δ.layered (δ.trimmed (δ.painted e))

/-- True if a change runs whose two shapes have two looks: each then has its own opacity. -/
def Delta.twoLooks (δ : Delta K) : Bool :=
  δ.next.isSome && (δ.morph.isSome || δ.textTo.isSome)

/-- The new shape `e` of a change that runs, with its look. -/
def Delta.arriving (δ : Delta K) (e : Elem K) : Elem K :=
  match δ.next with
  | some l => let δ := δ.withLook l; δ.faded (δ.dressed e)
  | none => δ.dressed e

/-- The element of the object `id` with its shape, its text and its parts, and with the change of
its shape or of its text that runs. The shape that the object leaves has the paints, the
opacity and the drawn part of the state and the states of its parts, and the new one has its own
(`Delta.next`): the change blends the one into the other. The layer is that of both. -/
def Delta.reshape (id : String) (δ : Delta K) (by_ : Beside K) (e : Elem K) : Elem K :=
  let own := δ.shaped id e
  let a := withParts by_.parts by_.ink (δ.dressed own)
  let a := if δ.twoLooks then δ.faded a else a
  let name := lastSegment id ++ by_.fresh
  let e := match δ.textTo with
    | some (tex, p, keys, q) =>
      morphElem (id ++ " text") name a (δ.arriving ((withText tex own).named "")) p
        { kind := .formula keys, turn := q }
    | none =>
      match δ.morph with
      | some (to, p, how) => morphElem (id ++ " shape") name a (δ.arriving (to.named "")) p how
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
jump when the object exits. -/
def Delta.apply (id : String) (δ : Delta K) (e : Elem K) (by_ : Beside K := {}) : Elem K :=
  if !δ.visible then applyPose δ.pose δ.place (fadeElem 0 (δ.shaped id e))
  else
    let e := δ.reshape id by_ e
    δ.replaced (applyPose δ.pose δ.place (if δ.twoLooks then e else δ.faded e))

mutual

/-- The element (element number `i` of the scope at `w`) with each named element inside it, and
itself, changed by the function that `look` gives for its id. -/
def Elem.applyAt (look : String → Option (Elem K → Elem K)) (w : Where) (i : Nat) :
    Elem K → Elem K
  | .leaf l =>
    if validSegment l.name then
      match look (w.idOf l.name i) with
      | some f => f (.leaf l)
      | none => .leaf l
    else .leaf l
  | .scope sc body =>
    let inner : Elem K := match w.depth with
      | 0 => .scope sc body
      | _ + 1 => .scope sc (Elem.applyListAt look (w.enter sc.name i) 0 body)
    if validSegment sc.name then
      match look (w.idOf sc.name i) with
      | some f => f inner
      | none => inner
    else inner

/-- The elements, numbered from `i`, each changed (`Elem.applyAt`). -/
def Elem.applyListAt (look : String → Option (Elem K → Elem K)) (w : Where) (i : Nat) :
    List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Elem.applyAt look w i e :: Elem.applyListAt look w (i + 1) es

end

/-- The tracked values of the prepared scene at the time `t`, as a function (0 for a name that is
not tracked). -/
def Prepared.valueFn (p : Prepared K) (t : Rat) : String → Rat :=
  let values := p.values.map fun (x, v, cs) => (x, valueOf v cs t)
  fun x => (values.lookup x).getD 0

/-- The state of the prepared scene at the time `t` of the scene, for a camera whose frame
starts as `frame`. -/
def Prepared.stateAt (p : Prepared K) (frame : Frame) (t : Rat) : State K :=
  let v := p.valueFn t
  { objs := p.tracks.map fun tr => (tr.name, tr.at v t)
    parts := p.parts.map fun q =>
      { id := q.track.name, node := q.node, part := q.part, era := q.era
        delta := if t < q.since then {} else q.track.at v t }
    values := p.values.map fun (x, v, cs) => (x, valueOf v cs t)
    frame := frameOf frame p.camera t
    extras := p.extras }

mutual

/-- The ink that the text of the element with the id `id` has from the scopes around it, when the
element is in `e` (element number `i` of the scope at `w`, with the ink `ink` around it). -/
def inkAround (id : String) (w : Where) (i : Nat) (ink : Option Ink) : Elem K → Option Ink
  | .leaf l => if w.idOf l.name i == id then ink else none
  | .scope s body =>
    if validSegment s.name && w.idOf s.name i == id then ink
    else match w.depth with
      | 0 => none
      | _ + 1 => inkAroundList id (w.enter s.name i) 0 (s.style.textInk.or ink) body

/-- The ink around the element with the id `id` in the elements, numbered from `i`. -/
def inkAroundList (id : String) (w : Where) (i : Nat) (ink : Option Ink) :
    List (Elem K) → Option Ink
  | [] => none
  | e :: es => (inkAround id w i ink e).or (inkAroundList id w (i + 1) ink es)

end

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
  let look (id : String) : Option (Elem K → Elem K) :=
    match objs.lookup id, parts.filter (·.node == id) with
    | none, [] => none
    | some δ, [] => some fun e => δ.apply id e { fresh }
    | δ?, ps =>
      let δ := δ?.getD {}
      let mine := (ps.filter (·.era == δ.era)).map fun p => (p.part, p.delta)
      let ink := inkAroundList id {} 0 none pic.elems
      some fun e => δ.apply id e { parts := mine, ink, fresh }
  { pic with elems := Elem.applyListAt look {} 0 pic.elems }

end Apply

section Denotation

variable {K : Type} [Scalar K] (s : Scene K)

/-- The state of the scene at the time `t`: for each object, each tracked value and the camera,
the cues that have started, applied in the order of their starts. A time before 0 gives the
first state, and a time after the end gives the last. -/
def stateAt (t : Rat) : State K := s.prepare.stateAt s.frame (s.clampTime t)

/-- The picture of the scene in the state `st`: the stage and the dependent elements at the
tracked values, then an empty element for each object of a motion or of a custom clip that the
stage does not have, with each object changed by its state. -/
def pictureOf (st : State K) : Picture K :=
  let base := s.basePicture (fun x => (st.values.lookup x).getD 0) st.frame
  applyDeltas st.objs st.parts
    { base with elems := base.elems ++ st.extras.map fun n => .scope { name := n } [] }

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

/-- The slides: the name, the caption and the picture of each pause point. -/
def slides : List (String × String × Picture K) :=
  s.pauses.map fun (n, t, caption) => (n, caption, s.at t)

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
  /-- A clip at the time `at_` that a combinator could not make, with the reason. -/
  | invalid (at_ : Rat) (why : String)
  /-- A turn or a scaling at the time `at_` names no center, and the coordinates of the object
  `n` do not give one in the field. -/
  | noCenter (at_ : Rat) (n : String)
  /-- An act at the time `at_` on the part `n` of the text of a node that a part does not take
  (`Act.onPart`). -/
  | partAct (at_ : Rat) (n : String)
  /-- A value of a clip at the time `at_` is outside its range: `what` says which. -/
  | badValue (at_ : Rat) (what : String)
  /-- A clip at the time `at_`, or the scene, asks for something that the scene core does not
  draw: `what` says what. -/
  | notBuilt (at_ : Rat) (what : String)
  /-- The scene loops with a cut and does not end as it starts. -/
  | notClosed
  deriving DecidableEq, Repr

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
    | _ => [(n, a.channel)]
  | .motion n _ | .custom n _ _ => [(n, .shape)]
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
  let scene : List Problem :=
    (if 0 < s.frame.height && 0 < s.frame.aspect then []
      else [.badValue 0 "the height or the aspect of the frame of the camera"]) ++
    (if s.insets.isEmpty then [] else [.notBuilt 0 "an inset"])
  let perCue := cs.zipIdx.flatMap fun (c, i) =>
    match c.clip with
    | .act n a d r =>
      (if known n then []
        else match partOf n with
          | some (node, part) =>
            if !hasPartAt node part c i then [.unknownObject c.start n]
            else if a.onPart then [] else [.partAct c.start n]
          | none => [.unknownObject c.start n]) ++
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
        | .along p lo hi =>
          (if known p then [] else [.unknownObject c.start p]) ++
            (if unit01 lo && unit01 hi then [] else [.badValue c.start "a fraction of a path"])
        | .turn _ none | .scale _ none =>
          let tr := ((prep.tracks.find? (·.name == n)).orElse fun _ =>
            (prep.parts.find? fun q => q.track.name == n &&
              q.era == eraOf (textChanges cs q.node) c i).map (·.track)).getD { name := n }
          let δ := tr.at (valuesAt c.start) c.start
          if ((tr.ctr (valuesAt c.start) δ).bind (poseImage? δ.pose)).isSome && !turnsWith i n c
          then [] else [.noCenter c.start n]
        | .fade to => if unit01 to then [] else [.badValue c.start "an opacity"]
        | .trim lo hi =>
          if 0 ≤ lo && lo ≤ hi && hi ≤ 1 then [] else [.badValue c.start "a drawn part"]
        | _ => []) ++ durRate c d r
    | .set x _ d r =>
      (if (s.trackers.lookup x).isSome then [] else [.unknownTracker c.start x]) ++ durRate c d r
    | .camera v a d r =>
      (if v == "" then [] else
        (if s.insets.any (·.name == v) then [] else [.unknownObject c.start v]) ++
          [.notBuilt c.start "a camera move of an inset"]) ++
      (match a with
        | .follow n =>
          (if known n then [] else [.unknownObject c.start n]) ++
            [.notBuilt c.start "a camera that follows an object"]
        | .to _ h => if 0 < h then [] else [.badValue c.start "a height of the camera"]
        | .zoom k => if 0 < k then [] else [.badValue c.start "a zoom"]
        | .pan _ => []) ++ durRate c d r
    | .custom _ d _ => if d < 0 then [.negative c.start] else []
    | .motion _ m =>
      (if m.dur < 0 then [.negative c.start] else []) ++
        (if m.keys.all fun k => 0 ≤ k && k ≤ m.dur then []
          else [.badValue c.start "a key time of a motion"])
    | .invalid why _ => [.invalid c.start why]
    | _ => []
  let acts : List (String × Channel × Rat × Rat) := cs.flatMap fun c =>
    (c.touches.filter (·.2 != .pose)).map fun (n, ch) => (n, ch, c.start, c.stop)
  let overlaps := acts.zipIdx.flatMap fun ((n, ch, a, b), i) =>
    (acts.drop (i + 1)).filterMap fun (n', ch', a', b') =>
      if ch == ch' && related ch n n' && runTogether a b a' b' then
        some (.overlap n ch (max a a'))
      else none
  let names := s.pauses.map (·.1)
  let dups := (names.zipIdx.filter fun (n, i) => (names.take i).contains n).map
    fun (n, _) => Problem.duplicatePause n
  scene ++ perCue ++ overlaps ++ dups

/-- The problems of the scene, and the problem of a loop with a cut that does not close. -/
def check [DecidableEq K] (s : Scene K) : List Problem :=
  s.problems ++ if s.loop = some .cut ∧ ¬ s.Closes then [.notClosed] else []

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
parameters in the field that a theorem can state. -/
def Row.exact (r : Row) : Bool := r.whys.isEmpty

/-- True if the clip of the row is an illustration at the time `t`: it has a reason, and `t` is
strictly inside it and is not one of its exact times. At its start and at its end every clip is
exact. -/
def Row.floatingAt (r : Row) (t : Rat) : Bool :=
  !r.whys.isEmpty && r.start < t && t < r.stop && !r.keys.contains t

/-- True if the outline of the element is one path of straight segments between points whose
lengths the field holds: the point at every rational fraction of its length is then exact in the
coordinates of the element. `Scene.lengthsHeld` asks in addition that the transformations around
it keep the ratios of lengths. -/
def Elem.lengthsHeld : Elem K → Bool
  | .leaf (.path _ p _ _) =>
    match p.traverse coordPt? with
    | some q =>
      match q.lengths? with
      | some ls => ls.all (·.arcs.isEmpty)
      | none => false
    | none => false
  | _ => false

/-- True if the act changes the shape or the lengths of its object: a morph, a replacement, a
change into another element, a change of text, a linear map. -/
def Act.changesLengths {K : Type} : Act K → Bool
  | .morph .. | .replace .. | .become _ | .matchTo .. | .apply .. => true
  | _ => false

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

mutual

/-- The objects of the element (element number `i` of the scope at `w`), as `targetsOf` lists
them, each with `true` when its lengths are field values where it is drawn: it is one path of
straight segments whose lengths the field holds (`Elem.lengthsHeld`), and every step of the scopes
and the wrappers around it keeps the ratios of lengths (`keepsRatios`). `kept` is true when the
steps around the element do. -/
def heldOf (w : Where) (i : Nat) (kept : Bool) : Elem K → List (String × Bool)
  | .leaf l =>
    if validSegment l.name then [(w.idOf l.name i, kept && Elem.lengthsHeld (.leaf l))] else []
  | .scope s body =>
    (if validSegment s.name then [(w.idOf s.name i, false)] else []) ++
      match w.depth with
      | 0 => []
      | _ + 1 => heldList (w.enter s.name i) 0 (kept && s.xform.steps.all keepsRatios) body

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
  held := ((heldList {} 0 true s.stage).filter (·.2)).map (·.1)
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

/-- The row of a cue, when its clip does something; `held n u` is true when the lengths of the
outline of the object `n` are field values where it is drawn, up to the time `u`
(`Scene.lengthsHeld`). A part of an outline and a place on a path are by length: they have the
reason `length` unless the lengths are held. A custom clip
and a key-frame motion are functions of time: exact, except for the reasons that the motion gives
for its drawing between its key frames, and then exact at its key frames. `part n` is true when
`n` is a part of the text of a node: the typesetter gives the place of a part, so an act that moves
or writes one has the reason `glyphs`. -/
def Cue.row? (held : String → Rat → Bool) (c : Cue K) (part : String → Bool := fun _ => false) :
    Option Row :=
  let spline (r : Rate) : List Why := if r.exact then [] else [.spline]
  match c.clip with
  | .act n a _ r =>
    let len : List Why := match a with
      | .create | .uncreate => if part n then [.glyphs] else if held n c.stop then [] else [.length]
      | .trim .. => if held n c.stop then [] else [.length]
      | .turn .. | .slide _ | .scale .. => if part n then [.glyphs] else []
      | .along p .. => if held p c.stop then [] else [.length]
      | _ => []
    some ⟨c.start, c.stop, n, a.kind, spline r ++ a.whys ++ len, []⟩
  | .set x _ _ r => some ⟨c.start, c.stop, x, "tracked value", spline r, []⟩
  | .camera v (.follow _) _ _ => some ⟨c.start, c.stop, v, "camera follows", [.follow], []⟩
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
  let objs := s.objects
  let part (n : String) : Bool :=
    !objs.contains n && (splitPart objs.contains n).isSome
  s.cues.filterMap fun c => Cue.row? l.at c part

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

/-- The clips of the scene that are illustrations at the time `t`, and the seam of a loop with a
crossfade when `t` is inside it: there the writers blend the last and the first picture, while
`Scene.at t` is the last picture. -/
def floatingAt (s : Scene K) (t : Rat) : List (String × List Why) :=
  let d := s.dur
  let t' := max 0 (min t d)
  let seam : List (String × List Why) := match s.loop with
    | some (.crossfade c) => if d < t && t < d + c then [("seam", [.seam])] else []
    | _ => []
  (s.table.filter (·.floatingAt t')).map (fun r => (r.object, r.whys)) ++ seam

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
  | .turn .. | .slide _ | .scale .. | .apply .. | .fade _ | .fadeIn | .fadeOut | .trim ..
  | .create | .uncreate | .paint _ | .setZ _ | .appear | .vanish => true
  | _ => false

/-- True if the cue is of an exact act. -/
def exactCue (c : Cue K) : Bool :=
  match c.clip with
  | .act _ a _ _ => exactAct a
  | .motion .. | .custom .. => false
  | _ => true

/-- True if the scene is of free paths under exact moves: its stage is a list of free paths, it
has no dependent element, no named style and no small picture, and every cue of an object is a
turn, a slide, a scaling, a linear map, a fade, a trim, a paint, a change of layer, an entrance
or an exit. For a given scene, `decide` checks it. -/
def exactMoves (s : Scene K) : Bool :=
  s.stage.all freeElem && s.derived.isEmpty && s.styles.isEmpty && s.pics.isEmpty &&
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
