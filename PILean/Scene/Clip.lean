/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Basic

/-!
# Clips: times and combinators

The duration of a clip and the start of every clip inside it are functions of the structure of
the clip alone (`Clip.dur`, `Clip.cues`): a rate never changes a start or an end.

The combinators make clips from clips. A sequence, clips together and clips with lagged starts
are constructors of `Clip`. This module adds the changes of a clip: a new duration
(`Clip.during`, `Clip.stretch`, `Clip.speed`), a rate (`Clip.rate`), a repetition
(`Clip.repeated`) and the clip backward (`Clip.reverse`).

## Main definitions

* `Clip.dur`, `Clip.sumDur`, `Clip.maxDur`, `Clip.lagDur`: durations.
* `Cue`, `Clip.cues`: the leaf clips of a clip with their starts.
* `Clip.faults`: negative waits and lags, which no cue shows.
* `Clip.spansSeq`, `Clip.lagStarts`, `Tile`: the times of the clips of a group.
* `Clip.mapLeaves`, `Clip.withDur`, `Clip.stretch`, `Clip.during`, `Clip.speed`, `Clip.rate`,
  `Clip.repeated`.
* `Act.inverse?`, `CameraAct.inverse?`, `Clip.reverse`.
-/

namespace PILean.Scene

open Picture Vec

variable {K : Type}

/-! ### Durations and starts -/

mutual

/-- The duration of the clip in seconds. -/
def Clip.dur : Clip K → Rat
  | .act _ _ d _ | .set _ _ d _ | .camera _ _ d _ | .wait d | .custom _ d _ => max d 0
  | .pause .. => 0
  | .seq cs => Clip.sumDur cs
  | .par cs => Clip.maxDur cs
  | .lag r cs => Clip.lagDur (max r 0) cs
  | .times n c => n * c.dur
  | .motion _ m => max m.dur 0
  | .invalid _ c => c.dur

/-- The duration of the clips one after the other. -/
def Clip.sumDur : List (Clip K) → Rat
  | [] => 0
  | c :: cs => c.dur + Clip.sumDur cs

/-- The duration of the clips together. -/
def Clip.maxDur : List (Clip K) → Rat
  | [] => 0
  | c :: cs => max c.dur (Clip.maxDur cs)

/-- The duration of the clips with lagged starts of the ratio `r`. -/
def Clip.lagDur (r : Rat) : List (Clip K) → Rat
  | [] => 0
  | c :: cs => max c.dur (r * c.dur + Clip.lagDur r cs)

end

/-- A leaf clip with its start: an act, a change of a tracked value, a camera move, a pause
point, a motion, a custom clip or an invalid clip, at `start` seconds from the start of the
scene. -/
structure Cue (K : Type) where
  /-- The start, in seconds. -/
  start : Rat
  /-- The clip, which is not a group of clips. -/
  clip : Clip K

/-- The end of the cue, in seconds. -/
def Cue.stop (c : Cue K) : Rat := c.start + c.clip.dur

/-- The cue moved by `d` seconds. -/
def Cue.delay (d : Rat) (q : Cue K) : Cue K := { q with start := q.start + d }

mutual

/-- The cues of the clip when it starts at `s`: its leaf clips with their starts, in the order of
the clip. A wait has no cue. -/
def Clip.cues (s : Rat) : Clip K → List (Cue K)
  | .seq cs => Clip.cuesSeq s cs
  | .par cs => Clip.cuesPar s cs
  | .lag r cs => Clip.cuesLag (max r 0) s cs
  | .times n c =>
    (List.range n).flatMap fun (i : Nat) => (c.cues 0).map (Cue.delay (s + (i : Rat) * c.dur))
  | .wait _ => []
  | c => [⟨s, c⟩]

/-- The cues of the clips one after the other from `s`. -/
def Clip.cuesSeq (s : Rat) : List (Clip K) → List (Cue K)
  | [] => []
  | c :: cs => c.cues s ++ Clip.cuesSeq (s + c.dur) cs

/-- The cues of the clips together from `s`. -/
def Clip.cuesPar (s : Rat) : List (Clip K) → List (Cue K)
  | [] => []
  | c :: cs => c.cues s ++ Clip.cuesPar s cs

/-- The cues of the clips with lagged starts of the ratio `r` from `s`. -/
def Clip.cuesLag (r s : Rat) : List (Clip K) → List (Cue K)
  | [] => []
  | c :: cs => c.cues s ++ Clip.cuesLag r (s + r * c.dur) cs

end

/-- What is wrong with a clip or a group of clips that leaves no trace in its cues. -/
inductive Clip.Fault where
  /-- A wait of a negative duration, which takes no time. -/
  | wait
  /-- Clips with lagged starts of a negative ratio, which start together. -/
  | lag
  deriving DecidableEq, Repr

mutual

/-- The faults of the clip when it starts at `s`, each with its time: the waits of a negative
duration and the groups of a negative lag. -/
def Clip.faults (s : Rat) : Clip K → List (Rat × Clip.Fault)
  | .wait d => if d < 0 then [(s, .wait)] else []
  | .seq cs => Clip.faultsSeq s cs
  | .par cs => Clip.faultsLag 0 s cs
  | .lag r cs => (if r < 0 then [(s, .lag)] else []) ++ Clip.faultsLag (max r 0) s cs
  | .times n c => if n = 0 then [] else c.faults s
  | .invalid _ c => c.faults s
  | _ => []

/-- The faults of the clips one after the other from `s`. -/
def Clip.faultsSeq (s : Rat) : List (Clip K) → List (Rat × Clip.Fault)
  | [] => []
  | c :: cs => c.faults s ++ Clip.faultsSeq (s + c.dur) cs

/-- The faults of the clips with lagged starts of the ratio `r` from `s`. -/
def Clip.faultsLag (r s : Rat) : List (Clip K) → List (Rat × Clip.Fault)
  | [] => []
  | c :: cs => c.faults s ++ Clip.faultsLag r (s + r * c.dur) cs

end

/-- The start and the end of each clip of a sequence that starts at `s`. -/
def Clip.spansSeq (s : Rat) : List (Clip K) → List (Rat × Rat)
  | [] => []
  | c :: cs => (s, s + c.dur) :: Clip.spansSeq (s + c.dur) cs

/-- The start of each clip of a lagged group of the ratio `r` that starts at `s`. -/
def Clip.lagStarts (r s : Rat) : List (Clip K) → List Rat
  | [] => []
  | c :: cs => s :: Clip.lagStarts r (s + r * c.dur) cs

/-- The property that the spans tile the time from `a` to `b`: the first starts at `a`, each
starts where the one before it ends, none ends before it starts, and the last ends at `b`. -/
inductive Tile : Rat → List (Rat × Rat) → Rat → Prop where
  /-- No span tiles the time from `a` to `a`. -/
  | nil (a : Rat) : Tile a [] a
  /-- A span from `a` to `b`, then spans that tile the time from `b` to `c`. -/
  | cons {a b c : Rat} {rest : List (Rat × Rat)} : a ≤ b → Tile b rest c →
      Tile a ((a, b) :: rest) c

/-! ### Changes of a clip -/

mutual

/-- The clip with `f` applied to each of its leaf clips. -/
def Clip.mapLeaves (f : Clip K → Clip K) : Clip K → Clip K
  | .seq cs => .seq (Clip.mapLeavesList f cs)
  | .par cs => .par (Clip.mapLeavesList f cs)
  | .lag r cs => .lag r (Clip.mapLeavesList f cs)
  | .times n c => .times n (c.mapLeaves f)
  | .invalid w c => .invalid w (c.mapLeaves f)
  | c => f c

/-- The clips with `f` applied to each of their leaf clips. -/
def Clip.mapLeavesList (f : Clip K → Clip K) : List (Clip K) → List (Clip K)
  | [] => []
  | c :: cs => c.mapLeaves f :: Clip.mapLeavesList f cs

end

/-- The leaf clip with the duration `d` (a pause point is unchanged; a motion and a custom clip
run through their own time at another speed). -/
def Clip.withDur (d : Rat) : Clip K → Clip K
  | .act n a _ r => .act n a d r
  | .set x v _ r => .set x v d r
  | .camera v a _ r => .camera v a d r
  | .wait _ => .wait d
  | .custom n d₀ f => .custom n d (fun t => if d ≤ 0 then f d₀ else f (t * d₀ / d))
  | .motion n m =>
    .motion n { dur := d, keys := if m.dur ≤ 0 then m.keys else m.keys.map (· * d / m.dur),
                draw := fun t => if d ≤ 0 then m.draw m.dur else m.draw (t * m.dur / d) }
  | c => c

/-- The clip with every duration multiplied by `k`. -/
def Clip.stretch (c : Clip K) (k : Rat) : Clip K :=
  c.mapLeaves fun l => l.withDur (k * l.dur)

/-- The clip in `d` seconds: a leaf clip takes `d` seconds, and a group of clips is stretched to
`d` seconds. -/
def Clip.during (c : Clip K) (d : Rat) : Clip K :=
  match c with
  | .seq _ | .par _ | .lag .. | .times .. | .invalid .. =>
    if c.dur = 0 then c else c.stretch (d / c.dur)
  | c => c.withDur d

/-- The clip at `k` times its speed: every duration divided by `k`. A speed that is not positive
is a problem of the scene. -/
def Clip.speed (c : Clip K) (k : Rat) : Clip K :=
  if 0 < k then c.stretch (1 / k) else .invalid "a speed that is not positive" c

/-- The clip with the rate `r` for each of its acts, tracked values and camera moves. -/
def Clip.rate (c : Clip K) (r : Rate) : Clip K :=
  c.mapLeaves fun
    | .act n a d _ => .act n a d r
    | .set x v d _ => .set x v d r
    | .camera v a d _ => .camera v a d r
    | l => l

/-- The clip `n` times, one after the other. -/
def Clip.repeated (c : Clip K) (n : Nat) : Clip K := .times n c

/-- `a ++ b` is `a`, then `b`. -/
instance : Append (Clip K) := ⟨fun a b => .seq [a, b]⟩

/-- `a ∥ b` is `a` and `b` together. -/
scoped infixl:60 " ∥ " => fun a b => Clip.par [a, b]

/-! ### A clip backward -/

/-- True if the act changes its object at the start of its clip, with no transition: `appear`,
`vanish`, `become`, a change of layer. -/
def Act.instant : Act K → Bool
  | .appear | .vanish | .become _ | .setZ _ | .offPath .. => true
  | _ => false

/-- The act that undoes `a` when its rate ended at 1: the exit of an entrance, the entrance of an
exit, the move along a path back to its start (which `Act.offPath` then ends), the growth after a
shrinking. `none` for the other acts. -/
def Act.inverseAt1 : Act K → Option (Act K)
  | .along p lo hi back => some (.along p hi lo !back)
  | .shrink k c => some (.grow k c)
  | .grow k c => some (.shrink k c)
  | .fadeIn => some .fadeOut
  | .fadeOut => some .fadeIn
  | .create => some .uncreate
  | .borderThenFill => some .fillThenBorder
  | .fillThenBorder => some .borderThenFill
  | .uncreate => some .create
  | .write => some .unwrite
  | .unwrite => some .write
  | _ => none

/-- The act that undoes `a` when `a` ended at the progress `fin`: under the reversed rate
(`Rate.reversed`), the two acts one after the other show `a` backward in time. A move (a turn, a
slide, a scaling, a linear map) is undone for every final progress. An act that sets a value from
its progress alone (a move along a path, an entrance, an exit, a shrinking) is undone only when its
rate ends at 1 (`Act.inverseAt1`): `none` otherwise. `none` for an act that goes to a value from the
present one (a fade to an opacity, a trim, a paint, a morph, a layer): its start is not in the
clip. -/
def Act.inverse? [Scalar K] (fin : Rat) : Act K → Option (Act K)
  | .turn q c => some (.turn (-q) c)
  | .slide v => some (.slide (vneg v))
  | .scale k c =>
    let s := 1 + (k - 1) * fin
    if s = 0 then none else some (.scale (1 - (k - 1) / s) c)
  | .apply a b c d =>
    -- the matrix `I - (M - I) N⁻¹`, where `N = (1 - fin) I + fin M` is the map at the end
    let f : K := Scalar.ofRat fin
    let g : K := Scalar.ofRat (1 - fin)
    let (na, nb, nc, nd) := (g + f * a, f * b, f * c, g + f * d)
    let det := na * nd - nb * nc
    if Scalar.isZero det then none
    else
      let (ia, ib, ic, id) := (nd / det, -nb / det, -nc / det, na / det)
      let (ea, eb, ec, ed) := (a - one, b, c, d - one)
      some (.apply (one - (ea * ia + ec * ib)) (-(eb * ia + ed * ib)) (-(ea * ic + ec * id))
        (one - (eb * ic + ed * id)))
  | .appear => some .vanish
  | .vanish => some .appear
  | a => if fin = 1 then a.inverseAt1 else none

/-- The camera act that undoes `a`, which ran under the rate `r`, with the rate under which the two
one after the other show `a` backward in time; `none` when there is none. A zoom is a function of
its progress that is linear between 0 and 1 only (`CameraAct.apply`), so a zoom that ends in part
is undone only when its rate stays between its start and its end. -/
def CameraAct.inverse? (r : Rate) : CameraAct → Option (CameraAct × Rate)
  | .pan v => some (.pan (-v.1, -v.2), r.reversed)
  | .zoom k =>
    let s := 1 + (k - 1) * r.final
    if r.final = 1 then if k = 0 then none else some (.zoom (1 / k), r.reversed)
    -- the rate that takes each progress that `r` took, in the opposite order
    else if r.final = 0 then some (.zoom k, r.reversed.scaled (-1))
    else if s ≤ 0 || r.final < 0 || 1 < r.final || !r.within 0 r.final then none
    -- the zoom back over the whole of a rate that ends at 1
    else some (.zoom (1 / s), r.reversed.scaled (1 / r.final))
  | .follow n => some (.follow n, r.reversed)
  | .to .. => none

/-- The reason of an invalid clip that `Clip.reverse` makes. -/
def notReversible : String := "the reverse of a clip that goes to a value from the present one"

/-- The reason of an invalid clip that `Clip.reverse` makes of a clip that can be reversed only when
its rate ends at 1. -/
def notReversibleInPart : String := "the reverse of a clip whose rate does not end at 1"

/-- The reason of an invalid clip that `Clip.reverse` makes of clips that move one object at one
time: the moves of a pose compose in the order of their starts, so the inverse moves, which start
in the opposite order of the ends, would not undo them. -/
def notReversibleTogether : String := "the reverse of clips that move one object at one time"

/-- The objects whose pose or place the clip changes. -/
def Clip.movedObjects (c : Clip K) : List String :=
  (c.cues 0).filterMap fun q =>
    match q.clip with
    | .act n a _ _ => if a.channel == .pose || a.channel == .place then some n else none
    | _ => none

/-- True if two of the clips move one object. -/
def Clip.shareMoves (cs : List (Clip K)) : Bool :=
  cs.zipIdx.any fun (c, i) =>
    (cs.drop (i + 1)).any fun c' => c.movedObjects.any (c'.movedObjects.contains ·)

mutual

/-- The clip backward: its clips in the opposite order of time, each act undone under the
reversed rate. After a clip, its reverse returns every object that the clip moved to its place, an
object that entered leaves, and an object that left is as it was: at its opacity, with its drawn
part and in its size. A clip that goes to a value from the present one (a fade to
an opacity, a paint, a morph, a tracked value, a camera move to a frame) has no reverse, and
neither have clips together, or with lagged starts that overlap, of which two move one object:
the result is an invalid clip, a problem of the scene. -/
def Clip.reverse [Scalar K] : Clip K → Clip K
  | .act n a d r =>
    match a.inverse? r.final with
    | some b =>
      -- an entrance or an exit with no transition happens at the start of its clip, so its
      -- inverse happens at the end of the reversed clip
      if a.instant then .seq [.wait d, .act n b 0 r.reversed]
      else match b with
        -- the object was at another place before it came to the path, and jumps back to it
        | .along p lo hi true =>
          let off : Clip K := .act n (.offPath p hi lo) 0 .smooth
          if d ≤ 0 then off else .seq [.act n b d r.reversed, off]
        | _ => .act n b d r.reversed
    | none => match a with
      -- the end of a move back along a path: the move itself starts with a jump to the path
      | .offPath .. => .wait d
      | _ => .invalid (if (a.inverse? 1).isSome then notReversibleInPart else notReversible)
          (.act n a d r)
  | .set x v d r => .invalid notReversible (.set x v d r)
  | .camera v a d r =>
    match a.inverse? r with
    | some (b, r') => .camera v b d r'
    | none => .invalid (match a with
      | .to .. => notReversible
      | _ => notReversibleInPart) (.camera v a d r)
  | .wait d => .wait d
  | .pause n c => .pause n c
  | .seq cs => .seq (Clip.reverseSeq cs [])
  | .par cs =>
    if Clip.shareMoves cs then .invalid notReversibleTogether (.par cs)
    else .par (Clip.reversePar (Clip.maxDur cs) cs)
  | .lag r cs =>
    if max r 0 < 1 && Clip.shareMoves cs then .invalid notReversibleTogether (.lag r cs)
    else .par (Clip.reverseLag (max r 0) (Clip.lagDur (max r 0) cs) 0 cs)
  | .times n c => .times n c.reverse
  | .motion n m =>
    .motion n { dur := m.dur, keys := (m.keys.map (max m.dur 0 - ·)).reverse,
                draw := fun t => m.draw (max m.dur 0 - t) }
  | .custom n d f => .custom n d (fun t => f (max d 0 - t))
  | .invalid w c => .invalid w c

/-- The reverses of the clips, in the opposite order, in front of `acc`. -/
def Clip.reverseSeq [Scalar K] : List (Clip K) → List (Clip K) → List (Clip K)
  | [], acc => acc
  | c :: cs, acc => Clip.reverseSeq cs (c.reverse :: acc)

/-- The reverses of clips that ran together for `total` seconds: each after a wait, so that all
end together. -/
def Clip.reversePar [Scalar K] (total : Rat) : List (Clip K) → List (Clip K)
  | [] => []
  | c :: cs => .seq [.wait (total - c.dur), c.reverse] :: Clip.reversePar total cs

/-- The reverses of clips that ran with lagged starts of the ratio `r` for `total` seconds, the
first of them from `s`: each after a wait, so that it ends when it started, seen backward. -/
def Clip.reverseLag [Scalar K] (r total s : Rat) : List (Clip K) → List (Clip K)
  | [] => []
  | c :: cs =>
    .seq [.wait (total - (s + c.dur)), c.reverse] :: Clip.reverseLag r total (s + r * c.dur) cs

end

end PILean.Scene
