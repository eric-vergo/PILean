/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Proofs
import PILeanTest.Scenes

/-!
# Statements about the scenes

Theorems about the scenes of `PILeanTest.Scenes`, checked by the kernel. The ones about every
rational time use the statements of `PILean.Scene.Proofs`; the others are about the values of the
scenes at stated times (`decide +kernel`).

## Main results

* `row_not_closes`, `row_ends_undrawn`: `row` does not close (its dots end half a turn round),
  and no dot is drawn at its ends.
* `spinningLine_closes`, `linkedDots_closes`: these scenes end as they start.
* `movingAround_pose`, `movingAround_turn`: the pose of the square of `movingAround`, half a
  second into its turn, and at every rational time of its last clip.
* `exactClock_minute`, `exactClock_hour`: at every rational time `t` of its twelve seconds, the
  long hand of `exactClock` has turned by `t / 12` of a turn clockwise, and the short hand by
  `t / 144`.
* `tour_exact`, `spinningLine_exact`, `exactClock_minute_exact`: pictures with no floating part,
  at every rational time and at the quarter times.
* `groupToTarget_arrives`: the third dot of the group ends on the target.
* `rectangleUnderHyperbola_area`, `minimumSeeker_on_graph`: statements about the resolved
  pictures at stated times: the corner is on the hyperbola and the area is 2; the dot is on the
  drawn graph.
* `squareToCircle_morph_not_exact`: inside its morph, `squareToCircle` does not claim an exact
  picture.
* `minimumSeeker_rest`: where no clip runs, the picture of `minimumSeeker` does not change.
* `bounceOut_knots`: a rate of seven pieces has the value of each knot at its time.
* `tangent_value`, `minimumSeeker_value`, `pythagoras_pauses`, `row_starts`,
  `row_segments_tile`.
-/

namespace PILeanTest.SceneTheorems

open PILean PILean.Picture PILean.Scene PILeanTest.Scenes

/-- The scene `row` does not end as it starts: its dots end half a turn round. -/
theorem row_not_closes : ¬ row.Closes := by decide +kernel

/-- No dot of `row` is drawn at its start, and none at its end: so its loop with a crossfade fades
from nothing to nothing. -/
theorem row_ends_undrawn :
    dots.all (fun n => !(row.deltaAt n 0).visible && !(row.deltaAt n row.dur).visible) = true := by
  decide +kernel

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
    rw [Scene.poseAt, exactClock.deltaAt_of_track "minute" t hc, hd, tr.at_single _ hcues h0,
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
    rw [Scene.poseAt, exactClock.deltaAt_of_track "hour" t hc, hd, tr.at_single _ hcues h0,
      Act.step_pose_turn, hp']

/-- At every rational time, the picture of `tour` has no floating part: every mark is at exact
positions of the rationals (`Scene.at_inexact_nil`; `tour` has no turn, so every pose is held,
`Scene.turnsHeldAt_of_noTurn`). -/
theorem tour_exact (t : Rat) : (tour.at t).inexact = [] :=
  at_inexact_nil tour rfl (by decide +kernel) t (turnsHeldAt_of_noTurn tour (by decide +kernel) t)

/-- At its quarter times (0, 2 and 4 seconds), when its line has turned by a whole number of
quarter turns, the picture of `spinningLine` has no floating part (`Scene.at_inexact_nil`); in
between, the turn is not held by the rationals and the picture core lists it. -/
theorem spinningLine_exact : ∀ t ∈ [(0 : Rat), 2, 4], (spinningLine.at t).inexact = [] := by
  intro t ht
  refine at_inexact_nil spinningLine rfl (by decide +kernel) t ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> decide +kernel

/-- At its quarter times (0, 3, 6, 9 and 12 seconds), the long hand of `exactClock` is at a whole
number of quarter turns, and the picture core lists no floating part of it; the short hand and
the ticks between the quarters are turns that the rationals do not hold. -/
theorem exactClock_minute_exact :
    [(0 : Rat), 3, 6, 9, 12].all (fun t =>
      !((exactClock.at t).inexact.map (·.1)).contains "minute") = true := by
  decide +kernel

/-- The third dot of the group of `groupToTarget` ends on the target. -/
theorem groupToTarget_arrives :
    (groupToTarget.at 2).plan.center? "group.d2" = some (.exact { world := target }) := by
  decide +kernel

/-- At each second of `rectangleUnderHyperbola`, in its picture, the corner dot is on the
hyperbola `x y = 2` (the product of its coordinates is 2), and the rectangle is the rectangle from
the origin to that corner: its area is 2. A statement about the resolved picture of the scene at
five times. -/
theorem rectangleUnderHyperbola_area :
    [(0 : Rat), 1, 2, 3, 4].all (fun t =>
      let plan := (rectangleUnderHyperbola.at t).plan
      match plan.center? "corner", (plan.pathOf? "rectangle").map (·.coords.map LocOf.pos?) with
      | some (.exact c), some [some p0, some p1, some p2, some p3] =>
        c.world.1 * c.world.2 == 2 && p0.world == (0, 0) && p1.world == (c.world.1, 0) &&
          p2.world == c.world && p3.world == (0, c.world.2)
      | _, _ => false) = true := by
  decide +kernel

/-- At each half second of `minimumSeeker`, in its picture, the dot is on the drawn graph: it is
the point of the quadratic curve of the graph at the parameter `(x + 4) / 8`, where `x` is its
abscissa. A statement about the resolved picture of the scene at nine times. -/
theorem minimumSeeker_on_graph :
    ((List.range 9).map fun (i : Nat) => (i : Rat) / 2).all (fun t =>
      let plan := (minimumSeeker.at t).plan
      match plan.center? "P", (plan.pathOf? "graph").map (·.coords.map LocOf.pos?) with
      | some (.exact d), some [some a, some c, some b] =>
        let s := (d.world.1 + 4) / 8
        d.world == ((1 - s) * (1 - s) * a.world.1 + 2 * s * (1 - s) * c.world.1 +
            s * s * b.world.1,
          (1 - s) * (1 - s) * a.world.2 + 2 * s * (1 - s) * c.world.2 + s * s * b.world.2)
      | _, _ => false) = true := by
  decide +kernel

/-- The tracked abscissa of `minimumSeeker` ends at 0. -/
theorem minimumSeeker_value : minimumSeeker.valueAt "x" 4 = 0 := by
  decide +kernel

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
  cases hc : movingAround.prepare.tracks.find? fun tr => "square" == tr.name with
  | none => rw [hc] at hf; simp at hf
  | some tr =>
    rw [hc] at hf
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨hn, hp, hcues⟩ := hf
    have hs := Cue.eq_of_map_act? (as := [⟨0, "square", .slide (-3, 0), 1, .smooth⟩,
      ⟨1, "square", .paint (.accent 1), 1, .smooth⟩,
      ⟨2, "square", .scale (3 / 10) (some (-3, 0)), 1, .smooth⟩,
      ⟨3, "square", .turn (1 / 10) (some (-3, 0)), 1, .smooth⟩]) hcues
    simp only [List.map_cons, List.map_nil] at hs
    rw [movingAround.poseAt_split "square" t hc (pre := [_, _, _]) (post := []) hs
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp [ActCue.cue, Cue.stop, Clip.dur, hd] <;> grind)
      (by simp), hd, hn, hp]
    simp only [ActCue.cue]
    rw [Cue.applyTo_act _ _ _ _ _ h3, Act.step_pose_turn,
      foldl_applyTo_center _ _ (fun _ => none) (·.stop) _ _ (by decide +kernel)]
    have : (List.foldl
        (fun (δ : Delta Rat) (c : Cue Rat) => c.applyTo "square" (fun _ => none) c.stop δ)
        ({} : Delta Rat) [⟨0, .act "square" (.slide (-3, 0)) 1 .smooth⟩,
          ⟨1, .act "square" (.paint (.accent 1)) 1 .smooth⟩,
          ⟨2, .act "square" (.scale (3 / 10) (some (-3, 0))) 1 .smooth⟩]).pose =
        ([.scale (3 / 10) (-3, 0), .shift (-3, 0)] : List (Move Rat)) := by decide +kernel
    rw [this]

end PILeanTest.SceneTheorems
