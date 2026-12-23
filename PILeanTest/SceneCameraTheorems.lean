/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Proofs
import PILeanTest.SceneCamera

/-!
# Statements about followed cameras and trails

Theorems about the scenes of `PILeanTest.SceneCamera`, checked by the kernel.

## Main results

* `fifths_follow`: at every rational time of its six turns, the center of the view of `fifths` is
  the center that the scene gives for the point.
* `slidingTangent_follow`: at stated times, the view and the inset of `slidingTangent` have the
  place of the drawn point as their centers, exactly.
* `fifths_trail`: the trail of the point under turns by fifths is the path of six arcs.
* `dotWithTrail_rest`: while nothing moves, a picture with a trail does not change.
* `cycloid_resolves`: the kernel computes a sampled trail.
* `slope_shown`: the slope that `slidingTangent` shows is within 1/200 of the slope, at every time.
-/

namespace PILeanTest.SceneCameraTheorems

open PILean PILean.Picture PILean.Scene PILeanTest.SceneCamera

/-- At every rational time `t` from 1 to 7, while the point of `fifths` turns by fifths of a turn,
the center of the view is the center of the point at `t` (`Scene.cameraAt_follow`). -/
theorem fifths_follow (t : Rat) (h0 : 1 ≤ t) (h1 : t < 7) {x : Spot Rat}
    (hx : fifths.centerAt "p" t = some x) :
    (fifths.cameraAt t).center = x.point ∧ (fifths.cameraAt t).near = x.near := by
  have hd : fifths.clampTime t = t := by
    have : fifths.dur = 8 := by decide +kernel
    simp only [Scene.clampTime, this]; grind
  -- the clips of the camera, without the pictures of a clip that is a function
  let read (c : Cue Rat) : Rat × Option (String × CameraAct × Rat × Rate) :=
    (c.start, match c.clip with
      | .camera v a d r => some (v, a, d, r)
      | _ => none)
  have back : ∀ (c : Cue Rat) (s : Rat) (v : String) (a : CameraAct) (d : Rat) (r : Rate),
      read c = (s, some (v, a, d, r)) → c = ⟨s, .camera v a d r⟩ := by
    rintro ⟨s', clip⟩ s v a d r h
    cases clip <;> simp_all [read]
  have hr : fifths.prepare.camera.map read =
      [(0, some ("", .to fifthStart 4, 1, .smooth)), (1, some ("", .follow "p", 6, .linear)),
        (7, some ("", .to (0, 0) 6, 1, .smooth))] := by
    decide +kernel
  match hc : fifths.prepare.camera, hr with
  | [], hr => simp at hr
  | [_], hr => simp at hr
  | [_, _], hr => simp at hr
  | _ :: _ :: _ :: _ :: _, hr => simp at hr
  | [a, b, c], hr =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hr
    have hb := back _ _ _ _ _ _ hr.2.1
    have hc' := back _ _ _ _ _ _ hr.2.2
    subst hb hc'
    exact fifths.cameraAt_follow (pre := [a]) (d := 6) hc (by rw [hd]; exact h0)
      (by rw [hd]; grind) (by simpa [hd] using h1) hx

/-- At each half second from 11/2 to 15/2, the center of the view of `slidingTangent`, the center of
its inset, and the place of the drawn point of contact are one point of the parabola. -/
theorem slidingTangent_follow :
    [(11 / 2 : Rat), 6, 13 / 2, 7, 15 / 2].all (fun t =>
      let x := slidingTangent.valueAt "x" t
      (slidingTangent.at t).plan.center? "P" == some (.exact { world := (x, parabola x) }) &&
        (slidingTangent.cameraAt t).center == (x, parabola x) &&
        (slidingTangent.cameraAt t "near").center == (x, parabola x)) = true := by
  decide +kernel

/-- When its turns are done, the trail of the point of `fifths` is the path of the turns: the arcs
about the two centers by a fifth of a turn each, exact as data. -/
theorem fifths_trail :
    (fifths.stateAt 7).trails.map (·.2) =
      [("p-trail", .scope
        { name := "p-trail"
          style := { stroke := some (.accent 2), width := some 2, cap := some .round,
                     join := some .round } }
        [.leaf (.path "" (turnsPath fifthStart fifthTurns))])] := by
  decide +kernel

/-- While `dotWithTrail` waits (from 4 to 9/2 seconds) its picture, with the trail, does not change
(`Scene.at_rest`). -/
theorem dotWithTrail_rest (t : Rat) (h0 : 4 ≤ t) (h1 : t ≤ 17 / 4) :
    dotWithTrail.at t = dotWithTrail.at 4 :=
  dotWithTrail.at_rest (by decide +kernel) (by decide +kernel) h0 h1 fun q hq => by
    have h := List.all_eq_true.1 (by decide +kernel :
      dotWithTrail.cues.all (fun q => decide (q.stop ≤ 4 ∨ 17 / 4 < q.start)) = true) q hq
    simpa using h

/-- The kernel computes a trail that is sampled, and the places near a point that the field does not
hold: half a second into `cycloid` its picture has no problem and its trail is an illustration. -/
theorem cycloid_resolves :
    ((cycloid.at (1 / 2)).plan.problems.isEmpty &&
      (cycloid.at (1 / 2)).plan.marks.any fun m =>
        m.id == "wheel-rim-trail.#15" && m.illustration == some trailWhy) = true := by
  decide +kernel

/-- The slope that `slidingTangent` shows, with two decimals, is within 1/200 of the slope of the
tangent at every time. -/
theorem slope_shown (t : Rat) :
    let m := slidingTangent.valueAt "x" t / 2
    m - roundTo 2 m ≤ 1 / 200 ∧ roundTo 2 m - m ≤ 1 / 200 := by
  have h := abs_sub_roundTo_le 2 (slidingTangent.valueAt "x" t / 2)
  have e : ((10 ^ 2 : Nat) : Rat) = 100 := by decide +kernel
  rw [e] at h
  constructor <;> grind

end PILeanTest.SceneCameraTheorems
