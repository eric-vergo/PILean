/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Faithful
import PILean.Picture.Lawful
import PILean.Scene.Build

/-!
# What is proved of every scene

The statements of the scene core. Each is about the definitions of `PILean.Scene.Rate`, `Clip`
and `Semantics` as they run, and none has a hypothesis that no scene satisfies: the theorems of
`PILeanTest.SceneTheorems` use the main results on the sample scenes.

## Main results

Rates:

* `Rate.eval_zero`, `Rate.eval_of_one_le`: the progress is 0 at the start of a clip, and the
  final progress from its end on.
* `Rate.smooth_eval`, `Rate.linear_eval`: the default rate is `3 x² - 2 x³`, and the linear rate
  is `x`, at every rational `x` of `[0, 1]`.
* `Rate.smooth_mono`, `Rate.smooth_mem`: the default rate does not go back, and stays in
  `[0, 1]`.
* `Rate.eval_knot`: at the time of each knot, a well-formed rate of polynomial pieces has the
  value of the knot.

Times:

* `Clip.dur_nonneg`, `Scene.dur_nonneg`: no clip lasts less than zero.
* `Clip.spansSeq_tile`, `Scene.steps_tile`: the clips of a sequence tile its time.
* `Clip.lagStarts_uniform`: child `i` of a lagged group of clips of one duration `d` starts
  `i * (r * d)` after the group.
* `Clip.cuesLag_one`, `Clip.cuesLag_zero`, `Clip.lagDur_one`, `Clip.lagDur_zero`: a lagged group
  of the ratio 1 is the sequence, and of the ratio 0 the clips together.
* `Clip.cues_bounds`: every cue of a clip starts and ends inside the clip.
* `Clip.rate_dur`, `Clip.reverse_dur`: a rate does not change the duration of a clip, and
  neither does its reverse.
* `Scene.boundaries_pairwise`, `Scene.boundaries_head`, `Scene.boundaries_last`,
  `Scene.segments_tile`: the boundaries of a scene increase strictly from 0 to its duration, and
  the segments between them tile the scene: no gap and no overlap.
* `Scene.mem_boundaries`: the start and the end of every cue are boundaries, so a writer that
  puts a key time at each boundary has one at each start and at each end.
* `sortCues_sorted`, `mem_sortCues`, `sortCues_filter`: the cues are put in the order of their
  starts, none is lost, and the cues of one start keep the order of the play.

The denotation:

* `Scene.at_of_le_zero`, `Scene.at_of_dur_le`: before its start a scene shows its first picture,
  and after its end its last.
* `Scene.atAll_eq`, `Scene.frame'_eq`: a baker's pictures are `Scene.at` at the times of the
  frames.
* `Cue.applyTo_of_lt`, `Cue.applyTo_of_stop_le`, `progress_start`: a cue that has not started
  changes nothing, a cue that has ended has its final effect at every later time, and a clip
  starts at the progress 0.
* `Track.at_split`, `Scene.poseAt_split`: the state of an object in a clip is that clip applied
  to the final effects of the clips before it. With `Act.step_pose_turn`, `Act.step_pose_slide`,
  `Act.step_pose_scale` and `Act.step_pose_apply` this gives the exact pose at every rational
  time.
* `Scene.at_rest`: where no clip runs, the picture does not change, unless a trail fades.
* `Camera.look_center`, `cameraOf_follow`, `Scene.cameraAt_follow`: while a camera follows an
  object, the center of its view is the center of the object, in the field.
* `cameraOf_eq_frameOf`, `Scene.frameAt_eq`: a camera that follows no object is its frame.
* `Act.step_effect_ends`: an effect leaves nothing behind.
* `Scene.deltaAt_eq`, `Scene.deltaAt_of_track`, `Track.at_single`: the state of an object of a
  scene is the state of its track; for a track of one act it is that act at its progress.
* `progress_linear`, `progress_smooth`: the progress under the linear rate and under the default
  rate, as a function of the time.
* `Scene.closes_of_stateAt_eq`: a scene whose last state is its first state closes.
* `Cue.applyTo_center`, `foldl_applyTo_center`: the center of an object matters only to a turn
  or a scaling about it.

What a scene claims:

* `Row.not_floatingAt_start`, `Row.not_floatingAt_stop`: at its start and at its end every clip
  is exact.
* `Scene.standingAt_of_floating`: while a clip that is an illustration runs, the scene does not
  claim that its picture is exact.
* `Scene.at_inexact_nil`: the picture of a scene of free paths under exact moves has no floating
  part at a rational time at which the field holds every turn of every pose.
* `Scene.turnsHeldAt_of_noTurn`: in a scene with no turn, that is every time.
-/

namespace PILean.Scene

open Picture Vec

/-! ### Rationals -/

/-- A quotient of a number that is not negative by a positive number is not negative. -/
theorem div_nonneg' {a d : Rat} (ha : 0 ≤ a) (hd : 0 < d) : 0 ≤ a / d := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.2 hd))

/-- A quotient by a positive number that is not less is at most one. -/
theorem div_le_one' {a d : Rat} (hd : 0 < d) (h : a ≤ d) : a / d ≤ 1 := by
  refine Rat.not_lt.1 fun hlt => ?_
  have := (Rat.lt_div_iff hd).1 hlt
  grind

/-! ### Rates -/

namespace Rate

/-- The progress is 0 at the start of a clip, under every rate. -/
@[simp] theorem eval_zero (r : Rate) : r.eval 0 = 0 := by simp [eval]

/-- The progress is 0 before the start of a clip. -/
theorem eval_of_nonpos (r : Rate) {x : Rat} (h : x ≤ 0) : r.eval x = 0 := by simp [eval, h]

/-- From the time of the last knot on, the progress is the value of the last knot. -/
theorem evalFrom_of_le (t₀ v₀ : Rat) (ks : List Knot) {x : Rat} (h : ∀ k ∈ ks, k.time ≤ x) :
    evalFrom t₀ v₀ ks x = ks.foldl (fun _ k => k.value) v₀ := by
  induction ks generalizing t₀ v₀ with
  | nil => rfl
  | cons k ks ih =>
    have hk : ¬ x < k.time := Rat.not_lt.2 (h k (by simp))
    simp only [evalFrom, hk, ↓reduceIte, List.foldl_cons]
    exact ih _ _ fun k' hk' => h k' (by simp [hk'])

/-- The times of the knots of a well-formed rate are at most 1. -/
theorem time_le_one_of_wellFormedFrom (t₀ : Rat) (ks : List Knot)
    (h : wellFormedFrom t₀ ks = true) : t₀ ≤ 1 ∧ ∀ k ∈ ks, k.time ≤ 1 := by
  induction ks generalizing t₀ with
  | nil => simp only [wellFormedFrom, beq_iff_eq] at h; subst h; simp
  | cons k ks ih =>
    simp only [wellFormedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih k.time h.2
    refine ⟨by grind, fun k' hk' => ?_⟩
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact this.1
    · exact this.2 k' hk'

/-- From the end of a clip on, the progress of a well-formed rate is its final progress. -/
theorem eval_of_one_le (r : Rate) (h : r.wellFormed = true) {x : Rat} (hx : 1 ≤ x) :
    r.eval x = r.final := by
  simp only [wellFormed, Bool.and_eq_true] at h
  have hk := (time_le_one_of_wellFormedFrom 0 r.knots h.2).2
  have h1 : ¬ (1 : Rat) ≤ 0 := by decide
  have hx0 : ¬ x ≤ 0 := by grind
  simp only [final, eval, hx0, h1, ↓reduceIte]
  rw [evalFrom_of_le 0 0 r.knots fun k hk' => Rat.le_trans (hk k hk') hx,
    evalFrom_of_le 0 0 r.knots hk]

/-- The default rate is smoothstep: `3 x² - 2 x³` at every rational `x` of `[0, 1]`. -/
theorem smooth_eval {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    smooth.eval x = 3 * x * x - 2 * x * x * x := by
  by_cases hx : x ≤ 0
  · have : x = 0 := by grind
    subst this; decide +kernel
  · by_cases hx1 : x < 1
    · simp [eval, smooth, ofPiece, evalFrom, hx, hx1, Piece.smooth, Piece.eval, bernstein,
        casteljau, lerpPairs]
      grind
    · have : x = 1 := by grind
      subst this; decide +kernel

/-- The linear rate is the identity at every rational `x` of `[0, 1]`. -/
theorem linear_eval {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : linear.eval x = x := by
  by_cases hx : x ≤ 0
  · have : x = 0 := by grind
    subst this; decide +kernel
  · by_cases hx1 : x < 1
    · simp [eval, linear, ofPiece, evalFrom, hx, hx1, Piece.linear, Piece.eval, bernstein,
        casteljau, lerpPairs]
      grind
    · have : x = 1 := by grind
      subst this; decide +kernel

/-- The default rate does not go back: it is monotone on `[0, 1]`. -/
theorem smooth_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    smooth.eval x ≤ smooth.eval y := by
  rw [smooth_eval hx (by grind), smooth_eval (by grind) hy]
  have h1 : 0 ≤ x * (3 - 2 * x - y) := Rat.mul_nonneg hx (by grind)
  have h2 : 0 ≤ y * (3 - 2 * y - x) := Rat.mul_nonneg (by grind) (by grind)
  have h3 : 0 ≤ (y - x) * (x * (3 - 2 * x - y) + y * (3 - 2 * y - x)) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind

/-- The default rate stays between 0 and 1 on `[0, 1]`. -/
theorem smooth_mem {x : Rat} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ smooth.eval x ∧ smooth.eval x ≤ 1 := by
  have h0 := smooth_mono (Rat.le_refl) hx hx1
  have h1 := smooth_mono hx hx1 (Rat.le_refl)
  rw [eval_zero] at h0
  have : smooth.eval 1 = 1 := by decide +kernel
  rw [this] at h1
  exact ⟨h0, h1⟩

/-- A step of the algorithm of de Casteljau has one number less. -/
theorem length_lerpPairs (s : Rat) : ∀ l : List Rat, (lerpPairs s l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [lerpPairs, List.length_cons, length_lerpPairs s (b :: rest)]
    omega

/-- At the fraction 0, the algorithm of de Casteljau gives the first number. -/
theorem casteljau_zero : ∀ (n : Nat) (l : List Rat), n < l.length → l.head? = some 0 →
    casteljau 0 n l = 0
  | 0, l, _, h => by
    cases l with
    | nil => simp at h
    | cons a l => simp at h; simp [casteljau, h]
  | n + 1, l, hl, h => by
    simp only [casteljau]
    match l, hl, h with
    | a :: b :: rest, hl, h =>
      refine casteljau_zero n _ ?_ ?_
      · rw [length_lerpPairs]; simp at hl ⊢; omega
      · simp only [List.head?_cons, Option.some.injEq] at h
        simp [lerpPairs, h, Rat.add_zero]

/-- A polynomial piece starts at progress 0. -/
theorem Piece.eval_zero_of_exact {p : Piece} (h : p.exact = true) : p.eval 0 = 0 := by
  cases p with
  | poly ys =>
    simp only [Piece.eval, bernstein]
    exact casteljau_zero _ _ (by simp) (by simp)
  | spline x₁ y₁ x₂ y₂ => simp [Piece.exact] at h

/-- The knots of a well-formed rate are after the time `t₀` they start from. -/
theorem lt_of_wellFormedFrom {t₀ : Rat} : ∀ {ks : List Knot}, wellFormedFrom t₀ ks = true →
    ∀ k ∈ ks, t₀ < k.time
  | [], _, k, hk => by simp at hk
  | k' :: rest, h, k, hk => by
    simp only [wellFormedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.1
    · have := lt_of_wellFormedFrom h.2 k hk; grind

/-- At the time of the knot it starts from, the progress is the value of that knot, when the
pieces are polynomials. -/
theorem evalFrom_self {t v : Rat} : ∀ {ks : List Knot}, wellFormedFrom t ks = true →
    ks.all (·.piece.exact) = true → evalFrom t v ks t = v
  | [], _, _ => rfl
  | k :: rest, h, he => by
    simp only [wellFormedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.all_cons, Bool.and_eq_true] at he
    have e : (t - t) / (k.time - t) = 0 := by rw [Rat.sub_self, Rat.div_def, Rat.zero_mul]
    simp only [evalFrom, h.1, ↓reduceIte, e, Piece.eval_zero_of_exact he.1, Rat.mul_zero,
      Rat.add_zero]

/-- At the time of each knot, the progress is the value of the knot, when the pieces are
polynomials. -/
theorem evalFrom_knot {t₀ v₀ : Rat} : ∀ {ks : List Knot}, wellFormedFrom t₀ ks = true →
    ks.all (·.piece.exact) = true → ∀ k ∈ ks, evalFrom t₀ v₀ ks k.time = k.value
  | [], _, _, k, hk => by simp at hk
  | k' :: rest, h, he, k, hk => by
    simp only [wellFormedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.all_cons, Bool.and_eq_true] at he
    rcases List.mem_cons.1 hk with rfl | hk
    · simp only [evalFrom, Rat.lt_irrefl, ↓reduceIte]
      exact evalFrom_self h.2 he.2
    · have h1 : ¬ k.time < k'.time := Rat.not_lt.2 (Rat.le_of_lt (lt_of_wellFormedFrom h.2 k hk))
      simp only [evalFrom, h1, ↓reduceIte]
      exact evalFrom_knot h.2 he.2 k hk

/-- At the time of each of its knots, a well-formed rate whose pieces are polynomials has the
value of the knot. -/
theorem eval_knot {r : Rate} (h : r.wellFormed = true) (he : r.exact = true) :
    ∀ k ∈ r.knots, r.eval k.time = k.value := by
  intro k hk
  simp only [wellFormed, Bool.and_eq_true] at h
  have hpos : ¬ k.time ≤ 0 := Rat.not_le.2 (lt_of_wellFormedFrom h.2 k hk)
  simp only [eval, hpos, ↓reduceIte]
  exact evalFrom_knot h.2 he k hk

end Rate

/-! ### The times of clips -/

section Times

variable {K : Type}

mutual

/-- No clip lasts less than zero. -/
theorem Clip.dur_nonneg : ∀ c : Clip K, 0 ≤ c.dur
  | .act .. | .set .. | .camera .. | .wait _ | .custom .. | .motion .. => by
    simp only [Clip.dur]; grind
  | .pause .. => by simp [Clip.dur]
  | .seq cs => by simpa only [Clip.dur] using Clip.sumDur_nonneg cs
  | .par cs => by simpa only [Clip.dur] using Clip.maxDur_nonneg cs
  | .lag r cs => by simpa only [Clip.dur] using Clip.lagDur_nonneg _ cs
  | .times n c => by
    simp only [Clip.dur]
    exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Clip.dur_nonneg c)
  | .invalid _ c => by simpa only [Clip.dur] using Clip.dur_nonneg c

/-- Clips one after the other do not last less than zero. -/
theorem Clip.sumDur_nonneg : ∀ cs : List (Clip K), 0 ≤ Clip.sumDur cs
  | [] => by simp [Clip.sumDur]
  | c :: cs => by
    have := Clip.dur_nonneg c
    have := Clip.sumDur_nonneg cs
    simp only [Clip.sumDur]; grind

/-- Clips together do not last less than zero. -/
theorem Clip.maxDur_nonneg : ∀ cs : List (Clip K), 0 ≤ Clip.maxDur cs
  | [] => by simp [Clip.maxDur]
  | c :: cs => by
    have := Clip.dur_nonneg c
    simp only [Clip.maxDur]; grind

/-- Clips with lagged starts do not last less than zero. -/
theorem Clip.lagDur_nonneg (r : Rat) : ∀ cs : List (Clip K), 0 ≤ Clip.lagDur r cs
  | [] => by simp [Clip.lagDur]
  | c :: cs => by
    have := Clip.dur_nonneg c
    simp only [Clip.lagDur]; grind

end

/-- The clips of a sequence tile its time: each starts where the one before it ends, and the last
ends at the end of the sequence. -/
theorem Clip.spansSeq_tile (s : Rat) (cs : List (Clip K)) :
    Tile s (Clip.spansSeq s cs) (s + (Clip.seq cs).dur) := by
  induction cs generalizing s with
  | nil => simp only [Clip.spansSeq, Clip.dur, Clip.sumDur, Rat.add_zero]; exact .nil s
  | cons c cs ih =>
    have h := ih (s + c.dur)
    have hc := Clip.dur_nonneg c
    simp only [Clip.dur] at h
    simp only [Clip.spansSeq, Clip.dur, Clip.sumDur]
    rw [Rat.add_assoc] at h
    exact .cons (by grind) h

/-- In a lagged group of the ratio `r` that starts at `s`, whose clips all last `d` seconds,
clip `i` starts at `s + i * (r * d)`. -/
theorem Clip.lagStarts_uniform (r s d : Rat) (cs : List (Clip K)) (h : ∀ c ∈ cs, c.dur = d)
    (i : Nat) (hi : i < cs.length) :
    (Clip.lagStarts r s cs)[i]? = some (s + i * (r * d)) := by
  induction cs generalizing s i with
  | nil => simp at hi
  | cons c cs ih =>
    have hc : c.dur = d := h c (by simp)
    cases i with
    | zero => simp [Clip.lagStarts, Rat.zero_mul, Rat.add_zero]
    | succ i =>
      have := ih (s + r * d) (fun x hx => h x (by simp [hx])) i (by simpa using hi)
      simp only [Clip.lagStarts, List.getElem?_cons_succ, hc, this, Option.some.injEq]
      grind

/-- A lagged group of the ratio 1 has the cues of the sequence. -/
theorem Clip.cuesLag_one (s : Rat) (cs : List (Clip K)) :
    Clip.cuesLag 1 s cs = Clip.cuesSeq s cs := by
  induction cs generalizing s with
  | nil => simp [Clip.cuesLag, Clip.cuesSeq]
  | cons c cs ih => simp [Clip.cuesLag, Clip.cuesSeq, ih, Rat.one_mul]

/-- A lagged group of the ratio 0 has the cues of the clips together. -/
theorem Clip.cuesLag_zero (s : Rat) (cs : List (Clip K)) :
    Clip.cuesLag 0 s cs = Clip.cuesPar s cs := by
  induction cs generalizing s with
  | nil => simp [Clip.cuesLag, Clip.cuesPar]
  | cons c cs ih => simp [Clip.cuesLag, Clip.cuesPar, ih, Rat.zero_mul, Rat.add_zero]

/-- A lagged group of the ratio 1 lasts as long as the sequence. -/
theorem Clip.lagDur_one (cs : List (Clip K)) : Clip.lagDur 1 cs = Clip.sumDur cs := by
  induction cs with
  | nil => simp [Clip.lagDur, Clip.sumDur]
  | cons c cs ih =>
    have := Clip.sumDur_nonneg cs
    simp only [Clip.lagDur, Clip.sumDur, ih]; grind

/-- A lagged group of the ratio 0 lasts as long as the clips together. -/
theorem Clip.lagDur_zero (cs : List (Clip K)) : Clip.lagDur 0 cs = Clip.maxDur cs := by
  induction cs with
  | nil => simp [Clip.lagDur, Clip.maxDur]
  | cons c cs ih => simp only [Clip.lagDur, Clip.maxDur, ih]; grind

/-- The end of a cue is not before its start. -/
theorem Cue.start_le_stop (q : Cue K) : q.start ≤ q.stop := by
  have := Clip.dur_nonneg q.clip
  simp only [Cue.stop]; grind

mutual

/-- Every cue of a clip that starts at `s` starts at `s` or later, and ends at the end of the
clip or before. -/
theorem Clip.cues_bounds : ∀ (c : Clip K) (s : Rat), ∀ q ∈ c.cues s,
    s ≤ q.start ∧ q.stop ≤ s + c.dur
  | .seq cs, s, q, hq => by
    simp only [Clip.cues] at hq
    simpa only [Clip.dur] using Clip.cuesSeq_bounds cs s q hq
  | .par cs, s, q, hq => by
    simp only [Clip.cues] at hq
    simpa only [Clip.dur] using Clip.cuesPar_bounds cs s q hq
  | .lag r cs, s, q, hq => by
    simp only [Clip.cues] at hq
    simpa only [Clip.dur] using Clip.cuesLag_bounds (max r 0) (by grind) cs s q hq
  | .times n c, s, q, hq => by
    simp only [Clip.cues, List.mem_flatMap, List.mem_range, List.mem_map] at hq
    obtain ⟨i, hi, q', hq', rfl⟩ := hq
    have hb := Clip.cues_bounds c 0 q' hq'
    have hd := Clip.dur_nonneg c
    have hi0 : (0 : Rat) ≤ (i : Rat) := by exact_mod_cast Nat.zero_le i
    have h1 : 0 ≤ (i : Rat) * c.dur := Rat.mul_nonneg hi0 hd
    have h2 : ((i : Rat) + 1) * c.dur ≤ (n : Rat) * c.dur :=
      Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
    simp only [Cue.delay, Cue.stop, Clip.dur] at hb ⊢
    grind
  | .wait _, _, q, hq => by simp [Clip.cues] at hq
  | .act n a d r, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | .set x v d r, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | .camera v a d r, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | .pause n c, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | .motion n m, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | .custom n d f, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | .invalid w c, s, q, hq => by
    simp only [Clip.cues, List.mem_singleton] at hq; subst hq
    exact ⟨Rat.le_refl, Rat.le_refl⟩

/-- The cues of a sequence are inside the sequence. -/
theorem Clip.cuesSeq_bounds : ∀ (cs : List (Clip K)) (s : Rat), ∀ q ∈ Clip.cuesSeq s cs,
    s ≤ q.start ∧ q.stop ≤ s + Clip.sumDur cs
  | [], _, q, hq => by simp [Clip.cuesSeq] at hq
  | c :: cs, s, q, hq => by
    simp only [Clip.cuesSeq, List.mem_append] at hq
    have hc := Clip.dur_nonneg c
    have hs := Clip.sumDur_nonneg cs
    simp only [Clip.sumDur]
    rcases hq with hq | hq
    · have := Clip.cues_bounds c s q hq; grind
    · have := Clip.cuesSeq_bounds cs (s + c.dur) q hq; grind

/-- The cues of clips together are inside the group. -/
theorem Clip.cuesPar_bounds : ∀ (cs : List (Clip K)) (s : Rat), ∀ q ∈ Clip.cuesPar s cs,
    s ≤ q.start ∧ q.stop ≤ s + Clip.maxDur cs
  | [], _, q, hq => by simp [Clip.cuesPar] at hq
  | c :: cs, s, q, hq => by
    simp only [Clip.cuesPar, List.mem_append] at hq
    simp only [Clip.maxDur]
    rcases hq with hq | hq
    · have := Clip.cues_bounds c s q hq; grind
    · have := Clip.cuesPar_bounds cs s q hq; grind

/-- The cues of clips with lagged starts are inside the group. -/
theorem Clip.cuesLag_bounds (r : Rat) (hr : 0 ≤ r) : ∀ (cs : List (Clip K)) (s : Rat),
    ∀ q ∈ Clip.cuesLag r s cs, s ≤ q.start ∧ q.stop ≤ s + Clip.lagDur r cs
  | [], _, q, hq => by simp [Clip.cuesLag] at hq
  | c :: cs, s, q, hq => by
    simp only [Clip.cuesLag, List.mem_append] at hq
    have hc : 0 ≤ r * c.dur := Rat.mul_nonneg hr (Clip.dur_nonneg c)
    simp only [Clip.lagDur]
    rcases hq with hq | hq
    · have := Clip.cues_bounds c s q hq; grind
    · have := Clip.cuesLag_bounds r hr cs (s + r * c.dur) q hq; grind

end

mutual

/-- A change of the leaf clips that keeps the duration of each keeps the duration of the clip. -/
theorem Clip.mapLeaves_dur (f : Clip K → Clip K) (hf : ∀ c, (f c).dur = c.dur) :
    ∀ c : Clip K, (c.mapLeaves f).dur = c.dur
  | .seq cs => by simp only [Clip.mapLeaves, Clip.dur]; exact Clip.mapLeavesList_sumDur f hf cs
  | .par cs => by simp only [Clip.mapLeaves, Clip.dur]; exact Clip.mapLeavesList_maxDur f hf cs
  | .lag r cs => by simp only [Clip.mapLeaves, Clip.dur]; exact Clip.mapLeavesList_lagDur f hf _ cs
  | .times n c => by simp only [Clip.mapLeaves, Clip.dur, Clip.mapLeaves_dur f hf c]
  | .invalid w c => by simp only [Clip.mapLeaves, Clip.dur, Clip.mapLeaves_dur f hf c]
  | .act .. | .set .. | .camera .. | .wait _ | .pause .. | .motion .. | .custom .. => by
    simp only [Clip.mapLeaves, hf]

/-- The duration of a sequence under a change of the leaf clips that keeps durations. -/
theorem Clip.mapLeavesList_sumDur (f : Clip K → Clip K) (hf : ∀ c, (f c).dur = c.dur) :
    ∀ cs : List (Clip K), Clip.sumDur (Clip.mapLeavesList f cs) = Clip.sumDur cs
  | [] => rfl
  | c :: cs => by
    simp only [Clip.mapLeavesList, Clip.sumDur, Clip.mapLeaves_dur f hf c,
      Clip.mapLeavesList_sumDur f hf cs]

/-- The duration of clips together under a change of the leaf clips that keeps durations. -/
theorem Clip.mapLeavesList_maxDur (f : Clip K → Clip K) (hf : ∀ c, (f c).dur = c.dur) :
    ∀ cs : List (Clip K), Clip.maxDur (Clip.mapLeavesList f cs) = Clip.maxDur cs
  | [] => rfl
  | c :: cs => by
    simp only [Clip.mapLeavesList, Clip.maxDur, Clip.mapLeaves_dur f hf c,
      Clip.mapLeavesList_maxDur f hf cs]

/-- The duration of a lagged group under a change of the leaf clips that keeps durations. -/
theorem Clip.mapLeavesList_lagDur (f : Clip K → Clip K) (hf : ∀ c, (f c).dur = c.dur) (r : Rat) :
    ∀ cs : List (Clip K), Clip.lagDur r (Clip.mapLeavesList f cs) = Clip.lagDur r cs
  | [] => rfl
  | c :: cs => by
    simp only [Clip.mapLeavesList, Clip.lagDur, Clip.mapLeaves_dur f hf c,
      Clip.mapLeavesList_lagDur f hf r cs]

end

/-- A rate changes the progress of a clip and never its duration. -/
theorem Clip.rate_dur (c : Clip K) (r : Rate) : (c.rate r).dur = c.dur := by
  refine Clip.mapLeaves_dur _ (fun l => ?_) c
  cases l <;> rfl

/-- No clip of a group lasts longer than the clips together. -/
theorem Clip.le_maxDur : ∀ (cs : List (Clip K)), ∀ c ∈ cs, c.dur ≤ Clip.maxDur cs
  | [], _, h => by simp at h
  | x :: xs, c, h => by
    simp only [Clip.maxDur]
    rcases List.mem_cons.1 h with rfl | h
    · grind
    · have := Clip.le_maxDur xs c h; grind

mutual

/-- A clip backward lasts as long as the clip. -/
theorem Clip.reverse_dur [Scalar K] : ∀ c : Clip K, c.reverse.dur = c.dur
  | .act n a d r => by
    simp only [Clip.reverse]
    split
    · split
      · simp only [Clip.dur, Clip.sumDur]; grind
      · rfl
    · rfl
  | .set .. | .wait _ | .pause .. | .motion .. | .custom .. | .invalid .. => rfl
  | .camera v a d r => by
    simp only [Clip.reverse]
    split <;> rfl
  | .seq cs => by
    simp only [Clip.reverse, Clip.dur, Clip.reverseSeq_sumDur cs [], Clip.sumDur]
    grind
  | .par cs => by
    simp only [Clip.reverse]
    split
    · rfl
    · simp only [Clip.dur]
      rw [Clip.reversePar_maxDur cs (Clip.maxDur cs) (Clip.le_maxDur cs) (Clip.maxDur_nonneg cs)]
      cases cs <;> simp [Clip.maxDur]
  | .lag r cs => by
    simp only [Clip.reverse]
    split
    · rfl
    · simp only [Clip.dur]
      rw [Clip.reverseLag_maxDur (max r 0) (by grind) cs _ 0 (by grind)]
      cases cs <;> simp [Clip.lagDur] <;> grind
  | .times n c => by simp only [Clip.reverse, Clip.dur, Clip.reverse_dur c]

/-- The reverses of the clips of a sequence, one after the other, last as long as the
sequence. -/
theorem Clip.reverseSeq_sumDur [Scalar K] : ∀ (cs acc : List (Clip K)),
    Clip.sumDur (Clip.reverseSeq cs acc) = Clip.sumDur cs + Clip.sumDur acc
  | [], acc => by simp only [Clip.reverseSeq, Clip.sumDur]; grind
  | c :: cs, acc => by
    simp only [Clip.reverseSeq, Clip.reverseSeq_sumDur cs (c.reverse :: acc), Clip.sumDur,
      Clip.reverse_dur c]
    grind

/-- The reverses of clips that ran together for `total` seconds last `total` seconds. -/
theorem Clip.reversePar_maxDur [Scalar K] : ∀ (cs : List (Clip K)) (total : Rat),
    (∀ c ∈ cs, c.dur ≤ total) → 0 ≤ total →
    Clip.maxDur (Clip.reversePar total cs) = if cs.isEmpty then 0 else total
  | [], _, _, _ => rfl
  | c :: cs, total, h, h0 => by
    have hc := h c (by simp)
    have ih := Clip.reversePar_maxDur cs total (fun x hx => h x (by simp [hx])) h0
    simp only [Clip.reversePar, Clip.maxDur, Clip.dur, Clip.sumDur, Clip.reverse_dur c, ih,
      List.isEmpty_cons]
    split <;> grind

/-- The reverses of clips that ran with lagged starts, the first of them from `s`, last from
`s` to the end of the group. -/
theorem Clip.reverseLag_maxDur [Scalar K] (r : Rat) (hr : 0 ≤ r) : ∀ (cs : List (Clip K))
    (total s : Rat), s + Clip.lagDur r cs ≤ total →
    Clip.maxDur (Clip.reverseLag r total s cs) = if cs.isEmpty then 0 else total - s
  | [], _, _, _ => rfl
  | c :: cs, total, s, h => by
    have hd := Clip.dur_nonneg c
    have hrd : 0 ≤ r * c.dur := Rat.mul_nonneg hr hd
    simp only [Clip.lagDur] at h
    have ih := Clip.reverseLag_maxDur r hr cs total (s + r * c.dur) (by grind)
    simp only [Clip.reverseLag, Clip.maxDur, Clip.dur, Clip.sumDur, Clip.reverse_dur c, ih,
      List.isEmpty_cons]
    split <;> grind

end

end Times

/-! ### The order of the cues -/

section Order

variable {K : Type}

/-- A cue of a list with one more cue is that cue or a cue of the list. -/
theorem mem_insertCue {c d : Cue K} : ∀ {l : List (Cue K)}, d ∈ insertCue c l ↔ d = c ∨ d ∈ l
  | [] => by simp [insertCue]
  | x :: xs => by
    simp only [insertCue]
    split
    · simp
    · simp only [List.mem_cons, mem_insertCue]; grind

/-- The cues in the order of their starts are the cues. -/
theorem mem_sortCues {cs : List (Cue K)} {c : Cue K} : c ∈ sortCues cs ↔ c ∈ cs := by
  have key : ∀ (l acc : List (Cue K)),
      c ∈ l.foldl (fun acc c => insertCue c acc) acc ↔ c ∈ acc ∨ c ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, mem_insertCue, List.mem_cons]
      grind
  simpa [sortCues] using key cs []

/-- A list of cues in the order of their starts stays in that order with one more cue. -/
theorem insertCue_sorted (c : Cue K) : ∀ {l : List (Cue K)}, l.Pairwise (·.start ≤ ·.start) →
    (insertCue c l).Pairwise (·.start ≤ ·.start)
  | [], _ => by simp [insertCue]
  | x :: xs, h => by
    have hx := List.pairwise_cons.1 h
    simp only [insertCue]
    split
    · next hlt =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Rat.le_of_lt hlt
      · exact Rat.le_trans (Rat.le_of_lt hlt) (hx.1 y hy)
    · next hge =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, insertCue_sorted c hx.2⟩
      rcases mem_insertCue.1 hy with rfl | hy
      · exact Rat.not_lt.1 hge
      · exact hx.1 y hy

/-- `sortCues` puts the cues in the order of their starts. -/
theorem sortCues_sorted (cs : List (Cue K)) : (sortCues cs).Pairwise (·.start ≤ ·.start) := by
  have key : ∀ (l acc : List (Cue K)), acc.Pairwise (·.start ≤ ·.start) →
      (l.foldl (fun acc c => insertCue c acc) acc).Pairwise (·.start ≤ ·.start) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun acc h => ih _ (insertCue_sorted x h)
  exact key cs [] List.Pairwise.nil

/-- A cue put into a list in the order of the starts comes after the cues of its start. -/
theorem insertCue_filter (p : Rat) (c : Cue K) : ∀ {l : List (Cue K)},
    l.Pairwise (·.start ≤ ·.start) →
    (insertCue c l).filter (·.start == p) =
      l.filter (·.start == p) ++ (if c.start == p then [c] else [])
  | [], _ => by cases h : c.start == p <;> simp [insertCue, h]
  | x :: xs, h => by
    have hx := List.pairwise_cons.1 h
    simp only [insertCue]
    split
    · next hlt =>
      by_cases hc : c.start = p
      · have hnil : (x :: xs).filter (·.start == p) = [] := by
          refine List.filter_eq_nil_iff.2 fun y hy => ?_
          rcases List.mem_cons.1 hy with rfl | hy
          · simp only [beq_iff_eq]; grind
          · have := hx.1 y hy; simp only [beq_iff_eq]; grind
        rw [List.filter_cons_of_pos (by simpa using hc), hnil]
        simp [hc]
      · have : (c.start == p) = false := by simpa using hc
        simp [List.filter_cons (x := c), this]
    · rw [List.filter_cons, List.filter_cons, insertCue_filter p c hx.2]
      split <;> simp

/-- **Determinism of the order.** The cues of one start keep the order of the play: so the state of
an object depends on the play and the time only. -/
theorem sortCues_filter (p : Rat) (cs : List (Cue K)) :
    (sortCues cs).filter (·.start == p) = cs.filter (·.start == p) := by
  have key : ∀ (l acc : List (Cue K)), acc.Pairwise (·.start ≤ ·.start) →
      (l.foldl (fun acc c => insertCue c acc) acc).filter (·.start == p) =
        acc.filter (·.start == p) ++ l.filter (·.start == p) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc h
      rw [List.foldl_cons, ih _ (insertCue_sorted x h), insertCue_filter p x h, List.filter_cons]
      split <;> simp_all
  simpa [sortCues] using key cs [] List.Pairwise.nil

end Order

/-! ### The timeline of a scene -/

section Timeline

variable {K : Type} (s : Scene K)

/-- A scene does not last less than zero. -/
theorem dur_nonneg : 0 ≤ s.dur := Clip.dur_nonneg _

/-- The clips of the play tile the scene: the first starts at 0, each starts where the one before
it ends, and the last ends at the end of the scene. -/
theorem steps_tile : Tile 0 s.spans s.dur := by
  have h := Clip.spansSeq_tile 0 s.play
  rwa [Rat.zero_add] at h

/-- A time of a list with one more time is that time or a time of the list. -/
theorem mem_insertTime {x y : Rat} : ∀ {l : List Rat}, y ∈ insertTime x l → y = x ∨ y ∈ l
  | [], h => by simpa [insertTime] using h
  | z :: zs, h => by
    simp only [insertTime] at h
    split at h
    · simpa using h
    · split at h
      · exact .inr h
      · rcases List.mem_cons.1 h with rfl | h
        · simp
        · rcases mem_insertTime h with rfl | h
          · simp
          · simp [h]

/-- A list of times that increases strictly still does with one more time. -/
theorem insertTime_pairwise (x : Rat) : ∀ {l : List Rat}, l.Pairwise (· < ·) →
    (insertTime x l).Pairwise (· < ·)
  | [], _ => by simp [insertTime]
  | z :: zs, h => by
    have hz := List.pairwise_cons.1 h
    simp only [insertTime]
    split
    · next hxz =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hxz
      · have := hz.1 y hy; grind
    · split
      · exact h
      · next h1 h2 =>
        refine List.pairwise_cons.2 ⟨fun y hy => ?_, insertTime_pairwise x hz.2⟩
        rcases mem_insertTime hy with rfl | hy
        · grind
        · exact hz.1 y hy

/-- A time that is not before the first time of a list does not change its first time. -/
theorem insertTime_head {x a : Rat} (hx : a ≤ x) : ∀ {l : List Rat}, l.head? = some a →
    (insertTime x l).head? = some a
  | [], h => by simp at h
  | z :: zs, h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [insertTime]
    have : ¬ x < z := by grind
    simp only [this, ↓reduceIte]
    split <;> rfl

/-- A time that is not after the last time of a list does not change its last time. -/
theorem insertTime_last {x b : Rat} (hx : x ≤ b) : ∀ {l : List Rat}, l.getLast? = some b →
    (insertTime x l).getLast? = some b
  | [], h => by simp at h
  | [z], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp only [insertTime]
    split
    · simp
    · split
      · simp
      · next h1 h2 => exact absurd (by grind : x = z) h2
  | z :: w :: zs, h => by
    rw [List.getLast?_cons_cons] at h
    have ih := insertTime_last hx h
    simp only [insertTime] at ih ⊢
    split
    · simpa [List.getLast?_cons_cons] using h
    · split
      · simpa [List.getLast?_cons_cons] using h
      · generalize (if x < w then x :: w :: zs else if x = w then w :: zs
          else w :: insertTime x zs) = l at ih ⊢
        cases l with
        | nil => simp at ih
        | cons a l => rw [List.getLast?_cons_cons]; exact ih

/-- The time `t` brought into the scene is in the scene. -/
theorem clampTime_mem (t : Rat) : 0 ≤ s.clampTime t ∧ s.clampTime t ≤ s.dur := by
  have := s.dur_nonneg
  simp only [clampTime]; grind

/-- The three properties of the boundaries of a scene that last `d` seconds. -/
def Bounded (d : Rat) (l : List Rat) : Prop :=
  l.Pairwise (· < ·) ∧ l.head? = some 0 ∧ l.getLast? = some d

/-- The properties of the boundaries stay when times of the scene are put in. -/
theorem bounded_foldl (xs : List Rat) : ∀ {l : List Rat}, Bounded s.dur l →
    Bounded s.dur (xs.foldl (fun acc x => insertTime (s.clampTime x) acc) l) := by
  induction xs with
  | nil => exact fun h => h
  | cons x xs ih =>
    intro l h
    have hm := s.clampTime_mem x
    exact ih ⟨insertTime_pairwise _ h.1, insertTime_head hm.1 h.2.1, insertTime_last hm.2 h.2.2⟩

/-- The boundaries of a scene have the three properties. -/
theorem boundaries_bounded : Bounded s.dur s.boundaries := by
  refine s.bounded_foldl _ ?_
  have hd := s.dur_nonneg
  refine ⟨insertTime_pairwise _ (by simp), insertTime_head hd rfl, ?_⟩
  simp only [insertTime]
  split
  · next h => exact absurd h (by grind)
  · split
    · next h => simp [h]
    · simp

/-- The boundaries of a scene increase strictly: no two are equal. -/
theorem boundaries_pairwise : s.boundaries.Pairwise (· < ·) := s.boundaries_bounded.1

/-- The first boundary of a scene is 0. -/
theorem boundaries_head : s.boundaries.head? = some 0 := s.boundaries_bounded.2.1

/-- The last boundary of a scene is its duration. -/
theorem boundaries_last : s.boundaries.getLast? = some s.dur := s.boundaries_bounded.2.2

/-- The spans between the neighbors of a list of times that increases tile the time from its
first time to its last. -/
theorem spansOf_tile : ∀ (a : Rat) (rest : List Rat) (b : Rat),
    (a :: rest).getLast? = some b → (a :: rest).Pairwise (· < ·) →
    Tile a (spansOf (a :: rest)) b
  | a, [], b, h, _ => by
    have : a = b := by simpa using h
    subst this
    exact .nil a
  | a, c :: rest, b, h, hp => by
    rw [List.getLast?_cons_cons] at h
    have hc := List.pairwise_cons.1 hp
    exact .cons (Rat.le_of_lt (hc.1 c (by simp))) (spansOf_tile c rest b h hc.2)

/-- The segments of a scene tile it: the first starts at 0, each starts where the one before it
ends, and the last ends at the end of the scene. So the timeline has no gap and no overlap. -/
theorem segments_tile : Tile 0 s.segments s.dur := by
  have hb := s.boundaries_bounded
  simp only [segments]
  cases hl : s.boundaries with
  | nil => rw [hl] at hb; simp [Bounded] at hb
  | cons a rest =>
    rw [hl] at hb
    have ha : a = 0 := by simpa using hb.2.1
    subst ha
    exact spansOf_tile 0 rest s.dur hb.2.2 hb.1

/-- A time put into a list is in the list. -/
theorem mem_insertTime_self (x : Rat) : ∀ (l : List Rat), x ∈ insertTime x l
  | [] => by simp [insertTime]
  | y :: ys => by
    simp only [insertTime]
    split
    · simp
    · split
      · next h => simp [h]
      · exact List.mem_cons_of_mem _ (mem_insertTime_self x ys)

/-- A time of a list stays in it when a time is put in. -/
theorem mem_insertTime_of_mem {x y : Rat} : ∀ {l : List Rat}, y ∈ l → y ∈ insertTime x l
  | [], h => by simp at h
  | z :: zs, h => by
    simp only [insertTime]
    split
    · exact List.mem_cons_of_mem _ h
    · split
      · exact h
      · rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (mem_insertTime_of_mem h)

/-- The start and the end of every cue of a scene are boundaries of the scene. -/
theorem mem_boundaries {q : Cue K} (hq : q ∈ s.cues) :
    q.start ∈ s.boundaries ∧ q.stop ∈ s.boundaries := by
  have hb := Clip.cues_bounds s.clip 0 q hq
  have hs := q.start_le_stop
  have e1 : s.clampTime q.start = q.start := by simp only [clampTime, dur]; grind
  have e2 : s.clampTime q.stop = q.stop := by simp only [clampTime, dur]; grind
  have key : ∀ (xs acc : List Rat) (y : Rat), (y ∈ acc ∨ ∃ x ∈ xs, s.clampTime x = y) →
      y ∈ xs.foldl (fun acc x => insertTime (s.clampTime x) acc) acc := by
    intro xs
    induction xs with
    | nil => intro acc y h; simpa using h
    | cons x xs ih =>
      intro acc y h
      refine ih _ y ?_
      rcases h with h | ⟨x', hx', rfl⟩
      · exact .inl (mem_insertTime_of_mem h)
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · exact .inl (mem_insertTime_self _ _)
        · exact .inr ⟨x', hx', rfl⟩
  refine ⟨key _ _ _ (.inr ⟨q.start, ?_, e1⟩), key _ _ _ (.inr ⟨q.stop, ?_, e2⟩)⟩ <;>
    exact List.mem_flatMap.2 ⟨q, hq, by simp⟩

end Timeline

/-! ### The denotation -/

section Denotation

variable {K : Type} [Scalar K]

/-- A clip that has ended is at its final progress. -/
theorem progress_of_stop_le (a d : Rat) (r : Rate) {t : Rat} (h : a + max d 0 ≤ t) :
    progress a d r t = r.final := by
  simp only [progress]
  by_cases hd : d ≤ 0
  · simp only [hd, ↓reduceIte]
  · have : a + d ≤ t := by grind
    simp only [hd, this, ↓reduceIte]

/-- A clip that takes time starts at the progress 0. -/
theorem progress_start (a : Rat) {d : Rat} (r : Rate) (hd : 0 < d) : progress a d r a = 0 := by
  have h1 : ¬ d ≤ 0 := by grind
  have h2 : ¬ a + d ≤ a := by grind
  have h3 : (a - a) / d = 0 := by grind
  simp [progress, h1, h2, h3]

/-- A cue that has not started changes nothing. -/
theorem Cue.applyTo_of_lt (n : String) (ctr : Delta K → Option (K × K)) {t : Rat} (c : Cue K)
    (δ : Delta K) (h : t < c.start) : c.applyTo n ctr t δ = δ := by
  simp [Cue.applyTo, h]

/-- A cue of an act on its own object that has started is the act at its progress. -/
theorem Cue.applyTo_act (n : String) (ctr : Delta K → Option (K × K)) {t st d : Rat} (a : Act K)
    (r : Rate) (δ : Delta K) (h : st ≤ t) :
    Cue.applyTo n ctr t ⟨st, .act n a d r⟩ δ = a.step (ctr δ) (progress st d r t) δ := by
  have : ¬ t < st := Rat.not_lt.2 h
  simp [Cue.applyTo, this]

/-- A cue that has ended has, at every later time, the effect that it has at its end. -/
theorem Cue.applyTo_of_stop_le (n : String) (ctr : Delta K → Option (K × K)) {t : Rat} (c : Cue K)
    (δ : Delta K) (h : c.stop ≤ t) : c.applyTo n ctr t δ = c.applyTo n ctr c.stop δ := by
  have hs := c.start_le_stop
  have h1 : ¬ t < c.start := by grind
  have h2 : ¬ c.stop < c.start := by grind
  obtain ⟨start, clip⟩ := c
  simp only [Cue.applyTo, h1, h2, ↓reduceIte]
  cases clip with
  | act m a d r =>
    simp only [Cue.stop, Clip.dur] at h ⊢
    rw [progress_of_stop_le start d r h, progress_of_stop_le start d r (Rat.le_refl)]
  | custom m d f =>
    simp only [Cue.stop, Clip.dur] at h ⊢
    have e1 : min (t - start) (max d 0) = max d 0 := by grind
    have e2 : min (start + max d 0 - start) (max d 0) = max d 0 := by grind
    rw [e1, e2]
  | motion m e =>
    simp only [Cue.stop, Clip.dur] at h ⊢
    have e1 : min (t - start) (max e.dur 0) = max e.dur 0 := by grind
    have e2 : min (start + max e.dur 0 - start) (max e.dur 0) = max e.dur 0 := by grind
    rw [e1, e2]
  | _ => rfl

/-- Cues that have not started change nothing. -/
theorem foldl_applyTo_of_lt (n : String) (ctr : Delta K → Option (K × K)) {t : Rat} :
    ∀ (cs : List (Cue K)) (δ : Delta K), (∀ c ∈ cs, t < c.start) →
      cs.foldl (fun δ c => c.applyTo n ctr t δ) δ = δ
  | [], _, _ => rfl
  | c :: cs, δ, h => by
    rw [List.foldl_cons, Cue.applyTo_of_lt n ctr c δ (h c (by simp))]
    exact foldl_applyTo_of_lt n ctr cs δ fun c' hc' => h c' (by simp [hc'])

/-- Cues that have ended have their final effects. -/
theorem foldl_applyTo_of_stop_le (n : String) (ctr : Delta K → Option (K × K)) {t : Rat} :
    ∀ (cs : List (Cue K)) (δ : Delta K), (∀ c ∈ cs, c.stop ≤ t) →
      cs.foldl (fun δ c => c.applyTo n ctr t δ) δ =
        cs.foldl (fun δ c => c.applyTo n ctr c.stop δ) δ
  | [], _, _ => rfl
  | c :: cs, δ, h => by
    rw [List.foldl_cons, List.foldl_cons, Cue.applyTo_of_stop_le n ctr c δ (h c (by simp))]
    exact foldl_applyTo_of_stop_le n ctr cs _ fun c' hc' => h c' (by simp [hc'])

/-- The look that the morphs leave is no change of the pose. -/
theorem Track.settled_pose (tr : Track K) (v : String → Rat) (t : Rat) (δ : Delta K) :
    (tr.settled v t δ).pose = δ.pose := by
  simp only [Track.settled]
  split <;> rfl

/-- The state of an object while the clip `q` runs, when the clips `pre` of its track have ended
and the clips `post` have not started: `q` at its progress, applied to the final effects of the
clips before it, with the look that the morphs leave (`Track.settled`, which changes no pose). The
state before `q` does not depend on the time. -/
theorem Track.at_split (tr : Track K) (v : String → Rat) (pre post : List (Cue K)) (q : Cue K)
    {t : Rat} (h : tr.cues = pre ++ q :: post) (hpre : ∀ c ∈ pre, c.stop ≤ t)
    (hpost : ∀ c ∈ post, t < c.start) :
    tr.at v t = tr.settled v t (q.applyTo tr.name (tr.ctr v) t
      (pre.foldl (fun δ c => c.applyTo tr.name (tr.ctr v) c.stop δ)
        { present := tr.present })) := by
  simp only [Track.at, Track.after, h, List.foldl_append, List.foldl_cons]
  rw [foldl_applyTo_of_lt tr.name (tr.ctr v) post _ hpost,
    foldl_applyTo_of_stop_le tr.name (tr.ctr v) pre _ hpre]

/-- The pose after a turn about a given point: the turn by the fraction `p` of its angle, after
the pose before. -/
theorem Act.step_pose_turn (c₀ : Option (K × K)) (q : Turn) (c : K × K) (p : Rat) (δ : Delta K) :
    ((Act.turn q (some c)).step c₀ p δ).pose = pushMove (.turn (q * p) c) δ.pose := rfl

/-- The pose after a slide: the translation by the fraction `p` of its vector, after the pose
before. -/
theorem Act.step_pose_slide (c₀ : Option (K × K)) (v : K × K) (p : Rat) (δ : Delta K) :
    ((Act.slide v).step c₀ p δ).pose =
      pushMove (.shift (Scalar.ofRat p * v.1, Scalar.ofRat p * v.2)) δ.pose := rfl

/-- The pose after a scaling about a given point: the scaling by `1 + (k - 1) p`, after the pose
before. -/
theorem Act.step_pose_scale (c₀ : Option (K × K)) (k : Rat) (c : K × K) (p : Rat) (δ : Delta K) :
    ((Act.scale k (some c)).step c₀ p δ).pose =
      pushMove (.scale (Scalar.ofRat (1 + (k - 1) * p)) c) δ.pose := rfl

/-- The pose after a linear map: the map `(1 - p) I + p M`, after the pose before. -/
theorem Act.step_pose_apply (c₀ : Option (K × K)) (a b c d : K) (p : Rat) (δ : Delta K) :
    ((Act.apply a b c d).step c₀ p δ).pose =
      pushMove (.matrix (Scalar.ofRat (1 - p) + Scalar.ofRat p * a) (Scalar.ofRat p * b)
        (Scalar.ofRat p * c) (Scalar.ofRat (1 - p) + Scalar.ofRat p * d)) δ.pose := rfl

/-- The progress of a clip under the linear rate is the fraction of its time that has passed. -/
theorem progress_linear {a d t : Rat} (hd : 0 < d) (h0 : a ≤ t) (h1 : t ≤ a + d) :
    progress a d .linear t = (t - a) / d := by
  have hd' : ¬ d ≤ 0 := by grind
  simp only [progress, hd', ↓reduceIte]
  split
  · have e : (t - a) / d = 1 := by
      have : t = a + d := by grind
      subst this; grind
    rw [e]; decide +kernel
  · exact Rate.linear_eval (div_nonneg' (by grind) hd) (div_le_one' hd (by grind))

/-- The progress of a clip under the default rate is smoothstep of the fraction of its time that
has passed. -/
theorem progress_smooth {a d t : Rat} (hd : 0 < d) (h0 : a ≤ t) (h1 : t ≤ a + d) :
    progress a d .smooth t =
      3 * ((t - a) / d) * ((t - a) / d) - 2 * ((t - a) / d) * ((t - a) / d) * ((t - a) / d) := by
  have hd' : ¬ d ≤ 0 := by grind
  simp only [progress, hd', ↓reduceIte]
  split
  · have e : (t - a) / d = 1 := by
      have : t = a + d := by grind
      subst this; grind
    rw [e]; decide +kernel
  · exact Rate.smooth_eval (div_nonneg' (by grind) hd) (div_le_one' hd (by grind))

omit [Scalar K] in
/-- A cue that is an act on an object is the cue of its start, its object, its act, its duration
and its rate. -/
theorem Cue.eq_of_act? {c : Cue K} {a d : Rat} {m : String} {act : Act K} {r : Rate}
    (h : c.act? = some ⟨a, m, act, d, r⟩) : c = ⟨a, .act m act d r⟩ := by
  obtain ⟨start, clip⟩ := c
  cases clip <;> simp [Cue.act?] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

omit [Scalar K] in
/-- Cues that are acts on objects are the cues of their data. -/
theorem Cue.eq_of_map_act? : ∀ {cs : List (Cue K)} {as : List (ActCue K)},
    cs.map Cue.act? = as.map some → cs = as.map ActCue.cue
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: cs, ⟨st, m, act, d, r⟩ :: as, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Cue.eq_of_act? h1, Cue.eq_of_map_act? h2]
    rfl

/-- The state of an object whose track is one act on it, from the start of the act on: the act
at its progress, from the first state. -/
theorem Track.at_single (tr : Track K) (v : String → Rat) {a d : Rat} {act : Act K} {r : Rate}
    (h : tr.cues.map Cue.act? = [some ⟨a, tr.name, act, d, r⟩]) {t : Rat} (ht : a ≤ t) :
    tr.at v t = act.step (tr.ctr v { present := tr.present }) (progress a d r t)
      { present := tr.present } := by
  have ht' : ¬ t < a := by grind
  cases hc : tr.cues with
  | nil => rw [hc] at h; simp at h
  | cons c cs =>
    rw [hc] at h
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h
    obtain ⟨h1, rfl⟩ := h
    have := Cue.eq_of_act? h1
    subst this
    cases act <;>
      simp [Track.at, Track.settled, Track.newLook, Track.after, Cue.reshapes?, hc, Cue.applyTo,
        ht', Act.step, Delta.withLook, Delta.look, ActedLook.renewed, Delta.move] <;>
      grind

omit [Scalar K] in
/-- The state of an object of a prepared scene, by the name of its track. -/
theorem lookup_tracks_eq_find (tracks : List (Track K)) (f : Track K → Delta K) (n : String) :
    (tracks.map fun tr => (tr.name, f tr)).lookup n =
      (tracks.find? fun tr => n == tr.name).map f := by
  induction tracks with
  | nil => rfl
  | cons tr trs ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    cases n == tr.name <;> simp [ih]

/-- A cue that has ended by `a`, or that starts after `b`, has one effect at every time from `a`
to `b`. -/
theorem Cue.applyTo_rest (n : String) (ctr : Delta K → Option (K × K)) {a b t : Rat}
    (c : Cue K) (δ : Delta K) (hat : a ≤ t) (htb : t ≤ b) (hc : c.stop ≤ a ∨ b < c.start) :
    c.applyTo n ctr t δ = c.applyTo n ctr a δ := by
  rcases hc with hc | hc
  · rw [Cue.applyTo_of_stop_le n ctr c δ (Rat.le_trans hc hat),
      Cue.applyTo_of_stop_le n ctr c δ hc]
  · rw [Cue.applyTo_of_lt n ctr c δ (by grind), Cue.applyTo_of_lt n ctr c δ (by grind)]

omit [Scalar K] in
/-- A cue that has ended by `a`, or that starts after `b`, is a morph at one progress at every time
from `a` to `b`. -/
theorem Cue.reshapes?_rest (c : Cue K) (n : String) {a b t : Rat} (hat : a ≤ t) (htb : t ≤ b)
    (hc : c.stop ≤ a ∨ b < c.start) : c.reshapes? n t = c.reshapes? n a := by
  have hs := c.start_le_stop
  obtain ⟨start, clip⟩ := c
  rcases hc with hc | hc
  · have h1 : ¬ t < start := by simp only at hs; grind
    have h2 : ¬ a < start := by simp only at hs; grind
    simp only [Cue.reshapes?, h1, h2, ↓reduceIte]
    cases clip with
    | act m x d r =>
      simp only [Cue.stop, Clip.dur] at hc
      cases x <;> simp only [progress_of_stop_le start d r (Rat.le_trans hc hat),
        progress_of_stop_le start d r hc]
    | _ => rfl
  · have h1 : t < start := by simp only at hc; grind
    have h2 : a < start := by simp only at hc; grind
    simp [Cue.reshapes?, h1, h2]

/-- If every cue of a track has ended by `a` or starts after `b`, the object has one state from
`a` to `b`. -/
theorem Track.at_rest (tr : Track K) (v : String → Rat) {a b t : Rat} (hat : a ≤ t) (htb : t ≤ b)
    (h : ∀ c ∈ tr.cues, c.stop ≤ a ∨ b < c.start) : tr.at v t = tr.at v a := by
  have key : ∀ (cs : List (Cue K)) (δ : Delta K), (∀ c ∈ cs, c.stop ≤ a ∨ b < c.start) →
      tr.after v t cs δ = tr.after v a cs δ := by
    intro cs
    simp only [Track.after]
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro δ hc
      simp only [List.foldl_cons]
      rw [Cue.applyTo_rest _ _ c δ hat htb (hc c (by simp))]
      exact ih _ fun c' hc' => hc c' (by simp [hc'])
  have part : ∀ (p : Cue K × Nat → Bool), ∀ c ∈ (tr.cues.zipIdx.filter p).map (·.1),
      c.stop ≤ a ∨ b < c.start := by
    intro p c hc
    obtain ⟨⟨c', i⟩, hm, rfl⟩ := List.mem_map.1 hc
    exact h _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hm).1)
  have look : tr.newLook v t = tr.newLook v a := by
    funext c i
    simp only [Track.newLook]
    rw [key _ _ (part _), key _ _ (part _)]
  have changes : (tr.cues.zipIdx.filterMap fun (c, i) => (c.reshapes? tr.name t).map (c, i, ·)) =
      tr.cues.zipIdx.filterMap fun (c, i) => (c.reshapes? tr.name a).map (c, i, ·) := by
    have all : ∀ cs : List (Cue K × Nat), (∀ c ∈ cs, c.1 ∈ tr.cues) →
        (cs.filterMap fun (c, i) => (c.reshapes? tr.name t).map (c, i, ·)) =
          cs.filterMap fun (c, i) => (c.reshapes? tr.name a).map (c, i, ·) := by
      intro cs
      induction cs with
      | nil => exact fun _ => rfl
      | cons c cs ih =>
        intro hc
        simp only [List.filterMap_cons, ih fun c' hc' => hc c' (by simp [hc']),
          Cue.reshapes?_rest c.1 tr.name hat htb (h c.1 (hc c (by simp)))]
    exact all _ fun c hc => List.fst_mem_of_mem_zipIdx hc
  simp only [Track.at, Track.settled, key _ _ h, look, changes]

/-- A clip that has ended by `a` has one progress from `a` on. -/
theorem progress_rest {st d : Rat} (r : Rate) {a t : Rat} (hat : a ≤ t)
    (hc : st + max d 0 ≤ a) : progress st d r t = progress st d r a := by
  rw [progress_of_stop_le st d r (Rat.le_trans hc hat), progress_of_stop_le st d r hc]

omit [Scalar K] in
/-- If every cue of a tracked value has ended by `a` or starts after `b`, the value is one value
from `a` to `b`. -/
theorem valueOf_rest (v : Rat) {a b t : Rat} (hat : a ≤ t) (htb : t ≤ b) :
    ∀ (cs : List (Cue K)), (∀ c ∈ cs, c.stop ≤ a ∨ b < c.start) →
      valueOf v cs t = valueOf v cs a := by
  intro cs h
  simp only [valueOf]
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [← ih _ fun c' hc' => h c' (by simp [hc'])]
    congr 1
    obtain ⟨st, clip⟩ := c
    rcases h ⟨st, clip⟩ (by simp) with hc | hc
    · simp only [Cue.stop] at hc
      have h1 : ¬ t < st := by have := Clip.dur_nonneg clip; grind
      have h2 : ¬ a < st := by have := Clip.dur_nonneg clip; grind
      simp only [h1, h2, ↓reduceIte]
      cases clip with
      | set x to d r => simp only [Clip.dur] at hc; simp only [progress_rest r hat hc]
      | _ => rfl
    · have h1 : t < st := by grind
      have h2 : a < st := by grind
      simp [h1, h2]

omit [Scalar K] in
/-- If every cue of the camera has ended by `a` or starts after `b`, the frame is one frame from
`a` to `b`. -/
theorem frameOf_rest (f : Frame) {a b t : Rat} (hat : a ≤ t) (htb : t ≤ b) :
    ∀ (cs : List (Cue K)), (∀ c ∈ cs, c.stop ≤ a ∨ b < c.start) →
      frameOf f cs t = frameOf f cs a := by
  intro cs h
  simp only [frameOf]
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [← ih _ fun c' hc' => h c' (by simp [hc'])]
    congr 1
    obtain ⟨st, clip⟩ := c
    rcases h ⟨st, clip⟩ (by simp) with hc | hc
    · simp only [Cue.stop] at hc
      have h1 : ¬ t < st := by have := Clip.dur_nonneg clip; grind
      have h2 : ¬ a < st := by have := Clip.dur_nonneg clip; grind
      simp only [h1, h2, ↓reduceIte]
      cases clip with
      | camera v act d r => simp only [Clip.dur] at hc; simp only [progress_rest r hat hc]
      | _ => rfl
    · have h1 : t < st := by grind
      have h2 : a < st := by grind
      simp [h1, h2]

/-! ### The camera -/

/-- True if the cue is a camera that follows an object. -/
def Cue.follows (c : Cue K) : Bool :=
  match c.clip with
  | .camera _ (.follow _) _ _ => true
  | _ => false

/-- A camera that follows no object is its frame: the camera is `frameOf`, and the center of the
view is that of the frame. -/
theorem cameraOf_eq_frameOf (seek : String → Rat → Option (Spot K)) (t : Rat) :
    ∀ (cs : List (Cue K)) (f : Frame), (∀ c ∈ cs, c.follows = false) →
      cameraOf seek { frame := f } cs t = { frame := frameOf f cs t } := by
  intro cs
  induction cs with
  | nil => exact fun _ _ => rfl
  | cons c cs ih =>
    intro f h
    have hc := h c (by simp)
    have ih := fun f => ih f fun c' hc' => h c' (by simp [hc'])
    simp only [cameraOf, frameOf, List.foldl_cons] at ih ⊢
    rw [← ih]
    congr 1
    obtain ⟨st, clip⟩ := c
    split
    · rfl
    · cases clip with
      | camera v act d r =>
        cases act with
        | follow n => simp [Cue.follows] at hc
        | to c h => simp only [Camera.act]; split <;> rfl
        | pan v => rfl
        | zoom k => rfl
      | _ => rfl

/-- If every cue of the camera has ended by `a` or starts after `b`, the camera is one camera from
`a` to `b`, whatever the objects that it followed do then. -/
theorem cameraOf_rest (seek : String → Rat → Option (Spot K)) (f : Camera K) {a b t : Rat}
    (hat : a ≤ t) (htb : t ≤ b) :
    ∀ (cs : List (Cue K)), (∀ c ∈ cs, c.stop ≤ a ∨ b < c.start) →
      cameraOf seek f cs t = cameraOf seek f cs a := by
  intro cs h
  simp only [cameraOf]
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [← ih _ fun c' hc' => h c' (by simp [hc'])]
    congr 1
    have hs := c.start_le_stop
    rcases h c (by simp) with hc | hc
    · have h1 : ¬ t < c.start := by grind
      have h2 : ¬ a < c.start := by grind
      have e : min t c.stop = min a c.stop := by grind
      simp only [h1, h2, ↓reduceIte, e]
      obtain ⟨st, clip⟩ := c
      cases clip with
      | camera v act d r =>
        simp only [Cue.stop, Clip.dur] at hc
        cases act <;> simp only [progress_rest r hat hc]
      | _ => rfl
    · have h1 : t < c.start := by grind
      have h2 : a < c.start := by grind
      simp [h1, h2]

/-- The camera that looks at a point has it as the center of its view: `Camera.look` splits the
point into a rational point and the rest, and loses nothing. -/
theorem Camera.look_center [L : LawfulScalar K] (x : Spot K) (c : Camera K) :
    (c.look x).center = x.point := by
  letI := L.field
  have add_sub (a b : K) : a + (b - a) = b := by
    rw [L.add_eq, L.sub_eq]
    exact Law.add_sub_self a b
  have of_zero (a b : K) (h : Scalar.isZero (b - a) = true) : a = b := by
    rw [L.isZero_iff, L.sub_eq] at h
    exact Law.eq_of_sub_zero a b h
  obtain ⟨⟨x, y⟩, n⟩ := x
  simp only [Camera.look, Camera.center, vsub, vadd]
  by_cases hz : (Scalar.isZero (x - Scalar.ofRat (Near.ratPoint (x, y)).1) &&
      Scalar.isZero (y - Scalar.ofRat (Near.ratPoint (x, y)).2)) = true
  · simp only [hz, ↓reduceIte]
    simp only [Bool.and_eq_true] at hz
    rw [of_zero _ _ hz.1, of_zero _ _ hz.2]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, add_sub]

/-- **The camera that follows.** While the camera cue `q` follows the object `n`, and after it until
the next camera cue starts, the center of the view is the point that `seek` gives for the object at
that time (at the end of the clip, after it), and the camera is marked `near` exactly when that
point is. -/
theorem cameraOf_follow [LawfulScalar K] (seek : String → Rat → Option (Spot K)) (f : Camera K)
    {t st d : Rat} {v n : String} {r : Rate} (pre post : List (Cue K))
    (hst : st ≤ t) (hpost : ∀ c ∈ post, t < c.start) {x : Spot K}
    (hx : seek n (min t (st + max d 0)) = some x) :
    let c := cameraOf seek f (pre ++ ⟨st, .camera v (.follow n) d r⟩ :: post) t
    c.center = x.point ∧ c.near = x.near := by
  have rest : ∀ (cs : List (Cue K)) (g : Camera K), (∀ c ∈ cs, t < c.start) →
      cameraOf seek g cs t = g := by
    intro cs
    induction cs with
    | nil => exact fun _ _ => rfl
    | cons c cs ih =>
      intro g h
      have := ih g fun c' hc' => h c' (by simp [hc'])
      simp only [cameraOf, List.foldl_cons, h c (by simp), ↓reduceIte] at this ⊢
      exact this
  have e : cameraOf seek f (pre ++ ⟨st, .camera v (.follow n) d r⟩ :: post) t =
      (cameraOf seek f pre t).look x := by
    have := rest post ((cameraOf seek f pre t).look x) hpost
    have hn : ¬ t < st := by grind
    simp only [cameraOf, List.foldl_append, List.foldl_cons, Cue.stop, Clip.dur, hn, ↓reduceIte,
      hx] at this ⊢
    exact this
  simp only [e, Camera.look_center, true_and]
  rfl

/-! ### Trails -/

omit [Scalar K] in
/-- If every cue has ended by `a` or starts after `b`, the last time of a move is one time from `a`
to `b`. -/
theorem movedUntil_rest {a b t : Rat} (hat : a ≤ t) (htb : t ≤ b) :
    ∀ (cs : List (Cue K)), (∀ c ∈ cs, c.stop ≤ a ∨ b < c.start) →
      movedUntil cs t = movedUntil cs a := by
  intro cs h
  suffices key : ∀ m : Rat,
      cs.foldl (fun m c => if t < c.start then m else max m (min t c.stop)) m =
        cs.foldl (fun m c => if a < c.start then m else max m (min a c.stop)) m from key 0
  induction cs with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih fun c' hc' => h c' (by simp [hc'])]
    congr 1
    have hs := c.start_le_stop
    rcases h c (by simp) with hc | hc <;> grind

/-- A trail that does not fade stays as it is while no cue that moves its point runs. -/
theorem Prepared.trailAt_rest (p : Prepared K) (tr : Trail K) (hf : tr.fade = none)
    (cs : List (Cue K)) {a b t : Rat} (hat : a ≤ t) (htb : t ≤ b)
    (h : ∀ c ∈ cs, c.stop ≤ a ∨ b < c.start) : p.trailAt tr cs t = p.trailAt tr cs a := by
  have e : movedUntil cs (min (tr.stop.getD t) t) = movedUntil cs (min (tr.stop.getD a) a) := by
    cases tr.stop with
    | none =>
      simp only [Option.getD_none]
      rw [show min t t = t by grind, show min a a = a by grind]
      exact movedUntil_rest hat htb cs h
    | some x =>
      simp only [Option.getD_some]
      by_cases hx : x ≤ a
      · rw [show min x t = x by grind, show min x a = x by grind]
      · rw [show min x a = a by grind]
        exact movedUntil_rest (b := b) (by grind) (by grind) cs h
  simp only [Prepared.trailAt, hf, e]

variable (s : Scene K)

/-- The state of an object of a scene at a time is the state of the track of its name. -/
theorem deltaAt_of_track (n : String) (t : Rat) {tr : Track K}
    (h : s.prepare.tracks.find? (fun tr => n == tr.name) = some tr) :
    s.deltaAt n t = tr.at (s.prepare.valueFn (s.clampTime t)) (s.clampTime t) := by
  simp only [deltaAt, stateAt, Prepared.stateAt, lookup_tracks_eq_find, h, Option.map_some,
    Option.getD_some]

/-- The state of an object of a scene at a time is the state of its track at that time, brought
into the scene. -/
theorem deltaAt_eq (n : String) (t : Rat) :
    s.deltaAt n t =
      ((s.prepare.tracks.map fun tr =>
        (tr.name, tr.at (s.prepare.valueFn (s.clampTime t)) (s.clampTime t))).lookup n).getD
        {} := rfl

/-- Before its start, a scene shows its first picture. -/
theorem at_of_le_zero {t : Rat} (h : t ≤ 0) : s.at t = s.at 0 := by
  have hd := s.dur_nonneg
  have e : s.clampTime t = s.clampTime 0 := by simp only [clampTime]; grind
  simp only [Scene.at, stateAt, e]

/-- After its end, a scene shows its last picture. -/
theorem at_of_dur_le {t : Rat} (h : s.dur ≤ t) : s.at t = s.at s.dur := by
  have hd := s.dur_nonneg
  have e : s.clampTime t = s.clampTime s.dur := by simp only [clampTime]; grind
  simp only [Scene.at, stateAt, e]

/-- The pictures that a baker makes with the scene prepared once are the pictures of the scene
at the times. -/
theorem atAll_eq (ts : List Rat) : s.atAll ts = ts.map s.at := rfl

/-- Frame `i` of a baked output at `fps` frames per second is the scene at the time `i / fps`. -/
theorem frame'_eq (i fps : Nat) : s.frame' i fps = s.at ((i : Rat) / max fps 1) := rfl

/-- A scene whose last state is its first state ends as it starts. -/
theorem closes_of_stateAt_eq (h : s.stateAt s.dur = s.stateAt 0) : s.Closes := by
  simp only [Closes, Scene.at, h]

/-- The cues of the tracks, of the tracked values and of the camera of a prepared scene are cues
of the scene. -/
theorem mem_cues_of_prepare {c : Cue K} :
    ((∃ tr ∈ s.prepare.tracks, c ∈ tr.cues) ∨ (∃ x ∈ s.prepare.values, c ∈ x.2.2) ∨
      c ∈ s.prepare.camera) → c ∈ s.cues := by
  intro h
  simp only [prepare, List.mem_map, List.mem_filter] at h
  rcases h with ⟨tr, ⟨n, _, rfl⟩, hc⟩ | ⟨x, ⟨y, _, rfl⟩, hc⟩ | hc
  · simp only [List.mem_filter] at hc; exact mem_sortCues.1 hc.1
  · simp only [List.mem_filter] at hc; exact mem_sortCues.1 hc.1
  · exact mem_sortCues.1 hc.1

/-- The cues of the insets of a prepared scene are cues of the scene. -/
theorem mem_cues_of_insets {c : Cue K} {i : String × Frame × List (Cue K)}
    (hi : i ∈ s.prepare.insets) (h : c ∈ i.2.2) : c ∈ s.cues := by
  simp only [prepare, List.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact mem_sortCues.1 (List.mem_filter.1 h).1

/-- The cues that move the point of a trail of a prepared scene are cues of the scene. -/
theorem mem_cues_of_trails {c : Cue K} {x : Trail K × List (Cue K) × Nat}
    (hx : x ∈ s.prepare.trails) (h : c ∈ x.2.1) : c ∈ s.cues ∧ x.1 ∈ s.trails := by
  simp only [prepare, List.mem_map] at hx
  obtain ⟨tr, htr, rfl⟩ := hx
  refine ⟨?_, htr⟩
  simp only at h
  generalize List.find? _ _ = o at h
  cases o with
  | none => simp at h
  | some w =>
    simp only [Option.map_some, Option.getD_some, stirring] at h
    exact mem_sortCues.1 (List.mem_filter.1 h).1

/-- The trails of a prepared scene are the trails of the scene. -/
theorem mem_trails_of_prepare {x : Trail K × List (Cue K) × Nat} (hx : x ∈ s.prepare.trails) :
    x.1 ∈ s.trails := by
  simp only [prepare, List.mem_map] at hx
  obtain ⟨tr, htr, rfl⟩ := hx
  exact htr

omit [Scalar K] in
/-- The changes of a text by cues end when these cues end or start. -/
theorem textChange_mem {cs : List (Cue K)} {n : String} {ch : TextChange}
    (h : ch ∈ textChanges cs n) : ∃ c ∈ cs, ch.stop = c.stop ∨ ch.stop = c.start := by
  simp only [textChanges, List.mem_filterMap] at h
  obtain ⟨⟨c, i⟩, hc, h⟩ := h
  refine ⟨c, List.fst_mem_of_mem_zipIdx hc, ?_⟩
  grind

/-- The cues of the tracks of the parts of texts are cues of the scene, and a text that the parts
belong to is there from the start, or from the end or the start of a cue on. -/
theorem parts_of_prepare {q : PartTrack K} (h : q ∈ s.prepare.parts) :
    (∀ c ∈ q.track.cues, c ∈ s.cues) ∧
      (q.since = 0 ∨ ∃ c ∈ s.cues, q.since = c.stop ∨ q.since = c.start) := by
  simp only [prepare, List.mem_flatMap] at h
  obtain ⟨n, -, h⟩ := h
  split at h
  · rename_i node part _
    simp only [List.mem_filterMap] at h
    obtain ⟨era, -, h⟩ := h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [List.mem_map, List.mem_filter] at hc
        obtain ⟨⟨c', i⟩, ⟨hc, -⟩, rfl⟩ := hc
        exact mem_sortCues.1 (List.fst_mem_of_mem_zipIdx hc)
      · cases era with
        | zero => exact .inl rfl
        | succ k =>
          simp only
          cases hk : (textChanges (sortCues s.cues) node)[k]? with
          | none => exact .inl rfl
          | some ch =>
            obtain ⟨c, hc, h⟩ := textChange_mem (List.mem_of_getElem? hk)
            exact .inr ⟨c, mem_sortCues.1 hc, h⟩
  · simp at h

/-- **Rests.** If no cue runs between the times `a` and `b` of a scene (each has ended by `a` or
starts after `b`), and the scene has no trail that fades, the scene shows one picture from `a` to
`b`: also when a camera has followed an object, and in its insets. -/
theorem at_rest {a b t : Rat} (ha : 0 ≤ a) (hb : b ≤ s.dur) (hat : a ≤ t) (htb : t ≤ b)
    (h : ∀ q ∈ s.cues, q.stop ≤ a ∨ b < q.start)
    (hf : ∀ tr ∈ s.trails, tr.fade = none := by decide) : s.at t = s.at a := by
  have et : s.clampTime t = t := by simp only [clampTime]; grind
  have ea : s.clampTime a = a := by have := s.dur_nonneg; simp only [clampTime]; grind
  have hv : s.prepare.values.map (fun (x, v, cs) => (x, valueOf v cs t)) =
      s.prepare.values.map (fun (x, v, cs) => (x, valueOf v cs a)) := by
    refine List.map_congr_left fun ⟨y, v, cs⟩ hx => ?_
    simp only
    rw [valueOf_rest _ hat htb _ fun c hc =>
      h c (s.mem_cues_of_prepare (.inr (.inl ⟨(y, v, cs), hx, hc⟩)))]
  have hw : s.prepare.valueFn t = s.prepare.valueFn a := by
    simp only [Prepared.valueFn, hv]
  simp only [Scene.at, stateAt, et, ea, Prepared.stateAt, hw, hv]
  congr 2
  · refine List.map_congr_left fun tr htr => ?_
    rw [tr.at_rest _ hat htb fun c hc => h c (s.mem_cues_of_prepare (.inl ⟨tr, htr, hc⟩))]
  · exact cameraOf_rest _ _ hat htb _ fun c hc => h c (s.mem_cues_of_prepare (.inr (.inr hc)))
  · refine List.map_congr_left fun q hq => ?_
    obtain ⟨hcues, hsince⟩ := s.parts_of_prepare hq
    have hs : t < q.since ↔ a < q.since := by
      rcases hsince with h0 | ⟨c, hc, h0⟩
      · grind
      · have : c.start ≤ c.stop := by
          have := c.clip.dur_nonneg
          simp only [Cue.stop]; grind
        have := h c hc
        grind
    rw [q.track.at_rest _ hat htb fun c hc => h c (hcues c hc)]
    simp only [hs]
  · refine List.map_congr_left fun i hi => ?_
    rw [cameraOf_rest _ _ hat htb _ fun c hc => h c (s.mem_cues_of_insets hi hc)]
  · refine List.map_congr_left fun x hx => ?_
    rw [Prepared.trailAt_rest _ _ (hf _ (s.mem_trails_of_prepare hx)) _ hat htb
      fun c hc => h c (s.mem_cues_of_trails hx hc).1]

/-- The frame of a scene whose camera follows no object is the fold of its camera cues. -/
theorem frameAt_eq (t : Rat) (h : ∀ c ∈ s.prepare.camera, c.follows = false) :
    s.frameAt t = frameOf s.frame s.prepare.camera (s.clampTime t) := by
  simp only [frameAt, State.frame, stateAt, Prepared.stateAt, cameraOf_eq_frameOf _ _ _ _ h]

/-- **The camera of a scene that follows.** At every time of a clip that follows the object `n`,
when the clips of the camera before it are `pre` and the ones after it, `post`, have not started,
the center of the view is the center of the object at that time (`Scene.centerAt`), in the field. -/
theorem cameraAt_follow [LawfulScalar K] {t st d : Rat} {v n : String} {r : Rate}
    {pre post : List (Cue K)}
    (hs : s.prepare.camera = pre ++ ⟨st, .camera v (.follow n) d r⟩ :: post)
    (h0 : st ≤ s.clampTime t) (h1 : s.clampTime t ≤ st + max d 0)
    (hpost : ∀ c ∈ post, s.clampTime t < c.start) {x : Spot K} (hx : s.centerAt n t = some x) :
    (s.cameraAt t).center = x.point ∧ (s.cameraAt t).near = x.near := by
  have e : min (s.clampTime t) (st + max d 0) = s.clampTime t := by grind
  have h := cameraOf_follow s.prepare.centerAt { frame := s.frame } (v := v) (r := r) pre post h0
    hpost (x := x) (by rw [e]; exact hx)
  simp only [← hs] at h
  simpa [cameraAt, stateAt, Prepared.stateAt] using h

/-- **The pose while a clip runs.** The pose of the object `n` at the time `t`, when its track is
the cues `pre`, then `q`, then `post`, the cues `pre` have ended and the cues `post` have not
started: the pose that `q` gives at `t`, from the state that the cues `pre` leave at their ends.
With `Act.step_pose_turn`, `Act.step_pose_slide`, `Act.step_pose_scale` and
`Act.step_pose_apply`, this is the exact pose at every rational time of the clip. -/
theorem poseAt_split (n : String) (t : Rat) {tr : Track K}
    (htr : s.prepare.tracks.find? (fun tr => n == tr.name) = some tr) {pre post : List (Cue K)}
    {q : Cue K} (hs : tr.cues = pre ++ q :: post) (hpre : ∀ c ∈ pre, c.stop ≤ s.clampTime t)
    (hpost : ∀ c ∈ post, s.clampTime t < c.start) :
    s.poseAt n t =
      let ctr := tr.ctr (s.prepare.valueFn (s.clampTime t))
      (q.applyTo tr.name ctr (s.clampTime t)
        (pre.foldl (fun δ c => c.applyTo tr.name ctr c.stop δ)
          { present := tr.present })).pose.reverse := by
  rw [poseAt, s.deltaAt_of_track n t htr, tr.at_split _ pre post q hs hpre hpost,
    Track.settled_pose]

/-- True if the cue is a turn or a scaling about the center of its object: the only cues that
read the center (`Cue.applyTo`). -/
def Cue.usesCenter (c : Cue K) : Bool :=
  match c.clip with
  | .act _ (.turn _ none) _ _ | .act _ (.scale _ none) _ _ => true
  | _ => false

/-- The center of an object matters only to a turn or a scaling about it. -/
theorem Cue.applyTo_center (n : String) (ctr ctr' : Delta K → Option (K × K)) (t : Rat)
    {c : Cue K} (h : c.usesCenter = false) (δ : Delta K) :
    c.applyTo n ctr t δ = c.applyTo n ctr' t δ := by
  obtain ⟨st, clip⟩ := c
  simp only [Cue.applyTo]
  split
  · rfl
  · cases clip with
    | act m a d r =>
      simp only
      split
      · cases a with
        | turn q c =>
          cases c with
          | none => simp [Cue.usesCenter] at h
          | some c => rfl
        | scale k c =>
          cases c with
          | none => simp [Cue.usesCenter] at h
          | some c => rfl
        | _ => rfl
      · rfl
    | _ => rfl

/-- Cues that do not read the center of their object give one state whatever the center is, each
cue `c` applied at the time `tm c`. -/
theorem foldl_applyTo_center (n : String) (ctr ctr' : Delta K → Option (K × K))
    (tm : Cue K → Rat) : ∀ (cs : List (Cue K)) (δ : Delta K), cs.all (!·.usesCenter) = true →
      cs.foldl (fun δ c => c.applyTo n ctr (tm c) δ) δ =
        cs.foldl (fun δ c => c.applyTo n ctr' (tm c) δ) δ
  | [], _, _ => rfl
  | c :: cs, δ, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [List.foldl_cons, List.foldl_cons, Cue.applyTo_center n ctr ctr' (tm c) h.1]
    exact foldl_applyTo_center n ctr ctr' tm cs _ (by simpa using h.2)

/-! ### What a scene claims -/

/-- At its start, every clip is exact. -/
theorem Row.not_floatingAt_start (r : Row) : r.floatingAt r.start = false := by
  simp [Row.floatingAt, Rat.lt_irrefl]

/-- At its end, every clip is exact. -/
theorem Row.not_floatingAt_stop (r : Row) : r.floatingAt r.stop = false := by
  simp [Row.floatingAt, Rat.lt_irrefl]

/-- While a clip that is an illustration runs, the scene does not claim that its picture is
exact, whatever the picture core finds in the picture. -/
theorem standingAt_of_floating (t : Rat) (r : Row) (hr : r ∈ s.table)
    (h : r.floatingAt (s.clampTime t) = true) : (s.standingAt t).exact = false := by
  have hm : (r.object, r.whys) ∈ s.floatingAt t := by
    simp only [floatingAt, List.mem_append, List.mem_map, List.mem_filter]
    exact .inl (.inl ⟨r, ⟨hr, h⟩, rfl⟩)
  have hne : s.floatingAt t ≠ [] := by
    intro he
    rw [he] at hm
    simp at hm
  simp only [Standing.exact, standingAt]
  cases hc : s.floatingAt t with
  | nil => exact absurd hc hne
  | cons => simp

end Denotation

/-! ### Exact moves keep the marks exact -/

section Exact

variable {K : Type} [Scalar K]

/-- The state of an object of a free path under exact moves: its shape and its text are its own,
no change runs, and it is not on a path. Its pose is any list of moves. -/
structure Delta.Plain (δ : Delta K) : Prop where
  /-- No element replaced the object. -/
  shape : δ.shape = none
  /-- No morph runs. -/
  morph : δ.morph = none
  /-- The text is the object's own. -/
  text : δ.text = none
  /-- No change of text runs. -/
  textTo : δ.textTo = none
  /-- The object leaves no replacement. -/
  leaves : δ.leaves = []
  /-- The object enters by no replacement. -/
  enters : δ.enters = none
  /-- No writing runs. -/
  written : δ.written = none
  /-- The object is not on a path. -/
  place : δ.place = none
  /-- No effect runs. -/
  effects : δ.effects = []

/-- An exact act keeps the state plain. -/
theorem Act.step_plain (c₀ : Option (K × K)) {a : Act K} (ha : exactAct a = true) (p : Rat)
    {δ : Delta K} (h : δ.Plain) : (a.step c₀ p δ).Plain := by
  cases a <;> simp only [exactAct, Bool.false_eq_true] at ha <;>
    first
    | exact ⟨h.shape, h.morph, h.text, h.textTo, h.leaves, h.enters, h.written, h.place, h.effects⟩
    | (simp only [Act.step]; split <;>
        exact ⟨h.shape, h.morph, h.text, h.textTo, h.leaves, h.enters, h.written, h.place,
          h.effects⟩)

/-- A cue of an exact act keeps the state plain. -/
theorem Cue.applyTo_plain (n : String) (ctr : Delta K → Option (K × K)) (t : Rat) {c : Cue K}
    (hc : exactCue c = true) {δ : Delta K} (h : δ.Plain) : (c.applyTo n ctr t δ).Plain := by
  obtain ⟨start, clip⟩ := c
  simp only [Cue.applyTo]
  split
  · exact h
  · cases clip with
    | act m a d r =>
      simp only [exactCue] at hc
      simp only
      split
      · exact Act.step_plain _ hc _ h
      · cases a <;> simp only [exactAct, Bool.false_eq_true] at hc <;> exact h
    | motion m e => simp [exactCue] at hc
    | custom m d f => simp [exactCue] at hc
    | _ => exact h

/-- The state of a track of exact acts is plain at every time. -/
theorem Track.at_plain (tr : Track K) (h : tr.cues.all exactCue = true) (v : String → Rat)
    (t : Rat) : (tr.at v t).Plain := by
  have key : ∀ (cs : List (Cue K)) (δ : Delta K), cs.all exactCue = true → δ.Plain →
      (cs.foldl (fun δ c => c.applyTo tr.name (tr.ctr v) t δ) δ).Plain := by
    intro cs
    induction cs with
    | nil => exact fun _ _ h => h
    | cons c cs ih =>
      intro δ hc hδ
      simp only [List.all_cons, Bool.and_eq_true] at hc
      exact ih _ hc.2 (Cue.applyTo_plain _ _ _ hc.1 hδ)
  have hp := key _ _ h (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
    Delta.Plain ({ present := tr.present } : Delta K))
  simp only [Track.at, Track.settled]
  split <;>
    exact ⟨hp.shape, hp.morph, hp.text, hp.textTo, hp.leaves, hp.enters, hp.written, hp.place,
      hp.effects⟩

/-- True if the field holds the step: a translation, a scaling, a linear map, or a turn whose
direction the field holds. -/
def plainStep : Xform.Step K → Bool
  | .shift _ | .scale .. | .matrix .. => true
  | .rotate q _ => (Scalar.unit? (K := K) q).isSome
  | _ => false

/-- An element that resolution keeps exact: a free path, in scopes that are transformations of
it by steps that the field holds. -/
inductive Good : Elem K → Prop where
  /-- A free path. -/
  | leaf (l : Leaf K) : freeLeaf l = true → Good (.leaf l)
  /-- A good element under translations, scalings, linear maps and held turns. -/
  | wrap (x : Xform K) (e : Elem K) : (∀ st ∈ x.steps, plainStep st = true) → Good e →
      Good (.scope { xform := x, wrapper := true } [e])

omit [Scalar K] in
/-- A free path whose style changes, with its decoration kept, is a free path. -/
theorem freeLeaf_mapStyle {l : Leaf K} (h : freeLeaf l = true) (g : StyleDelta → StyleDelta)
    (hg : ∀ st, (g st).decoration = st.decoration) : freeLeaf (Elem.mapStyle.go g l) = true := by
  unfold freeLeaf at h
  split at h
  · simp only [Elem.mapStyle.go, freeLeaf, hg]; exact h
  · simp at h

omit [Scalar K] in
/-- A change of the style of a free path that keeps its decoration gives a free path. -/
theorem freeElem_mapStyle {e : Elem K} (h : freeElem e = true) (g : StyleDelta → StyleDelta)
    (hg : ∀ st, (g st).decoration = st.decoration) : freeElem (e.mapStyle g) = true := by
  cases e with
  | leaf l => simpa [Elem.mapStyle, Elem.onElement, freeElem] using freeLeaf_mapStyle h g hg
  | scope sc body => simp [freeElem] at h

omit [Scalar K] in
/-- A free path at an opacity is a free path. -/
theorem freeElem_fade (o : Rat) {e : Elem K} (h : freeElem e = true) :
    freeElem (fadeElem o e) = true := by
  cases e with
  | leaf l =>
    simpa [fadeElem, Elem.onElement, freeElem] using
      freeLeaf_mapStyle h (fun st => { st with opacity := some (o * st.opacity.getD 1) })
        (fun _ => rfl)
  | scope sc body => simp [freeElem] at h

/-- The steps of a move that the field holds are steps that the field holds. -/
theorem Move.steps_plain {m : Move K} (hm : m.held = true) : ∀ st ∈ m.steps,
    plainStep st = true := by
  cases m <;> simp_all [Move.steps, Move.held, plainStep]

/-- A free path under a pose that the field holds is good. -/
theorem applyPose_good {pose : List (Move K)} (hp : ∀ m ∈ pose, m.held = true) {e : Elem K}
    (he : freeElem e = true) : Good (applyPose pose none e) := by
  simp only [applyPose]
  split
  · cases e with
    | leaf l => exact .leaf l he
    | scope sc body => simp [freeElem] at he
  · cases e with
    | leaf l =>
      refine .wrap _ _ (fun st hst => ?_) (.leaf l he)
      simp only [poseXform, List.mem_flatMap, List.mem_reverse] at hst
      obtain ⟨m, hm, hst⟩ := hst
      exact Move.steps_plain (hp m hm) st hst
    | scope sc body => simp [freeElem] at he

/-- The element of a free path in a plain state whose pose the field holds is good. -/
theorem Delta.apply_good (id : String) {δ : Delta K} (hδ : δ.Plain)
    (hp : ∀ m ∈ δ.pose, m.held = true) {e : Elem K} (he : freeElem e = true)
    {by_ : Beside K} (hb : by_.parts = []) : Good (δ.apply id e by_) := by
  simp only [Delta.apply, hδ.effects, withEffects, withWaves, List.isEmpty_nil, ↓reduceIte,
    List.foldl_nil]
  split
  · have hs : δ.shaped id e = e := by simp [Delta.shaped, hδ.shape, hδ.text]
    rw [hs, hδ.place]
    exact applyPose_good hp (freeElem_fade 0 he)
  · have h2 : freeElem (δ.painted e by_.around) = true := by
      simp only [Delta.painted]
      split
      · exact he
      · exact freeElem_mapStyle he _ (fun _ => rfl)
    have h3 : freeElem (δ.trimmed (δ.painted e by_.around)) = true := by
      simp only [Delta.trimmed]
      split
      · exact h2
      · exact freeElem_mapStyle h2 _ (fun _ => rfl)
    have h4 : freeElem (δ.layered (δ.trimmed (δ.painted e by_.around))) = true := by
      simp only [Delta.layered]
      split
      · exact freeElem_mapStyle h3 _ (fun _ => rfl)
      · exact h3
    have h0 : δ.twoLooks = false := by simp [Delta.twoLooks, hδ.morph, hδ.textTo]
    have h1 : δ.reshape id by_ e = δ.layered (δ.trimmed (δ.painted e by_.around)) := by
      simp [Delta.reshape, Delta.shaped, Delta.dressed, withParts, withWaves, hb, h0, hδ.shape,
        hδ.text, hδ.textTo, hδ.morph, hδ.written, hδ.effects]
    have h5 : freeElem (δ.faded (δ.layered (δ.trimmed (δ.painted e by_.around)))) = true := by
      simp only [Delta.faded]
      split
      · exact h4
      · exact freeElem_fade _ h4
    simp only [Delta.replaced, hδ.leaves, hδ.enters, List.foldl_nil, h0,
      Bool.false_eq_true, ↓reduceIte]
    rw [h1, hδ.place]
    exact applyPose_good hp h5

/-- The elements of a stage of free paths, each changed by a function that gives a good element,
are good. -/
theorem applyListAt_good (look : String → Option (StyleDelta → Elem K → Elem K))
    (hl : ∀ id f, look id = some f → ∀ (around : StyleDelta) (e : Elem K), freeElem e = true →
      Good (f around e)) (paints : String → List (Role × Rat)) (w : Where) (around : StyleDelta) :
    ∀ (es : List (Elem K)) (i : Nat), es.all freeElem = true →
      ∀ e ∈ Elem.applyListAt look paints w around i es, Good e
  | [], _, _, e, he => by simp [Elem.applyListAt] at he
  | x :: xs, i, h, e, he => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Elem.applyListAt, List.mem_cons] at he
    rcases he with rfl | he
    · cases x with
      | leaf l =>
        simp only [Elem.applyAt]
        split
        · split
          · next f hf => exact hl _ f hf _ _ h.1
          · exact .leaf l h.1
        · exact .leaf l h.1
      | scope sc body => simp [freeElem] at h
    · exact applyListAt_good look hl paints w around xs (i + 1) h.2 e he

/-! #### Resolution of good elements -/

open Picture.Impl in
/-- A state of resolution without a floating part. -/
structure CleanSt (st : St K) : Prop where
  /-- No mark has a reason. -/
  marks : ∀ mk ∈ st.marks, mk.inexact = []
  /-- No scope has a clip or an opacity. -/
  groups : st.groups = []
  /-- No note. -/
  notes : st.notes = []

/-- A context in which a free path resolves to exact positions. -/
structure CleanCtx (ctx : Ctx K) : Prop where
  /-- The transformation is exact. -/
  why : ctx.why = none
  /-- No scope is declared an illustration. -/
  illustration : ctx.illustration = none
  /-- The scopes change no style. -/
  style : ctx.style = {}
  /-- No named style. -/
  styles : ctx.styles = []

/-- A report of problems changes no mark, no group and no note. -/
theorem cleanSt_report {st : St K} (h : CleanSt st) (ps : List Picture.Problem) :
    CleanSt (st.report ps) := by
  unfold St.report
  exact ⟨h.marks, h.groups, h.notes⟩

/-- A name changes no mark, no group and no note. -/
theorem cleanSt_name {st : St K} (h : CleanSt st) (ctx : Ctx K) (name id : String)
    (e : PEntry K) : CleanSt (st.name ctx name id e) := by
  unfold St.name
  split
  · split <;> exact ⟨h.marks, h.groups, h.notes⟩
  · dsimp only
    split <;> exact ⟨h.marks, h.groups, h.notes⟩

/-- A free segment resolves to a segment whose locations are exact positions, and that has no
reason of its own. -/
theorem freeSeg_resolve (tbl : Trie (PEntry K)) {ctx : Ctx K} (hc : ctx.why = none)
    {s : Seg (Coord K)} (hs : freeSeg s = true) :
    (resolveSeg tbl ctx s).coords.flatMap LocOf.inexact = [] ∧
      ∀ cur start, (segStep (resolveSeg tbl ctx s) cur start).why = [] := by
  unfold freeSeg at hs
  split at hs <;>
    simp_all [resolveSeg, Seg.map, Seg.coords, Coord.eval_pt, LocOf.inexact, segStep,
      SLoc.usedWhy, SLoc.ctrlWhy]

/-- Free segments resolve to segments without a reason. -/
theorem freeSegs_resolve (tbl : Trie (PEntry K)) {ctx : Ctx K} (hc : ctx.why = none) :
    ∀ (ss : List (Seg (Coord K))), ss.all freeSeg = true →
      ((ss.map (resolveSeg tbl ctx)).flatMap Seg.coords).flatMap LocOf.inexact = [] ∧
        ∀ cur start, segsWhy (ss.map (resolveSeg tbl ctx)) cur start = []
  | [], _ => by simp [segsWhy, segsWhyGo]
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := freeSeg_resolve tbl hc h.1
    have h2 := freeSegs_resolve tbl hc ss h.2
    refine ⟨by simp [h1.1, h2.1], fun cur start => ?_⟩
    rw [List.map_cons, segsWhy_cons, h1.2, h2.2]
    rfl

/-- A free path adds a mark without a reason. -/
theorem cleanSt_addLeaf (hK : Scalar.floating K = false) {ctx : Ctx K} (hc : CleanCtx ctx)
    (id : String) {l : Leaf K} (hl : freeLeaf l = true) {st : St K} (h : CleanSt st) :
    CleanSt (st.addLeaf ctx id l) := by
  unfold freeLeaf at hl
  split at hl
  · next n ss r sty =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hl
    have hr := freeSegs_resolve st.names hc.why ss hl.1
    have hd : (ctx.styleOf sty ["every path"]).decoration = none := by
      simp [Ctx.styleOf, hc.style, hc.styles, StyleDelta.expand, StyleDelta.over, hl.2]
    simp only [St.addLeaf, hd, Option.map_none, Ctx.labelMarks, List.append_nil]
    apply cleanSt_name
    apply cleanSt_report
    refine ⟨fun mk hmk => ?_, h.groups, h.notes⟩
    rcases List.mem_cons.1 hmk with rfl | hmk
    · simp [MarkOf.inexact, Ctx.mark, hc.why, hc.illustration, hK, Mark.ShapeOf.rasterReason,
        Mark.ShapeOf.locs, resolvePath, pathWhy, Path.coords, hr.1, hr.2]
    · exact h.marks mk hmk
  · simp at hl

/-- Steps that the field holds compose to an affine map, with no reason and no origin. -/
theorem stepsAff_plain : ∀ (ss : List (Xform.Step K)) (m : Option (Aff K)),
    (∀ st ∈ ss, plainStep st = true) → ∃ m', stepsAff ss m none = (.ok m', none)
  | [], m, _ => ⟨m, rfl⟩
  | st :: ss, m, h => by
    have hs := h st (by simp)
    have ih := fun m' => stepsAff_plain ss m' fun x hx => h x (by simp [hx])
    cases st with
    | rotate q o =>
      simp only [plainStep] at hs
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
      cases m <;> simp only [stepsAff, Aff.ofStep?, hu, Option.map_some] <;> exact ih _
    | _ =>
      simp only [plainStep, Bool.false_eq_true] at hs <;> cases m <;>
        simp only [stepsAff, Aff.ofStep?] <;> exact ih _

/-- The context inside a scope that is a transformation by steps that the field holds is as
clean as the context around it. -/
theorem cleanCtx_enter {ctx : Ctx K} (hc : CleanCtx ctx) (tbl : Trie (PEntry K)) (x : Xform K)
    (hx : ∀ st ∈ x.steps, plainStep st = true) (i : Nat) (id : String) :
    CleanCtx (ctx.enter tbl { xform := x, wrapper := true } i id) := by
  obtain ⟨m', hm⟩ := stepsAff_plain x.steps none hx
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Ctx.enter, hm, hc.why, hc.illustration, hc.style, hc.styles]

/-- A good element adds no floating part. -/
theorem cleanSt_resolveInto (hK : Scalar.floating K = false) : ∀ {e : Elem K}, Good e →
    ∀ {ctx : Ctx K}, CleanCtx ctx → ∀ (i : Nat) {st : St K}, CleanSt st →
      CleanSt (Elem.resolveInto ctx i e st) := by
  intro e he
  induction he with
  | leaf l hl =>
    intro ctx hc i st h
    simp only [Elem.resolveInto]
    refine cleanSt_addLeaf hK (ctx := ctx.withMeets _) ?_ _ hl (st := st.cacheMeets ctx _) ?_
    · exact ⟨hc.why, hc.illustration, hc.style, hc.styles⟩
    · exact ⟨h.marks, h.groups, h.notes⟩
  | wrap x e hx _ ih =>
    intro ctx hc i st h
    simp only [Elem.resolveInto]
    split
    · exact cleanSt_report h _
    · simp only [Elem.resolveListInto, St.addGroup]
      exact ih (cleanCtx_enter hc _ x hx i _) 0 (cleanSt_name (cleanSt_report h _) _ _ _ _)

/-- Good elements add no floating part. -/
theorem cleanSt_resolveListInto (hK : Scalar.floating K = false) {ctx : Ctx K}
    (hc : CleanCtx ctx) : ∀ (es : List (Elem K)) (i : Nat) {st : St K}, (∀ e ∈ es, Good e) →
      CleanSt st → CleanSt (Elem.resolveListInto ctx i es st)
  | [], _, _, _, h => by simpa [Elem.resolveListInto] using h
  | e :: es, i, st, hg, h => by
    simp only [Elem.resolveListInto]
    exact cleanSt_resolveListInto hK hc es (i + 1) (fun x hx => hg x (by simp [hx]))
      (cleanSt_resolveInto hK (hg e (by simp)) hc i h)

/-- A picture of good elements, with no named style and no small picture, over an exact field,
has no floating part. -/
theorem inexact_nil_of_good (hK : Scalar.floating K = false) (pic : Picture K)
    (hs : pic.styles = []) (hp : pic.pics = []) (hg : ∀ e ∈ pic.elems, Good e) :
    pic.inexact = [] := by
  have hc : CleanCtx pic.rootCtx := ⟨rfl, rfl, rfl, by simp [Picture.rootCtx, hs]⟩
  have h := cleanSt_resolveListInto hK hc pic.elems 0 hg
    (st := {}) ⟨by simp, rfl, rfl⟩
  have hm : ∀ mk ∈ (Elem.resolveListInto pic.rootCtx 0 pic.elems {}).marks.reverse,
      mk.inexact = [] := fun mk hmk => h.marks mk (List.mem_reverse.1 hmk)
  simp only [Picture.inexact, Picture.plan, Picture.planCore, hp, Picture.picsPlan,
    List.foldr_nil, List.append_nil, ResolvedOf.inexact, h.groups, h.notes, List.reverse_nil,
    List.filterMap_nil, hK, Bool.false_eq_true, ite_false, List.nil_append]
  refine List.filterMap_eq_nil_iff.2 fun mk hmk => ?_
  simp [hm mk hmk]

/-- True if the move is not a turn. -/
def Move.noTurn : Move K → Bool
  | .turn .. => false
  | _ => true

/-- Two moves that are not turns merge into a move that is not a turn. -/
theorem Move.noTurn_merge {a b x : Move K} (ha : a.noTurn = true) (hb : b.noTurn = true)
    (h : a.merge? b = some x) : x.noTurn = true := by
  cases a <;> cases b <;> simp_all [Move.merge?, Move.noTurn]
  all_goals (first | (subst h; rfl) | (obtain ⟨_, rfl⟩ := h; rfl))

/-- A pose without a turn has none after a move that is not a turn. -/
theorem pushMove_noTurn {m : Move K} (hm : m.noTurn = true) : ∀ {l : List (Move K)},
    (∀ x ∈ l, x.noTurn = true) → ∀ x ∈ pushMove m l, x.noTurn = true
  | [], _, x, hx => by
    simp only [pushMove] at hx
    split at hx
    · simp at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hm
  | a :: rest, h, x, hx => by
    simp only [pushMove] at hx
    split at hx
    · next y hy =>
      split at hx
      · exact h x (by simp [hx])
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Move.noTurn_merge (h a (by simp)) hm hy
        · exact h x (by simp [hx])
    · split at hx
      · exact h x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hm
        · exact h x hx

/-- True if the cue is not a turn. -/
def Cue.noTurn (c : Cue K) : Bool :=
  match c.clip with
  | .act _ (.turn ..) _ _ => false
  | _ => true

/-- A cue that is not a turn puts no turn into a pose without one. -/
theorem Cue.applyTo_noTurn (n : String) (ctr : Delta K → Option (K × K)) (t : Rat) {c : Cue K}
    (hc : c.noTurn = true) {δ : Delta K} (h : ∀ m ∈ δ.pose, m.noTurn = true) :
    ∀ m ∈ (c.applyTo n ctr t δ).pose, m.noTurn = true := by
  obtain ⟨st, clip⟩ := c
  simp only [Cue.applyTo]
  split
  · exact h
  · cases clip with
    | act m a d r =>
      simp only
      split
      · cases a with
        | turn => simp [Cue.noTurn] at hc
        | slide v => exact pushMove_noTurn rfl h
        | scale k c => exact pushMove_noTurn rfl h
        | apply a b c d => exact pushMove_noTurn rfl h
        | paint => simp only [Act.step]; split <;> exact h
        | morph => simp only [Act.step]; split <;> (try split) <;> exact h
        | matchTo => simp only [Act.step]; split <;> (try split) <;> exact h
        | effect => simp only [Act.step]; split <;> exact h
        | replace => simp only [Act.step]; split <;> (try split) <;> (try split) <;> exact h
        | _ => exact h
      · simp only [Act.stepOther]
        split <;> (try split) <;> (try split) <;> exact h
    | motion m e => simp only; split <;> exact h
    | custom m d f => simp only; split <;> exact h
    | _ => exact h

/-- At every time, the pose of a scene none of whose cues is a turn has no turn, so the field
holds it. -/
theorem turnsHeldAt_of_noTurn (s : Scene K) (h : s.cues.all Cue.noTurn = true) (t : Rat) :
    s.turnsHeldAt t = true := by
  simp only [turnsHeldAt, stateAt, Prepared.stateAt, List.all_eq_true, List.mem_map]
  rintro ⟨id, δ⟩ ⟨tr, htr, he⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  have key : ∀ (cs : List (Cue K)) (δ : Delta K), (∀ c ∈ cs, c.noTurn = true) →
      (∀ m ∈ δ.pose, m.noTurn = true) →
      ∀ m ∈ (cs.foldl (fun δ c => c.applyTo tr.name (tr.ctr (s.prepare.valueFn
        (s.clampTime t))) (s.clampTime t) δ) δ).pose, m.noTurn = true := by
    intro cs
    induction cs with
    | nil => exact fun _ _ h => h
    | cons c cs ih =>
      intro δ hc hδ
      exact ih _ (fun c' hc' => hc c' (by simp [hc'])) (Cue.applyTo_noTurn _ _ _ (hc c (by simp)) hδ)
  have hn := key tr.cues { present := tr.present }
    (fun c hc => List.all_eq_true.1 h c (s.mem_cues_of_prepare (.inl ⟨tr, htr, hc⟩))) (by simp)
  simp only
  intro m hm
  rw [Track.at, Track.settled_pose] at hm
  have := hn m hm
  cases m <;> simp_all [Move.held, Move.noTurn]

omit [Scalar K] in
/-- A value that a lookup finds is in the list, under some key. -/
theorem lookup_some_mem {β : Type} {l : List (String × β)} {a : String} {b : β}
    (h : l.lookup a = some b) : ∃ k, (k, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup_cons] at h
    split at h
    · exact ⟨k, by simp at h; simp [h]⟩
    · obtain ⟨k', hk⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

/-- The state of an object of a prepared scene is the state of one of its tracks. -/
theorem lookup_tracks {tracks : List (Track K)} {v : String → Rat} {t : Rat} {id : String}
    {δ : Delta K} (h : (tracks.map fun tr => (tr.name, tr.at v t)).lookup id = some δ) :
    ∃ tr ∈ tracks, δ = tr.at v t := by
  induction tracks with
  | nil => simp at h
  | cons tr trs ih =>
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · exact ⟨tr, by simp, by simpa using h.symm⟩
    · obtain ⟨tr', h1, h2⟩ := ih h
      exact ⟨tr', by simp [h1], h2⟩

/-- At its start and from its end on, an effect leaves the state of its object as it is. -/
theorem Act.step_effect_ends (c₀ : Option (K × K)) (e : Effect) (δ : Delta K) :
    (Act.effect e).step c₀ 0 δ = δ ∧ (Act.effect e).step c₀ 1 δ = δ := by
  simp [Act.step]

/-- `borderThenFill` ends in the whole object. -/
theorem Act.step_borderThenFill_one (c₀ : Option (K × K)) (δ : Delta K) :
    (Act.borderThenFill.step c₀ 1 δ).trim = (0, 1) ∧
      (Act.borderThenFill.step c₀ 1 δ).fill = none := by
  constructor
  · simp only [Act.step]; congr 1; decide +kernel
  · rfl

/-- **Exact moves keep the marks exact.** The picture of a scene of free paths under exact moves
(`Scene.exactMoves`: turns, slides, scalings, linear maps, fades, trims, paints, entrances and
exits of paths through given points), over an exact field, has no floating part at a rational
time `t` at which the field holds every turn of every pose (`Scene.turnsHeldAt`): every mark of
`s.at t` is at exact positions of the field, under every rate, whatever the camera and the insets
do. Over the rationals, a turn is held
when it is a whole number of quarter turns. -/
theorem at_inexact_nil (s : Scene K) (hK : Scalar.floating K = false)
    (hs : s.exactMoves = true) (t : Rat) (ht : s.turnsHeldAt t = true) :
    (s.at t).inexact = [] := by
  simp only [exactMoves, Bool.and_eq_true, List.isEmpty_iff] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hstage, hder⟩, htrail⟩, hsty⟩, hpics⟩, hext⟩, hparts⟩, htr⟩ := hs
  simp only [turnsHeldAt, stateAt, Prepared.stateAt, List.all_eq_true] at ht
  have hnt : s.prepare.trails = [] := by simp [prepare, htrail]
  refine inexact_nil_of_good hK _ ?_ ?_ ?_
  · simp [Scene.at, pictureOf, stateAt, Prepared.stateAt, applyDeltas, hparts, basePicture, hsty]
  · simp [Scene.at, pictureOf, stateAt, Prepared.stateAt, applyDeltas, hparts, basePicture,
      hpics]
  · intro e he
    simp only [Scene.at, pictureOf, stateAt, Prepared.stateAt, applyDeltas, hparts, hext,
      basePicture, hder, hnt, withTrails, List.isEmpty_nil, ↓reduceIte, List.map_nil,
      List.append_nil, List.filter_nil] at he
    refine applyListAt_good _ (fun id f hf around e he => ?_) _ {} {} s.stage 0 hstage e he
    split at hf
    · simp at hf
    · rename_i δ hδ _
      simp only [Option.some.injEq] at hf
      subst hf
      obtain ⟨k, hmem⟩ := lookup_some_mem hδ
      have hp := ht _ hmem
      obtain ⟨tr, htr', rfl⟩ := lookup_tracks hδ
      exact Delta.apply_good id (Track.at_plain tr (List.all_eq_true.1 htr tr htr') _ _) hp he rfl
    · rename_i hnone hsome
      exact (Option.eq_none_or_eq_some _).elim (fun h => (hnone h rfl).elim)
        fun ⟨δ, h⟩ => (hsome δ h rfl).elim

end Exact

end PILean.Scene
