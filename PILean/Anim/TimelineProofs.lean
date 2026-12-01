/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Timeline

/-!
# Theorems about timelines

A timeline built from `n` steps (`Timeline.build`) has `n + 1` key frames. These theorems hold
for it:

* `build_kinds_cut`, `build_kinds_crossfade`: its first segment is the rest on key `0`. Then, for
  each step `i`, come the move of step `i` and the rest on key `i + 1`. Under a crossfade, the
  fade in is first and the fade out is last. Thus there are `2 (n + 1) - 1` segments under a cut
  and `2 (n + 1) + 1` under a crossfade (`build_size_cut`, `build_size_crossfade`).
* `build_segment_spec`, `build_move_spec`, `build_rest_spec`, `build_seam_spec`: these give the
  durations and the easings of the segments.
  * The move of step `j` lasts as long as step `j` and has its easing.
  * The rest on key `k` lasts `Pacing.restOf k` (`restOf_own`, `restOf_default`). This is the
    own rest of the key, else `firstHold` on key `0`, `lastHold` on the last key, and `hold` for
    all other rests.
  * The fades exist only under a crossfade `d`, and each fade lasts `d / 2`.
  * Rests and fades are not eased. A negative duration counts as zero.
* `build_start_zero`, `build_start_succ`, `build_stop_last`, `build_dur_nonneg`: the segments
  tile the cycle. The first segment starts at `0`, and each segment starts where the segment
  before it ends. The last segment ends at the end of the cycle, and no segment has a negative
  duration.
* `keyTimes_size`, `keyTimes_zero`, `keyTimes_last`, `keyTimes_mono`: there is one more boundary,
  as a fraction of the cycle, than segments. The boundaries start at `0` and never decrease. They
  end at `1` when the cycle is longer than zero (`build_cycle_pos`).
* `wrap_mem`, `segmentAt_mem`, `progress_mem`: when the cycle is longer than zero, each time,
  brought into the cycle, is in the segment that `segmentAt` names. The progress through that
  segment is in `[0, 1)`.
* `divide_tiles`, `divide_dur_nonneg`: divide the segments into any parts (`Timeline.divide`,
  which first makes the parts sound). Then the segments still tile the cycle (`Tiles`), and no
  part lasts less than zero.

All of these are equalities and inequalities of rational numbers.

For one key frame (no steps), the timeline is the rest on key `0`, with the fade in and out
under a crossfade. Thus it has one segment under a cut and three under a crossfade. Its cycle is
longer than zero when `firstHold` is longer than zero. You cannot ask for zero key frames,
because `build` always has key `0`. A cycle of length zero (all durations zero) is permitted.
Then each key time is `0`, and the statements that must have a cycle longer than zero say so.

`Easing.eval` and `Easing.part` use floating point, and nothing about them is proved. Tests
examine them against known values and against each other.
-/

namespace PILean.Anim

namespace Timeline

/-! ### Pieces laid end to end -/

private theorem max_nonneg (d : Rat) : 0 ≤ max d 0 := by grind

/-- The pieces laid end to end give one segment each. -/
theorem length_layout (s : Rat) (l : List Piece) : (layout s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [layout, ih]

/-- The total duration of pieces is not negative. -/
theorem total_nonneg (l : List Piece) : 0 ≤ total l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    simp only [total]
    have : 0 ≤ max d 0 := max_nonneg _
    grind

/-- The first segment of pieces laid end to end from `s` starts at `s`. -/
theorem layout_getElem_zero_start (s : Rat) (l : List Piece) (h : 0 < (layout s l).length) :
    (layout s l)[0].start = s := by
  match l, h with
  | (k, d, e) :: l, _ => rfl

/-- Each segment of pieces laid end to end starts where the one before it ends. -/
theorem layout_getElem_succ_start (s : Rat) (l : List Piece) (i : Nat)
    (h : i + 1 < (layout s l).length) :
    (layout s l)[i + 1].start = (layout s l)[i].stop := by
  induction l generalizing s i with
  | nil => simp [layout] at h
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    cases i with
    | zero =>
      simp only [layout, List.getElem_cons_succ, List.getElem_cons_zero, Segment.stop]
      exact layout_getElem_zero_start _ _ _
    | succ i =>
      simp only [layout, List.getElem_cons_succ]
      exact ih _ _ (by simpa [layout] using h)

/-- No segment of pieces laid end to end has a negative duration. -/
theorem layout_getElem_dur_nonneg (s : Rat) (l : List Piece) (i : Nat)
    (h : i < (layout s l).length) : 0 ≤ (layout s l)[i].dur := by
  induction l generalizing s i with
  | nil => simp [layout] at h
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    cases i with
    | zero => exact max_nonneg _
    | succ i =>
      simp only [layout, List.getElem_cons_succ]
      exact ih _ _ (by simpa [layout] using h)

/-- Segment `i` of pieces laid end to end from `s` ends at `s` plus the total duration of the
first `i + 1` pieces. -/
theorem layout_getElem_stop (s : Rat) (l : List Piece) (i : Nat)
    (h : i < (layout s l).length) : (layout s l)[i].stop = s + total (l.take (i + 1)) := by
  induction l generalizing s i with
  | nil => simp [layout] at h
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    cases i with
    | zero => simp [layout, total, Segment.stop]; grind
    | succ i =>
      simp only [layout, List.getElem_cons_succ, List.take_succ_cons, total]
      rw [ih _ _ (by simpa [layout] using h)]
      grind

/-- The last segment of pieces laid end to end from `s` ends at `s` plus their total duration. -/
theorem layout_last_stop (s : Rat) (l : List Piece) (h : 0 < (layout s l).length) :
    (layout s l)[(layout s l).length - 1].stop = s + total l := by
  rw [layout_getElem_stop]
  rw [List.take_of_length_le (by simp [length_layout]; omega)]

/-- A time `u` from `s` to the end of the pieces laid end to end from `s` is in the segment that
`findSeg` finds. That is, `u` is at or after the start of that segment and before its end. -/
theorem findSeg_layout (s u : Rat) (l : List Piece) (h₁ : s ≤ u) (h₂ : u < s + total l) :
    ∃ h : findSeg u (layout s l) < (layout s l).length,
      (layout s l)[findSeg u (layout s l)].start ≤ u ∧
        u < (layout s l)[findSeg u (layout s l)].stop := by
  induction l generalizing s with
  | nil => simp [total] at h₂; grind
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    by_cases hu : u < s + max d 0
    · refine ⟨by simp [layout, findSeg, Segment.stop, hu], ?_⟩
      simp [layout, findSeg, Segment.stop, hu, h₁]
    · have h₁' : s + max d 0 ≤ u := by grind
      have h₂' : u < s + max d 0 + total l := by simp only [total] at h₂; grind
      obtain ⟨hlt, hs, hstop⟩ := ih (s + max d 0) h₁' h₂'
      have hf : findSeg u (layout s ((k, d, e) :: l)) = findSeg u (layout (s + max d 0) l) + 1 := by
        simp [layout, findSeg, Segment.stop, hu]
      refine ⟨by simp only [hf]; simp [layout]; exact hlt, ?_⟩
      simp only [hf]
      simp only [layout, List.getElem_cons_succ]
      exact ⟨hs, hstop⟩

/-! ### The kinds of the segments -/

/-- The steps give two segments each: the move and the rest after it. -/
theorem length_flatMap_steps (n : Nat) :
    ((List.range n).flatMap fun j => [SegKind.move j, .rest (j + 1)]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih]; omega

/-- `layout` keeps the kinds of the pieces. -/
theorem kinds_layout (s : Rat) (l : List Piece) :
    (layout s l).map (·.kind) = l.map (·.1) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => obtain ⟨k, d, e⟩ := a; simp [layout, ih]

/-- Segment `i` of pieces laid end to end has the kind, the duration (at least zero) and the
easing of piece `i`. -/
theorem layout_getElem (s : Rat) (l : List Piece) (i : Nat) (h : i < (layout s l).length) :
    (layout s l)[i].kind = (l[i]'(by simpa [length_layout] using h)).1 ∧
      (layout s l)[i].dur = max (l[i]'(by simpa [length_layout] using h)).2.1 0 ∧
      (layout s l)[i].easing = (l[i]'(by simpa [length_layout] using h)).2.2 := by
  induction l generalizing s i with
  | nil => simp [layout] at h
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    cases i with
    | zero => simp [layout]
    | succ i =>
      simp only [layout, List.getElem_cons_succ]
      exact ih _ _ (by simpa [layout] using h)

/-- A piece in the list adds at least its duration (counted as at least zero) to the total. -/
theorem le_total_of_mem {x : Piece} {l : List Piece} (h : x ∈ l) : max x.2.1 0 ≤ total l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    have := total_nonneg l
    have := max_nonneg d
    simp only [total]
    rcases List.mem_cons.mp h with h | h
    · subst h; grind
    · have := ih h; grind

variable (steps : Array Step) (p : Pacing)

/-- A timeline of `n` steps has `n + 1` key frames. -/
theorem build_keys : (build steps p).keys = steps.size + 1 := rfl

/-- The cycle is the total duration of the pieces. -/
theorem build_cycle : (build steps p).cycle = total (pieces steps p) := rfl

/-- The segments are the pieces laid end to end from `0`. -/
theorem build_segments : (build steps p).segments.toList = layout 0 (pieces steps p) := by
  simp [build]

/-- The kinds of the segments are `kinds`. -/
theorem build_kinds : (build steps p).segments.toList.map (·.kind) = kinds steps p := by
  rw [build_segments, kinds_layout, pieces, List.map_map]
  exact List.map_id _

/-- Under a cut, the first segment is the rest on key `0`. Then, for each step `i`, the segments
are the move of step `i` and the rest on key `i + 1`. -/
theorem build_kinds_cut (h : p.seam = .cut) :
    (build steps p).segments.toList.map (·.kind) =
      .rest 0 :: (List.range steps.size).flatMap fun j => [.move j, .rest (j + 1)] := by
  rw [build_kinds, kinds, h]

/-- Under a crossfade, the first segment is the fade in, and the next is the rest on key `0`.
Then, for each step `i`, the segments are the move of step `i` and the rest on key `i + 1`. The
last segment is the fade out. -/
theorem build_kinds_crossfade (d : Rat) (h : p.seam = .crossfade d) :
    (build steps p).segments.toList.map (·.kind) =
      .seamIn :: .rest 0 :: ((List.range steps.size).flatMap fun j => [.move j, .rest (j + 1)]) ++
        [.seamOut] := by
  rw [build_kinds, kinds, h]

/-- There is one segment for each piece. -/
theorem build_size_eq : (build steps p).segments.size = (kinds steps p).length := by
  simp [build, length_layout, pieces]

/-- Under a cut, a timeline of `n` key frames has `2 n - 1` segments. -/
theorem build_size_cut (h : p.seam = .cut) :
    (build steps p).segments.size = 2 * (build steps p).keys - 1 := by
  rw [build_size_eq, build_keys, kinds, h]
  simp only [List.length_cons, length_flatMap_steps]
  omega

/-- Under a crossfade, a timeline of `n` key frames has `2 n + 1` segments. -/
theorem build_size_crossfade (d : Rat) (h : p.seam = .crossfade d) :
    (build steps p).segments.size = 2 * (build steps p).keys + 1 := by
  rw [build_size_eq, build_keys, kinds, h]
  simp only [List.length_cons, List.length_append, length_flatMap_steps, List.length_nil]
  omega

/-- A timeline has at least one segment (the rest on key `0`). -/
theorem build_size_pos : 0 < (build steps p).segments.size := by
  rw [build_size_eq, kinds]
  split <;> simp

/-! ### Durations and easings -/

/-- Each segment has the duration (at least zero) and the easing that `spec` gives for its kind.
-/
theorem build_segment_spec (i : Nat) (h : i < (build steps p).segments.size) :
    (build steps p).segments[i].dur = max (spec steps p (build steps p).segments[i].kind).1 0 ∧
      (build steps p).segments[i].easing = (spec steps p (build steps p).segments[i].kind).2 := by
  obtain ⟨hk, hd, he⟩ := layout_getElem 0 (pieces steps p) i (by simpa [build] using h)
  simp only [build, List.getElem_toArray]
  rw [hd, he, hk]
  simp [pieces]

/-- The kind of each segment is one of `kinds`. -/
theorem build_kind_mem (i : Nat) (h : i < (build steps p).segments.size) :
    (build steps p).segments[i].kind ∈ kinds steps p := by
  rw [← build_kinds]
  exact List.mem_map.mpr ⟨_, List.getElem_mem (by simpa using h), rfl⟩

/-- The move of step `j` lasts as long as step `j` (at least zero) and has its easing. -/
theorem build_move_spec (i j : Nat) (h : i < (build steps p).segments.size)
    (hk : (build steps p).segments[i].kind = .move j) :
    ∃ hj : j < steps.size, (build steps p).segments[i].dur = max steps[j].dur 0 ∧
      (build steps p).segments[i].easing = steps[j].easing := by
  have hm := build_kind_mem steps p i h
  rw [hk] at hm
  have hj : j < steps.size := by
    simp only [kinds] at hm
    split at hm <;> simp at hm <;> omega
  obtain ⟨hd, he⟩ := build_segment_spec steps p i h
  refine ⟨hj, ?_, ?_⟩ <;> simp [hd, he, hk, spec, hj]

/-- The rest on key `k` lasts as `Pacing.restOf` says (at least zero), and is not eased. -/
theorem build_rest_spec (i k : Nat) (h : i < (build steps p).segments.size)
    (hk : (build steps p).segments[i].kind = .rest k) :
    (build steps p).segments[i].dur = max (p.restOf k steps.size) 0 ∧
      (build steps p).segments[i].easing = .linear := by
  obtain ⟨hd, he⟩ := build_segment_spec steps p i h
  simp [hd, he, hk, spec]

/-- A key with a rest of its own (`Pacing.holds`) rests that long. This is also true for the
first and the last key. -/
theorem restOf_own (k last : Nat) (d : Rat) (h : p.holds[k]? = some (some d)) :
    p.restOf k last = d := by
  simp [Pacing.restOf, h]

/-- A key without a rest of its own rests `firstHold` on key `0`, `lastHold` on the last key, and
`hold` on all other keys. -/
theorem restOf_default (k last : Nat) (h : p.holds[k]?.join = none) :
    p.restOf k last = if k = 0 then p.firstHold else if k = last then p.lastHold else p.hold := by
  unfold Pacing.restOf
  split
  · rename_i d hd; simp [hd] at h
  · rfl

/-- The fades exist only under a crossfade `d`. Each fade lasts `d / 2` (at least zero) and is
not eased. -/
theorem build_seam_spec (i : Nat) (h : i < (build steps p).segments.size)
    (hk : (build steps p).segments[i].kind = .seamIn ∨
      (build steps p).segments[i].kind = .seamOut) :
    ∃ d, p.seam = .crossfade d ∧ (build steps p).segments[i].dur = max (d / 2) 0 ∧
      (build steps p).segments[i].easing = .linear := by
  have hm := build_kind_mem steps p i h
  obtain ⟨hd, he⟩ := build_segment_spec steps p i h
  match hs : p.seam, hk with
  | .cut, hk =>
    simp only [kinds, hs] at hm
    rcases hk with hk | hk <;> rw [hk] at hm <;> simp at hm
  | .crossfade d, hk =>
    refine ⟨d, rfl, ?_, ?_⟩ <;>
      rcases hk with hk | hk <;> simp [hd, he, hk, spec, Pacing.seamHalf, hs]

/-! ### The segments tile the cycle -/

/-- The first segment starts at `0`. -/
theorem build_start_zero :
    ((build steps p).segments[0]'(build_size_pos steps p)).start = 0 := by
  have h := build_size_pos steps p
  simp only [build, List.getElem_toArray]
  exact layout_getElem_zero_start _ _ _

/-- Each segment starts where the one before it ends. -/
theorem build_start_succ (i : Nat) (h : i + 1 < (build steps p).segments.size) :
    (build steps p).segments[i + 1].start = (build steps p).segments[i].stop := by
  simp only [build, List.getElem_toArray]
  exact layout_getElem_succ_start _ _ _ _

/-- The last segment ends at the end of the cycle. -/
theorem build_stop_last :
    ((build steps p).segments[(build steps p).segments.size - 1]'
      (Nat.sub_lt (build_size_pos steps p) Nat.one_pos)).stop = (build steps p).cycle := by
  have h := build_size_pos steps p
  simp only [build, List.getElem_toArray, List.size_toArray]
  rw [layout_last_stop _ _ (by simpa [build] using h)]
  exact Rat.zero_add _

/-- No segment has a negative duration. -/
theorem build_dur_nonneg (i : Nat) (h : i < (build steps p).segments.size) :
    0 ≤ (build steps p).segments[i].dur := by
  simp only [build, List.getElem_toArray]
  exact layout_getElem_dur_nonneg _ _ _ _

/-- The cycle is not negative. -/
theorem build_cycle_nonneg : 0 ≤ (build steps p).cycle := total_nonneg _

/-- The cycle is longer than zero when the rest on the first key is longer than zero. -/
theorem build_cycle_pos (h : 0 < p.restOf 0 steps.size) : 0 < (build steps p).cycle := by
  have hm : (SegKind.rest 0, spec steps p (.rest 0)) ∈ pieces steps p := by
    refine List.mem_map.mpr ⟨.rest 0, ?_, rfl⟩
    simp only [kinds]; split <;> simp
  have := le_total_of_mem hm
  simp only [spec] at this
  rw [build_cycle]
  grind

/-! ### Key times -/

/-- There is one more key time than segments. -/
theorem keyTimes_size :
    (build steps p).keyTimes.size = (build steps p).segments.size + 1 := by
  simp [keyTimes, boundaries]

/-- Boundary `i`, for a segment `i`, is where that segment starts. -/
theorem boundaries_getElem_lt (tl : Timeline) (i : Nat) (h : i < tl.segments.size) :
    tl.boundaries[i]'(by simp [boundaries]; omega) = tl.segments[i].start := by
  simp [boundaries, Array.getElem_push, h]

/-- The last boundary is the end of the cycle. -/
theorem boundaries_getElem_size (tl : Timeline) :
    tl.boundaries[tl.segments.size]'(by simp [boundaries]) = tl.cycle := by
  simp [boundaries, Array.getElem_push]

/-- Consecutive boundaries do not decrease: the next boundary is where the segment ends. -/
theorem build_boundaries_succ (i : Nat) (h : i < (build steps p).segments.size) :
    (build steps p).boundaries[i + 1]'(by simp [boundaries]; omega) =
      (build steps p).segments[i].stop := by
  by_cases hi : i + 1 < (build steps p).segments.size
  · rw [boundaries_getElem_lt _ _ hi, build_start_succ]
  · have : i = (build steps p).segments.size - 1 := by omega
    subst this
    have hs : (build steps p).segments.size - 1 + 1 = (build steps p).segments.size := by omega
    simp only [hs, boundaries_getElem_size]
    exact (build_stop_last steps p).symm

/-- Consecutive boundaries do not decrease. -/
theorem build_boundaries_mono_succ (i : Nat) (h : i + 1 < (build steps p).boundaries.size) :
    (build steps p).boundaries[i] ≤ (build steps p).boundaries[i + 1] := by
  have hi : i < (build steps p).segments.size := by simpa [boundaries] using h
  rw [build_boundaries_succ _ _ _ hi, boundaries_getElem_lt _ _ hi]
  have := build_dur_nonneg steps p i hi
  simp only [Segment.stop]
  grind

private theorem div_le_div_of_nonneg {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  refine Rat.mul_le_mul_of_nonneg_right hab ?_
  rcases (Rat.le_iff_lt_or_eq.mp hc) with hc | hc
  · exact Rat.le_of_lt (Rat.inv_pos.mpr hc)
  · rw [← hc, Rat.inv_zero]; exact Rat.le_refl

/-- The key times start at `0`. -/
theorem keyTimes_zero :
    (build steps p).keyTimes[0]'(by rw [keyTimes_size]; omega) = 0 := by
  have h := build_size_pos steps p
  simp only [keyTimes, Array.getElem_map]
  rw [boundaries_getElem_lt _ _ h, build_start_zero]
  rw [Rat.div_def]
  exact Rat.zero_mul _

/-- The key times end at `1` when the cycle is longer than zero. -/
theorem keyTimes_last (h : 0 < (build steps p).cycle) :
    (build steps p).keyTimes[(build steps p).segments.size]'(by rw [keyTimes_size]; omega) = 1 := by
  simp only [keyTimes, Array.getElem_map, boundaries_getElem_size]
  rw [Rat.div_def]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt h)

/-- The key times never decrease. -/
theorem keyTimes_mono (i j : Nat) (hij : i ≤ j) (hj : j < (build steps p).keyTimes.size) :
    (build steps p).keyTimes[i] ≤ (build steps p).keyTimes[j] := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Rat.le_refl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with hij | hij
    · refine Rat.le_trans (ih (by omega) (by omega)) ?_
      simp only [keyTimes, Array.getElem_map]
      exact div_le_div_of_nonneg
        (build_boundaries_mono_succ _ _ _ (by simpa [keyTimes] using hj))
        (build_cycle_nonneg _ _)
    · subst hij; exact Rat.le_refl

/-! ### The segment at a time -/

/-- A time brought into a cycle longer than zero is in `[0, cycle)`. -/
theorem wrap_mem (tl : Timeline) (h : 0 < tl.cycle) (t : Rat) :
    0 ≤ tl.wrap t ∧ tl.wrap t < tl.cycle := by
  have hn : ¬ tl.cycle ≤ 0 := Rat.not_le.mpr h
  simp only [wrap, hn, ite_false]
  have h₁ := Rat.floor_le (t / tl.cycle)
  have h₂ := Rat.lt_floor_add_one (t / tl.cycle)
  have hm₁ := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.le_of_lt h)
  have hm₂ := (Rat.mul_lt_mul_left h).mpr h₂
  have hc : tl.cycle * (t / tl.cycle) = t := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt h)
  rw [hc] at hm₁ hm₂
  push_cast at hm₂
  grind

/-- When the cycle is longer than zero, the time `t` brought into the cycle is in the segment
`segmentAt t`. It is at or after the start of that segment, and before its end. -/
theorem segmentAt_mem (h : 0 < (build steps p).cycle) (t : Rat) :
    ∃ hi : (build steps p).segmentAt t < (build steps p).segments.size,
      (build steps p).segments[(build steps p).segmentAt t].start ≤ (build steps p).wrap t ∧
        (build steps p).wrap t < (build steps p).segments[(build steps p).segmentAt t].stop := by
  obtain ⟨h₁, h₂⟩ := wrap_mem _ h t
  have := findSeg_layout 0 ((build steps p).wrap t) (pieces steps p) h₁
    (by rw [Rat.zero_add]; exact h₂)
  simpa [segmentAt, build] using this

/-- When the cycle is longer than zero, the progress through the segment at any time is in
`[0, 1)`. -/
theorem progress_mem (h : 0 < (build steps p).cycle) (t : Rat) :
    0 ≤ (build steps p).progress t ∧ (build steps p).progress t < 1 := by
  obtain ⟨hi, hs, hstop⟩ := segmentAt_mem steps p h t
  simp only [progress, Array.getElem?_eq_getElem hi]
  simp only [Segment.stop] at hstop
  have hd := build_dur_nonneg steps p _ hi
  split
  · rename_i h0; rw [h0] at hstop; grind
  · rename_i h0
    have hpos : 0 < (build steps p).segments[(build steps p).segmentAt t].dur := by grind
    refine ⟨?_, ?_⟩
    · rw [Rat.div_def]
      exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    · rw [Rat.div_lt_iff hpos]; grind

/-- The segment that `locate` reports is the segment that `segmentAt` names. -/
theorem locate_fst (h : 0 < (build steps p).cycle) (t : Rat) :
    ∃ hi : (build steps p).segmentAt t < (build steps p).segments.size,
      ((build steps p).locate t).1 =
        (build steps p).segments[(build steps p).segmentAt t].kind := by
  obtain ⟨hi, -⟩ := segmentAt_mem steps p h t
  exact ⟨hi, by simp [locate, Array.getElem?_eq_getElem hi]⟩

/-! ### Divided timelines -/

/-- The segments `l` tile the time from `a` to `b`. The first segment starts at `a`, and each
segment starts where the segment before it ends. The last segment ends at `b`. When there is no
segment, `a = b`. -/
def Tiles : Rat → List Segment → Rat → Prop
  | a, [], b => a = b
  | a, s :: rest, b => s.start = a ∧ Tiles s.stop rest b

/-- Pieces laid end to end from `s` tile the time from `s` to `s` plus their total. -/
theorem tiles_layout (s : Rat) (l : List Piece) : Tiles s (layout s l) (s + total l) := by
  induction l generalizing s with
  | nil => simp [layout, total, Tiles, Rat.add_zero]
  | cons a l ih =>
    obtain ⟨k, d, e⟩ := a
    refine ⟨rfl, ?_⟩
    have := ih (s + max d 0)
    simp only [Segment.stop, total]
    rwa [Rat.add_assoc] at this

/-- Two tilings end to end are one tiling. -/
theorem tiles_append {a b c : Rat} {l m : List Segment} (hl : Tiles a l b) (hm : Tiles b m c) :
    Tiles a (l ++ m) c := by
  induction l generalizing a with
  | nil => simp only [Tiles] at hl; subst hl; exact hm
  | cons s l ih => exact ⟨hl.1, ih hl.2⟩

/-- The parts of a segment from the fraction `a` tile its time from that fraction to the end of
its last part. -/
theorem tiles_partsFrom (s : Segment) (a : Rat) (ps : List (Rat × Easing)) :
    Tiles (s.start + s.dur * a) (s.partsFrom a ps)
      (s.start + s.dur * ((ps.getLast?.map (·.1)).getD a)) := by
  induction ps generalizing a with
  | nil => simp [Segment.partsFrom, Tiles]
  | cons x ps ih =>
    obtain ⟨b, e⟩ := x
    refine ⟨rfl, ?_⟩
    have hs : s.start + s.dur * a + s.dur * (b - a) = s.start + s.dur * b := by grind
    have := ih b
    simp only [Segment.stop, hs]
    cases ps with
    | nil => simpa using this
    | cons y ps =>
      rw [List.getLast?_eq_some_getLast (by simp)] at this ⊢
      simpa using this

/-- If there is at least one part, the parts made sound with `monoFrom` end at `1`. -/
theorem monoFrom_last (a : Rat) (ps : List (Rat × Easing)) (h : ps ≠ []) :
    (Segment.monoFrom a ps).getLast?.map (·.1) = some 1 := by
  induction ps generalizing a with
  | nil => exact absurd rfl h
  | cons x ps ih =>
    obtain ⟨b, e⟩ := x
    cases ps with
    | nil => simp [Segment.monoFrom]
    | cons y ps =>
      simp only [Segment.monoFrom]
      have := ih (min 1 (max a b)) (by simp)
      obtain ⟨z, zs, hz⟩ : ∃ z zs, Segment.monoFrom (min 1 (max a b)) (y :: ps) = z :: zs := by
        cases ps <;> simp [Segment.monoFrom]
      rw [hz] at this ⊢
      rw [List.getLast?_cons_cons]
      exact this

/-- After `monoFrom a` with `a ≤ 1`, the ends of the parts never decrease from `a`. -/
theorem monoFrom_mono (a : Rat) (ha : a ≤ 1) (ps : List (Rat × Easing)) :
    (a :: (Segment.monoFrom a ps).map (·.1)).Pairwise (· ≤ ·) := by
  induction ps generalizing a with
  | nil => simp [Segment.monoFrom]
  | cons x ps ih =>
    obtain ⟨b, e⟩ := x
    cases ps with
    | nil => simp [Segment.monoFrom, ha]
    | cons y ps =>
      simp only [Segment.monoFrom, List.map_cons]
      have hb₁ : a ≤ min 1 (max a b) := by grind
      have hb₂ : min 1 (max a b) ≤ 1 := by grind
      have hr := ih (min 1 (max a b)) hb₂
      refine List.Pairwise.cons ?_ hr
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact hb₁
      · exact Rat.le_trans hb₁ ((List.pairwise_cons.mp hr).1 z hz)

/-- `monoFrom a` keeps parts that are sound from `a` as they are. -/
theorem monoFrom_of_soundFrom (a : Rat) (ps : List (Rat × Easing))
    (h : Segment.soundFrom a ps = true) : Segment.monoFrom a ps = ps := by
  induction ps generalizing a with
  | nil => rfl
  | cons x ps ih =>
    obtain ⟨b, e⟩ := x
    cases ps with
    | nil =>
      simp only [Segment.soundFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [Segment.monoFrom, h.2]
    | cons y ps =>
      simp only [Segment.soundFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hb⟩, hr⟩ := h
      have hb' : min 1 (max a b) = b := by grind
      simp only [Segment.monoFrom, hb', ih b hr]

/-- `Segment.normalize` does not change sound parts. Thus a segment divided into sound parts is
divided into exactly those parts. -/
theorem normalize_of_sound (ps : List (Rat × Easing)) (h : Segment.sound ps = true) :
    Segment.normalize ps = ps :=
  monoFrom_of_soundFrom 0 ps h

/-- A timeline divided into sound parts (`Segment.sound`) is divided into exactly those parts.
That is, `Segment.normalize` repairs nothing. -/
theorem divide_of_sound (tl : Timeline) (parts : Segment → List (Rat × Easing))
    (h : ∀ s ∈ tl.segments.toList, Segment.sound (parts s) = true) :
    tl.divide parts = { tl with segments := (tl.segments.toList.flatMap fun s =>
      if (parts s).isEmpty then [s] else s.partsFrom 0 (parts s)).toArray } := by
  simp only [divide, Segment.divide]
  congr 2
  generalize tl.segments.toList = l at h ⊢
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.flatMap_cons]
    rw [normalize_of_sound _ (h s (by simp)), ih fun x hx => h x (by simp [hx])]

/-- `monoFrom` keeps the number of parts. -/
theorem length_monoFrom (a : Rat) (ps : List (Rat × Easing)) :
    (Segment.monoFrom a ps).length = ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons x ps ih =>
    cases ps with
    | nil => rfl
    | cons y ps => simp only [Segment.monoFrom, List.length_cons, ih]

/-- `partsFrom` gives as many parts of a segment as it is given. -/
theorem length_partsFrom (s : Segment) (a : Rat) (ps : List (Rat × Easing)) :
    (s.partsFrom a ps).length = ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons x ps ih => obtain ⟨b, e⟩ := x; simp [Segment.partsFrom, ih]

/-- A segment divided into any parts is tiled by them. The parts are first made sound with
`Segment.normalize`. -/
theorem tiles_divide (s : Segment) (ps : List (Rat × Easing)) :
    Tiles s.start (s.divide ps) s.stop := by
  unfold Segment.divide
  by_cases hp : ps = []
  · subst hp; exact ⟨rfl, rfl⟩
  · have hne : ps.isEmpty = false := by cases ps <;> simp_all
    simp only [hne, Bool.false_eq_true, ite_false]
    have := tiles_partsFrom s 0 (Segment.normalize ps)
    rw [Segment.normalize, monoFrom_last 0 ps hp] at this
    simpa [Segment.normalize, Segment.stop, Rat.mul_zero, Rat.add_zero, Rat.mul_one] using this

/-- If each tile of a tiling is divided into parts that tile it, the parts are a tiling. -/
theorem tiles_flatMap {a b : Rat} {l : List Segment} (f : Segment → List Segment)
    (hl : Tiles a l b) (hf : ∀ s ∈ l, Tiles s.start (f s) s.stop) : Tiles a (l.flatMap f) b := by
  induction l generalizing a with
  | nil => exact hl
  | cons s l ih =>
    rw [List.flatMap_cons]
    have h₁ := hf s (by simp)
    rw [hl.1] at h₁
    exact tiles_append h₁ (ih hl.2 fun x hx => hf x (by simp [hx]))

/-- The segments of a timeline, divided into any parts, still tile its cycle. The first starts at
`0`, and each starts where the one before it ends. The last ends at the end of the cycle. -/
theorem divide_tiles (parts : Segment → List (Rat × Easing)) :
    Tiles 0 ((build steps p).divide parts).segments.toList
      ((build steps p).divide parts).cycle := by
  simp only [divide, List.toList_toArray]
  have h := tiles_layout 0 (pieces steps p)
  rw [Rat.zero_add, ← build_cycle, ← build_segments] at h
  exact tiles_flatMap _ h fun s _ => tiles_divide s (parts s)

/-- Let a segment last no less than zero, and let its parts from the fraction `a` have ends that
do not decrease from `a`. Then these parts last no less than zero. -/
theorem partsFrom_dur_nonneg (s : Segment) (hs : 0 ≤ s.dur) (a : Rat) (ps : List (Rat × Easing))
    (h : (a :: ps.map (·.1)).Pairwise (· ≤ ·)) : ∀ x ∈ s.partsFrom a ps, 0 ≤ x.dur := by
  induction ps generalizing a with
  | nil => simp [Segment.partsFrom]
  | cons y ps ih =>
    obtain ⟨b, e⟩ := y
    intro x hx
    simp only [Segment.partsFrom, List.mem_cons] at hx
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at h
    rcases hx with hx | hx
    · subst hx
      exact Rat.mul_nonneg hs (by have := h.1 b (Or.inl rfl); grind)
    · exact ih b (by simpa using h.2) x hx

/-- No part of a timeline divided into any parts lasts less than zero. -/
theorem divide_dur_nonneg (parts : Segment → List (Rat × Easing)) :
    ∀ x ∈ ((build steps p).divide parts).segments.toList, 0 ≤ x.dur := by
  simp only [divide, List.toList_toArray, List.mem_flatMap]
  rintro x ⟨s, hs, hx⟩
  have hd : 0 ≤ s.dur := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact build_dur_nonneg steps p i (by simpa using hi)
  unfold Segment.divide at hx
  split at hx
  · simp only [List.mem_singleton] at hx; subst hx; exact hd
  · exact partsFrom_dur_nonneg s hd 0 _ (by
      simpa [Segment.normalize] using monoFrom_mono 0 (by decide) (parts s)) x hx

/-- The hypotheses can be met: with the default pacing, two turns give a cycle of
`0.2 + 1.2 + 1 + 0.6 + 1 + 1.8 + 0.2 = 6` seconds in seven segments. -/
example : (build #[({} : Pacing).turnStep, ({} : Pacing).turnStep] {}).cycle = 6 ∧
    (build #[({} : Pacing).turnStep, ({} : Pacing).turnStep] {}).segments.size = 7 := by
  decide +kernel

end Timeline

end PILean.Anim
