/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Model

/-!
# Straight drawings of graphs: exact places and crossings

A straight drawing of a graph puts each node at a rational point and draws each edge as the segment
between its two places. This module decides if such a drawing has a crossing, with a proof of what
the answer means. The layouts `Graph.stressPlaces` (`PILean.Graph.Stress`) and
`Graph.planarPlaces?` (`PILean.Graph.Planar`) give the places; an author can write them too.

The places are an array of points, `y` up. A node without a point is at the origin
(`Graph.placeOf`), as in `Diagram.Layout.given`.

The statement is about the segments: a self-loop is no segment, and edges between the same two
nodes are one segment (`Graph.segments`). A panel bends such edges apart (`PILean.Panel.Graph`).

## Main definitions

* `Graph.segments`: the pairs of different nodes with an edge between them, each once.
* `Graph.OnSegment`, `Graph.onSegment`: a point on a segment, and the test for it.
* `Graph.NoCrossing`: different nodes have different places, a node is on an edge only at its end,
  and two edges have a common point only at the place of a common end.
* `Graph.straightCrossings`: the list of the faults of a drawing (`Graph.Crossing`).
* `Graph.nearEdges`: the nodes that are too near to an edge that is not theirs.

## Main results

* `Graph.mem_segments`: what a segment is.
* `Graph.onSegment_iff`: the test of a point on a segment is right.
* `Graph.straightCrossings_eq_nil_iff`: the list of faults is empty exactly when there is no
  crossing. So `NoCrossing` is decidable, and the kernel decides it for a graph and its places.

The points in these statements are rational. Two segments between rational points that have a common
point have a rational one, so nothing is lost.
-/

namespace PILean.Graph

/-! ### Places and segments -/

/-- The place of node `i`: its point, or the origin for a node without one. -/
def placeOf (P : Array (Rat × Rat)) (i : Nat) : Rat × Rat := P.getD i (0, 0)

/-- The ends of an edge, the lesser first. -/
def Edge.ends (e : Graph.Edge) : Nat × Nat := (min e.src e.dst, max e.src e.dst)

/-- The members of a list, each once, the last occurrence of each. -/
def Impl.once : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: es => if es.contains e then once es else e :: once es

/-- The pairs of different nodes with an edge between them, the lesser node first, each once: the
segments of a straight drawing. Self-loops, and edges without two nodes, have none. -/
def segments (g : Graph) : List (Nat × Nat) :=
  Impl.once (((g.edges.toList.filter fun e =>
    decide (e.src < g.nodes.size) && decide (e.dst < g.nodes.size)).map Edge.ends).filter
      fun e => decide (e.1 < e.2))

private theorem Impl.mem_once {e : Nat × Nat} : ∀ {es : List (Nat × Nat)}, e ∈ once es ↔ e ∈ es
  | [] => Iff.rfl
  | f :: es => by
    unfold once
    split
    · next h =>
      have h : f ∈ es := by simpa using h
      rw [mem_once, List.mem_cons]
      exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_once]

/-- A pair is a segment exactly when its nodes are different nodes of the graph, the lesser first,
and an edge joins them. -/
theorem mem_segments (g : Graph) (a b : Nat) : (a, b) ∈ g.segments ↔
    a < b ∧ b < g.nodes.size ∧
      ∃ e ∈ g.edges, (e.src = a ∧ e.dst = b) ∨ (e.src = b ∧ e.dst = a) := by
  simp only [segments, Impl.mem_once, List.mem_filter, List.mem_map, Array.mem_toList_iff,
    Bool.and_eq_true, decide_eq_true_eq, Edge.ends, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e, ⟨he, h1, h2⟩, rfl, rfl⟩, h⟩
    refine ⟨h, by omega, e, he, ?_⟩
    omega
  · rintro ⟨h, hb, e, he, h'⟩
    exact ⟨⟨e, ⟨he, by omega, by omega⟩, by omega, by omega⟩, h⟩

/-! ### Points of a segment -/

/-- The point `p` is on the segment from `a` to `b`, its ends included. -/
def OnSegment (a b p : Rat × Rat) : Prop :=
  ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ p = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

/-- Twice the signed area of the triangle `a b c`: positive when `c` is on the left of the line
from `a` to `b`, zero when the three points are on a line. -/
def area (a b c : Rat × Rat) : Rat :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The number `z` is between `x` and `y`, in either order. -/
def Impl.between (x y z : Rat) : Bool :=
  (decide (x ≤ z) && decide (z ≤ y)) || (decide (y ≤ z) && decide (z ≤ x))

/-- The test of a point on a segment: on the line, and in the box of the two ends. -/
def onSegment (a b p : Rat × Rat) : Bool :=
  area a b p == 0 && Impl.between a.1 b.1 p.1 && Impl.between a.2 b.2 p.2

private theorem Impl.div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  by_cases h : b = 0
  · subst h; simp
  · exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.2 (by grind)))

private theorem Impl.div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.2 hb)

private theorem Impl.neg_div_sub (u v : Rat) : -u / (v - u) = u / (u - v) := by
  by_cases h : v - u = 0
  · have h' : u - v = 0 := by grind
    rw [h, h', Rat.div_def, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.mul_zero]
  · have h' : u - v ≠ 0 := by grind
    grind

private theorem Impl.between_iff (x y z : Rat) :
    between x y z = true ↔ (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x) := by
  simp [between]

private theorem Impl.between_param {x y t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    between x y (x + t * (y - x)) = true := by
  rw [between_iff]
  have hs : 0 ≤ 1 - t := by grind
  rcases Rat.le_total (a := x) (b := y) with h | h
  · have hd : 0 ≤ y - x := by grind
    have := Rat.mul_nonneg h0 hd
    have := Rat.mul_nonneg hs hd
    left; constructor <;> grind
  · have hd : 0 ≤ x - y := by grind
    have := Rat.mul_nonneg h0 hd
    have := Rat.mul_nonneg hs hd
    right; constructor <;> grind

/-- The parameter of a number between two different numbers. -/
theorem Impl.param_of_between {x y z : Rat} (hne : x ≠ y) (h : between x y z = true) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ z = x + t * (y - x) := by
  rw [between_iff] at h
  have hd : y - x ≠ 0 := by grind
  refine ⟨(z - x) / (y - x), ?_, ?_, by grind⟩
  · rcases h with h | h
    · exact Impl.div_nonneg (by grind) (by grind)
    · have : (z - x) / (y - x) = (x - z) / (x - y) := by grind
      rw [this]; exact Impl.div_nonneg (by grind) (by grind)
  · have key : 1 - (z - x) / (y - x) = (y - z) / (y - x) := by grind
    have : 0 ≤ (y - z) / (y - x) := by
      rcases h with h | h
      · exact Impl.div_nonneg (by grind) (by grind)
      · have : (y - z) / (y - x) = (z - y) / (x - y) := by grind
        rw [this]; exact Impl.div_nonneg (by grind) (by grind)
    grind

/-- The test of a point on a segment is right. -/
theorem onSegment_iff (a b p : Rat × Rat) : onSegment a b p = true ↔ OnSegment a b p := by
  simp only [onSegment, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    by_cases hx : a.1 = b.1
    · by_cases hy : a.2 = b.2
      · rw [Impl.between_iff] at h1 h2
        exact ⟨0, by decide, by decide, by ext <;> grind⟩
      · obtain ⟨t, ht0, ht1, ht⟩ := Impl.param_of_between hy h2
        rw [Impl.between_iff] at h1
        exact ⟨t, ht0, ht1, by ext <;> grind⟩
    · obtain ⟨t, ht0, ht1, ht⟩ := Impl.param_of_between hx h1
      refine ⟨t, ht0, ht1, ?_⟩
      have : (b.1 - a.1) * (p.2 - (a.2 + t * (b.2 - a.2))) = 0 := by
        unfold area at h0; rw [ht] at h0; grind
      rcases Rat.mul_eq_zero.1 this with h | h
      · grind
      · ext <;> grind
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨⟨by unfold area; grind, Impl.between_param h0 h1⟩, Impl.between_param h0 h1⟩

instance (a b p : Rat × Rat) : Decidable (OnSegment a b p) :=
  decidable_of_iff _ (onSegment_iff a b p)

/-- A segment has its first end. -/
theorem OnSegment.left (a b : Rat × Rat) : OnSegment a b a :=
  ⟨0, by decide, by decide, by ext <;> grind⟩

/-- A segment has its second end. -/
theorem OnSegment.right (a b : Rat × Rat) : OnSegment a b b :=
  ⟨1, by decide, by decide, by ext <;> grind⟩

/-- A segment has no direction. -/
theorem OnSegment.symm {a b p : Rat × Rat} (h : OnSegment a b p) : OnSegment b a p := by
  obtain ⟨t, h0, h1, rfl⟩ := h
  exact ⟨1 - t, by grind, by grind, by ext <;> grind⟩

/-- The square of the distance from `p` to the segment from `a` to `b`, rounded down. -/
def Impl.segDist2 (a b p : Int × Int) : Int :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let (px, py) := (p.1 - a.1, p.2 - a.2)
  let l := dx * dx + dy * dy
  let t := px * dx + py * dy
  if t ≤ 0 then px * px + py * py
  else if l ≤ t then (p.1 - b.1) * (p.1 - b.1) + (p.2 - b.2) * (p.2 - b.2)
  else let c := dx * py - dy * px; c * c / l

/-- The square of the room of a node at `p`, whatever lines cross: of the least distance from `p` to
the other nodes `nodes` and to the segments `far`, and from the lines to its neighbors `near` to the
nodes that are not at their ends. The nodes have their numbers, and `near` and `far` their ends. -/
def Impl.openRoom (nodes : List (Nat × Int × Int)) (near : List (Nat × Int × Int))
    (far : List ((Int × Int) × (Int × Int))) (p : Int × Int) : Int :=
  let r := nodes.foldl (fun r (_, q) => min r (segDist2 q q p)) (2 ^ 80)
  let r := far.foldl (fun r (a, b) => min r (segDist2 a b p)) r
  near.foldl (fun r (i, q) =>
    nodes.foldl (fun r (j, u) => if i = j then r else min r (segDist2 p q u)) r) r

/-- The square of the distance from `p` to the segment from `a` to `b`. -/
def distanceSq (a b p : Rat × Rat) : Rat :=
  let d : Rat × Rat := (b.1 - a.1, b.2 - a.2)
  let v : Rat × Rat := (p.1 - a.1, p.2 - a.2)
  let l := d.1 * d.1 + d.2 * d.2
  let t := if l = 0 then 0 else max 0 (min 1 ((v.1 * d.1 + v.2 * d.2) / l))
  let w : Rat × Rat := (v.1 - t * d.1, v.2 - t * d.2)
  w.1 * w.1 + w.2 * w.2

/-- The nodes of a straight drawing that are nearer than `clearance` to an edge that is not theirs,
each with the two ends of the edge. A drawn node has a size, so an edge can go through its outline
and be read as two edges, although no node is on an edge (`Graph.straightCrossings`). -/
def nearEdges (g : Graph) (P : Array (Rat × Rat)) (clearance : Rat := 1 / 4) :
    List (Nat × (Nat × Nat)) :=
  g.segments.flatMap fun (a, b) => (List.range g.nodes.size).filterMap fun v =>
    if v = a ∨ v = b then none
    else if distanceSq (placeOf P a) (placeOf P b) (placeOf P v) < clearance * clearance then
      some (v, (a, b))
    else none

/-- Two segments cross inside: the ends of each are on different sides of the other. -/
def crossInside (a b c d : Rat × Rat) : Bool :=
  decide (area a b c * area a b d < 0) && decide (area c d a * area c d b < 0)

/-- Two segments that cross inside have a common point. -/
theorem crossInside_point {a b c d : Rat × Rat} (h : crossInside a b c d = true) :
    ∃ p, OnSegment a b p ∧ OnSegment c d p := by
  simp only [crossInside, Bool.and_eq_true, decide_eq_true_eq] at h
  -- the fraction of a segment at which a function changes its sign
  have frac {u v : Rat} (h : u * v < 0) : u - v ≠ 0 ∧ 0 ≤ u / (u - v) ∧ u / (u - v) ≤ 1 := by
    have hne : u - v ≠ 0 := by
      intro e
      have : u = v := by grind
      subst this
      have : 0 ≤ u * u := by
        rcases Rat.le_total (a := 0) (b := u) with h | h
        · exact Rat.mul_nonneg h h
        · have := Rat.mul_nonneg (a := -u) (b := -u) (by grind) (by grind); grind
      grind
    have signs : (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v) := by
      rcases Rat.le_total (a := 0) (b := u) with hu | hu <;>
        rcases Rat.le_total (a := 0) (b := v) with hv | hv
      · have := Rat.mul_nonneg hu hv; grind
      · exact .inl ⟨hu, hv⟩
      · exact .inr ⟨hu, hv⟩
      · have := Rat.mul_nonneg (a := -u) (b := -v) (by grind) (by grind); grind
    have e1 : 1 - u / (u - v) = -v / (u - v) := by grind
    have e2 : u / (u - v) = -u / (v - u) := by grind
    have e3 : -v / (u - v) = v / (v - u) := by grind
    refine ⟨hne, ?_, ?_⟩
    · rcases signs with h | h
      · exact Impl.div_nonneg h.1 (by grind)
      · rw [e2]; exact Impl.div_nonneg (by grind) (by grind)
    · have : 0 ≤ 1 - u / (u - v) := by
        rw [e1]
        rcases signs with h | h
        · exact Impl.div_nonneg (by grind) (by grind)
        · rw [e3]; exact Impl.div_nonneg h.2 (by grind)
      grind
  obtain ⟨hs, hs0, hs1⟩ := frac h.1
  obtain ⟨ht, ht0, ht1⟩ := frac h.2
  refine ⟨_, ⟨_, ht0, ht1, rfl⟩, ⟨_, hs0, hs1, ?_⟩⟩
  unfold area at *
  ext <;> grind

/-- Two segments with a common point cross inside, or one has an end of the other. -/
theorem crossInside_or_end {a b c d p : Rat × Rat} (h1 : OnSegment a b p) (h2 : OnSegment c d p) :
    crossInside a b c d = true ∨ OnSegment a b c ∨ OnSegment a b d ∨ OnSegment c d a ∨
      OnSegment c d b := by
  obtain ⟨s, hs0, hs1, hp⟩ := h1
  obtain ⟨t, ht0, ht1, hq⟩ := h2
  -- a value that is zero at a mean of two numbers
  have mean {u v r : Rat} (h0 : 0 ≤ r) (h1 : r ≤ 1) (h : (1 - r) * u + r * v = 0) :
      u * v < 0 ∨ r = 0 ∨ r = 1 ∨ (u = 0 ∧ v = 0) := by
    by_cases hr0 : r = 0
    · exact .inr (.inl hr0)
    by_cases hr1 : r = 1
    · exact .inr (.inr (.inl hr1))
    have r0 : 0 < r := by grind
    have r1 : 0 < 1 - r := by grind
    by_cases hu : u = 0
    · have : r * v = 0 := by grind
      rcases Rat.mul_eq_zero.1 this with h | h
      · exact absurd h hr0
      · exact .inr (.inr (.inr ⟨hu, h⟩))
    · left
      have hv : v = -((1 - r) / r) * u := by grind
      have hk : 0 < (1 - r) / r := Impl.div_pos r1 r0
      have hu2 : 0 < u * u := by
        rcases Rat.le_total (a := 0) (b := u) with h | h
        · exact Rat.mul_pos (by grind) (by grind)
        · have := Rat.mul_pos (a := -u) (b := -u) (by grind) (by grind); grind
      have := Rat.mul_pos hk hu2
      have e : u * v = -((1 - r) / r * (u * u)) := by rw [hv]; grind
      rw [e]; grind
  have e1 : (1 - t) * area a b c + t * area a b d = 0 := by
    have hx := congrArg Prod.fst (hp.symm.trans hq)
    have hy := congrArg Prod.snd (hp.symm.trans hq)
    unfold area; grind
  have e2 : (1 - s) * area c d a + s * area c d b = 0 := by
    have hx := congrArg Prod.fst (hp.symm.trans hq)
    have hy := congrArg Prod.snd (hp.symm.trans hq)
    unfold area; grind
  have onab : OnSegment a b p := ⟨s, hs0, hs1, hp⟩
  have oncd : OnSegment c d p := ⟨t, ht0, ht1, hq⟩
  have ends_t0 : t = 0 → OnSegment a b c := fun h => by
    have : p = c := by rw [hq, h]; ext <;> grind
    exact this ▸ onab
  have ends_t1 : t = 1 → OnSegment a b d := fun h => by
    have : p = d := by rw [hq, h]; ext <;> grind
    exact this ▸ onab
  have ends_s0 : s = 0 → OnSegment c d a := fun h => by
    have : p = a := by rw [hp, h]; ext <;> grind
    exact this ▸ oncd
  have ends_s1 : s = 1 → OnSegment c d b := fun h => by
    have : p = b := by rw [hp, h]; ext <;> grind
    exact this ▸ oncd
  -- all four points on one line
  have flat (hc : area a b c = 0) (hd : area a b d = 0) :
      OnSegment a b c ∨ OnSegment a b d ∨ OnSegment c d a ∨ OnSegment c d b := by
    by_cases hab : a = b
    · refine .inr (.inr (.inl ?_))
      have : p = a := by rw [hp, ← hab]; ext <;> grind
      exact this ▸ oncd
    -- the parameters of `c` and `d` on the line through `a` and `b`
    have par {q : Rat × Rat} (h : area a b q = 0) :
        ∃ u : Rat, q = (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2)) := by
      unfold area at h
      by_cases hx : a.1 = b.1
      · have hy : a.2 ≠ b.2 := fun hy => hab (Prod.ext hx hy)
        have h' : (b.2 - a.2) * (q.1 - a.1) = 0 := by grind
        rcases Rat.mul_eq_zero.1 h' with h' | h'
        · grind
        · have hd : b.2 - a.2 ≠ 0 := by grind
          have e := Rat.div_mul_cancel (a := q.2 - a.2) hd
          refine ⟨(q.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
          · show q.1 = a.1 + _ * (b.1 - a.1)
            rw [hx]; grind
          · show q.2 = a.2 + _
            rw [e]; grind
      · have hd : b.1 - a.1 ≠ 0 := by grind
        have e := Rat.div_mul_cancel (a := q.1 - a.1) hd
        refine ⟨(q.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
        · show q.1 = a.1 + _
          rw [e]; grind
        · show q.2 = a.2 + _
          generalize (q.1 - a.1) / (b.1 - a.1) = w at e ⊢
          have : (q.2 - (a.2 + w * (b.2 - a.2))) * (b.1 - a.1) = 0 := by grind
          exact (Rat.mul_eq_zero.1 this).elim (fun h => by grind) (fun h => absurd h hd)
    obtain ⟨u, hu⟩ := par hc
    obtain ⟨v, hv⟩ := par hd
    have hsuv : s = (1 - t) * u + t * v := by
      have hx := congrArg Prod.fst (hp.symm.trans hq)
      have hy := congrArg Prod.snd (hp.symm.trans hq)
      rw [hu, hv] at hx hy
      simp only at hx hy
      have hx' : (s - ((1 - t) * u + t * v)) * (b.1 - a.1) = 0 := by grind
      have hy' : (s - ((1 - t) * u + t * v)) * (b.2 - a.2) = 0 := by grind
      rcases Rat.mul_eq_zero.1 hx' with h | h
      · grind
      · rcases Rat.mul_eq_zero.1 hy' with h' | h'
        · grind
        · exact absurd (Prod.ext (by grind) (by grind)) hab
    have ht0' : 0 ≤ 1 - t := by grind
    by_cases cu : 0 ≤ u ∧ u ≤ 1
    · exact .inl ⟨u, cu.1, cu.2, hu⟩
    by_cases cv : 0 ≤ v ∧ v ≤ 1
    · exact .inr (.inl ⟨v, cv.1, cv.2, hv⟩)
    refine .inr (.inr (.inl ?_))
    -- `c` and `d` are on different sides of the segment, so `a` is between them
    have opp : (u < 0 ∧ 1 < v) ∨ (1 < u ∧ v < 0) := by
      by_cases u0 : u < 0
      · by_cases v0 : v < 0
        · have := Rat.mul_nonneg ht0' (b := -u) (by grind)
          have := Rat.mul_nonneg ht0 (b := -v) (by grind)
          by_cases hz : t = 0
          · subst hz; grind
          · have := Rat.mul_pos (a := t) (b := -v) (by grind) (by grind); grind
        · left; grind
      · have u1 : 1 < u := by grind
        by_cases v0 : v < 0
        · exact .inr ⟨u1, v0⟩
        · have v1 : 1 < v := by grind
          have := Rat.mul_nonneg ht0' (b := u - 1) (by grind)
          have := Rat.mul_nonneg ht0 (b := v - 1) (by grind)
          by_cases hz : t = 0
          · subst hz; grind
          · have := Rat.mul_pos (a := t) (b := v - 1) (by grind) (by grind); grind
    have hne : v - u ≠ 0 := by grind
    refine ⟨-u / (v - u), ?_, ?_, ?_⟩
    · rcases opp with h | h
      · exact Impl.div_nonneg (by grind) (by grind)
      · have : -u / (v - u) = u / (u - v) := Impl.neg_div_sub u v
        rw [this]; exact Impl.div_nonneg (by grind) (by grind)
    · have e : 1 - -u / (v - u) = v / (v - u) := by grind
      have : 0 ≤ v / (v - u) := by
        rcases opp with h | h
        · exact Impl.div_nonneg (by grind) (by grind)
        · have : v / (v - u) = -v / (u - v) := by grind
          rw [this]; exact Impl.div_nonneg (by grind) (by grind)
      grind
    · have e := Rat.div_mul_cancel (a := -u) hne
      generalize -u / (v - u) = w at e ⊢
      have e1 : w * ((v - u) * (b.1 - a.1)) = -u * (b.1 - a.1) := by rw [← Rat.mul_assoc, e]
      have e2 : w * ((v - u) * (b.2 - a.2)) = -u * (b.2 - a.2) := by rw [← Rat.mul_assoc, e]
      rw [hu, hv]
      exact Prod.ext (by simp only; grind) (by simp only; grind)
  rcases mean ht0 ht1 e1 with h1 | h | h | ⟨h, h'⟩
  · rcases mean hs0 hs1 e2 with h2 | h | h | ⟨h, h'⟩
    · left; simp [crossInside, h1, h2]
    · exact .inr (.inr (.inr (.inl (ends_s0 h))))
    · exact .inr (.inr (.inr (.inr (ends_s1 h))))
    · -- `a` and `b` on the line through `c` and `d`: then `c` and `d` on the one of `a` and `b`
      exfalso
      have hz : area a b c * area a b d = 0 := by
        by_cases hcd : c = d
        · subst hcd
          have : area a b c = 0 := by grind
          grind
        · unfold area at *
          have k1 : (d.1 - c.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
            grind
          have k2 : (d.2 - c.2) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
            grind
          rcases Rat.mul_eq_zero.1 k1 with k | k
          · rcases Rat.mul_eq_zero.1 k2 with k' | k'
            · exact absurd (Prod.ext (by grind) (by grind)) hcd
            · rw [k']; grind
          · rw [k]; grind
      rw [hz] at h1
      exact absurd h1 (by decide)
  · exact .inr (.inl (ends_t0 h))
  · exact .inr (.inr (.inl (ends_t1 h)))
  · exact .inr (flat h h')

/-! ### Crossings -/

/-- A fault of a straight drawing. -/
inductive Crossing where
  /-- The nodes `i` and `j` have one place. -/
  | places (i j : Nat)
  /-- The node `k` is on the edge between the nodes `e.1` and `e.2`, and is not an end of it. -/
  | node (k : Nat) (e : Nat × Nat)
  /-- The edges `e` and `f` cross inside, or have an end in common and one is along the other. -/
  | edges (e f : Nat × Nat)
  deriving DecidableEq, Repr

/-- A straight drawing without a crossing. -/
structure NoCrossing (g : Graph) (P : Array (Rat × Rat)) : Prop where
  /-- Different nodes have different places. -/
  places : ∀ i < g.nodes.size, ∀ j < g.nodes.size, placeOf P i = placeOf P j → i = j
  /-- A node is on an edge only when it is an end of it. -/
  nodes : ∀ e ∈ g.segments, ∀ k < g.nodes.size,
    OnSegment (placeOf P e.1) (placeOf P e.2) (placeOf P k) → k = e.1 ∨ k = e.2
  /-- A common point of two different edges is the place of a common end. -/
  edges : ∀ e ∈ g.segments, ∀ f ∈ g.segments, e ≠ f → ∀ p,
    OnSegment (placeOf P e.1) (placeOf P e.2) p → OnSegment (placeOf P f.1) (placeOf P f.2) p →
      ∃ v, (v = e.1 ∨ v = e.2) ∧ (v = f.1 ∨ v = f.2) ∧ p = placeOf P v

/-- The faults that `f` finds in the pairs of members of a list, the first before the second. -/
def Impl.pairFaults {α : Type} (f : α → α → Option Crossing) : List α → List Crossing
  | [] => []
  | x :: xs => xs.filterMap (f x) ++ pairFaults f xs

private theorem Impl.pairFaults_eq_nil {α : Type} (f : α → α → Option Crossing) (l : List α) :
    pairFaults f l = [] ↔ l.Pairwise fun a b => f a b = none := by
  induction l with
  | nil => simp [pairFaults]
  | cons x xs ih =>
    simp [pairFaults, List.filterMap_eq_nil_iff, ih, List.pairwise_cons]

/-- The faults of the straight drawing of the graph with node `i` at `P[i]`: first the nodes with
one place, then the nodes on edges, then the edges that cross. The work grows with the square of the
number of edges. -/
def straightCrossings (g : Graph) (P : Array (Rat × Rat)) : List Crossing :=
  let ps := (List.range g.nodes.size).map fun i => (i, placeOf P i)
  let es := g.segments.map fun e => (e, placeOf P e.1, placeOf P e.2)
  Impl.pairFaults (fun a b => if a.2 = b.2 then some (.places a.1 b.1) else none) ps ++
    es.flatMap (fun e => ps.filterMap fun k =>
      if k.1 ≠ e.1.1 ∧ k.1 ≠ e.1.2 ∧ onSegment e.2.1 e.2.2 k.2 = true then some (.node k.1 e.1)
      else none) ++
    Impl.pairFaults (fun e f =>
      if crossInside e.2.1 e.2.2 f.2.1 f.2.2 = true then some (.edges e.1 f.1) else none) es

private theorem Impl.crossInside_symm {a b c d : Rat × Rat} (h : crossInside a b c d = true) :
    crossInside c d a b = true := by
  simp only [crossInside, Bool.and_eq_true] at h ⊢
  exact ⟨h.2, h.1⟩

/-- The list of the faults is empty exactly when the drawing has no crossing. -/
theorem straightCrossings_eq_nil_iff (g : Graph) (P : Array (Rat × Rat)) :
    g.straightCrossings P = [] ↔ g.NoCrossing P := by
  have hsym : ∀ x y : (Nat × Nat) × (Rat × Rat) × (Rat × Rat),
      ((if crossInside x.2.1 x.2.2 y.2.1 y.2.2 = true then some (Crossing.edges x.1 y.1)
        else none) = none) →
      ((if crossInside y.2.1 y.2.2 x.2.1 x.2.2 = true then some (Crossing.edges y.1 x.1)
        else none) = none) := by
    intro x y h
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at h ⊢
    exact fun h' => h (Impl.crossInside_symm h')
  -- an edge does not cross itself inside
  have hself : ∀ a b : Rat × Rat, crossInside a b a b = false := by
    intro a b
    have : area a b a = 0 := by unfold area; grind
    simp [crossInside, this]
  simp only [straightCrossings, List.append_eq_nil_iff, Impl.pairFaults_eq_nil,
    List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff,
    List.mem_map, List.mem_range, List.pairwise_map]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hp : ∀ i < g.nodes.size, ∀ j < g.nodes.size, placeOf P i = placeOf P j → i = j := by
      intro i hi j hj hij
      rw [List.pairwise_iff_getElem] at h1
      rcases Nat.lt_trichotomy i j with h | h | h
      · have := h1 i j (by simpa using hi) (by simpa using hj) h
        simp [hij] at this
      · exact h
      · have := h1 j i (by simpa using hj) (by simpa using hi) h
        simp [hij] at this
    have hn : ∀ e ∈ g.segments, ∀ k < g.nodes.size,
        OnSegment (placeOf P e.1) (placeOf P e.2) (placeOf P k) → k = e.1 ∨ k = e.2 := by
      intro e he k hk hon
      have := h2 _ ⟨e, he, rfl⟩ _ ⟨k, hk, rfl⟩
      simp only [(onSegment_iff _ _ _).2 hon, ite_eq_right_iff, reduceCtorEq, imp_false,
        not_and, and_true] at this
      by_cases h : k = e.1
      · exact .inl h
      · exact .inr (Classical.byContradiction fun h' => this h h')
    refine ⟨hp, hn, ?_⟩
    rintro ⟨a, b⟩ he ⟨c, d⟩ hf hne p hpe hpf
    obtain ⟨hab, hb, -⟩ := (mem_segments g a b).1 he
    obtain ⟨hcd, hd, -⟩ := (mem_segments g c d).1 hf
    have ha : a < g.nodes.size := by omega
    have hc : c < g.nodes.size := by omega
    simp only at hpe hpf ⊢
    -- two edges from the node `v`, to `x` and to `y`, neither on the other
    have fan : ∀ v x y : Rat × Rat, ¬ OnSegment v x y → ¬ OnSegment v y x →
        OnSegment v x p → OnSegment v y p → p = v := by
      intro v x y hy hx ⟨s, hs0, hs1, hs⟩ ⟨t, ht0, ht1, ht⟩
      by_cases s0 : s = 0
      · rw [hs, s0]; ext <;> grind
      by_cases t0 : t = 0
      · rw [ht, t0]; ext <;> grind
      exfalso
      have ex := congrArg Prod.fst (hs.symm.trans ht)
      have ey := congrArg Prod.snd (hs.symm.trans ht)
      simp only at ex ey
      rcases Rat.le_total (a := s) (b := t) with hst | hst
      · refine hy ⟨s / t, Impl.div_nonneg hs0 ht0, ?_, by ext <;> grind⟩
        have : 0 ≤ (t - s) / t := Impl.div_nonneg (by grind) ht0
        have e : (t - s) / t = 1 - s / t := by grind
        grind
      · refine hx ⟨t / s, Impl.div_nonneg ht0 hs0, ?_, by ext <;> grind⟩
        have : 0 ≤ (s - t) / s := Impl.div_nonneg (by grind) hs0
        have e : (s - t) / s = 1 - t / s := by grind
        grind
    have off : ∀ x y z, ((x, y) ∈ g.segments ∨ (y, x) ∈ g.segments) → z < g.nodes.size →
        z ≠ x → z ≠ y → ¬ OnSegment (placeOf P x) (placeOf P y) (placeOf P z) := by
      intro x y z h hz h1 h2 hon
      rcases h with h | h
      · exact (hn _ h z hz hon).elim h1 h2
      · exact (hn _ h z hz hon.symm).elim h2 h1
    by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun h => hne (by rw [h])
      exact ⟨a, .inl rfl, .inl rfl, fan _ _ _ (off a b d (.inl he) hd (by omega) (Ne.symm hbd))
        (off a d b (.inl hf) hb (by omega) hbd) hpe hpf⟩
    by_cases had : a = d
    · subst had
      exact ⟨a, .inl rfl, .inr rfl, fan _ _ _ (off a b c (.inl he) hc (by omega) (by omega))
        (off a c b (.inr hf) hb (by omega) (by omega)) hpe hpf.symm⟩
    by_cases hbc : b = c
    · subst hbc
      exact ⟨b, .inr rfl, .inl rfl, fan _ _ _ (off b a d (.inr he) hd (by omega) (by omega))
        (off b d a (.inl hf) ha (by omega) (by omega)) hpe.symm hpf⟩
    by_cases hbd : b = d
    · subst hbd
      exact ⟨b, .inr rfl, .inr rfl, fan _ _ _ (off b a c (.inr he) hc (by omega) (Ne.symm hac))
        (off b c a (.inr hf) ha (by omega) hac) hpe.symm hpf.symm⟩
    exfalso
    have hX : crossInside (placeOf P a) (placeOf P b) (placeOf P c) (placeOf P d) = false := by
      rw [List.pairwise_iff_getElem] at h3
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
      obtain ⟨j, hj, hjf⟩ := List.getElem_of_mem hf
      have : (if crossInside (placeOf P a) (placeOf P b) (placeOf P c) (placeOf P d) = true then
          some (Crossing.edges (a, b) (c, d)) else none) = none := by
        rcases Nat.lt_trichotomy i j with h | h | h
        · have := h3 i j hi hj h
          rwa [hie, hjf] at this
        · subst h; exact absurd (hie.symm.trans hjf) hne
        · have := hsym ((c, d), placeOf P c, placeOf P d) ((a, b), placeOf P a, placeOf P b)
          have h' := h3 j i hj hi h
          rw [hie, hjf] at h'
          exact this h'
      simpa using this
    rcases crossInside_or_end hpe hpf with h | h | h | h | h
    · rw [hX] at h; cases h
    · exact off a b c (.inl he) hc (Ne.symm hac) (Ne.symm hbc) h
    · exact off a b d (.inl he) hd (Ne.symm had) (Ne.symm hbd) h
    · exact off c d a (.inl hf) ha hac had h
    · exact off c d b (.inl hf) hb hbc hbd h
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_range] at hi hj
      simp only [List.getElem_range, ite_eq_right_iff, reduceCtorEq, imp_false]
      exact fun e => absurd (h.places i hi j hj e) (by omega)
    · rintro _ ⟨e, he, rfl⟩ _ ⟨k, hk, rfl⟩
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
      rintro ⟨h1, h2, h3⟩
      exact (h.nodes e he k hk ((onSegment_iff _ _ _).1 h3)).elim h1 h2
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      have he := List.getElem_mem hi
      have hf := List.getElem_mem hj
      generalize g.segments[i] = e at he ⊢
      generalize g.segments[j] = f at hf ⊢
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
      intro hX
      by_cases hef : e = f
      · subst hef; rw [hself] at hX; cases hX
      obtain ⟨p, hp1, hp2⟩ := crossInside_point hX
      obtain ⟨v, hv1, hv2, -⟩ := h.edges e he f hf hef p hp1 hp2
      simp only [crossInside, Bool.and_eq_true, decide_eq_true_eq] at hX
      -- a common end makes one of the areas zero
      have z1 : ∀ x y : Rat × Rat, area x y x = 0 := fun x y => by unfold area; grind
      have z2 : ∀ x y : Rat × Rat, area x y y = 0 := fun x y => by unfold area; grind
      have hlt : ¬ (0 : Rat) < 0 := by decide
      rcases hv2 with h' | h' <;> rcases hv1 with h'' | h'' <;>
        rw [← h', ← h''] at hX <;> simp [z1, z2] at hX

/-- A drawing without a crossing is decidable: `by decide +kernel` proves it for a graph and its
places. -/
instance (g : Graph) (P : Array (Rat × Rat)) : Decidable (g.NoCrossing P) :=
  decidable_of_iff _ (straightCrossings_eq_nil_iff g P)

/-! ### What the layouts share -/

/-- The neighbors of each node as the bits of a number: bit `j` of entry `i` is set when the
different nodes `i` and `j` have an edge between them. -/
def neighbours (g : Graph) : Array Nat :=
  g.segments.foldl (fun nb (a, b) => (nb.modify a (· ||| 2 ^ b)).modify b (· ||| 2 ^ a))
    (Array.replicate g.nodes.size 0)

/-- The members of the set of numbers below `n` whose bits `s` has, in order. -/
def Impl.members (n s : Nat) : List Nat := (List.range n).filter s.testBit

/-- The bits of `s` without those of `t`. -/
def Impl.without (s t : Nat) : Nat := s ^^^ (s &&& t)

/-- The nodes next to a node of the set `s`. -/
def Impl.nextTo (nb : Array Nat) (n s : Nat) : Nat :=
  (members n s).foldl (fun t v => t ||| nb.getD v 0) 0

/-- A sine or a cosine of the angle `x`, by its series, in units of `2 ^ -48`: the terms from `term`
on, whose number is `k`. -/
def Impl.series (x : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, sum => sum
  | fuel + 1, k, term, sum =>
    let t := -(term * x / 2 ^ 48 * x / 2 ^ 48) / ((k + 1) * (k + 2) : Nat)
    series x fuel (k + 2) t (sum + t)

/-- The point of the unit circle at the turn `t` from the top, clockwise, for `t` from 0 to 1,
rounded to multiples of `2 ^ -20`. -/
def Impl.circlePoint (t : Rat) : Rat × Rat :=
  let tau : Rat := 7074237752028440 / 1125899906842624
  let x : Int := (t * tau * 2 ^ 48).floor
  let round (y : Int) : Rat := ((y + 2 ^ 27) / 2 ^ 28 : Int) / (2 ^ 20 : Nat)
  (round (series x 24 1 x x), round (series x 24 0 (2 ^ 48) (2 ^ 48)))

/-- The corners of a regular polygon with `k` corners on the unit circle, clockwise, rounded to
multiples of `2 ^ -20`. The first is at the top, or half a step after it when `half` holds. -/
def polygonPlaces (k : Nat) (half : Bool := false) : List (Rat × Rat) :=
  (List.range k).map fun i =>
    Impl.circlePoint (((2 * i + (if half then 1 else 0) : Nat) : Rat) / (2 * k : Nat))

end PILean.Graph
