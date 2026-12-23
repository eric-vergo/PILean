/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Lawful
import PILean.Picture.Build

/-!
# Plane geometry as elements of a picture

The words of plane geometry that the builders of the picture core do not have, for a picture over
any field of numbers `K`: a line and a ray cut at a box, the regions of two disks, a tick across a
line, and a text beside a segment. Each gives an `Elem K`, so every modifier applies to it and it
stands in one picture with the elements of every other kind.

```
[ lineIn ((0, 0), (4, 3)) (1, 0) (2, 1) |>.accent 1 |>.named "l",
  tickAt (2, 1) (1, 0) (2, 1),
  labelBeside "$\\ell$" (1, 0) (2, 1) ]
```

The functions of the same names in `PILean.Plane.Exact` give items of a plane figure
(`Plane.Figure`), whose points become floating-point numbers. The elements here keep the numbers of
the field, and the kernel decides a statement about their places.

An element that has nothing to draw (a line that does not pass through its box, a lens of two disks
that are apart) is the problem `misused`, with the reason in words. No element is dropped.

## The cut at a box

`Geo.clipParams?` cuts the line `a + t (b - a)` at a box by the method of Liang and Barsky: each
side of the box is an inequality `e t ≤ q`, which bounds `t` on one side, or decides that the line
misses the box when `e` is zero. The start of a ray is one more inequality. The ends that
`Geo.clipLine?` and `Geo.clipRay?` give are in the field: no square root is needed.

## Main definitions

* `Geo.inBox`, `Geo.clipParams?`, `Geo.clipLine?`, `Geo.clipRay?`: the cut at a box.
* `lineIn`, `rayIn`: a line and a ray, cut at a box.
* `lens`, `diskUnion`, `diskDifference`: the regions of two disks, given by centers and radii.
* `tickAt`: a tick across a line at a point.
* `labelBeside`: a text on the left of a segment, at its middle.

## Main results

* `Geo.clipLine?_collinear`, `Geo.clipRay?_collinear`: in every lawful field, the ends of the cut
  are on the line.
* `Geo.clipParams?_iff`: over the rationals, the parameters between the two ends are exactly those
  of the points of the line (or of the ray) in the box. So the ends are in the box
  (`Geo.clipLine?_inBox`, `Geo.clipRay?_inBox`), and nothing of the line in the box is lost.
* `Geo.clipParams?_eq_none`: over the rationals, without a cut the line has at most one point in the
  box.
* `Geo.leftSide_clear`: over the rationals, a box of any size that `labelBeside` puts beside a
  segment has each of its points on the left of the line of the segment, at the distance `gap` or
  farther.
* `Geo.disksApart_sound`, `Geo.diskWithin_sound`: over the rationals, a lens or a difference that is
  refused as empty has no point inside.
-/

namespace PILean.Picture

open Vec

namespace Geo

variable {K : Type} [Scalar K]

/-! ### The cut of a line at a box -/

/-- True if the point `p` is in the closed box with the lower left corner `box.1` and the upper
right corner `box.2`. -/
def inBox (box : (K × K) × (K × K)) (p : K × K) : Bool :=
  !klt p.1 box.1.1 && !klt box.2.1 p.1 && !klt p.2 box.1.2 && !klt box.2.2 p.2

/-- The bounds of the numbers `t` between `lo` and `hi` (`none` for no bound) that have `e t ≤ q`
for each pair `(e, q)` of the list. `none` when a pair has no such `t` at all (`e` is zero and `q`
is negative). A lower bound can be above the upper bound: then no number has all the
inequalities. -/
def clipBounds? : List (K × K) → Option K → Option K → Option (Option K × Option K)
  | [], lo, hi => some (lo, hi)
  | (e, q) :: rest, lo, hi =>
    if Scalar.isZero e then if Scalar.pos (-q) then none else clipBounds? rest lo hi
    else
      let t := q / e
      if Scalar.pos e then
        clipBounds? rest lo (some (match hi with | some s => if klt s t then s else t | none => t))
      else
        clipBounds? rest (some (match lo with | some s => if klt t s then s else t | none => t)) hi

/-- The inequalities `e t ≤ q` that the point `a + t (b - a)` is in the box: its left, right,
lower and upper side. -/
def boxSides (box : (K × K) × (K × K)) (a b : K × K) : List (K × K) :=
  let d := vsub b a
  [(-d.1, a.1 - box.1.1), (d.1, box.2.1 - a.1), (-d.2, a.2 - box.1.2), (d.2, box.2.2 - a.2)]

/-- The parameters `s < t` of the ends of the part in the box `box` of the line `a + t (b - a)`, or
of the ray from `a` through `b` when `ray`. `none` when that part has no length: the line misses
the box or only touches a corner of it, or `a` and `b` are one point. -/
def clipParams? (box : (K × K) × (K × K)) (a b : K × K) (ray : Bool := false) :
    Option (K × K) :=
  let sides := boxSides box a b
  match clipBounds? (if ray then (-one, zero) :: sides else sides) none none with
  | some (some s, some t) => if klt s t then some (s, t) else none
  | _ => none

/-- The ends of the part in the box `box` of the line through `a` and `b`, in the direction from
`a` to `b`; `none` when that part has no length (`clipParams?`). -/
def clipLine? (box : (K × K) × (K × K)) (a b : K × K) : Option ((K × K) × (K × K)) :=
  (clipParams? box a b).map fun (s, t) => (between a b s, between a b t)

/-- The ends of the part in the box `box` of the ray from `a` through `b`, in the direction of the
ray; `none` when that part has no length (`clipParams?`). -/
def clipRay? (box : (K × K) × (K × K)) (a b : K × K) : Option ((K × K) × (K × K)) :=
  (clipParams? box a b true).map fun (s, t) => (between a b s, between a b t)

/-! ### The side of a line -/

/-- The side of the page to which the left of the direction `v` points: of the two sides of a
slanted direction, the corner between them. For a box attached by the corner or the side
opposite to it (`Side.anchors`), the attached point is the nearest one to the line. -/
def leftSide (v : K × K) : Side :=
  if Scalar.pos v.1 then
    if Scalar.pos v.2 then .aboveLeft else if Scalar.isZero v.2 then .above else .aboveRight
  else if Scalar.isZero v.1 then
    if Scalar.pos v.2 then .left else if Scalar.isZero v.2 then .center else .right
  else if Scalar.pos v.2 then .belowLeft else if Scalar.isZero v.2 then .below else .belowRight

/-! ### Disks -/

/-- True if the disks about `c₁` and `c₂` with the radii `r₁` and `r₂` have no inner point in
common: `|c₁ c₂| ≥ r₁ + r₂`. The radii are positive. -/
def disksApart (c₁ c₂ : K × K) (r₁ r₂ : K) : Bool :=
  !klt (radiusSq c₁ c₂) ((r₁ + r₂) * (r₁ + r₂))

/-- True if the disk about `c₁` with the radius `r₁` is in the disk about `c₂` with the radius
`r₂`: `r₁ ≤ r₂` and `|c₁ c₂| ≤ r₂ - r₁`. The radii are positive. -/
def diskWithin (c₁ c₂ : K × K) (r₁ r₂ : K) : Bool :=
  !klt r₂ r₁ && !klt ((r₂ - r₁) * (r₂ - r₁)) (radiusSq c₁ c₂)

/-! ### What the cut gives -/

section Lawful

variable [LawfulScalar K]

/-- In every lawful field, the two ends of the cut of a line at a box are on the line. -/
theorem clipLine?_collinear {box : (K × K) × (K × K)} {a b p q : K × K}
    (h : clipLine? box a b = some (p, q)) : collinear a b p = true ∧ collinear a b q = true := by
  simp only [clipLine?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨u, -, rfl, rfl⟩ := h
  exact ⟨between_collinear a b u.1, between_collinear a b u.2⟩

/-- In every lawful field, the two ends of the cut of a ray at a box are on its line. -/
theorem clipRay?_collinear {box : (K × K) × (K × K)} {a b p q : K × K}
    (h : clipRay? box a b = some (p, q)) : collinear a b p = true ∧ collinear a b q = true := by
  simp only [clipRay?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨u, -, rfl, rfl⟩ := h
  exact ⟨between_collinear a b u.1, between_collinear a b u.2⟩

end Lawful

/-! The statements about the order are over the rationals: `LawfulScalar` has no law of the sign. -/

private theorem isZero_rat (x : Rat) : Scalar.isZero x = true ↔ x = 0 := by
  show (x == 0) = true ↔ x = 0
  simp

private theorem pos_rat (x : Rat) : Scalar.pos x = true ↔ 0 < x := by
  show decide (0 < x) = true ↔ 0 < x
  simp

private theorem klt_rat (x y : Rat) : klt x y = true ↔ x < y := by
  rw [klt, pos_rat]; grind

/-- A number is between two bounds, of which each can be absent. -/
private def Within (lo hi : Option Rat) (t : Rat) : Prop :=
  (∀ s, lo = some s → s ≤ t) ∧ ∀ s, hi = some s → t ≤ s

private theorem mul_le_iff_pos {e q t : Rat} (h : 0 < e) : e * t ≤ q ↔ t ≤ q / e := by
  have h1 := Rat.div_lt_iff' (a := q) (b := e) (c := t) h
  grind

private theorem mul_le_iff_neg {e q t : Rat} (h : e < 0) : e * t ≤ q ↔ q / e ≤ t := by
  have h1 := Rat.lt_div_iff' (a := t) (b := -q) (c := -e) (by grind)
  have h2 : -q / -e = q / e := by grind
  grind

private theorem clipBounds?_iff : ∀ (cs : List (Rat × Rat)) (lo hi : Option Rat) (t : Rat),
    (Within lo hi t ∧ ∀ c ∈ cs, c.1 * t ≤ c.2) ↔
      ∃ lo' hi', clipBounds? cs lo hi = some (lo', hi') ∧ Within lo' hi' t
  | [], lo, hi, t => by
    constructor
    · exact fun h => ⟨lo, hi, rfl, h.1⟩
    · rintro ⟨_, _, h, w⟩
      cases h
      exact ⟨w, by simp⟩
  | (e, q) :: rest, lo, hi, t => by
    simp only [List.mem_cons, forall_eq_or_imp, clipBounds?]
    by_cases hz : e = 0
    · subst hz
      rw [ite_eq_left ((isZero_rat 0).2 rfl)]
      by_cases hq : 0 < -q
      · rw [ite_eq_left ((pos_rat _).2 hq)]
        simp only [reduceCtorEq, false_and, exists_false, iff_false]
        rintro ⟨-, h, -⟩
        grind
      · rw [ite_eq_right (mt (pos_rat _).1 hq), ← clipBounds?_iff rest lo hi t]
        exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨by grind, h⟩⟩
    · rw [ite_eq_right (mt (isZero_rat e).1 hz)]
      by_cases hp : 0 < e
      · rw [ite_eq_left ((pos_rat e).2 hp), ← clipBounds?_iff rest, mul_le_iff_pos hp]
        cases hi with
        | none => simp [Within]; grind
        | some s =>
          have := klt_rat s (q / e)
          simp only [Within, Option.some.injEq, forall_eq']
          split <;> grind
      · rw [ite_eq_right (mt (pos_rat e).1 hp), ← clipBounds?_iff rest, mul_le_iff_neg (by grind)]
        cases lo with
        | none => simp [Within]; grind
        | some s =>
          have := klt_rat (q / e) s
          simp only [Within, Option.some.injEq, forall_eq']
          split <;> grind

private theorem inBox_rat (box : (Rat × Rat) × (Rat × Rat)) (p : Rat × Rat) :
    inBox box p = true ↔ box.1.1 ≤ p.1 ∧ p.1 ≤ box.2.1 ∧ box.1.2 ≤ p.2 ∧ p.2 ≤ box.2.2 := by
  simp only [inBox, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, klt_rat]
  grind

/-- The inequalities of the cut hold for `t` exactly when the point of the line at `t` is in the
box, and on the ray when `ray`. -/
private theorem sides_iff (box : (Rat × Rat) × (Rat × Rat)) (a b : Rat × Rat) (ray : Bool)
    (t : Rat) :
    (∀ c ∈ (if ray then (-one, zero) :: boxSides box a b else boxSides box a b),
      c.1 * t ≤ c.2) ↔ inBox box (between a b t) = true ∧ (ray = true → 0 ≤ t) := by
  have h1 : (one : Rat) = 1 := rfl
  have h0 : (zero : Rat) = 0 := rfl
  rw [inBox_rat]
  cases ray <;> simp [boxSides, between, vsub, h1, h0] <;> grind

private theorem clipParams?_bounds {box : (Rat × Rat) × (Rat × Rat)} {a b : Rat × Rat}
    {ray : Bool} (t : Rat) :
    (inBox box (between a b t) = true ∧ (ray = true → 0 ≤ t)) ↔
      ∃ lo hi, clipBounds? (if ray then (-one, zero) :: boxSides box a b else boxSides box a b)
        none none = some (lo, hi) ∧ Within lo hi t := by
  rw [← sides_iff, ← clipBounds?_iff]
  simp [Within]

/-- Over the rationals, the cut of a line at a box is exactly the part of the line in the box: the
parameters from `s` to `t` are those of the points of the line `a + u (b - a)` that are in the box,
and, for a ray, that are not before its start. -/
theorem clipParams?_iff {box : (Rat × Rat) × (Rat × Rat)} {a b : Rat × Rat} {ray : Bool}
    {s t : Rat} (h : clipParams? box a b ray = some (s, t)) (u : Rat) :
    (s ≤ u ∧ u ≤ t) ↔ (inBox box (between a b u) = true ∧ (ray = true → 0 ≤ u)) := by
  rw [clipParams?_bounds]
  simp only [clipParams?] at h
  split at h
  · next s' t' e =>
    split at h
    · cases h
      rw [e]
      constructor
      · exact fun h => ⟨_, _, rfl, fun _ h' => by cases h'; exact h.1,
          fun _ h' => by cases h'; exact h.2⟩
      · rintro ⟨_, _, h, w⟩
        cases h
        exact ⟨w.1 _ rfl, w.2 _ rfl⟩
    · cases h
  · cases h

/-- Over the rationals, the ends of a cut are different: the cut has a length. -/
theorem clipParams?_lt {box : (Rat × Rat) × (Rat × Rat)} {a b : Rat × Rat} {ray : Bool}
    {s t : Rat} (h : clipParams? box a b ray = some (s, t)) : s < t := by
  simp only [clipParams?] at h
  split at h
  · split at h
    · next hlt => cases h; exact (klt_rat _ _).1 hlt
    · cases h
  · cases h

/-- A coordinate that changes along a line leaves each interval, on both sides of `u`. -/
private theorem exists_outside {x₀ x₁ a d u : Rat} (hd : d ≠ 0)
    (h : x₀ ≤ a + u * d ∧ a + u * d ≤ x₁) (up : Bool) :
    ∃ t, (if up then u ≤ t else t ≤ u) ∧ ¬ (x₀ ≤ a + t * d ∧ a + t * d ≤ x₁) := by
  -- a step of the length `x₁ - x₀ + 1` in the coordinate, up or down
  have step (k : Rat) : a + (u + k / d) * d = a + u * d + k := by grind
  have sign (k : Rat) (hk : 0 < k) : 0 ≤ k / d ∨ 0 ≤ -k / d := by
    by_cases hp : 0 < d
    · left; have := Rat.lt_div_iff (a := 0) (b := k) (c := d) hp; grind
    · right; have := Rat.lt_div_iff (a := 0) (b := k) (c := -d) (by grind); grind
  have hk : 0 < x₁ - x₀ + 1 := by grind
  have s1 := step (x₁ - x₀ + 1)
  have s2 := step (-(x₁ - x₀ + 1))
  have neg : -(x₁ - x₀ + 1) / d = -((x₁ - x₀ + 1) / d) := by grind
  rcases sign _ hk with hs | hs <;> cases up
  · exact ⟨u + -(x₁ - x₀ + 1) / d, by grind, by grind⟩
  · exact ⟨u + (x₁ - x₀ + 1) / d, by grind, by grind⟩
  · exact ⟨u + (x₁ - x₀ + 1) / d, by grind, by grind⟩
  · exact ⟨u + -(x₁ - x₀ + 1) / d, by grind, by grind⟩

/-- Over the rationals, when `a` and `b` are different points and there is no cut, the line (or the
ray) has at most one point in the box. -/
theorem clipParams?_eq_none {box : (Rat × Rat) × (Rat × Rat)} {a b : Rat × Rat} {ray : Bool}
    (hab : a ≠ b) (h : clipParams? box a b ray = none) {u v : Rat}
    (hu : inBox box (between a b u) = true ∧ (ray = true → 0 ≤ u))
    (hv : inBox box (between a b v) = true ∧ (ray = true → 0 ≤ v)) : u = v := by
  have hd : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
    by_cases h1 : b.1 - a.1 = 0
    · exact .inr fun h2 => hab (Prod.ext (by grind) (by grind))
    · exact .inl h1
  obtain ⟨lo, hi, e, wu⟩ := (clipParams?_bounds u).1 hu
  obtain ⟨lo', hi', e', wv⟩ := (clipParams?_bounds v).1 hv
  rw [e] at e'
  cases e'
  simp only [clipParams?, e] at h
  have hu1 := (inBox_rat _ _).1 hu.1
  have leaves (up : Bool) (all : ∀ t, (if up then u ≤ t else t ≤ u) → Within lo hi t) : False := by
    have inside t ht := (inBox_rat _ _).1 ((clipParams?_bounds t).2 ⟨lo, hi, e, all t ht⟩).1
    simp only [between] at hu1 inside
    rcases hd with hd | hd
    · obtain ⟨t, ht, hn⟩ := exists_outside hd ⟨hu1.1, hu1.2.1⟩ up
      exact hn ⟨(inside t ht).1, (inside t ht).2.1⟩
    · obtain ⟨t, ht, hn⟩ := exists_outside hd hu1.2.2 up
      exact hn (inside t ht).2.2
  match lo, hi with
  | none, _ =>
    exact (leaves false fun t ht => ⟨by simp, fun s hs => by have := wu.2 s hs; grind⟩).elim
  | some s, none =>
    exact (leaves true fun t ht => ⟨fun s hs => by have := wu.1 s hs; grind, by simp⟩).elim
  | some s, some t =>
    have h1 : ¬ s < t := fun hlt => by simp [(klt_rat s t).2 hlt] at h
    have := wu.1 s rfl; have := wu.2 t rfl; have := wv.1 s rfl; have := wv.2 t rfl
    grind

/-- Over the rationals, the two ends of the cut of a line at a box are in the box. -/
theorem clipLine?_inBox {box : (Rat × Rat) × (Rat × Rat)} {a b p q : Rat × Rat}
    (h : clipLine? box a b = some (p, q)) : inBox box p = true ∧ inBox box q = true := by
  simp only [clipLine?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨u, hu, rfl, rfl⟩ := h
  have hlt := clipParams?_lt hu
  exact ⟨((clipParams?_iff hu u.1).1 (by grind)).1, ((clipParams?_iff hu u.2).1 (by grind)).1⟩

/-- Over the rationals, the two ends of the cut of a ray at a box are in the box. -/
theorem clipRay?_inBox {box : (Rat × Rat) × (Rat × Rat)} {a b p q : Rat × Rat}
    (h : clipRay? box a b = some (p, q)) : inBox box p = true ∧ inBox box q = true := by
  simp only [clipRay?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨u, hu, rfl, rfl⟩ := h
  have hlt := clipParams?_lt hu
  exact ⟨((clipParams?_iff hu u.1).1 (by grind)).1, ((clipParams?_iff hu u.2).1 (by grind)).1⟩

private theorem clear_aux {p q gap X Y : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hg : 0 ≤ gap)
    (hY : p = 0 ∨ gap ≤ Y) (hX : q = 0 ∨ gap ≤ X) :
    0 ≤ p * Y + q * X ∧ gap * gap * (p * p + q * q) ≤ (p * Y + q * X) * (p * Y + q * X) := by
  have h1 : p * gap ≤ p * Y := by
    rcases hY with rfl | h
    · grind
    · exact Rat.mul_le_mul_of_nonneg_left h hp
  have h2 : q * gap ≤ q * X := by
    rcases hX with rfl | h
    · grind
    · exact Rat.mul_le_mul_of_nonneg_left h hq
  have pg := Rat.mul_nonneg hp hg
  have qg := Rat.mul_nonneg hq hg
  have hm : 0 ≤ p * gap + q * gap := by grind
  have hc : p * gap + q * gap ≤ p * Y + q * X := by grind
  have s1 := Rat.mul_le_mul_of_nonneg_left hc hm
  have s2 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_trans hm hc)
  have s3 := Rat.mul_nonneg pg qg
  exact ⟨by grind, by grind⟩

/-- Over the rationals, a box beside a line is clear of it. Take a direction `v` that is not zero, a
box with the half width `w` and the half height `h`, attached by the point opposite to
`leftSide v`, and move it by `gap` along the axes to that side. Then every point `(x, y)` of the
box, measured from the point of the line where it is attached, is on the left of `v`, and its
distance from the line is at least `gap`: the cross product of `v` and `(x, y)` is not negative, and
its square is at least `gap ^ 2 * |v| ^ 2`. -/
theorem leftSide_clear {v : Rat × Rat} (hv : v ≠ (0, 0)) {gap w h x y : Rat} (hg : 0 ≤ gap)
    (hx : (leftSide v).dir.1 * (gap + w) - w ≤ x ∧ x ≤ (leftSide v).dir.1 * (gap + w) + w)
    (hy : (leftSide v).dir.2 * (gap + h) - h ≤ y ∧ y ≤ (leftSide v).dir.2 * (gap + h) + h) :
    0 ≤ vcross v (x, y) ∧ gap * gap * vnormSq v ≤ vcross v (x, y) * vcross v (x, y) := by
  obtain ⟨p, q⟩ := v
  have key := @clear_aux
  simp only [vcross, vnormSq, vdot]
  by_cases hp : 0 < p
  · by_cases hq : 0 < q
    · have e : leftSide (p, q) = .aboveLeft := by simp [leftSide, pos_rat, hp, hq]
      simp only [e, Side.dir] at hx hy
      have := key (p := p) (q := q) (X := -x) (Y := y) (by grind) (by grind) hg (by grind)
        (by grind)
      grind
    · by_cases hq0 : q = 0
      · have e : leftSide (p, q) = .above := by simp [leftSide, pos_rat, isZero_rat, hp, hq0]
        simp only [e, Side.dir] at hx hy
        have := key (p := p) (q := q) (X := -x) (Y := y) (by grind) (by grind) hg (by grind)
          (by grind)
        grind
      · have e : leftSide (p, q) = .aboveRight := by
          simp [leftSide, pos_rat, isZero_rat, hp, hq, hq0]
        simp only [e, Side.dir] at hx hy
        have := key (p := p) (q := -q) (X := x) (Y := y) (by grind) (by grind) hg (by grind)
          (by grind)
        grind
  · by_cases hp0 : p = 0
    · by_cases hq : 0 < q
      · have e : leftSide (p, q) = .left := by simp [leftSide, pos_rat, isZero_rat, hp0, hq]
        simp only [e, Side.dir] at hx hy
        have := key (p := p) (q := q) (X := -x) (Y := y) (by grind) (by grind) hg (by grind)
          (by grind)
        grind
      · have hq0 : q ≠ 0 := by grind
        have e : leftSide (p, q) = .right := by simp [leftSide, pos_rat, isZero_rat, hp0, hq, hq0]
        simp only [e, Side.dir] at hx hy
        have := key (p := p) (q := -q) (X := x) (Y := y) (by grind) (by grind) hg (by grind)
          (by grind)
        grind
    · by_cases hq : 0 < q
      · have e : leftSide (p, q) = .belowLeft := by
          simp [leftSide, pos_rat, isZero_rat, hp, hp0, hq]
        simp only [e, Side.dir] at hx hy
        have := key (p := -p) (q := q) (X := -x) (Y := -y) (by grind) (by grind) hg (by grind)
          (by grind)
        grind
      · by_cases hq0 : q = 0
        · have e : leftSide (p, q) = .below := by simp [leftSide, pos_rat, isZero_rat, hp, hp0, hq0]
          simp only [e, Side.dir] at hx hy
          have := key (p := -p) (q := q) (X := -x) (Y := -y) (by grind) (by grind) hg (by grind)
            (by grind)
          grind
        · have e : leftSide (p, q) = .belowRight := by
            simp [leftSide, pos_rat, isZero_rat, hp, hp0, hq, hq0]
          simp only [e, Side.dir] at hx hy
          have := key (p := -p) (q := -q) (X := x) (Y := -y) (by grind) (by grind) hg (by grind)
            (by grind)
          grind

private theorem mul_self_nonneg_rat (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

/-- Over the rationals, `disksApart` is right: no point is inside both disks. -/
theorem disksApart_sound {c₁ c₂ : Rat × Rat} {r₁ r₂ : Rat} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h : disksApart c₁ c₂ r₁ r₂ = true) (p : Rat × Rat) :
    ¬ (radiusSq c₁ p < r₁ * r₁ ∧ radiusSq c₂ p < r₂ * r₂) := by
  rintro ⟨a, b⟩
  simp only [disksApart, Bool.not_eq_true', ← Bool.not_eq_true, klt_rat] at h
  have ha := Rat.mul_lt_mul_of_pos_left a h₂
  have hb := Rat.mul_lt_mul_of_pos_left b h₁
  have hs : 0 < r₁ + r₂ := by grind
  have hsum : r₂ * radiusSq c₁ p + r₁ * radiusSq c₂ p < r₂ * (r₁ * r₁) + r₁ * (r₂ * r₂) := by
    grind
  have hab := Rat.mul_lt_mul_of_pos_left hsum hs
  have hd := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.1 h) (Rat.le_of_lt (Rat.mul_pos h₁ h₂))
  have sx := mul_self_nonneg_rat (r₂ * (p.1 - c₁.1) + r₁ * (p.1 - c₂.1))
  have sy := mul_self_nonneg_rat (r₂ * (p.2 - c₁.2) + r₁ * (p.2 - c₂.2))
  simp only [radiusSq, vsub, vnormSq, vdot] at *
  grind

/-- Over the rationals, `diskWithin` is right: each point of the first disk is in the second one. -/
theorem diskWithin_sound {c₁ c₂ : Rat × Rat} {r₁ r₂ : Rat} (h₁ : 0 < r₁)
    (h : diskWithin c₁ c₂ r₁ r₂ = true) {p : Rat × Rat} (hp : radiusSq c₁ p ≤ r₁ * r₁) :
    radiusSq c₂ p ≤ r₂ * r₂ := by
  simp only [diskWithin, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, klt_rat] at h
  obtain ⟨hr, hd⟩ := h
  by_cases he : r₁ = r₂
  · subst he
    have x := mul_self_nonneg_rat (c₂.1 - c₁.1)
    have y := mul_self_nonneg_rat (c₂.2 - c₁.2)
    simp only [radiusSq, vsub, vnormSq, vdot] at *
    have hx : (c₂.1 - c₁.1) * (c₂.1 - c₁.1) = 0 := by grind
    have hy : (c₂.2 - c₁.2) * (c₂.2 - c₁.2) = 0 := by grind
    have hx' : c₂.1 = c₁.1 := by have := Rat.mul_eq_zero.1 hx; grind
    have hy' : c₂.2 = c₁.2 := by have := Rat.mul_eq_zero.1 hy; grind
    rw [hx', hy']; exact hp
  · have hs : 0 < r₂ - r₁ := by grind
    have h₂ : 0 ≤ r₂ := by grind
    have ha := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt hs)) h₂
    have hb := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.1 hd) (Rat.le_of_lt h₁)) h₂
    have sx := mul_self_nonneg_rat ((r₂ - r₁) * (p.1 - c₁.1) - r₁ * (c₁.1 - c₂.1))
    have sy := mul_self_nonneg_rat ((r₂ - r₁) * (p.2 - c₁.2) - r₁ * (c₁.2 - c₂.2))
    have key : (r₁ * (r₂ - r₁)) * radiusSq c₂ p ≤ (r₁ * (r₂ - r₁)) * (r₂ * r₂) := by
      simp only [radiusSq, vsub, vnormSq, vdot] at *
      grind
    exact Rat.le_of_mul_le_mul_left key (Rat.mul_pos h₁ hs)

end Geo

/-! ### Lines and rays -/

section Builders

variable {K : Type} [Scalar K]

/-- The segment between the ends of a cut, or, without a cut, the segment from `a` to `b` marked
`misused` for the reason `why`. -/
def Impl.cutElem (why : String) (a b : K × K) : Option ((K × K) × (K × K)) → Elem K
  | some (p, q) => segment (.pt p) (.pt q)
  | none => .leaf (.misused why (.path "" (.segment (.pt a) (.pt b))))

/-- The line through `a` and `b`, cut at the box with the lower left corner `box.1` and the upper
right corner `box.2` (`Geo.clipLine?`): a segment in the direction from `a` to `b`, whose ends are
in the field. A line that does not pass through the box is the problem `misused`. -/
def lineIn (box : (K × K) × (K × K)) (a b : K × K) : Elem K :=
  Impl.cutElem (Leaf.fault "the line does not pass through its box") a b (Geo.clipLine? box a b)

/-- The ray from `a` through `b`, cut at the box with the lower left corner `box.1` and the upper
right corner `box.2` (`Geo.clipRay?`): a segment in the direction of the ray, whose ends are in the
field. A ray that does not pass through the box is the problem `misused`. -/
def rayIn (box : (K × K) × (K × K)) (a b : K × K) : Elem K :=
  Impl.cutElem (Leaf.fault "the ray does not pass through its box") a b (Geo.clipRay? box a b)

/-! ### The regions of two disks -/

/-- The region `op` of the disk about `c₁` with the radius `r₁` and the disk about `c₂` with the
radius `r₂`, its outline in the ink `i` and its inside in the tint of `i`. A radius that is not
positive, and a region without a point inside (`empty`), are the problem `misused`. -/
def Impl.disksElem (op : BoolOp) (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink) (empty : Bool) : Elem K :=
  let l : Leaf K := .path "" (.op op (.disk (.pt c₁) r₁) (.disk (.pt c₂) r₂))
    { stroke := some i, fill := some (.flat i) }
  .leaf (if !Scalar.pos r₁ || !Scalar.pos r₂ then .misused (Leaf.fault "a radius is not positive") l
    else if empty then .misused (Leaf.fault "the region of the disks is empty") l else l)

/-- The intersection of the disk about `c₁` with the radius `r₁` and the disk about `c₂` with the
radius `r₂`: a lens when the circles cross. Its outline is in the ink `i`, and its inside in the
tint of `i`. The mark states the two disks and the operation.

Two disks that are apart, or only touch, are the problem `misused`. For two circles through given
points, the path is `Path.circle c₁ p₁ ∩ Path.circle c₂ p₂`. Like every filled mark that is not a
polygon, a lens can be the figure of a trusted standing only before the marks that it can cover:
put it first, or on the layer `background`. -/
def lens (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink := .ink) : Elem K :=
  Impl.disksElem .inter c₁ c₂ r₁ r₂ i (Geo.disksApart c₁ c₂ r₁ r₂)

/-- The union of the disk about `c₁` with the radius `r₁` and the disk about `c₂` with the radius
`r₂`, drawn as `lens`. -/
def diskUnion (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink := .ink) : Elem K :=
  Impl.disksElem .union c₁ c₂ r₁ r₂ i false

/-- The disk about `c₁` with the radius `r₁` without the disk about `c₂` with the radius `r₂`,
drawn as `lens`. A first disk that is in the second one is the problem `misused`. -/
def diskDifference (c₁ c₂ : K × K) (r₁ r₂ : K) (i : Ink := .ink) : Elem K :=
  Impl.disksElem .diff c₁ c₂ r₁ r₂ i (Geo.diskWithin c₁ c₂ r₁ r₂)

/-! ### Ticks and labels -/

/-- The part of the way from `a` to `b` that the line under a tick has. -/
def Impl.tickBase : Rat := 1 / 1000

/-- A tick at the point `p` across the direction from `a` to `b`, `length` points long whatever the
scale of the picture. The point `p` can be on the segment from `a` to `b`, or on a curve whose
direction there is from `a` to `b`.

The mark is a path that starts at `p` and goes a thousandth of the way from `a` to `b`, with a
stroke across it at its start (`Marking.tick`). So its first location is `p`, and the renderer
takes the direction of the stroke from exact points: the tick turns with its scope. The path itself
lies on the line that it marks, and is shorter than the line is wide. A direction between equal
points is the problem `misused`. -/
def tickAt (p a b : K × K) (length : Rat := 7) : Elem K :=
  let q := vadd p (vsmul (Scalar.ofRat Impl.tickBase) (vsub b a))
  let l : Leaf K := .path "" (.segment (.pt p) (.pt q))
    { decoration := some { kind := .markings [(0, .tick length)] } }
  .leaf (if veq a b then .misused (Leaf.fault "the two points of its line are one point") l else l)

/-- The text `s` beside the segment from `a` to `b`, at its middle, on the left of the direction
from `a` to `b`: `labelBeside s b a` is on the other side. The segment is not drawn.

The text is a node. The corner of its box that is nearest to the line (the middle of a side, for a
horizontal or a vertical segment) is `gap` points from the middle of the segment in each direction
of the page that leads away from the line. The box is then clear of the line by `gap` points at the
least, whatever its size (`Geo.leftSide_clear`). The side is chosen for the direction from `a` to
`b` as it is given, so in a scope that turns, label the segment itself (`Elem.label`). Do the same
in a picture with a view that needs a trusted standing: the kernel does not know the size of the
text, so it does not decide that the center of the node is in the view (`Hide.view`). A segment
between equal points is the problem `misused`. -/
def labelBeside (s : String) (a b : K × K) (gap : Rat := 4) : Elem K :=
  let side := Geo.leftSide (vsub b a)
  let l : Leaf K := .node ""
    (.nudge (.pt (Geo.midpoint a b)) (gap * side.dir.1, gap * side.dir.2)) s side.anchors.2
  .leaf (if veq a b then .misused (Leaf.fault "the two points of its line are one point") l else l)

/-- The line of a cut that exists is the segment between its ends. -/
theorem lineIn_eq {box : (K × K) × (K × K)} {a b p q : K × K}
    (h : Geo.clipLine? box a b = some (p, q)) : lineIn box a b = segment (.pt p) (.pt q) := by
  rw [lineIn, h]; rfl

/-- The ray of a cut that exists is the segment between its ends. -/
theorem rayIn_eq {box : (K × K) × (K × K)} {a b p q : K × K}
    (h : Geo.clipRay? box a b = some (p, q)) : rayIn box a b = segment (.pt p) (.pt q) := by
  rw [rayIn, h]; rfl

end Builders

end PILean.Picture
