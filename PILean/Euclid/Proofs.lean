/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Draw
import PILean.Euclid.Field

/-!
# What is proved of the constructions

The theorems hold in every lawful field of numbers of a picture (`LawfulScalar`, `LawfulOfRat`): in
`ℚ`, and in `ℚ(√d)` for each `d` that is not a square. They say that a construction has the property
that names it. A property is a test of `PILean.Euclid`, for example `Circ.contains`, so the same
words are used in a theorem and in a check of a picture (`decide +kernel`).

## Main results

* `perpBisector_equidistant`: a point of the perpendicular bisector is at equal distances from the
  two ends.
* `circumcircle_contains`: the circle through three points goes through them.
* `altitude_perpendicular`, `orthocenter_altitude`: the altitudes, and the orthocenter on them.
* `tangentAt_perpendicular`, `polar_contact`, `polar_contains_iff`: tangents and polars.
* `tangents_touches`, `outerTangents_touches`, `innerTangents_touches`: each tangent touches its
  circles.
* `radicalAxis_power`: a point of the radical axis has one power for the two circles.
* `invert_invert`, `invert_dot`: inversion undoes itself, and the product of the distances is the
  square of the radius.
* `Cline.invert_contains`: the image of a circle or a line has the images of its points.
* `orthogonalCircle_orthogonal`, `apollonius_contains`.
* `Conic.through_contains`: the conic through five points goes through them.
* `Conic.second?_contains`: a drawn point of a conic is on it.
* `Conic.leading_ne_of_joined`: a conic drawn between two of its points does not go to infinity
  between them.
* `Circ.at_contains`: a point of a circle at a parameter is on it.

The circles that touch the sides, the bisectors and the nine-point circle are in
`PILean.Euclid.TriangleProofs`.

## Implementation notes

A statement on the operations of `Scalar` is written as one on the field that `LawfulScalar` gives
(`scalar_laws`), and `grind` proves the identity in the field. The instances that take the
operations from `Scalar` are off in this module, so that `grind` sees one field.
-/

namespace PILean.Picture

open Vec Geo

attribute [-instance] Scalar.toAdd Scalar.toSub Scalar.toMul Scalar.toDiv Scalar.toNeg

variable {K : Type} [Scalar K] [L : LawfulScalar K]

/-- Unfolds the vectors and the tests of the goal and of the hypotheses to operations of
`Scalar`. -/
macro "geo_unfold" : tactic => `(tactic|
  simp only [Line.contains, Line.dir, Line.side, collinear, midpoint, vlerp, between, radiusSq,
    vnormSq, vdot, vcross, vsub, vadd, vsmul, vperp, keq, onCircle, Circ.contains, Circ.sq,
    zero, one] at *)

/-- A number for which the test for zero fails is not the zero of the field. -/
theorem ne_of_isZero {x : K} (h : Scalar.isZero x = false) : ¬ x = @Law.zero K L.field := by
  intro e; rw [← L.isZero_iff] at e; rw [e] at h; cases h

/-- A number that is not the zero of the field fails the test for zero. -/
theorem isZero_of_ne {x : K} (h : ¬ x = @Law.zero K L.field) : Scalar.isZero x = false := by
  cases e : Scalar.isZero x with
  | true => exact absurd ((L.isZero_iff x).mp e) h
  | false => rfl

/-- The inverse of a number that is not zero, as a new number with its equation. Then `grind` has a
polynomial goal. -/
theorem exists_inv {F : Type} [Lean.Grind.Field F] {x : F} (h : ¬ x = 0) :
    ∃ i, x⁻¹ = i ∧ x * i = 1 := ⟨x⁻¹, rfl, Lean.Grind.Field.mul_inv_cancel h⟩

/-- Twice a number that is not zero is not zero, in a field that holds a half. -/
theorem two_mul_ne {F : Type} [Lean.Grind.Field F] {s n : F} (hs : s + s = 1) (hn : ¬ n = 0) :
    ¬ (1 + 1) * n = 0 := by grind

/-- The difference of two equal numbers is zero. -/
theorem sub_eq_zero_of_eq {F : Type} [Lean.Grind.Field F] {x y : F} (h : x = y) : x - y = 0 := by
  grind

/-- `field_inv h`, for `h : ¬ d = 0`, replaces the divisions by `d` with products by a new number
`i` for which `d * i = 1`. -/
macro "field_inv " h:term : tactic => `(tactic|
  (obtain ⟨i, e, _⟩ := exists_inv $h
   simp only [Lean.Grind.Field.div_eq_mul_inv, e] at *
   clear e))

namespace Geo

/-! ### Lines and circles -/

/-- The tangent at a point is perpendicular to the radius. -/
theorem tangentAt_perpendicular (c : Circ K) (x : K × K) :
    (tangentAt c x).perpendicular ⟨c.center, x⟩ = true := by
  letI := L.field
  simp only [tangentAt, Line.perpendicular]
  geo_unfold; scalar_laws; grind

/-- The point `through` of a circle is on it. -/
theorem Circ.contains_through (c : Circ K) : c.contains c.through = true := by
  letI := L.field
  geo_unfold; scalar_laws; grind

/-- The altitude from `a` is perpendicular to the line through `b` and `c`. -/
theorem altitude_perpendicular (a b c : K × K) (h : Scalar.isZero (radiusSq b c) = false) :
    (altitude a b c).perpendicular ⟨b, c⟩ = true := by
  letI := L.field
  have h := ne_of_isZero h
  simp only [altitude]
  split
  · simp only [Geo.perpendicular, perpThrough, Line.perpendicular]
    geo_unfold; scalar_laws; grind
  · simp only [foot, Line.perpendicular]
    geo_unfold; scalar_laws; grind

/-- A point and its image under the inversion in a circle about `o` are on one ray, and the product
of their distances from `o` is the square of the radius: their dot product is that square. -/
theorem invert_dot (c : Circ K) (x : K × K)
    (hx : Scalar.isZero (radiusSq c.center x) = false) :
    collinear c.center x (invert c x) = true ∧
      vdot (vsub x c.center) (vsub (invert c x) c.center) = c.sq := by
  letI := L.field
  have hx := ne_of_isZero hx
  simp only [invert]
  geo_unfold; scalar_laws; constructor <;> grind

/-- Inversion in a circle undoes itself. -/
theorem invert_invert (c : Circ K) (x : K × K) (hc : c.ok = true)
    (hx : Scalar.isZero (radiusSq c.center x) = false) : invert c (invert c x) = x := by
  letI := L.field
  have hx := ne_of_isZero hx
  simp only [Circ.ok, Bool.not_eq_true'] at hc
  have hc := ne_of_isZero hc
  obtain ⟨o, t⟩ := c
  obtain ⟨x1, x2⟩ := x
  simp only [invert]
  geo_unfold; scalar_laws
  -- the vectors from the center
  have e1 : ∃ u, u = x1 - o.1 := ⟨_, rfl⟩
  have e2 : ∃ v, v = x2 - o.2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := e1
  obtain ⟨v, hv⟩ := e2
  rw [← hu, ← hv] at hx ⊢
  generalize ((t.1 - o.1) * (t.1 - o.1) + (t.2 - o.2) * (t.2 - o.2)) = q at *
  apply Prod.ext <;> simp only <;> grind

/-! ### Tangents and polars -/

/-- A point `p` where the polar of `x` meets the circle is a point of contact of a tangent from `x`:
the tangent at `p` goes through `x`. -/
theorem polar_contact (c : Circ K) (x p : K × K)
    (hx : Scalar.isZero (radiusSq c.center x) = false) (hp : c.contains p = true)
    (h : (polar c x).contains p = true) : (tangentAt c p).contains x = true := by
  letI := L.field
  have hx := ne_of_isZero hx
  have hx' : Scalar.isZero (vnormSq (vsub x c.center)) = false := isZero_of_ne (by
    geo_unfold; scalar_laws; grind)
  simp only [polar, hx', Bool.false_eq_true, ite_false, tangentAt] at *
  clear hx'
  geo_unfold; scalar_laws
  have hx : ¬ (x.1 - c.center.1) * (x.1 - c.center.1) + (x.2 - c.center.2) * (x.2 - c.center.2) =
      0 := by
    grind
  field_inv hx
  grind

/-- The tangent at a point `p` of the circle goes through `x` if and only if `p` is on the polar of
`x`: the points of contact of the tangents from `x` are the points of the circle on its polar. -/
theorem polar_contains_iff (c : Circ K) (x p : K × K)
    (hx : Scalar.isZero (radiusSq c.center x) = false) (hp : c.contains p = true) :
    (polar c x).contains p = true ↔ (tangentAt c p).contains x = true := by
  refine ⟨polar_contact c x p hx hp, fun h => ?_⟩
  letI := L.field
  have hx := ne_of_isZero hx
  have hx' : Scalar.isZero (vnormSq (vsub x c.center)) = false := isZero_of_ne (by
    geo_unfold; scalar_laws; grind)
  simp only [polar, hx', Bool.false_eq_true, ite_false, tangentAt] at *
  clear hx'
  geo_unfold; scalar_laws
  have hx : ¬ (x.1 - c.center.1) * (x.1 - c.center.1) + (x.2 - c.center.2) * (x.2 - c.center.2) =
      0 := by
    grind
  field_inv hx
  grind

/-- With the direction `(u, v)` of a line, a point of it at `(a, b)` from the center of a circle and
the center at `(x, y)` from the first point of the line: the distance of the line is the radius. -/
theorem Impl.touch {F : Type} [Lean.Grind.Field F] {u v a b x y q : F}
    (hz : u * (y + b) - v * (x + a) = 0) (h : u * a + v * b = 0) (hq : a * a + b * b = q) :
    (u * y - v * x) * (u * y - v * x) = q * (u * u + v * v) := by
  have : u * y - v * x = v * a - u * b := by grind
  rw [this]; grind

/-- A line touches a circle when it has a point of the circle at which it is perpendicular to the
radius. -/
theorem Line.touches_of_foot (l : Line K) (c : Circ K) (z : K × K) (hl : l.ok = true)
    (hz : l.contains z = true) (hc : c.contains z = true)
    (h : l.perpendicular ⟨c.center, z⟩ = true) : l.touches c = true := by
  letI := L.field
  simp only [Line.touches, hl, Bool.true_and, Line.perpendicular] at *
  clear hl
  geo_unfold; scalar_laws
  have := Impl.touch (u := l.q.1 - l.p.1) (v := l.q.2 - l.p.2) (a := z.1 - c.center.1)
    (b := z.2 - c.center.2) (x := c.center.1 - l.p.1) (y := c.center.2 - l.p.2) (by grind)
    (by grind) rfl
  rw [this]
  grind

/-! ### Conics -/

/-- The conic through five points goes through each of them. -/
theorem Conic.through_contains (p₁ p₂ p₃ p₄ p₅ : K × K) :
    ∀ p ∈ [p₁, p₂, p₃, p₄, p₅], (Conic.through p₁ p₂ p₃ p₄ p₅).contains p = true := by
  letI := L.field
  -- the value of a combination is the combination of the values
  have comb : ∀ (s t : K) (q r : Conic K) (p : K × K),
      (Conic.combine s q t r).eval p = Law.add (Law.mul s (q.eval p)) (Law.mul t (r.eval p)) := by
    intro s t q r p
    simp only [Conic.combine, Conic.eval]; scalar_laws; grind
  -- a pair of lines goes through the points of each of the two lines
  have first : ∀ (l m : Line K), (Conic.ofLines l m).eval l.p = Law.zero ∧
      (Conic.ofLines l m).eval l.q = Law.zero ∧ (Conic.ofLines l m).eval m.p = Law.zero ∧
      (Conic.ofLines l m).eval m.q = Law.zero := by
    intro l m
    simp only [Conic.ofLines, Conic.eval]; geo_unfold; scalar_laws
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [Conic.contains, L.isZero_iff, Conic.through, comb]
  have a := first ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  have b := first ⟨p₁, p₃⟩ ⟨p₂, p₄⟩
  simp only at a b
  generalize Conic.ofLines (K := K) ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ = q at *
  generalize Conic.ofLines (K := K) ⟨p₁, p₃⟩ ⟨p₂, p₄⟩ = r at *
  clear comb first
  scalar_laws
  rcases hp with h | h | h | h | h <;> subst h <;> grind

/-- The other point of a conic on a line through a point of it is on the conic. -/
theorem Conic.second?_contains (q : Conic K) (p u x : K × K) [LawfulOfRat K]
    (hp : q.contains p = true) (h : q.second? p u = some x) : q.contains x = true := by
  letI := L.field
  have h2 := ofRat_two K
  simp only [Conic.second?] at h
  split at h
  · cases h
  · next hk =>
    cases h
    simp only [Conic.contains, Conic.eval, Conic.gradient] at *
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat 2 : K) = two at *
    subst h2
    grind

variable [LawfulOfRat K]

/-! ### The circles of a triangle -/

/-- A point of the perpendicular bisector of `a` and `b` is at equal distances from `a` and `b`. -/
theorem perpBisector_equidistant (a b x : K × K) (h : (perpBisector a b).contains x = true) :
    radiusSq a x = radiusSq b x := by
  letI := L.field
  have h2 := ofRat_half K
  simp only [perpBisector] at h
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat (1 / 2) : K) = t at *
  grind

/-- A point of a circle at a parameter `t` is on the circle, when `1 + t²` is not zero. -/
theorem Circ.at_contains (c : Circ K) (t : K)
    (h : Scalar.isZero (vnormSq ((Scalar.ofRat 1, t) : K × K)) = false) :
    c.contains (c.at_ t) = true := by
  letI := L.field
  have h2 := ofRat_two K
  have h := ne_of_isZero h
  simp only [Circ.at_, rotateBy] at *
  geo_unfold; scalar_laws
  rw [show (1 : K) * 1 + t * t = 1 + t * t by grind] at h
  generalize (Scalar.ofRat 2 : K) = two at *
  subst h2
  field_inv h
  grind

/-- The circle through three points that are not on one line goes through them. -/
theorem circumcircle_contains (a b c : K × K) (hc : ¬ collinear a b c = true) :
    (circumcircle a b c).contains a = true ∧ (circumcircle a b c).contains b = true ∧
      (circumcircle a b c).contains c = true := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  rw [circumcircle, ite_eq_right hc]
  simp only [circumcenter]
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have hd : ¬ a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2) = 0 := by grind
  field_inv two_mul_ne h3 hd
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The orthocenter is on the altitude from each vertex: the line from `a` to it is perpendicular to
the line through `b` and `c`. -/
theorem orthocenter_altitude (a b c : K × K) (hc : ¬ collinear a b c = true) :
    vdot (vsub (orthocenter a b c) a) (vsub c b) = Scalar.ofRat 0 := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  simp only [orthocenter, circumcenter]
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have hd : ¬ a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2) = 0 := by grind
  field_inv two_mul_ne h3 hd
  grind

/-- A point of the radical axis has one power for the two circles. -/
theorem radicalAxis_power (c d : Circ K) (x : K × K) (ho : (radicalAxis c d).ok = true)
    (h : (radicalAxis c d).contains x = true) : c.power x = d.power x := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  unfold radicalAxis at h ho
  simp only at h ho
  split at h
  · next e =>
    simp only [e, ite_true, Line.ok, Bool.not_eq_true'] at ho
    have ho := ne_of_isZero ho
    geo_unfold; scalar_laws; grind
  · clear ho
    simp only [Circ.power]
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat 2 : K) = two at *
    generalize (Scalar.ofRat (1 / 2) : K) = s at *
    subst h2
    next hn =>
    field_inv two_mul_ne h3 hn
    grind

/-! ### Circles of a pencil and of a locus -/

/-- The circle through `x` and `y` orthogonal to `c` is orthogonal to `c` and goes through `y`. -/
theorem orthogonalCircle_orthogonal (c : Circ K) (x y : K × K)
    (h : (orthogonalCircle c x y).ok = true) :
    c.orthogonal (orthogonalCircle c x y) = true ∧ (orthogonalCircle c x y).contains y = true := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  unfold orthogonalCircle at h ⊢
  simp only at h ⊢
  split at h
  · simp only [Circ.ok, Bool.not_eq_true'] at h
    have h := ne_of_isZero h
    geo_unfold; scalar_laws; grind
  · next hd =>
    clear h
    rw [ite_eq_right hd]
    simp only [Circ.orthogonal]
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat 2 : K) = two at *
    generalize (Scalar.ofRat (1 / 2) : K) = s at *
    subst h2
    field_inv hd
    constructor <;> grind

/-- A point of the circle of Apollonius of `a` and `b` for `k`: the square of its distance from `a`
is `k²` times the square of its distance from `b`. -/
theorem apollonius_contains (a b x : K × K) (k : K) (hk : (apollonius a b k).ok = true)
    (h : (apollonius a b k).contains x = true) :
    radiusSq a x = radiusSq (vsmul k b) (vsmul k x) := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  unfold apollonius at h hk
  simp only at h hk
  split at h
  · next e =>
    simp only [e, ite_true, Circ.ok, Bool.not_eq_true'] at hk
    have hk := ne_of_isZero hk
    geo_unfold; scalar_laws; grind
  · next hd =>
    clear hk
    simp only [Bool.or_eq_true, not_or] at hd
    obtain ⟨d1, d2⟩ := hd
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat (1 / 2) : K) = s at *
    field_inv d1
    field_inv d2
    grind

/-! ### Tangents from a point and common tangents -/

/-- The point at the fraction `a` along the vector `v` between two centers, and at the fraction
`± h` across it, has the square distances `q₁` and `q₂` from the centers. -/
theorem Impl.circle_meet {F : Type} [Lean.Grind.Field F] {v1 v2 n i a h q1 q2 : F}
    (hn : v1 * v1 + v2 * v2 = n) (hi : n * i = 1) (ha : (1 + 1) * n * a = q1 - q2 + n)
    (hh : h * h = q1 * i - a * a) :
    (a * v1 - h * v2) * (a * v1 - h * v2) + (a * v2 + h * v1) * (a * v2 + h * v1) = q1 ∧
      (a * v1 - h * v2 - v1) * (a * v1 - h * v2 - v1) +
        (a * v2 + h * v1 - v2) * (a * v2 + h * v1 - v2) = q2 := by
  have h1 : (a * v1 - h * v2) * (a * v1 - h * v2) + (a * v2 + h * v1) * (a * v2 + h * v1) =
      (a * a + h * h) * (v1 * v1 + v2 * v2) := by grind
  have h2 : (a * v1 - h * v2 - v1) * (a * v1 - h * v2 - v1) +
      (a * v2 + h * v1 - v2) * (a * v2 + h * v1 - v2) =
      (a * a + h * h) * (v1 * v1 + v2 * v2) - (1 + 1) * (v1 * v1 + v2 * v2) * a +
        (v1 * v1 + v2 * v2) := by grind
  rw [h1, h2, hn, hh]
  constructor <;> grind

/-- The points that `circleCircle?` gives are on the two circles. -/
theorem circleCircle?_spec {o₁ o₂ : K × K} {q₁ q₂ : K} {ps : List (K × K)}
    (h : circleCircle? o₁ q₁ o₂ q₂ = some ps) :
    ∀ s ∈ ps, radiusSq o₁ s = q₁ ∧ radiusSq o₂ s = q₂ := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  -- the points are at a number `r` across, whose square is the one of the definition
  have key : ∀ (r : K) (s : K × K), let v := vsub o₂ o₁
      let a := Law.div (Law.add (Law.sub q₁ q₂) (vdot v v)) (Law.mul (Scalar.ofRat 2) (vdot v v))
      ¬ vdot v v = Law.zero →
      Law.mul r r = Law.sub (Law.div q₁ (vdot v v)) (Law.mul a a) →
      s = (Law.sub (Law.add o₁.1 (Law.mul a v.1)) (Law.mul r v.2),
        Law.add (Law.add o₁.2 (Law.mul a v.2)) (Law.mul r v.1)) →
      radiusSq o₁ s = q₁ ∧ radiusSq o₂ s = q₂ := by
    intro r s v a hd hr hs
    simp only [a, v] at *
    clear a v
    subst hs
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat 2 : K) = two at *
    generalize (Scalar.ofRat (1 / 2) : K) = t at *
    subst h2
    obtain ⟨i, ei, hi⟩ := exists_inv hd
    obtain ⟨j, ej, hj⟩ := exists_inv (two_mul_ne h3 hd)
    simp only [Lean.Grind.Field.div_eq_mul_inv, ei, ej] at hr ⊢
    clear ei ej hd h3
    have ha : ∃ a, a = (q₁ - q₂ + ((o₂.1 - o₁.1) * (o₂.1 - o₁.1) +
      (o₂.2 - o₁.2) * (o₂.2 - o₁.2))) * j := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ := ha
    rw [← ha] at hr ⊢
    obtain ⟨g1, g2⟩ := Impl.circle_meet rfl hi (q2 := q₂) (by rw [ha]; clear hr hi ha; grind) hr
    clear hr hi hj ha
    exact ⟨Eq.trans (by grind) g1, Eq.trans (by grind) g2⟩
  unfold circleCircle? at h
  simp only at h
  split at h
  · cases h; simp
  next hd =>
  have hd := ne_of_isZero (Bool.eq_false_iff.mpr hd)
  split at h
  · next hz =>
    cases h
    intro s hs
    simp only [List.mem_singleton] at hs
    refine key Law.zero s hd ?_ (hs.trans ?_)
    · clear key hs
      scalar_laws; grind
    · clear key hs hz
      scalar_laws; apply Prod.ext <;> simp only <;> grind
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr := L.sqrt?_sq _ _ hr
    subst h
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs
    · refine key r s hd (hr.trans ?_) (hs.trans ?_)
      · simp only [L.add_eq, L.sub_eq, L.mul_eq, L.div_eq]
      · clear key hs hr; simp only [vperp]; scalar_laws; apply Prod.ext <;> simp only <;> grind
    · refine key (Law.neg r) s hd (Eq.trans ?_ (hr.trans ?_)) (hs.trans ?_)
      · clear key hs hr; scalar_laws; grind
      · simp only [L.add_eq, L.sub_eq, L.mul_eq, L.div_eq]
      · clear key hs hr; simp only [vperp]; scalar_laws; apply Prod.ext <;> simp only <;> grind
  · cases h; simp

/-- The point at which a line of `tangents` touches the circle: a point `s` of the circle about `o`
and of the circle with the diameter from `o` to `x` has the radius to `s` perpendicular to the line
from `x` to `s`. -/
theorem Impl.thales (o x s : K × K)
    (h : radiusSq (midpoint o x) s = radiusSq (midpoint o x) o) :
    (⟨x, s⟩ : Line K).perpendicular ⟨o, s⟩ = true := by
  letI := L.field
  have h3 := ofRat_half K
  simp only [Line.perpendicular]
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat (1 / 2) : K) = t at *
  grind

/-- When the circle about `o` and the circle with the diameter from `o` to `x` have one point, `x`
is on the circle about `o`. -/
theorem Impl.tangentPoints?_single {o x s : K × K} {q : K}
    (h : tangentPoints? x o q = some [s]) (hq : Scalar.isZero q = false) : radiusSq o x = q := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hq := ne_of_isZero hq
  simp only [tangentPoints?, circleCircle?] at h
  split at h
  · cases h
  next hd =>
  have hd := ne_of_isZero (Bool.eq_false_iff.mpr hd)
  split at h
  · next hz =>
    clear h
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat 2 : K) = two at *
    generalize (Scalar.ofRat (1 / 2) : K) = t at *
    subst h2
    have hn : ∃ n, n = (o.1 + t * (x.1 - o.1) - o.1) * (o.1 + t * (x.1 - o.1) - o.1) +
      (o.2 + t * (x.2 - o.2) - o.2) * (o.2 + t * (x.2 - o.2) - o.2) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ := hn
    have e : (o.1 - (o.1 + t * (x.1 - o.1))) * (o.1 - (o.1 + t * (x.1 - o.1))) +
      (o.2 - (o.2 + t * (x.2 - o.2))) * (o.2 - (o.2 + t * (x.2 - o.2))) = n := by
      rw [hn]; clear hz hq hd hn; grind
    have g : (x.1 - o.1) * (x.1 - o.1) + (x.2 - o.2) * (x.2 - o.2) =
        (1 + 1) * (1 + 1) * n := by rw [hn]; clear hz hq hd e hn; grind
    rw [e, ← hn] at hz
    rw [← hn] at hd
    rw [g]
    obtain ⟨i, ei, hi⟩ := exists_inv hd
    obtain ⟨j, ej, hj⟩ := exists_inv (two_mul_ne h3 hd)
    simp only [Lean.Grind.Field.div_eq_mul_inv, ei, ej] at hz
    clear ei ej hn e g
    grind
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, _, h⟩ := h
    simp at h
  · cases h

/-- A line of `tangents` touches the circle, and goes through the point from which it is drawn. -/
theorem tangents_touches (c : Circ K) (x : K × K) (hc : c.ok = true) :
    ∀ l ∈ [(tangents c x).1, (tangents c x).2], l.ok = true →
      l.touches c = true ∧ l.contains x = true := by
  letI := L.field
  have first : ∀ (y : K × K), (⟨x, y⟩ : Line K).contains x = true := by
    intro y; geo_unfold; scalar_laws; grind
  have foot : ∀ s, radiusSq c.center s = c.sq → c.contains s = true := by
    intro s h; simp only [Circ.contains, onCircle, h, keq]; scalar_laws; grind
  have last : ∀ (y : K × K), (⟨x, y⟩ : Line K).contains y = true := by
    intro y; geo_unfold; scalar_laws; grind
  simp only [tangents]
  split
  · next s h =>
    have hs := circleCircle?_spec h s (by simp)
    -- one point: the circles touch, and it is `x`
    have hx := Impl.tangentPoints?_single h (by simpa only [Circ.ok, Bool.not_eq_true'] using hc)
    intro l hl ho
    have hl : l = tangentAt c x := by simpa using hl
    subst hl
    refine ⟨Line.touches_of_foot _ c x ho (first _) (foot x hx) ?_, first _⟩
    exact tangentAt_perpendicular c x
  · next s t h =>
    have hs := circleCircle?_spec h
    intro l hl ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hs
    rcases hl with hl | hl <;> subst hl
    · have := hs s (.inl rfl)
      exact ⟨Line.touches_of_foot _ c s ho (last s) (foot s this.1)
        (Impl.thales _ _ _ this.2), first _⟩
    · have := hs t (.inr rfl)
      exact ⟨Line.touches_of_foot _ c t ho (last t) (foot t this.1)
        (Impl.thales _ _ _ this.2), first _⟩
  · intro l hl ho
    have hl : l = ⟨x, x⟩ := by simpa using hl
    subst hl
    simp only [Line.ok, Bool.not_eq_true'] at ho
    have ho := ne_of_isZero ho
    geo_unfold; scalar_laws; grind

/-- A line of `outerTangents` or of `innerTangents` touches the two circles. -/
theorem Impl.commonTangents_touches (sign : K) (hs : vnormSq ((sign, zero) : K × K) = one)
    (c d : Circ K) :
    ∀ l ∈ [(Impl.commonTangents sign c d).1, (Impl.commonTangents sign c d).2], l.ok = true →
      l.touches c = true ∧ l.touches d = true := by
  letI := L.field
  have none' : ∀ l : Line K, l = ⟨c.center, c.center⟩ → l.ok = true →
      l.touches c = true ∧ l.touches d = true := by
    intro l hl ho
    subst hl
    simp only [Line.ok, Bool.not_eq_true'] at ho
    have ho := ne_of_isZero ho
    geo_unfold; scalar_laws; grind
  simp only [Impl.commonTangents]
  split
  · intro l hl; exact none' l (by simpa using hl)
  next hn =>
  split
  · intro l hl; exact none' l (by simpa using hl)
  next m hm =>
  split
  · intro l hl; exact none' l (by simpa using hl)
  next h hh =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
  have hv := ne_of_isZero hn.1
  have hc := ne_of_isZero hn.2
  have hm := L.sqrt?_sq _ _ hm
  have hh := L.sqrt?_sq _ _ hh
  -- a radius `r` of `c` whose product with the vector of the centers is right
  have key : ∀ r : K × K, vdot r r = c.sq →
      vdot r (vsub d.center c.center) = Law.sub c.sq (Law.mul sign m) →
      ∀ l : Line K, l = ⟨vadd c.center r, vadd d.center (vsmul (Law.div (Law.mul sign m) c.sq) r)⟩ →
      l.ok = true → l.touches c = true ∧ l.touches d = true := by
    intro r hr hrv l hl ho
    have hq : ∃ q, q = c.sq := ⟨_, rfl⟩
    have hs' : ∃ s, s = d.sq := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ := hq
    obtain ⟨s, hs'⟩ := hs'
    rw [← hq] at hr hrv hl hc hm
    rw [← hs'] at hm
    clear hv hh hn none'
    constructor
    · refine Line.touches_of_foot l c l.p ho ?_ ?_ ?_
      · geo_unfold; scalar_laws; grind
      · subst hl; simp only [Circ.contains, onCircle, ← hq]; clear hrv hm hq hs' ho
        geo_unfold; scalar_laws; grind
      · subst hl; clear hm hq hs' ho
        simp only [Line.perpendicular]; geo_unfold; scalar_laws
        field_inv hc
        grind
    · refine Line.touches_of_foot l d l.q ho ?_ ?_ ?_
      · geo_unfold; scalar_laws; grind
      · subst hl; simp only [Circ.contains, onCircle, ← hs']; clear hrv hq hs' ho
        geo_unfold; scalar_laws
        field_inv hc
        grind
      · subst hl; clear hm hq hs' ho
        simp only [Line.perpendicular]; geo_unfold; scalar_laws
        field_inv hc
        grind
  have radius : ∀ (g : K) (r : K × K), Law.mul g g = Law.mul h h →
      r = vsmul (Law.div (Scalar.ofRat 1) (vnormSq (vsub d.center c.center)))
        (vadd (vsmul (Law.sub c.sq (Law.mul sign m)) (vsub d.center c.center))
          (vsmul g (vperp (vsub d.center c.center)))) →
      vdot r r = c.sq ∧ vdot r (vsub d.center c.center) = Law.sub c.sq (Law.mul sign m) := by
    intro g r hg hr
    rw [hh] at hg
    clear key none' hm hh hn hs
    generalize c.sq = q at *
    generalize vsub d.center c.center = v at *
    subst hr
    geo_unfold; scalar_laws
    generalize sign * m = M at *
    field_inv hv; rename_i hi
    constructor <;> grind
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl
  · obtain ⟨h1, h2⟩ := radius h _ rfl rfl
    refine key _ h1 h2 l (hl.trans ?_)
    simp only [one, L.sub_eq, L.mul_eq, L.div_eq]
  · obtain ⟨h1, h2⟩ := radius (Law.neg h) _ (by scalar_laws; grind) rfl
    refine key _ h1 h2 l (hl.trans ?_)
    simp only [one, L.sub_eq, L.mul_eq, L.neg_eq, L.div_eq]

/-- The outer common tangents touch the two circles. -/
theorem outerTangents_touches (c d : Circ K) :
    ∀ l ∈ [(outerTangents c d).1, (outerTangents c d).2], l.ok = true →
      l.touches c = true ∧ l.touches d = true :=
  Impl.commonTangents_touches one (by
    letI := L.field
    geo_unfold; scalar_laws; grind) c d

/-- The inner common tangents touch the two circles. -/
theorem innerTangents_touches (c d : Circ K) :
    ∀ l ∈ [(innerTangents c d).1, (innerTangents c d).2], l.ok = true →
      l.touches c = true ∧ l.touches d = true :=
  Impl.commonTangents_touches _ (by
    letI := L.field
    geo_unfold; scalar_laws; grind) c d

/-! ### The image of a circle or a line under an inversion -/

/-- The image of a circle that does not go through the center of an inversion, in vectors from that
center: `v` is the point, `w` the center of the circle and `s` a point of it. -/
theorem Impl.invert_circle {F : Type} [Lean.Grind.Field F] {v1 v2 w1 w2 s1 s2 R n p i j : F}
    (hn : n = v1 * v1 + v2 * v2)
    (hp : p = w1 * w1 + w2 * w2 - ((s1 - w1) * (s1 - w1) + (s2 - w2) * (s2 - w2)))
    (hi : n * i = 1) (hj : p * j = 1)
    (h : (v1 - w1) * (v1 - w1) + (v2 - w2) * (v2 - w2) =
      (s1 - w1) * (s1 - w1) + (s2 - w2) * (s2 - w2)) :
    (R * i * v1 - R * j * w1) * (R * i * v1 - R * j * w1) +
      (R * i * v2 - R * j * w2) * (R * i * v2 - R * j * w2) =
    (R * j * s1 - R * j * w1) * (R * j * s1 - R * j * w1) +
      (R * j * s2 - R * j * w2) * (R * j * s2 - R * j * w2) := by
  have h1 : (1 + 1) * (v1 * w1 + v2 * w2) = n + p := by grind
  have h2 : (s1 - w1) * (s1 - w1) + (s2 - w2) * (s2 - w2) = w1 * w1 + w2 * w2 - p := by grind
  have a : (R * i * v1 - R * j * w1) * (R * i * v1 - R * j * w1) +
      (R * i * v2 - R * j * w2) * (R * i * v2 - R * j * w2) =
      R * R * (i * i * n - i * j * ((1 + 1) * (v1 * w1 + v2 * w2)) +
        j * j * (w1 * w1 + w2 * w2)) := by
    grind
  have b : (R * j * s1 - R * j * w1) * (R * j * s1 - R * j * w1) +
      (R * j * s2 - R * j * w2) * (R * j * s2 - R * j * w2) =
      R * R * (j * j * ((s1 - w1) * (s1 - w1) + (s2 - w2) * (s2 - w2))) := by grind
  rw [a, b, h1, h2]
  generalize w1 * w1 + w2 * w2 = W at *
  clear a b h1 h2 h hn hp
  grind

/-- The image of a circle through the center of an inversion, in vectors from that center: `v` is
the point and `w` is the center of the circle. -/
theorem Impl.invert_through {F : Type} [Lean.Grind.Field F] {v1 v2 w1 w2 R i j t : F}
    (ht : t + t = 1) (hi : (v1 * v1 + v2 * v2) * i = 1)
    (hj : ((w1 + w1) * (w1 + w1) + (w2 + w2) * (w2 + w2)) * j = 1)
    (h : (1 + 1) * (v1 * w1 + v2 * w2) = v1 * v1 + v2 * v2) :
    w2 * (R * i * v2 - R * j * (w2 + w2)) + w1 * (R * i * v1 - R * j * (w1 + w1)) = 0 := by
  have a : (1 + 1) * (w2 * (R * i * v2 - R * j * (w2 + w2)) +
      w1 * (R * i * v1 - R * j * (w1 + w1))) =
      R * (i * ((1 + 1) * (v1 * w1 + v2 * w2)) -
        ((w1 + w1) * (w1 + w1) + (w2 + w2) * (w2 + w2)) * j) := by grind
  rw [h, hj] at a
  grind

/-- The image of a line, in vectors from the center of the inversion: `v` is the point and `f` is
the foot of the perpendicular from the center. -/
theorem Impl.invert_foot {F : Type} [Lean.Grind.Field F] {v1 v2 f1 f2 R i j t : F}
    (ht : t + t = 1) (hi : (v1 * v1 + v2 * v2) * i = 1) (hj : (f1 * f1 + f2 * f2) * j = 1)
    (h : v1 * f1 + v2 * f2 = f1 * f1 + f2 * f2) :
    (R * i * v1 - t * (R * j * f1)) * (R * i * v1 - t * (R * j * f1)) +
      (R * i * v2 - t * (R * j * f2)) * (R * i * v2 - t * (R * j * f2)) =
    (t * (R * j * f1)) * (t * (R * j * f1)) + (t * (R * j * f2)) * (t * (R * j * f2)) := by
  have a : (R * i * v1 - t * (R * j * f1)) * (R * i * v1 - t * (R * j * f1)) +
      (R * i * v2 - t * (R * j * f2)) * (R * i * v2 - t * (R * j * f2)) =
      R * R * i * ((v1 * v1 + v2 * v2) * i) - (t + t) * (R * R * i * j * (v1 * f1 + v2 * f2)) +
      ((t * (R * j * f1)) * (t * (R * j * f1)) + (t * (R * j * f2)) * (t * (R * j * f2))) := by
    grind
  rw [a, h, hi, ht]
  grind

/-- The foot `g + T u` of the perpendicular on a line with the direction `u`: its product with
each point `v` of the line is its square. -/
theorem Impl.foot_dot {F : Type} [Lean.Grind.Field F] {v1 v2 g1 g2 u1 u2 T k : F}
    (hk : (u1 * u1 + u2 * u2) * k = 1) (hT : g1 * u1 + g2 * u2 + T * (u1 * u1 + u2 * u2) = 0)
    (hv : u1 * (v2 - g2) - u2 * (v1 - g1) = 0) :
    v1 * (g1 + T * u1) + v2 * (g2 + T * u2) =
      (g1 + T * u1) * (g1 + T * u1) + (g2 + T * u2) * (g2 + T * u2) := by
  have a : (u1 * u1 + u2 * u2) * (v1 * (g1 + T * u1) + v2 * (g2 + T * u2) -
      ((g1 + T * u1) * (g1 + T * u1) + (g2 + T * u2) * (g2 + T * u2))) =
      ((v1 - (g1 + T * u1)) * u1 + (v2 - (g2 + T * u2)) * u2) *
        (g1 * u1 + g2 * u2 + T * (u1 * u1 + u2 * u2)) +
      (u1 * (v2 - g2) - u2 * (v1 - g1)) * (u1 * (g2 + T * u2) - u2 * (g1 + T * u1)) := by grind
  rw [hT, hv] at a
  grind

/-- The foot is not the center when the line does not go through the center. -/
theorem Impl.foot_ne {F : Type} [Lean.Grind.Field F] {g1 g2 u1 u2 T : F}
    (hT : g1 * u1 + g2 * u2 + T * (u1 * u1 + u2 * u2) = 0) (h : ¬ u1 * g2 - u2 * g1 = 0) :
    ¬ (g1 + T * u1) * (g1 + T * u1) + (g2 + T * u2) * (g2 + T * u2) = 0 := by
  have a : (u1 * u1 + u2 * u2) *
      ((g1 + T * u1) * (g1 + T * u1) + (g2 + T * u2) * (g2 + T * u2)) =
      (g1 * u1 + g2 * u2 + T * (u1 * u1 + u2 * u2)) *
        (g1 * u1 + g2 * u2 + T * (u1 * u1 + u2 * u2)) +
      (u1 * g2 - u2 * g1) * (u1 * g2 - u2 * g1) := by grind
  intro e
  rw [e, hT] at a
  clear e hT
  grind

/-- The image of a circle or a line under an inversion has the images of its points. -/
theorem Cline.invert_contains (c : Circ K) (X : Cline K) (x : K × K) (hX : X.ok = true)
    (hx : Scalar.isZero (radiusSq c.center x) = false) (h : X.contains x = true) :
    (Cline.invert c X).contains (Geo.invert c x) = true := by
  letI := L.field
  have h3 := ofRat_half K
  have hx := ne_of_isZero hx
  cases X with
  | circle d =>
    simp only [Cline.invert, Cline.ok, Circ.ok, Bool.not_eq_true'] at hX ⊢
    have hX := ne_of_isZero hX
    split
    · next hp =>
      simp only [Cline.contains, Circ.power, Geo.invert] at *
      geo_unfold; scalar_laws
      generalize ((c.through.1 - c.center.1) * (c.through.1 - c.center.1) +
        (c.through.2 - c.center.2) * (c.through.2 - c.center.2)) = R at *
      generalize (Scalar.ofRat (1 / 2) : K) = t at *
      have hw : ¬ (d.center.1 + (d.center.1 - c.center.1) - c.center.1) *
          (d.center.1 + (d.center.1 - c.center.1) - c.center.1) +
          (d.center.2 + (d.center.2 - c.center.2) - c.center.2) *
          (d.center.2 + (d.center.2 - c.center.2) - c.center.2) = 0 := by grind
      obtain ⟨i, ei, hi⟩ := exists_inv hx
      obtain ⟨j, ej, hj⟩ := exists_inv hw
      simp only [Lean.Grind.Field.div_eq_mul_inv, ei, ej]
      have := Impl.invert_through (v1 := x.1 - c.center.1) (v2 := x.2 - c.center.2)
        (w1 := d.center.1 - c.center.1) (w2 := d.center.2 - c.center.2) (R := R) (j := j)
        h3 hi (by grind) (by grind)
      grind
    · next hp =>
      simp only [Cline.contains, Circ.power, Geo.invert] at *
      geo_unfold; scalar_laws
      generalize ((c.through.1 - c.center.1) * (c.through.1 - c.center.1) +
        (c.through.2 - c.center.2) * (c.through.2 - c.center.2)) = R at *
      have hp : ¬ (c.center.1 - d.center.1) * (c.center.1 - d.center.1) +
          (c.center.2 - d.center.2) * (c.center.2 - d.center.2) -
          ((d.through.1 - d.center.1) * (d.through.1 - d.center.1) +
            (d.through.2 - d.center.2) * (d.through.2 - d.center.2)) = 0 := hp
      obtain ⟨i, ei, hi⟩ := exists_inv hx
      obtain ⟨j, ej, hj⟩ := exists_inv hp
      simp only [Lean.Grind.Field.div_eq_mul_inv, ei, ej]
      have := Impl.invert_circle (v1 := x.1 - c.center.1) (v2 := x.2 - c.center.2)
        (w1 := d.center.1 - c.center.1) (w2 := d.center.2 - c.center.2)
        (s1 := d.through.1 - c.center.1) (s2 := d.through.2 - c.center.2) (R := R)
        rfl rfl hi (j := j) (by grind) (by grind)
      grind
  | line l =>
    simp only [Cline.invert, Cline.ok, Line.ok, Bool.not_eq_true'] at hX ⊢
    have hX := ne_of_isZero hX
    split
    · simp only [Cline.contains, Geo.invert] at *
      geo_unfold; scalar_laws; grind
    · next hp =>
      simp only [Cline.contains, Geo.invert, circleOnDiameter, Line.foot, foot] at *
      geo_unfold; scalar_laws
      generalize ((c.through.1 - c.center.1) * (c.through.1 - c.center.1) +
        (c.through.2 - c.center.2) * (c.through.2 - c.center.2)) = R at *
      generalize (Scalar.ofRat (1 / 2) : K) = t at *
      obtain ⟨i, ei, hi⟩ := exists_inv hx
      obtain ⟨k, ek, hk⟩ := exists_inv hX
      simp only [Lean.Grind.Field.div_eq_mul_inv, ei, ek]
      have hT : ∃ T, T = ((c.center.1 - l.p.1) * (l.q.1 - l.p.1) +
        (c.center.2 - l.p.2) * (l.q.2 - l.p.2)) * k := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ := hT
      rw [← hT]
      have hT' : (l.p.1 - c.center.1) * (l.q.1 - l.p.1) + (l.p.2 - c.center.2) * (l.q.2 - l.p.2) +
          T * ((l.q.1 - l.p.1) * (l.q.1 - l.p.1) + (l.q.2 - l.p.2) * (l.q.2 - l.p.2)) = 0 := by
        rw [hT]; grind
      have f1 := Impl.foot_dot (v1 := x.1 - c.center.1) (v2 := x.2 - c.center.2) hk hT'
        (by grind)
      have f2 := Impl.foot_ne hT' (by grind)
      obtain ⟨j, ej, hj⟩ := exists_inv f2
      have e : (l.p.1 + T * (l.q.1 - l.p.1) - c.center.1) *
          (l.p.1 + T * (l.q.1 - l.p.1) - c.center.1) +
          (l.p.2 + T * (l.q.2 - l.p.2) - c.center.2) *
          (l.p.2 + T * (l.q.2 - l.p.2) - c.center.2) =
          (l.p.1 - c.center.1 + T * (l.q.1 - l.p.1)) * (l.p.1 - c.center.1 + T * (l.q.1 - l.p.1)) +
          (l.p.2 - c.center.2 + T * (l.q.2 - l.p.2)) *
            (l.p.2 - c.center.2 + T * (l.q.2 - l.p.2)) := by grind
      rw [e, ej]
      have := Impl.invert_foot (R := R) h3 hi hj f1
      clear h3 hi hj hk hx hX hp h hT hT' f1 f2 e ei ek ej
      refine Eq.trans ?_ (sub_eq_zero_of_eq this)
      grind

/-! ### Arcs of a conic -/

/-- Between two directions that `Conic.joined` accepts, there is no direction in which the conic
goes to infinity: the form of the second degree is not zero there. So two points of `Conic.points`
that follow each other are the ends of an arc of the conic that is bounded. -/
theorem Conic.leading_ne_of_joined (q : Conic Rat) (u v : Rat × Rat) (h : q.joined u v = true)
    {s t : Rat} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : (s * u.1 + t * v.1, s * u.2 + t * v.2) ≠ (0, 0)) :
    q.leading (s * u.1 + t * v.1, s * u.2 + t * v.2) (s * u.1 + t * v.1, s * u.2 + t * v.2) ≠
      0 := by
  have sq : ∀ x : Rat, 0 ≤ x * x := fun x => by
    rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have h : 0 ≤ -x := by grind
      have := Rat.mul_nonneg h h
      grind
  have lead : ∀ x y : Rat × Rat, q.leading x y =
      q.a * (x.1 * y.1) + 1 / 2 * q.b * (x.1 * y.2 + x.2 * y.1) + q.c * (x.2 * y.2) :=
    fun _ _ => rfl
  have disc : q.disc = q.b * q.b - 4 * q.a * q.c := rfl
  simp only [Conic.joined, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : 0 < q.leading u u * q.leading v v := of_decide_eq_true h1
  rcases h2 with h2 | h2
  · -- an ellipse: the form is definite
    have h2 : 0 < -q.disc := of_decide_eq_true h2
    generalize s * u.1 + t * v.1 = x at *
    generalize s * u.2 + t * v.2 = y at *
    intro e
    rw [lead] at e
    rw [disc] at h2
    simp only at e
    have e1 : (2 * q.a * x + q.b * y) * (2 * q.a * x + q.b * y) +
        -(q.b * q.b - 4 * q.a * q.c) * (y * y) = 0 := by grind
    have hy : y = 0 := by
      have a1 := sq (2 * q.a * x + q.b * y)
      have a2 := Rat.mul_nonneg (Rat.le_of_lt h2) (sq y)
      have a3 : -(q.b * q.b - 4 * q.a * q.c) * (y * y) = 0 := by grind
      grind
    subst hy
    have ha : q.a ≠ 0 := by
      intro ha
      have := sq q.b
      rw [ha] at h2
      grind
    have hx : q.a * (x * x) = 0 := by grind
    have hx := (Rat.mul_eq_zero.mp hx).resolve_left ha
    have hx := (Rat.mul_eq_zero.mp hx).elim id id
    exact hw (by rw [hx])
  · -- the values at the two directions and between them have one sign
    have h2 : 0 < q.leading u u * q.leading u v := of_decide_eq_true h2
    intro e
    have e1 : s * s * (q.leading u u * q.leading u u) +
        2 * (s * t) * (q.leading u u * q.leading u v) +
        t * t * (q.leading u u * q.leading v v) = 0 := by
      simp only [lead] at e ⊢
      grind
    have ha : 0 < q.leading u u * q.leading u u := by
      have := sq (q.leading u u)
      have h0 : q.leading u u ≠ 0 := by intro h; rw [h] at h1; grind
      have h0 : q.leading u u * q.leading u u ≠ 0 := fun h =>
        h0 ((Rat.mul_eq_zero.mp h).elim id id)
      grind
    generalize q.leading u u * q.leading u u = A at *
    generalize q.leading u u * q.leading u v = B at *
    generalize q.leading u u * q.leading v v = C at *
    have b1 := Rat.mul_nonneg (sq s) (Rat.le_of_lt ha)
    have b2 := Rat.mul_nonneg (Rat.mul_nonneg hs ht) (Rat.le_of_lt h2)
    have b3 := Rat.mul_nonneg (sq t) (Rat.le_of_lt h1)
    have hs0 : s = 0 := by
      have h0 : s * s * A = 0 := by grind
      have h0 := (Rat.mul_eq_zero.mp h0).resolve_right (by grind)
      exact (Rat.mul_eq_zero.mp h0).elim id id
    have ht0 : t = 0 := by
      have h0 : t * t * C = 0 := by grind
      have h0 := (Rat.mul_eq_zero.mp h0).resolve_right (by grind)
      exact (Rat.mul_eq_zero.mp h0).elim id id
    subst hs0 ht0
    exact hw (by grind)

end Geo

end PILean.Picture
