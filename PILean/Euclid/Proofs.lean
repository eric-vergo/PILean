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
* `tangentAt_perpendicular`, `polar_contact`: tangents and polars.
* `radicalAxis_power`: a point of the radical axis has one power for the two circles.
* `invert_invert`, `invert_dot`: inversion undoes itself,
    and the product of the distances is the square
  of the radius.
* `orthogonalCircle_orthogonal`, `apollonius_contains`.
* `Conic.through_contains`: the conic through five points goes through them.
* `Conic.second?_contains`: a drawn point of a conic is on it.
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

/-- Unfolds the vectors and the tests of the goal and of the hypotheses to operations of `Scalar`.
    -/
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

/-- `field_inv h`, for `h : ¬ d = 0`,
    replaces the divisions by `d` with products by a new number `i`
for which `d * i = 1`. -/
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

/-- A point and its image under the inversion in a circle about `o` are on one ray,
    and the product of
their distances from `o` is the square of the radius: their dot product is that square. -/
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
    is
`k²` times the square of its distance from `b`. -/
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

end Geo

end PILean.Picture
