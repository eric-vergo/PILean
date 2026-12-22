/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Proofs

/-!
# What is proved of the circles of a triangle

The theorems hold in every lawful field of numbers of a picture. A hypothesis says that no side has
the square length zero: only a field with a root of `-1` gives that for two different points, and no
field of the picture core has one, but the laws of a field do not exclude it.

## Main results

* `ninePointCircle_center`, `ninePointCircle_contains`: the center of the nine-point circle, and the
  nine points on it.
* `incircle_touches`, `excircle_touches`: the lines of the three sides touch the incircle and the
  excircles.
* `bisector_distSq`: a point of the bisector of an angle is at one distance from the two sides.
-/

namespace PILean.Picture

open Vec Geo

attribute [-instance] Scalar.toAdd Scalar.toSub Scalar.toMul Scalar.toDiv Scalar.toNeg

variable {K : Type} [Scalar K] [L : LawfulScalar K] [LawfulOfRat K]

namespace Geo

/-- The center of the nine-point circle is the middle of the circumcenter and the orthocenter. -/
theorem ninePointCircle_center (a b c : K × K) (hc : ¬ collinear a b c = true) :
    (ninePointCircle a b c).center = ninePointCenter a b c := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hm : ¬ collinear (midpoint b c) (midpoint c a) (midpoint a b) = true := by
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat (1 / 2) : K) = s at *
    grind
  rw [ninePointCircle, circumcircle, ite_eq_right hm]
  simp only [ninePointCenter, circumcenter, orthocenter]
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have hd : ¬ a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2) = 0 := by grind
  have hd' : ¬ (b.1 + s * (c.1 - b.1)) * (c.2 + s * (a.2 - c.2) - (a.2 + s * (b.2 - a.2))) +
      (c.1 + s * (a.1 - c.1)) * (a.2 + s * (b.2 - a.2) - (b.2 + s * (c.2 - b.2))) +
      (a.1 + s * (b.1 - a.1)) * (b.2 + s * (c.2 - b.2) - (c.2 + s * (a.2 - c.2))) = 0 := by grind
  field_inv two_mul_ne h3 hd
  field_inv two_mul_ne h3 hd'
  apply Prod.ext <;> grind

/-- The nine points for which the nine-point circle has its name: the middles of the sides, the feet
of the altitudes, and the middles between the vertices and the orthocenter. -/
def ninePoints (a b c : K × K) : List (K × K) :=
  (medialTriangle a b c).toList ++ (orthicTriangle a b c).toList ++ (eulerTriangle a b c).toList

/-- The foot of an altitude is on the nine-point circle: it sees the diameter from the middle of the
side to the middle between the vertex and the orthocenter at a right angle. -/
theorem Impl.foot_ninePoint {F : Type} [Lean.Grind.Field F] (a b c o : F × F) (s i : F)
    (hs : s + s = 1)
    (hi : ((c.1 - b.1) * (c.1 - b.1) + (c.2 - b.2) * (c.2 - b.2)) * i = 1)
    (ho : (b.1 - o.1) * (b.1 - o.1) + (b.2 - o.2) * (b.2 - o.2) =
      (c.1 - o.1) * (c.1 - o.1) + (c.2 - o.2) * (c.2 - o.2)) (t n1 n2 f1 f2 : F)
    (ht : t = ((a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) * i)
    (hn1 : n1 = o.1 + s * (a.1 + b.1 + c.1 - (1 + 1) * o.1 - o.1))
    (hn2 : n2 = o.2 + s * (a.2 + b.2 + c.2 - (1 + 1) * o.2 - o.2))
    (hf1 : f1 = b.1 + t * (c.1 - b.1)) (hf2 : f2 = b.2 + t * (c.2 - b.2)) :
    (f1 - n1) * (f1 - n1) + (f2 - n2) * (f2 - n2) =
      (b.1 + s * (c.1 - b.1) - n1) * (b.1 + s * (c.1 - b.1) - n1) +
        (b.2 + s * (c.2 - b.2) - n2) * (b.2 + s * (c.2 - b.2) - n2) := by
  have e1 : (f1 - a.1) * (c.1 - b.1) + (f2 - a.2) * (c.2 - b.2) = 0 := by grind
  have e2 : (b.1 + c.1 - (o.1 + o.1)) * (c.1 - b.1) +
      (b.2 + c.2 - (o.2 + o.2)) * (c.2 - b.2) = 0 := by grind
  have e3 : (f1 + (b.1 + s * (c.1 - b.1)) - (n1 + n1)) * (c.1 - b.1) +
      (f2 + (b.2 + s * (c.2 - b.2)) - (n2 + n2)) * (c.2 - b.2) = 0 := by
    clear ho hi ht
    grind
  have g1 : f1 - (b.1 + s * (c.1 - b.1)) = (t - s) * (c.1 - b.1) := by grind
  have g2 : f2 - (b.2 + s * (c.2 - b.2)) = (t - s) * (c.2 - b.2) := by grind
  clear hn1 hn2 hf1 hf2 e1 e2 ht hi ho
  generalize b.1 + s * (c.1 - b.1) = m1 at *
  generalize b.2 + s * (c.2 - b.2) = m2 at *
  generalize t - s = r at *
  grind

/-- The nine-point circle goes through its nine points. No side has the square length zero,
    which only
a field with a root of `-1` gives for two different points. -/
theorem ninePointCircle_contains (a b c : K × K) (hc : ¬ collinear a b c = true)
    (hab : Scalar.isZero (radiusSq a b) = false) (hbc : Scalar.isZero (radiusSq b c) = false)
    (hca : Scalar.isZero (radiusSq c a) = false) :
    ∀ p ∈ ninePoints a b c, (ninePointCircle a b c).contains p = true := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hab := ne_of_isZero hab
  have hbc := ne_of_isZero hbc
  have hca := ne_of_isZero hca
  have hcen := ninePointCircle_center a b c hc
  have hthr : (ninePointCircle a b c).through = midpoint b c := by
    simp only [ninePointCircle, circumcircle]; split <;> rfl
  have ho := circumcircle_contains a b c hc
  rw [circumcircle, ite_eq_right hc] at ho
  intro p hp
  simp only [Circ.contains, Circ.sq, hcen, hthr, ninePointCenter]
  simp only [ninePoints, medialTriangle, orthicTriangle, eulerTriangle, Tri.map, Tri.toList,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [Circ.contains, Circ.sq] at ho
  simp only [orthocenter] at *
  generalize circumcenter a b c = o at *
  clear hcen hthr hc
  rcases hp with h | h | h | h | h | h | h | h | h
  all_goals subst h
  all_goals try simp only [foot]
  all_goals
    geo_unfold; scalar_laws
    generalize (Scalar.ofRat 2 : K) = two at *
    generalize (Scalar.ofRat (1 / 2) : K) = s at *
    subst h2
  case inr.inr.inr.inl =>
    field_inv hbc
    refine sub_eq_zero_of_eq ((Impl.foot_ninePoint a b c o s _ h3 ‹_› (by grind) _
      (o.1 + s * (a.1 + b.1 + c.1 - (1 + 1) * o.1 - o.1))
      (o.2 + s * (a.2 + b.2 + c.2 - (1 + 1) * o.2 - o.2))
      _ _ rfl (by grind) (by grind) rfl rfl).trans ?_)
    rfl
  case inr.inr.inr.inr.inl =>
    field_inv hca
    refine sub_eq_zero_of_eq ((Impl.foot_ninePoint b c a o s _ h3 ‹_› (by grind) _
      (o.1 + s * (a.1 + b.1 + c.1 - (1 + 1) * o.1 - o.1))
      (o.2 + s * (a.2 + b.2 + c.2 - (1 + 1) * o.2 - o.2))
      _ _ rfl (by grind) (by grind) rfl rfl).trans ?_)
    rename_i hi; clear hi; grind
  case inr.inr.inr.inr.inr.inl =>
    field_inv hab
    refine sub_eq_zero_of_eq ((Impl.foot_ninePoint c a b o s _ h3 ‹_› (by grind) _
      (o.1 + s * (a.1 + b.1 + c.1 - (1 + 1) * o.1 - o.1))
      (o.2 + s * (a.2 + b.2 + c.2 - (1 + 1) * o.2 - o.2))
      _ _ rfl (by grind) (by grind) rfl rfl).trans ?_)
    rename_i hi; clear hi; grind
  all_goals grind

/-! ### Circles that touch the sides -/

/-- The three lines of the sides of a triangle. -/
def sides (a b c : K × K) : List (Line K) := [⟨b, c⟩, ⟨c, a⟩, ⟨a, b⟩]

/-- A point whose weights have the squares of the ratios of the sides is at one distance from the
three lines of the sides. The signs of the weights select the incenter or an excenter. -/
theorem Impl.barycentric_dist {F : Type} [Lean.Grind.Field F] (a b c p : F × F)
    (u v w s qa qb qc ia ib ic d A B C : F)
    (hA : A = (c.1 - b.1) * (p.2 - b.2) - (c.2 - b.2) * (p.1 - b.1))
    (hB : B = (a.1 - c.1) * (p.2 - c.2) - (a.2 - c.2) * (p.1 - c.1))
    (hC : C = (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1))
    (hd : d = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
    (hs : (u + v + w) * s = 1)
    (h1 : p.1 = (u * a.1 + v * b.1 + w * c.1) * s) (h2 : p.2 = (u * a.2 + v * b.2 + w * c.2) * s)
    (ha : qa * ia = 1) (hb : qb * ib = 1) (hc : qc * ic = 1)
    (hu : u * u = qa * qa) (hv : v * v = qa * qb) (hw : w * w = qa * qc) :
    B * B * ib = A * A * ia ∧ C * C * ic = A * A * ia := by
  have e1 : A = u * d * s := by grind
  have e2 : B = v * d * s := by grind
  have e3 : C = w * d * s := by grind
  clear hA hB hC hd h1 h2 hs
  subst e1 e2 e3
  constructor <;> grind

/-- The square of the distance to a line is that to the foot of the perpendicular. -/
theorem Impl.dist_foot {F : Type} [Lean.Grind.Field F] (u v x y i f1 : F) {f2 : F}
    (hi : (u * u + v * v) * i = 1) (h1 : f1 = (x * u + y * v) * i * u - x)
    (h2 : f2 = (x * u + y * v) * i * v - y) :
    (u * y - v * x) * (u * y - v * x) * i = f1 * f1 + f2 * f2 := by
  have e : ∃ t, t = (x * u + y * v) * i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := e
  rw [← ht] at h1 h2
  have k : t * (u * u + v * v) = x * u + y * v := by grind
  have k2 : f1 * f1 + f2 * f2 = x * x + y * y - t * (x * u + y * v) := by grind
  have k3 : (u * y - v * x) * (u * y - v * x) = (x * x + y * y) * (u * u + v * v) - (x * u + y *
      v) * (x * u + y * v) := by
    grind
  rw [k2, k3, ht]
  clear h1 h2 k k2 k3 ht
  grind

omit [LawfulOfRat K] in
/-- The incenter and the excenters are at one distance from the three lines of the sides. -/
theorem Impl.ofRatios_dist (a b c p : K × K) (f : K → K → K → K × K × K)
    (hf : (∀ x y z, f x y z = (x, y, z)) ∨ ∀ x y z, f x y z = ((vneg (x, x)).1, y, z))
    (h : ofRatios? f a b c = some p)
    (hab : Scalar.isZero (radiusSq a b) = false) (hbc : Scalar.isZero (radiusSq b c) = false)
    (hca : Scalar.isZero (radiusSq c a) = false) :
    ∀ l ∈ sides a b c, l.distSq p = radiusSq p (foot p b c) := by
  letI := L.field
  have hab := ne_of_isZero hab
  have hbc := ne_of_isZero hbc
  have hca := ne_of_isZero hca
  simp only [ofRatios?, sideRatios?, Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨x, y, z⟩, ⟨y', hy, z', hz, e⟩, h⟩ := h
  cases e
  have ey := L.sqrt?_sq _ _ hy
  have ez := L.sqrt?_sq _ _ hz
  clear hy hz
  have key : ∀ u v w : K, Law.mul u u = Law.mul (radiusSq b c) (radiusSq b c) →
      Law.mul v v = radiusSq b c * radiusSq c a → Law.mul w w = radiusSq b c * radiusSq a b →
      ¬ Law.add (Law.add u v) w = Law.zero → barycentric a b c u v w = p →
      ∀ l ∈ sides a b c, l.distSq p = radiusSq p (foot p b c) := by
    intro u v w hu hv hw hs hp l hl
    simp only [barycentric] at hp
    have p1 := (congrArg Prod.fst hp).symm
    have p2 := (congrArg Prod.snd hp).symm
    clear h hp ey ez hf
    simp only at p1 p2
    have hl' : l.distSq p = (⟨b, c⟩ : Line K).distSq p := by
      simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h | h | h <;> subst h
      · rfl
      all_goals
        simp only [Line.distSq]
        geo_unfold; scalar_laws
        field_inv hab; field_inv hbc; field_inv hca; field_inv hs
        rename_i _ rab _ rbc _ rca _ rs
        have := Impl.barycentric_dist a b c p u v w _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
          rs p1 p2 rbc rca rab hu hv hw
      · exact this.1
      · exact this.2
    rw [hl']
    clear hl' hl hu hv hw p1 p2 hs
    simp only [Line.distSq, foot]
    geo_unfold; scalar_laws
    field_inv hbc
    rename_i hi
    exact Impl.dist_foot _ _ _ _ _ _ hi (by grind) (by grind)
  rcases hf with hf | hf
  · simp only [hf] at h
    split at h
    · cases h
    · next hs =>
      cases h
      exact key _ _ _ rfl (ey.trans (L.mul_eq _ _)) (ez.trans (L.mul_eq _ _))
        (by have := ne_of_isZero (Bool.eq_false_iff.mpr hs); scalar_laws; exact this) rfl
  · simp only [hf] at h
    split at h
    · cases h
    · next hs =>
      cases h
      exact key _ _ _ (by simp only [vneg]; scalar_laws; grind)
        (ey.trans (L.mul_eq _ _)) (ez.trans (L.mul_eq _ _))
        (by have := ne_of_isZero (Bool.eq_false_iff.mpr hs); scalar_laws; exact this) rfl

omit [LawfulOfRat K] in
/-- The incircle touches the lines of the three sides: the distance from the center to each of them
    is
the radius. -/
theorem incircle_touches (a b c : K × K) (h : (incircle a b c).ok = true)
    (hab : Scalar.isZero (radiusSq a b) = false) (hbc : Scalar.isZero (radiusSq b c) = false)
    (hca : Scalar.isZero (radiusSq c a) = false) :
    ∀ l ∈ sides a b c, l.distSq (incircle a b c).center = (incircle a b c).sq := by
  cases hi : incenter? a b c with
  | none =>
    letI := L.field
    simp only [incircle, hi, Impl.touching, Circ.ok, Bool.not_eq_true'] at h
    have h := ne_of_isZero h
    geo_unfold; scalar_laws; grind
  | some i =>
    simp only [incircle, hi, Impl.touching, Circ.sq]
    exact Impl.ofRatios_dist a b c i _ (.inl fun _ _ _ => rfl) hi hab hbc hca

omit [LawfulOfRat K] in
/-- The excircle touches the lines of the three sides (`incircle_touches`). -/
theorem excircle_touches (a b c : K × K) (h : (excircle a b c).ok = true)
    (hab : Scalar.isZero (radiusSq a b) = false) (hbc : Scalar.isZero (radiusSq b c) = false)
    (hca : Scalar.isZero (radiusSq c a) = false) :
    ∀ l ∈ sides a b c, l.distSq (excircle a b c).center = (excircle a b c).sq := by
  cases hi : excenter? a b c with
  | none =>
    letI := L.field
    simp only [excircle, hi, Impl.touching, Circ.ok, Bool.not_eq_true'] at h
    have h := ne_of_isZero h
    geo_unfold; scalar_laws; grind
  | some i =>
    simp only [excircle, hi, Impl.touching, Circ.sq]
    exact Impl.ofRatios_dist a b c i _ (.inr fun _ _ _ => rfl) hi hab hbc hca

/-- Opposite rays: the perpendicular is at one distance from the two. -/
theorem Impl.bisector_perp {F : Type} [Lean.Grind.Field F] (x1 x2 y1 y2 X1 X2 ab ix iy : F)
    (hx : (x1 * x1 + x2 * x2) * ix = 1) (hy : (y1 * y1 + y2 * y2) * iy = 1)
  (w1 : ab * x1 + (x1 * x1 + x2 * x2) * y1 = 0) (w2 : ab * x2 + (x1 * x1 + x2 * x2) * y2 = 0)
  (h : x1 * X1 + x2 * X2 = 0) :
  (x1 * X2 - x2 * X1) * (x1 * X2 - x2 * X1) * ix = (y1 * X2 - y2 * X1) * (y1 * X2 - y2 * X1) * iy :=
      by
  have e1 : (x1 * X2 - x2 * X1) * (x1 * X2 - x2 * X1) = (x1 * x1 + x2 * x2) * (X1 * X1 + X2 *
      X2) := by
    grind
  have e2 : y1 * X1 + y2 * X2 = 0 := by grind
  have e3 : (y1 * X2 - y2 * X1) * (y1 * X2 - y2 * X1) = (y1 * y1 + y2 * y2) * (X1 * X1 + X2 *
      X2) := by
    grind
  grind

/-- The bisector is at one distance from the two rays. -/
theorem Impl.bisector_dist {F : Type} [Lean.Grind.Field F] (x1 x2 y1 y2 X1 X2 ab ix iy : F)
    (hx : (x1 * x1 + x2 * x2) * ix = 1) (hy : (y1 * y1 + y2 * y2) * iy = 1)
  (hab : ab * ab = (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2))
  (h : (ab * x1 + (x1 * x1 + x2 * x2) * y1) * X2 - (ab * x2 + (x1 * x1 + x2 * x2) * y2) * X1 = 0) :
  (x1 * X2 - x2 * X1) * (x1 * X2 - x2 * X1) * ix = (y1 * X2 - y2 * X1) * (y1 * X2 - y2 * X1) * iy :=
      by
  have e : ab * (x1 * X2 - x2 * X1) = -((x1 * x1 + x2 * x2) * (y1 * X2 - y2 * X1)) := by grind
  clear h
  generalize x1 * X2 - x2 * X1 = p at *
  generalize y1 * X2 - y2 * X1 = q at *
  generalize x1 * x1 + x2 * x2 = k at *
  generalize y1 * y1 + y2 * y2 = l at *
  have e2 : (k * l) * (p * p) = k * k * (q * q) := by rw [← hab]; grind
  have e3 : l * (p * p) = k * (q * q) := by grind
  grind

/-- A point of the bisector of an angle is at one distance from the two sides. -/
theorem bisector_distSq (a v b x : K × K) (ho : (bisector a v b).ok = true)
    (h : (bisector a v b).contains x = true)
    (ha : Scalar.isZero (radiusSq v a) = false) (hb : Scalar.isZero (radiusSq v b) = false) :
    (⟨v, a⟩ : Line K).distSq x = (⟨v, b⟩ : Line K).distSq x := by
  letI := L.field
  have ha := ne_of_isZero ha
  have hb := ne_of_isZero hb
  unfold bisector at h ho
  simp only at h ho
  split at h
  · next e =>
    simp only [e, Line.ok, Bool.not_eq_true'] at ho
    have ho := ne_of_isZero ho
    geo_unfold; scalar_laws; grind
  · next ab e =>
    simp only [e] at ho
    unfold lengthProduct? at e
    simp only at e
    split at e
    · cases e
    have e := L.sqrt?_sq _ _ e
    split at h
    · next hs =>
      simp only [hs, ite_true, Line.ok, Bool.not_eq_true'] at ho
      have ho := ne_of_isZero ho
      geo_unfold; scalar_laws; grind
    · next hs =>
      clear ho
      simp only [Line.distSq]
      split at h
      · next hw =>
        simp only [veq, origin, Bool.and_eq_true] at hw
        obtain ⟨w1, w2⟩ := hw
        geo_unfold; scalar_laws
        have hs' : ¬ ab + ((a.1 - v.1) * (a.1 - v.1) + (a.2 - v.2) * (a.2 - v.2)) = 0 := hs
        clear hs
        field_inv ha; rename_i ra
        field_inv hb; rename_i rb
        field_inv hs'; rename_i rs
        exact Impl.bisector_perp _ _ _ _ _ _ ab _ _ ra rb (by clear w2 h e; grind)
          (by clear w1 h e; grind) (by clear w1 w2 e; grind)
      · next hw =>
        clear hw
        geo_unfold; scalar_laws
        have hs' : ¬ ab + ((a.1 - v.1) * (a.1 - v.1) + (a.2 - v.2) * (a.2 - v.2)) = 0 := hs
        clear hs
        field_inv ha; rename_i ra
        field_inv hb; rename_i rb
        field_inv hs'; rename_i rs
        exact Impl.bisector_dist _ _ _ _ _ _ ab _ _ ra rb e (by clear e; grind)

end Geo

end PILean.Picture
