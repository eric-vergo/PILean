/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.HyperbolicPlane
import PILeanMathlib.ModularDomain
import PILeanMathlib.MoebiusDrawings

/-!
# Images under Möbius maps

`Mob.segment`, `Mob.circle`, `Mob.bisector` and `Mob.polygon` draw the image of a segment, a circle,
a perpendicular bisector and a polygon of the upper half-plane under a matrix of positive
determinant. The theorems of this module say that the drawn image is the image of the drawn set
under Mathlib's action of `GL(2, ℝ)` on `UpperHalfPlane`. For an element `g` of `SL(2, ℤ)`, write
`Mob.ofSL g` for the matrix; then the action is that of `SL(2, ℤ)`. `Modular.drawTileImage g h`
draws the image under `g` of the tile `h • 𝒟` of the modular tessellation.

```
def images (g : SL(2, ℤ)) : Picture ℚ where
  elems := [(Mob.ofSL g).circle (0, 1) (0, 2), (Mob.ofSL g).segment (0, 1) (1, 2)]
```

A set `A` of points of `ℂ` is drawn. Its image under `g` is written
`(↑) '' (g • ((↑) ⁻¹' A : Set ℍ))`: the part of `A` in `ℍ`, moved by `g`. A drawn segment, circle or
polygon is inside `ℍ` (`UHP.elem_segment`, `UHP.elem_circle`, `UHP.elem_polygon_subset`), so no
point of it is lost.

## Main definitions

* `Mob.ofSL`: the matrix over the field of the picture for an element of `SL(2, ℤ)`.
* `Modular.drawTileImage`: the image of a tile.

## Main results

* `UHP.dist_smul`: a matrix of positive determinant keeps the distances of `ℍ`.
* `UHP.toGL_zpow`: `Mob.zpow` is the power in `GL(2, ℝ)`.
* `Mob.elem_segment`, `Mob.elem_circle`, `Mob.elem_polygon`: the drawn image is the image of the
  drawn set.
* `Mob.mem_bisector_iff`, `Mob.mem_bisector_vertical_iff`: the same for the perpendicular bisector.
* `Mob.elem_segment_ofSL`, `Mob.elem_circle_ofSL`, `Mob.elem_polygon_ofSL`: the same for
  `SL(2, ℤ)`.
* `Modular.mem_drawTileImage_iff`: the drawn image of a tile is the image of the border of the tile.
-/

open scoped MatrixGroups Modular Pointwise UpperHalfPlane

namespace PILean.Hyperbolic

open PILean.Picture PILean.Exact Vec RealScalar PathTrace

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

namespace UHP

/-! ### The action keeps the distances -/

/-- **The isometry.** A matrix of positive determinant keeps the distances of `ℍ`. -/
theorem dist_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z w : ℍ) :
    dist (g • z) (g • w) = dist z w := by
  have hz := UpperHalfPlane.normSq_denom_pos g z.im_ne_zero
  have hw := UpperHalfPlane.normSq_denom_pos g w.im_ne_zero
  have dz := UpperHalfPlane.denom_ne_zero g z
  have dw := UpperHalfPlane.denom_ne_zero g w
  have e : ((g • z : ℍ) : ℂ) - (g • w : ℍ) = (g.det.val : ℂ) * (z - w) /
      (UpperHalfPlane.denom g z * UpperHalfPlane.denom g w) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, UpperHalfPlane.coe_smul_of_det_pos hg,
      div_sub_div _ _ dz dw]
    congr 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom]
    push_cast
    ring
  rw [dist_eq_iff_cosh, UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist, Complex.dist_eq,
    Complex.dist_eq, e, Complex.sq_norm, Complex.sq_norm, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, UpperHalfPlane.im_smul_eq_div_normSq,
    UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
  have := z.im_pos
  have := w.im_pos
  field_simp

theorem det_toGL_pos (m : Mob K) (h : 0 < val m.det) : 0 < (toGL m h).det.val := by
  change 0 < Matrix.det !![val m.a, val m.b; val m.c, val m.d]
  rw [Matrix.det_fin_two_of]
  simpa [Mob.det] using h

/-- The image of a drawn point above the axis is above the axis. -/
theorem act_im_pos (m : Mob K) (h : 0 < val m.det) {p : K × K} (hp : 0 < val p.2) :
    0 < val (m.act p).2 := by
  rw [← point_im, ← coe_smul_eq_act m h p hp]
  exact UpperHalfPlane.im_pos _

/-- The image of a drawn point is its image under Mathlib's action (`UHP.coe_smul_eq_act`), as an
equality in `ℍ`. -/
theorem toHalfPlane_act (m : Mob K) (h : 0 < val m.det) (p : K × K) (hp : 0 < val p.2) :
    toHalfPlane (m.act p) (act_im_pos m h hp) = toGL m h • toHalfPlane p hp :=
  UpperHalfPlane.ext (coe_smul_eq_act m h p hp).symm

/-- Different points above the axis have different images. -/
theorem act_ne (m : Mob K) (h : 0 < val m.det) {p q : K × K} (hp : 0 < val p.2) (hq : 0 < val q.2)
    (hpq : p ≠ q) : m.act p ≠ m.act q := by
  intro e
  apply hpq
  have e' : toGL m h • toHalfPlane p hp = toGL m h • toHalfPlane q hq := by
    apply UpperHalfPlane.ext
    rw [coe_smul_eq_act, coe_smul_eq_act, e]
  have e2 := congrArg ((↑) : ℍ → ℂ) (smul_left_cancel _ e')
  exact Prod.ext (val_injective (congrArg Complex.re e2)) (val_injective (congrArg Complex.im e2))

/-! ### Powers -/

theorem det_mul (m n : Mob K) : val (m.mul n).det = val m.det * val n.det := by
  simp only [Mob.det, Mob.mul, val_sub, val_add, val_mul]
  ring

theorem det_pow_pos (m : Mob K) (h : 0 < val m.det) : ∀ n, 0 < val (m.pow n).det
  | 0 => by simp [Mob.pow, Mob.det]
  | n + 1 => by
    rw [Mob.pow, det_mul]
    exact mul_pos (det_pow_pos m h n) h

theorem det_inv_pos (m : Mob K) (h : 0 < val m.det) : 0 < val m.inv.det := by
  have e : val m.inv.det = (val m.det)⁻¹ := by
    have h' := h.ne'
    simp only [Mob.det, Mob.inv, val_sub, val_mul, val_div, val_neg] at h' ⊢
    field_simp
  rw [e]
  exact inv_pos.2 h

theorem det_zpow_pos (m : Mob K) (h : 0 < val m.det) : ∀ k, 0 < val (m.zpow k).det
  | .ofNat n => det_pow_pos m h n
  | .negSucc n => det_inv_pos _ (det_pow_pos m h (n + 1))

theorem toGL_mul (m n : Mob K) (hm : 0 < val m.det) (hn : 0 < val n.det)
    (h : 0 < val (m.mul n).det) : toGL (m.mul n) h = toGL m hm * toGL n hn := by
  apply Units.ext
  change !![val _, val _; val _, val _] =
    !![val m.a, val m.b; val m.c, val m.d] * !![val n.a, val n.b; val n.c, val n.d]
  simp [Mob.mul]

theorem toGL_pow (m : Mob K) (h : 0 < val m.det) :
    ∀ n, toGL (m.pow n) (det_pow_pos m h n) = toGL m h ^ n
  | 0 => by
    apply Units.ext
    change !![val _, val _; val _, val _] = 1
    simp [Mob.pow, Matrix.one_fin_two]
  | n + 1 => by
    rw [pow_succ, ← toGL_pow m h n]
    exact toGL_mul _ _ _ _ _

theorem toGL_inv (m : Mob K) (h : 0 < val m.det) : toGL m.inv (det_inv_pos m h) = (toGL m h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply Units.ext
  change !![val _, val _; val _, val _] * !![val m.a, val m.b; val m.c, val m.d] = 1
  have h' := h.ne'
  have hd : val m.a * val m.d - val m.b * val m.c = val m.det := by simp [Mob.det]
  simp only [Mob.inv, val_div, val_neg, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr <;> field_simp
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

/-- **The powers.** The matrix `m.zpow k` is the power `k` of `m` in `GL(2, ℝ)`. -/
theorem toGL_zpow (m : Mob K) (h : 0 < val m.det) :
    ∀ k : ℤ, toGL (m.zpow k) (det_zpow_pos m h k) = toGL m h ^ k
  | .ofNat n => by
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← toGL_pow m h n]
    rfl
  | .negSucc n => by
    rw [zpow_negSucc, ← toGL_pow m h (n + 1)]
    exact toGL_inv _ _

/-! ### The drawn sets are inside the half-plane -/

/-- The ends of a side that is not vertical are on one circle about its center. -/
theorem norm_sub_center {p q : K × K} (h : val p.1 ≠ val q.1) :
    ‖point q - point ((Geodesic.through p q).center, zero)‖ =
      ‖point p - point ((Geodesic.through p q).center, zero)‖ := by
  have hv : (Geodesic.through p q).vertical = false := by
    rw [Geodesic.vertical, Geodesic.through, isZero_eq_false_iff, val_sub]
    exact sub_ne_zero.2 (Ne.symm h)
  have ha : val q.1 - val p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hc : 2 * (val q.1 - val p.1) * val (Geodesic.through p q).center =
      val q.1 ^ 2 + val q.2 ^ 2 - (val p.1 ^ 2 + val p.2 ^ 2) := by
    rw [Geodesic.center, hv]
    simp only [Bool.false_eq_true, ite_false, Geodesic.through, val_div, val_mul, val_neg, val_sub,
      val_add, val_ofRat]
    push_cast
    field_simp
    ring
  rw [norm_sub_eq_iff]
  simp only [point_re, point_im, val_zero, sub_zero]
  linear_combination -hc

/-- A side between two points above the axis is above the axis. -/
theorem sideTrace_im_pos {p q : K × K} (hp : 0 < val p.2) (hq : 0 < val q.2) {z : ℂ}
    (hz : z ∈ sideTrace p q) : 0 < z.im := by
  by_cases h : val p.1 = val q.1
  · have hv : (Geodesic.through p q).vertical = true := by
      rw [Geodesic.vertical, Geodesic.through, isZero_iff, val_sub, h, sub_self]
    rw [sideTrace, segsTo, ite_eq_left hv] at hz
    simp only [segs, Set.union_empty] at hz
    have h2 := ((mem_vertical_segment h).1 hz).2
    exact (lt_min hp hq).trans_le h2.1
  · have hv : (Geodesic.through p q).vertical = false := by
      rw [Geodesic.vertical, Geodesic.through, isZero_eq_false_iff, val_sub]
      exact sub_ne_zero.2 (Ne.symm h)
    have hqc := norm_sub_center h
    rw [sideTrace, segsTo, hv] at hz
    simp only [Bool.false_eq_true, ite_false, segs, Set.union_empty] at hz
    -- a point of the arc between two points of the same circle, all above its center
    have key : ∀ {a b : ℂ}, 0 < a.im → 0 < b.im → b.re < a.re →
        ‖b - point ((Geodesic.through p q).center, zero)‖ =
          ‖a - point ((Geodesic.through p q).center, zero)‖ →
        z ∈ arc (point ((Geodesic.through p q).center, zero)) a b true → 0 < z.im := by
      intro a b ha hb hlt e hz
      obtain ⟨h1, h2, h3, h4⟩ := (mem_arc_iff_re e hlt (by simpa using ha.le)
        (by simpa using hb.le)).1 hz
      rw [norm_sub_eq_iff] at e h1
      simp only [point_re, point_im, val_zero, sub_zero] at e h1 h2
      refine lt_of_le_of_ne h2 fun h0 => ?_
      rw [← h0] at h1
      have := mul_pos ha ha
      have := mul_pos hb hb
      rcases le_total 0 (z.re - val (Geodesic.through p q).center) with h5 | h5 <;> nlinarith
    rcases lt_or_gt_of_ne h with hlt | hlt
    · rw [show Scalar.pos (p.1 - q.1) = false by simpa using hlt.le, arc_false] at hz
      exact key hq hp hlt hqc.symm hz
    · rw [show Scalar.pos (p.1 - q.1) = true by simpa using hlt] at hz
      exact key hp hq hlt hqc hz

/-- The points of a drawn segment, as a side of a polygon. -/
theorem elem_segment_eq (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2) :
    elem (UHP.segment p q) = sideTrace p q := by
  have h : ([p, q].all fun p => !Scalar.pos (-p.2)) = true := by simp [hp.le, hq.le]
  have := segs_segsTo_append p q [] (point p)
  simp only [List.append_nil] at this
  rw [UHP.segment, h]
  change path (.segs (.move (.pt p) :: segsTo p q)) = _
  rw [path, segs, this]
  simp [segs]

/-- **The segment** (`UHP.mem_segment_iff`), as an equality of sets of `ℂ`: a drawn segment is
inside `ℍ`. -/
theorem elem_segment (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2) :
    elem (UHP.segment p q) = ((↑) : ℍ → ℂ) '' {z | dist (toHalfPlane p hp) z +
      dist z (toHalfPlane q hq) = dist (toHalfPlane p hp) (toHalfPlane q hq)} := by
  ext z
  constructor
  · intro hz
    have h0 : 0 < z.im := sideTrace_im_pos hp hq (by rwa [← elem_segment_eq p q hp hq])
    exact ⟨⟨z, h0⟩, (mem_segment_iff p q hp hq ⟨z, h0⟩).1 hz, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_segment_iff p q hp hq w).2 hw

/-- The sides of the open polygon with the first vertex `p` and the other vertices `ps`. -/
noncomputable def sidesTrace (p : K × K) : List (K × K) → Set ℂ
  | [] => ∅
  | q :: ps => sideTrace p q ∪ sidesTrace q ps

omit [AllNormal K] in
theorem segs_sides (l : List (Seg (Coord K))) (start : ℂ) : ∀ (ps : List (K × K)) (p : K × K),
    segs ((((p :: ps).zip ps).flatMap fun s => segsTo s.1 s.2) ++ l) (point p) start =
      sidesTrace p ps ∪ segs l (point ((p :: ps).getLast (by simp))) start
  | [], p => by simp [sidesTrace]
  | q :: ps, p => by
    rw [List.zip_cons_cons, List.flatMap_cons, List.append_assoc, segs_segsTo_append,
      segs_sides l start ps q, sidesTrace, Set.union_assoc,
      List.getLast_cons (a := p) (List.cons_ne_nil q ps)]

/-- The points of a drawn polygon: its sides, from each vertex to the next and from the last to the
first. -/
theorem elem_polygon (p : K × K) (ps : List (K × K)) (h : ∀ q ∈ p :: ps, 0 < val q.2) :
    elem (UHP.polygon (p :: ps)) = sidesTrace p ps ∪
      (sideTrace ((p :: ps).getLast (by simp)) p ∪ {point p}) := by
  have h1 : ((p :: ps).map UHP.Vertex.at_).all UHP.Vertex.ok = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, UHP.Vertex.ok]
    intro q hq
    simpa using (h q hq).le
  have h2 : ((p :: ps).map UHP.Vertex.at_).filter (·.point?.isNone) = [] := by
    rw [List.filter_eq_nil_iff, List.forall_mem_map]
    exact fun _ _ => Bool.false_ne_true
  have h3 : ((p :: ps).map UHP.Vertex.at_).takeWhile (·.point?.isSome) =
      (p :: ps).map UHP.Vertex.at_ := by
    rw [List.takeWhile_map]
    simpa using congrArg (List.map UHP.Vertex.at_) (List.takeWhile_append_of_pos
      (p := (fun x : UHP.Vertex K => x.point?.isSome) ∘ UHP.Vertex.at_) (l₁ := p :: ps) (l₂ := [])
      fun _ _ => rfl)
  have h4 : ((p :: ps).map UHP.Vertex.at_).filterMap UHP.Vertex.point? = p :: ps := by
    rw [List.filterMap_map]
    exact List.filterMap_some
  have e : polygonPath ((p :: ps).map UHP.Vertex.at_) (Scalar.ofRat 3) =
      .segs (.move (.pt p) :: (((p :: ps).zip ps).flatMap (fun s => segsTo s.1 s.2) ++
        (segsTo ((p :: ps).getLast (by simp)) p ++ [.close]))) := by
    have h5 : ((p :: ps).map UHP.Vertex.at_).drop (((p :: ps).map UHP.Vertex.at_).length + 1) =
        [] := List.drop_eq_nil_of_le (Nat.le_succ _)
    simp only [polygonPath, h3, h5, List.nil_append, h4,
      List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil p ps), ite_true, List.drop_succ_cons,
      List.drop_zero, List.append_assoc]
  rw [UHP.polygon, polygonOf, h1, h2]
  change path (polygonPath ((p :: ps).map UHP.Vertex.at_) (Scalar.ofRat 3)) = _
  rw [e, path, segs, segs_sides, segs_segsTo_append]
  simp [segs]

theorem sidesTrace_im_pos : ∀ (ps : List (K × K)) (p : K × K), (∀ q ∈ p :: ps, 0 < val q.2) →
    ∀ z ∈ sidesTrace p ps, 0 < z.im
  | [], _, _, _, hz => hz.elim
  | q :: ps, p, h, z, hz => by
    rcases hz with hz | hz
    · exact sideTrace_im_pos (h p (by simp)) (h q (by simp)) hz
    · exact sidesTrace_im_pos ps q (fun r hr => h r (List.mem_cons_of_mem _ hr)) z hz

/-- A drawn polygon is inside `ℍ`. -/
theorem elem_polygon_subset (vs : List (K × K)) (h : ∀ p ∈ vs, 0 < val p.2) :
    elem (UHP.polygon vs) ⊆ {z | 0 < z.im} := by
  cases vs with
  | nil => intro z hz; exact hz.elim
  | cons p ps =>
    rw [elem_polygon p ps h]
    rintro z (hz | hz | rfl)
    · exact sidesTrace_im_pos ps p h z hz
    · exact sideTrace_im_pos (h _ (List.getLast_mem _)) (h p (by simp)) hz
    · exact h p (by simp)

end UHP

namespace Mob

open UHP

/-! ### The drawn images -/

/-- A set of points of `ℍ` is the image of another set when the action takes the points of the one
to those of the other. -/
theorem eq_image {g : GL (Fin 2) ℝ} {A B : Set ℂ} (hB : B ⊆ {z | 0 < z.im})
    (h : ∀ w : ℍ, ((g • w : ℍ) : ℂ) ∈ B ↔ (w : ℂ) ∈ A) :
    B = ((↑) : ℍ → ℂ) '' (g • ((↑) ⁻¹' A : Set ℍ)) := by
  ext z
  constructor
  · intro hz
    refine ⟨⟨z, hB hz⟩, ⟨g⁻¹ • ⟨z, hB hz⟩, ?_, by simp⟩, rfl⟩
    exact (h _).1 (by simpa using hz)
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (h w).2 hw

/-- An element with a positive determinant and points above the axis is drawn. -/
theorem checked_eq (m : Mob K) (h : 0 < val m.det) {ps : List (K × K)}
    (hp : ∀ p ∈ ps, 0 < val p.2) (e : Elem K) : m.checked ps e = e := by
  have h1 : Scalar.pos m.det = true := by simpa using h
  have h2 : UHP.Impl.above ps = true := by
    simpa [UHP.Impl.above, List.all_eq_true] using fun a b => hp (a, b)
  simp [checked, h1, h2]

/-- A point is on the side from `p` to `q` exactly when its image is on the side between the
images of `p` and `q`. -/
theorem smul_mem_sideTrace (m : Mob K) (h : 0 < val m.det) (p q : K × K) (hp : 0 < val p.2)
    (hq : 0 < val q.2) (w : ℍ) : ((toGL m h • w : ℍ) : ℂ) ∈ sideTrace (m.act p) (m.act q) ↔
      (w : ℂ) ∈ sideTrace p q := by
  have hg := det_toGL_pos m h
  rw [mem_sideTrace_iff_dist _ _ (act_im_pos m h hp) (act_im_pos m h hq),
    mem_sideTrace_iff_dist p q hp hq, toHalfPlane_act m h p hp, toHalfPlane_act m h q hq,
    dist_smul hg, dist_smul hg, dist_smul hg]

/-- **The image of a segment.** The drawn image is the image of the drawn segment. -/
theorem elem_segment (m : Mob K) (h : 0 < val m.det) (p q : K × K) (hp : 0 < val p.2)
    (hq : 0 < val q.2) : elem (m.segment p q) =
      ((↑) : ℍ → ℂ) '' (toGL m h • ((↑) ⁻¹' elem (UHP.segment p q) : Set ℍ)) := by
  rw [Mob.segment, checked_eq m h (by simp [hp, hq]), elem_segment_eq p q hp hq,
    elem_segment_eq _ _ (act_im_pos m h hp) (act_im_pos m h hq)]
  exact eq_image (fun z hz => sideTrace_im_pos (act_im_pos m h hp) (act_im_pos m h hq) hz)
    (smul_mem_sideTrace m h p q hp hq)

/-- **The image of a circle.** The drawn image is the image of the drawn circle. -/
theorem elem_circle (m : Mob K) (h : 0 < val m.det) (o p : K × K) (ho : 0 < val o.2)
    (hp : 0 < val p.2) (hop : o ≠ p) : elem (m.circle o p) =
      ((↑) : ℍ → ℂ) '' (toGL m h • ((↑) ⁻¹' elem (UHP.circle o p) : Set ℍ)) := by
  have hg := det_toGL_pos m h
  rw [Mob.circle, checked_eq m h (by simp [ho, hp]), UHP.elem_circle o p ho hp hop,
    UHP.elem_circle _ _ (act_im_pos m h ho) (act_im_pos m h hp) (act_ne m h ho hp hop)]
  refine eq_image ?_ fun w => ?_
  · rintro _ ⟨w, -, rfl⟩
    exact w.im_pos
  · rw [UpperHalfPlane.coe_injective.mem_set_image, UpperHalfPlane.coe_injective.mem_set_image,
      Metric.mem_sphere, Metric.mem_sphere, toHalfPlane_act m h o ho, toHalfPlane_act m h p hp,
      dist_smul hg, dist_smul hg]

/-- **The image of a polygon.** The drawn image is the image of the drawn sides. -/
theorem elem_polygon (m : Mob K) (h : 0 < val m.det) (vs : List (K × K))
    (hv : ∀ p ∈ vs, 0 < val p.2) : elem (m.polygon vs) =
      ((↑) : ℍ → ℂ) '' (toGL m h • ((↑) ⁻¹' elem (UHP.polygon vs) : Set ℍ)) := by
  have hv' : ∀ p ∈ vs.map m.act, 0 < val p.2 := by
    simp only [List.forall_mem_map]
    exact fun p hp => act_im_pos m h (hv p hp)
  rw [Mob.polygon, checked_eq m h hv]
  refine eq_image (elem_polygon_subset _ hv') fun w => ?_
  cases vs with
  | nil => exact Iff.rfl
  | cons p ps =>
    rw [List.map_cons] at hv' ⊢
    rw [UHP.elem_polygon p ps hv, UHP.elem_polygon _ _ hv']
    have sides : ∀ (ps : List (K × K)) (p : K × K), (∀ q ∈ p :: ps, 0 < val q.2) →
        (((toGL m h • w : ℍ) : ℂ) ∈ sidesTrace (m.act p) (ps.map m.act) ↔
          (w : ℂ) ∈ sidesTrace p ps) := by
      intro ps
      induction ps with
      | nil => exact fun _ _ => Iff.rfl
      | cons q ps ih =>
        intro p hp
        exact or_congr (smul_mem_sideTrace m h p q (hp p (by simp)) (hp q (by simp)) w)
          (ih q fun r hr => hp r (List.mem_cons_of_mem _ hr))
    have last : (m.act p :: ps.map m.act).getLast (by simp) =
        m.act ((p :: ps).getLast (by simp)) := by
      simp only [← List.map_cons]
      exact List.getLast_map _
    rw [last]
    refine or_congr (sides ps p hv) (or_congr (smul_mem_sideTrace m h _ _
      (hv _ (List.getLast_mem _)) (hv p (by simp)) w) ?_)
    have hp := hv p (by simp)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, ← coe_smul_eq_act m h p hp,
      ← coe_toHalfPlane p hp, UpperHalfPlane.coe_injective.eq_iff,
      UpperHalfPlane.coe_injective.eq_iff, smul_left_cancel_iff]

/-- **The image of a perpendicular bisector.** For images at different heights whose bisector has
its ends in the field, the drawn half circle is the image of the points at equal distances from `p`
and `q`. -/
theorem mem_bisector_iff (m : Mob K) (h : 0 < val m.det) (p q : K × K) (hp : 0 < val p.2)
    (hq : 0 < val q.2) (hv : val (m.act p).2 ≠ val (m.act q).2)
    (he : (Geodesic.bisector (m.act p) (m.act q)).ends?.isSome = true) (top : K) (z : ℍ) :
    (z : ℂ) ∈ elem (m.bisector p q top) ↔
      z ∈ toGL m h • {w | dist w (toHalfPlane p hp) = dist w (toHalfPlane q hq)} := by
  have hg := det_toGL_pos m h
  obtain ⟨w, rfl⟩ : ∃ w, z = toGL m h • w := ⟨(toGL m h)⁻¹ • z, by simp⟩
  rw [Mob.bisector, checked_eq m h (by simp [hp, hq]),
    mem_geodesic_bisector_iff _ _ (act_im_pos m h hp) (act_im_pos m h hq) hv he,
    toHalfPlane_act m h p hp, toHalfPlane_act m h q hq, dist_smul hg, dist_smul hg,
    Set.smul_mem_smul_set_iff, Set.mem_ofPred_eq]

/-- **The image of a perpendicular bisector** that is a vertical line, up to the height `top`. -/
theorem mem_bisector_vertical_iff (m : Mob K) (h : 0 < val m.det) (p q : K × K) (hp : 0 < val p.2)
    (hq : 0 < val q.2) (hv : val (m.act p).2 = val (m.act q).2) (hpq : p ≠ q) {top : K}
    (ht : 0 < val top) (z : ℍ) : (z : ℂ) ∈ elem (m.bisector p q top) ↔
      z ∈ toGL m h • {w | dist w (toHalfPlane p hp) = dist w (toHalfPlane q hq)} ∧
        z.im ≤ val top := by
  have hg := det_toGL_pos m h
  have hne : val (m.act p).1 ≠ val (m.act q).1 := fun e =>
    act_ne m h hp hq hpq (Prod.ext (val_injective e) (val_injective hv))
  obtain ⟨w, rfl⟩ : ∃ w, z = toGL m h • w := ⟨(toGL m h)⁻¹ • z, by simp⟩
  rw [Mob.bisector, checked_eq m h (by simp [hp, hq]),
    mem_geodesic_bisector_vertical_iff _ _ (act_im_pos m h hp) (act_im_pos m h hq) hv hne ht,
    toHalfPlane_act m h p hp, toHalfPlane_act m h q hq, dist_smul hg, dist_smul hg,
    Set.smul_mem_smul_set_iff, Set.mem_ofPred_eq]

/-! ### The group `SL(2, ℤ)` -/

/-- The matrix over the field of the picture for an element of `SL(2, ℤ)`. -/
def ofSL {K : Type} [Scalar K] (g : SL(2, ℤ)) : Mob K := .ofInt (Modular.ofSL g)

theorem det_ofSL (g : SL(2, ℤ)) : 0 < val (ofSL g : Mob K).det := by
  have := Modular.det_cast g
  simp only [ofSL, Mob.ofInt, Modular.ofSL, Mob.det, val_sub, val_mul, val_ofRat]
  push_cast
  rw [this]
  exact one_pos

/-- The matrix acts as the element of `SL(2, ℤ)`. -/
theorem toGL_ofSL (g : SL(2, ℤ)) : toGL (ofSL g : Mob K) (det_ofSL g) = (g : GL (Fin 2) ℝ) := by
  apply Units.ext
  change !![val _, val _; val _, val _] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofSL, Mob.ofInt, Modular.ofSL]

/-- **The image of a segment under `SL(2, ℤ)`.** -/
theorem elem_segment_ofSL (g : SL(2, ℤ)) (p q : K × K) (hp : 0 < val p.2) (hq : 0 < val q.2) :
    elem ((ofSL g).segment p q) =
      ((↑) : ℍ → ℂ) '' (g • ((↑) ⁻¹' elem (UHP.segment p q) : Set ℍ)) := by
  rw [elem_segment _ (det_ofSL g) p q hp hq, toGL_ofSL]
  rfl

/-- **The image of a circle under `SL(2, ℤ)`.** -/
theorem elem_circle_ofSL (g : SL(2, ℤ)) (o p : K × K) (ho : 0 < val o.2) (hp : 0 < val p.2)
    (hop : o ≠ p) : elem ((ofSL g).circle o p) =
      ((↑) : ℍ → ℂ) '' (g • ((↑) ⁻¹' elem (UHP.circle o p) : Set ℍ)) := by
  rw [elem_circle _ (det_ofSL g) o p ho hp hop, toGL_ofSL]
  rfl

/-- **The image of a polygon under `SL(2, ℤ)`.** -/
theorem elem_polygon_ofSL (g : SL(2, ℤ)) (vs : List (K × K)) (hv : ∀ p ∈ vs, 0 < val p.2) :
    elem ((ofSL g).polygon vs) =
      ((↑) : ℍ → ℂ) '' (g • ((↑) ⁻¹' elem (UHP.polygon vs) : Set ℍ)) := by
  rw [elem_polygon _ (det_ofSL g) vs hv, toGL_ofSL]
  rfl

end Mob

/-! ### Tiles of the modular tessellation -/

namespace Modular

/-- The image under `g` of the tile `h • 𝒟`, where `𝒟` is Mathlib's fundamental domain of
`SL(2, ℤ)`. An image that goes to infinity is cut at the height `top` (`Modular.drawTile`). -/
def drawTileImage (g h : SL(2, ℤ)) (top : QSqrt 3 := Scalar.ofRat 2) : Elem (QSqrt 3) :=
  drawTile (mul (ofSL g) (ofSL h)) top

/-- **The drawn tile.** The outline that `Modular.drawTile` draws for `h` has, above the axis, the
points of the border of `h • 𝒟`, up to the height `top` for a tile that goes to infinity. -/
theorem mem_drawTile_iff (h : SL(2, ℤ)) {top : QSqrt 3} (ht : 1 < val top) (z : ℍ) :
    (z : ℂ) ∈ elem (drawTile (ofSL h) top) ↔
      z ∈ h • (𝒟 \ 𝒟ᵒ : Set ℍ) ∧ (h 1 0 = 0 → z.im ≤ val top) := by
  rw [← mem_path_tile h ht, drawTile, det_ofSL]
  rfl

/-- **The image of a tile.** The drawn outline has, above the axis, the points of the image under
`g` of the border of `h • 𝒟`, up to the height `top` for an image that goes to infinity. -/
theorem mem_drawTileImage_iff (g h : SL(2, ℤ)) {top : QSqrt 3} (ht : 1 < val top) (z : ℍ) :
    (z : ℂ) ∈ elem (drawTileImage g h top) ↔
      z ∈ g • h • (𝒟 \ 𝒟ᵒ : Set ℍ) ∧ ((g * h) 1 0 = 0 → z.im ≤ val top) := by
  rw [drawTileImage, ← ofSL_mul, mem_drawTile_iff (g * h) ht, mul_smul]

/-- **The image of the drawn tile.** When neither the tile nor its image goes to infinity, the drawn
image has, above the axis, the points of the image of the drawn tile. -/
theorem mem_drawTileImage_iff_mem_drawTile (g h : SL(2, ℤ)) (h1 : h 1 0 ≠ 0)
    (h2 : (g * h) 1 0 ≠ 0) {top : QSqrt 3} (ht : 1 < val top) (z : ℍ) :
    (z : ℂ) ∈ elem (drawTileImage g h top) ↔
      z ∈ g • ((↑) ⁻¹' elem (drawTile (ofSL h) top) : Set ℍ) := by
  rw [mem_drawTileImage_iff g h ht]
  obtain ⟨w, rfl⟩ : ∃ w, z = g • w := ⟨g⁻¹ • z, by simp⟩
  rw [Set.smul_mem_smul_set_iff, Set.smul_mem_smul_set_iff, Set.mem_preimage,
    mem_drawTile_iff h ht]
  simp only [h1, h2, false_imp_iff, and_true]

end Modular

end PILean.Hyperbolic
