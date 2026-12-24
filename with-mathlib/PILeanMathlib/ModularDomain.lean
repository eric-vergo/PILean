/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import PILean.Hyperbolic.Modular
import PILeanMathlib.HyperbolicSides

/-!
# Fundamental domains of subgroups of `SL(2, ℤ)`

`Modular.drawDomain Γ` draws a fundamental domain of a subgroup `Γ` of `SL(2, ℤ)` in the upper
half-plane, and `Modular.drawDomainDisk Γ` draws it in the disk:

```
def domain : Picture (QSqrt 3) where
  elems := [Modular.drawDomainDisk (Gamma 3), Disk.boundary]
```

The group is that of Mathlib, and it needs a test of membership (`DecidablePred (· ∈ Γ)`). There is
one here for `Gamma0 N`, `Gamma1 N`, `Gamma N`, the whole group `⊤` and the intersection `Γ ⊓ Δ` of
two subgroups that have a test. For another subgroup, give an instance:

```
instance : DecidablePred (· ∈ myGroup) := fun _ => decidable_of_iff _ mem_myGroup.symm
```

`Picture.toSvg`, which writes the picture, needs `import PILean`.

The domain consists of tiles `g • 𝒟`, where `𝒟` is Mathlib's fundamental domain `ModularGroup.fd` of
the whole group and `g` is in a list of matrices, one of each coset of `Γ`, up to the sign. The list
has the matrices that are products of at most `depth` generators. A group of a large index needs a
larger `depth`: when the list is not complete, the picture has a problem.

## Main definitions

* `Modular.ofSL`: the matrix of the core for an element of `SL(2, ℤ)`.
* `Modular.domainTiles`: the matrices of the tiles.
* `Modular.isDomain`: the finite check of a list of tiles.
* `Modular.drawDomain`, `Modular.drawDomainDisk`: the elements of a picture.
* `Disk.cayley`: the map `z ↦ (z - i) / (z + i)` from `ℍ` to `𝔻`.

## Main results

* `Modular.mem_path_tile`: the outline drawn for `g` consists of the points of `g • (𝒟 \ 𝒟ᵒ)`.
* `Modular.mem_path_tileDisk`: the same in the disk.
* `Modular.isDomain_spec`: a list that passes the check is a fundamental domain of `Γ`.
* `Modular.drawDomain_spec`, `Modular.drawDomainDisk_spec`: what the elements draw.
-/

open scoped MatrixGroups Modular Pointwise

namespace PILean.Hyperbolic

open PILean.Picture PILean.Exact Vec RealScalar PathTrace UpperHalfPlane ModularGroup

namespace Modular

/-! ### The region and the border of a tile -/

/-- The matrix of an element of `SL(2, ℤ)`. -/
def ofSL (g : SL(2, ℤ)) : Mob ℤ := ⟨g 0 0, g 0 1, g 1 0, g 1 1⟩

/-- The three sides of the domain, as forms that are not negative on it. -/
def domainSides : List (UHP.Geodesic ℚ) := [⟨1, 0, -1⟩, ⟨0, 1, 1 / 2⟩, ⟨0, -1, 1 / 2⟩]

/-- The three sides of the tile of `m`. -/
def tileSides (m : Mob ℤ) : List (UHP.Geodesic ℚ) := domainSides.map (·.act (Mob.ofInt m))

theorem det_cast (g : SL(2, ℤ)) : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

theorem mem_fd_iff (z : ℍ) : z ∈ 𝒟 ↔ ∀ s ∈ domainSides, 0 ≤ s.form z := by
  simp only [domainSides, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    UHP.Geodesic.form, val_rat]
  rw [ModularGroup.fd, Set.mem_ofPred_eq, abs_le, Complex.normSq_apply]
  push_cast
  simp only [coe_re, coe_im]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mem_fdo_iff (z : ℍ) : z ∈ 𝒟ᵒ ↔ ∀ s ∈ domainSides, 0 < s.form z := by
  simp only [domainSides, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    UHP.Geodesic.form, val_rat]
  rw [ModularGroup.fdo, Set.mem_ofPred_eq, abs_lt, Complex.normSq_apply]
  push_cast
  simp only [coe_re, coe_im]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The form of a side moved by `g`, at a point moved by `g`. -/
theorem form_act (g : SL(2, ℤ)) (s : UHP.Geodesic ℚ) (z : ℍ) :
    (s.act (Mob.ofInt (ofSL g))).form (g • z : ℍ) = s.form z / Complex.normSq (denom g z) := by
  have hd := det_cast g
  have h0 : Complex.normSq (denom g z) ≠ 0 := normSq_denom_ne_zero _ z.im_ne_zero
  have hn : denom g z = (g 1 0 : ℂ) * z + g 1 1 := rfl
  have e : ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / denom g z := by
    rw [coe_specialLinearGroup_apply, hn]
    simp
  have hN : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ) * z.re + g 1 1) ^ 2 + ((g 1 0 : ℝ) * z.im) ^ 2 := by
    rw [hn, Complex.normSq_apply]
    simp
    ring
  have hre : ((g • z : ℍ) : ℂ).re = (((g 0 0 : ℝ) * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) +
      g 0 0 * g 1 0 * z.im ^ 2) / Complex.normSq (denom g z) := by
    rw [e, Complex.div_re, ← add_div, hn]
    congr 1
    simp
    ring
  have hns : ((g • z : ℍ) : ℂ).re ^ 2 + ((g • z : ℍ) : ℂ).im ^ 2 =
      (((g 0 0 : ℝ) * z.re + g 0 1) ^ 2 + ((g 0 0 : ℝ) * z.im) ^ 2) /
        Complex.normSq (denom g z) := by
    rw [sq, sq, ← Complex.normSq_apply, e, Complex.normSq_div]
    congr 1
    rw [Complex.normSq_apply]
    simp
    ring
  unfold UHP.Geodesic.form
  rw [hns, hre]
  field_simp
  rw [hN]
  simp only [UHP.Geodesic.act, Mob.ofInt, ofSL, Scalar.ofRat, id, val_rat, coe_re, coe_im]
  push_cast
  linear_combination (s.a * (z.re ^ 2 + z.im ^ 2) + s.b * z.re + s.c : ℝ) *
    ((g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 + 1) * hd

/-- **The region of a tile**: the image of Mathlib's fundamental domain under `g` is where the
forms of the three sides of the tile are not negative. -/
theorem mem_smul_fd_iff (g : SL(2, ℤ)) (z : ℍ) :
    z ∈ g • (𝒟 : Set ℍ) ↔ ∀ s ∈ tileSides (ofSL g), 0 ≤ s.form z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = g • w := ⟨g⁻¹ • z, by simp⟩
  rw [Set.smul_mem_smul_set_iff, mem_fd_iff]
  simp only [tileSides, List.forall_mem_map]
  refine forall₂_congr fun s _ => ?_
  have : 0 < Complex.normSq (denom g w) := normSq_denom_pos _ w.im_ne_zero
  rw [form_act, le_div_iff₀ this, zero_mul]

theorem mem_smul_fdo_iff (g : SL(2, ℤ)) (z : ℍ) :
    z ∈ g • (𝒟ᵒ : Set ℍ) ↔ ∀ s ∈ tileSides (ofSL g), 0 < s.form z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = g • w := ⟨g⁻¹ • z, by simp⟩
  rw [Set.smul_mem_smul_set_iff, mem_fdo_iff]
  simp only [tileSides, List.forall_mem_map]
  refine forall₂_congr fun s _ => ?_
  have : 0 < Complex.normSq (denom g w) := normSq_denom_pos _ w.im_ne_zero
  rw [form_act, lt_div_iff₀ this, zero_mul]

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

/-- **The action**: the image of a drawn point is the image under Mathlib's action. -/
theorem point_act (g : SL(2, ℤ)) (p : K × K) (z : ℍ) (h : point p = z) :
    point ((Mob.ofInt (ofSL g) : Mob K).act p) = (g • z : ℍ) := by
  have hd := det_cast g
  have h1 : val p.1 = z.re := congrArg Complex.re h
  have h2 : val p.2 = z.im := congrArg Complex.im h
  have hD := normSq_denom_ne_zero (g : GL (Fin 2) ℝ) z.im_ne_zero
  have hn : denom g z = (g 1 0 : ℂ) * z + g 1 1 := rfl
  have hN : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ) * z.re + g 1 1) * ((g 1 0 : ℝ) * z.re + g 1 1) +
        (g 1 0 : ℝ) * z.im * ((g 1 0 : ℝ) * z.im) := by
    rw [hn, Complex.normSq_apply]
    simp
  rw [coe_specialLinearGroup_apply]
  change _ = _ at hN
  rw [hN] at hD
  apply Complex.ext <;>
  simp only [point_re, point_im, ofSL, Mob.act, Mob.ofInt, Mob.denom, Mob.det, val_add, val_sub,
    val_mul, val_div, val_ofRat, h1, h2, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, algebraMap_int_eq,
    eq_intCast, Complex.ofReal_intCast, Complex.intCast_re, Complex.intCast_im,
    Rat.cast_intCast, coe_re, coe_im]
  · rw [← add_div]
    congr 1 <;> ring
  · rw [← sub_div]
    congr 1 <;> ring


omit [AllNormal K] in
/-- The form of a side moved by `g`, at the ideal vertex `a / c` of its tile. -/
theorem form_cusp (g : SL(2, ℤ)) (s : UHP.Geodesic ℚ) (h : g 1 0 ≠ 0) {p : K × K}
    (h1 : val p.1 = g 0 0 / g 1 0) (h2 : val p.2 = 0) :
    (s.act (Mob.ofInt (ofSL g))).form (point p) = s.a / (g 1 0 : ℝ) ^ 2 := by
  have hd := det_cast g
  have hc : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [UHP.Geodesic.form, point_re, point_im, h1, h2, UHP.Geodesic.act, Mob.ofInt, ofSL,
    Scalar.ofRat, id, val_rat]
  push_cast
  field_simp
  linear_combination (s.a : ℝ) * ((g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 + 1) * hd

/-! ### The outline of a tile in the half-plane -/

/-- The left finite vertex of the domain. -/
def leftVertex : QSqrt 3 × QSqrt 3 := (⟨-1 / 2, 0⟩, ⟨0, 1 / 2⟩)

/-- The right finite vertex of the domain. -/
def rightVertex : QSqrt 3 × QSqrt 3 := (⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩)

theorem sqrt_three_sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The left finite vertex as a point of `ℍ`. -/
noncomputable def leftPoint : ℍ := ⟨point leftVertex, by simp [leftVertex, val_qsqrt]⟩

/-- The right finite vertex as a point of `ℍ`. -/
noncomputable def rightPoint : ℍ := ⟨point rightVertex, by simp [rightVertex, val_qsqrt]⟩

theorem denom_ne (g : SL(2, ℤ)) (p : K × K) (h : 0 < val p.2) :
    Scalar.isZero ((Mob.ofInt (ofSL g) : Mob K).denom p) = false := by
  rw [isZero_eq_false_iff]
  have hd := det_cast g
  simp only [ofSL, Mob.ofInt, Mob.denom, val_add, val_mul, val_ofRat, Rat.cast_intCast]
  intro h0
  have h1 : (g 1 0 : ℝ) * val p.2 = 0 := by nlinarith
  have h2 : (g 1 0 : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_right h.ne'
  rw [h2] at h0 hd
  have h3 : (g 1 1 : ℝ) = 0 := by nlinarith
  rw [h3] at hd
  simp at hd

theorem tile_eq (g : SL(2, ℤ)) : tile (ofSL g) =
    [.at_ ((Mob.ofInt (ofSL g) : Mob _).act leftVertex),
      .at_ ((Mob.ofInt (ofSL g) : Mob _).act rightVertex),
      if g 1 0 = 0 then .infinity
        else .at_ (Scalar.ofRat (g 0 0) / Scalar.ofRat (g 1 0), zero)] := by
  have hl := denom_ne g leftVertex leftPoint.im_pos
  have hr := denom_ne g rightVertex rightPoint.im_pos
  have h : Scalar.isZero (Mob.ofInt (ofSL g) : Mob (QSqrt 3)).c = decide (g 1 0 = 0) := by
    rw [Bool.eq_iff_iff, isZero_iff, decide_eq_true_iff]
    simp [Mob.ofInt, ofSL]
  simp only [tile, domain, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · exact ite_eq_right (by simpa [leftVertex] using hl)
  · exact ite_eq_right (by simpa [rightVertex] using hr)
  · change (if _ then _ else _) = _
    rw [h]
    simp [Mob.ofInt, ofSL]

/-- The side of the unit circle, a side of the tile of `g`. -/
def arcSide (g : SL(2, ℤ)) : UHP.Geodesic ℚ :=
  (⟨1, 0, -1⟩ : UHP.Geodesic ℚ).act (Mob.ofInt (ofSL g))

/-- The side of the line `x = -1/2`. -/
def leftSide (g : SL(2, ℤ)) : UHP.Geodesic ℚ :=
  (⟨0, 1, 1 / 2⟩ : UHP.Geodesic ℚ).act (Mob.ofInt (ofSL g))

/-- The side of the line `x = 1/2`. -/
def rightSide (g : SL(2, ℤ)) : UHP.Geodesic ℚ :=
  (⟨0, -1, 1 / 2⟩ : UHP.Geodesic ℚ).act (Mob.ofInt (ofSL g))

/-- The border of the tile of `g`: some side is zero and no side is negative. -/
theorem mem_border_iff (g : SL(2, ℤ)) (z : ℍ) : z ∈ g • (𝒟 \ 𝒟ᵒ : Set ℍ) ↔
    (0 ≤ (arcSide g).form z ∧ 0 ≤ (leftSide g).form z ∧ 0 ≤ (rightSide g).form z) ∧
      ((arcSide g).form z = 0 ∨ (leftSide g).form z = 0 ∨ (rightSide g).form z = 0) := by
  rw [Set.smul_set_sdiff, Set.mem_sdiff, mem_smul_fd_iff, mem_smul_fdo_iff]
  simp only [tileSides, domainSides, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  change (0 ≤ (arcSide g).form z ∧ 0 ≤ (leftSide g).form z ∧ 0 ≤ (rightSide g).form z) ∧
    ¬ (0 < (arcSide g).form z ∧ 0 < (leftSide g).form z ∧ 0 < (rightSide g).form z) ↔ _
  refine and_congr_right fun ⟨h1, h2, h3⟩ => ?_
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp only [h1, h2, h3, true_and, ne_eq]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨Ne.symm hc.1, Ne.symm hc.2.1, Ne.symm hc.2.2⟩
  · rintro (h | h | h) ⟨a, b, c⟩
    exacts [a h.symm, b h.symm, c h.symm]

/-- The forms of the sides at the two finite vertices of the tile. -/
theorem forms_vertices (g : SL(2, ℤ)) :
    let P := point ((Mob.ofInt (ofSL g) : Mob _).act leftVertex)
    let Q := point ((Mob.ofInt (ofSL g) : Mob _).act rightVertex)
    ((arcSide g).form P = 0 ∧ (leftSide g).form P = 0 ∧ 0 < (rightSide g).form P) ∧
      ((arcSide g).form Q = 0 ∧ 0 < (leftSide g).form Q ∧ (rightSide g).form Q = 0) := by
  have h3 := sqrt_three_sq
  dsimp only
  rw [point_act g leftVertex leftPoint rfl, point_act g rightVertex rightPoint rfl]
  unfold arcSide leftSide rightSide
  simp only [form_act]
  have hl : 0 < Complex.normSq (denom g leftPoint) := normSq_denom_pos _ leftPoint.im_ne_zero
  have hr : 0 < Complex.normSq (denom g rightPoint) := normSq_denom_pos _ rightPoint.im_ne_zero
  have e1 : (leftPoint : ℂ) = point leftVertex := rfl
  have e2 : (rightPoint : ℂ) = point rightVertex := rfl
  have v1 : (⟨1, 0, -1⟩ : UHP.Geodesic ℚ).form leftPoint = 0 := by
    rw [e1]
    simp [UHP.Geodesic.form, leftVertex, val_qsqrt]
    linear_combination h3 / 4
  have v2 : (⟨0, 1, 1 / 2⟩ : UHP.Geodesic ℚ).form leftPoint = 0 := by
    rw [e1]
    simp [UHP.Geodesic.form, leftVertex, val_qsqrt]
    norm_num
  have v3 : (⟨0, -1, 1 / 2⟩ : UHP.Geodesic ℚ).form leftPoint = 1 := by
    rw [e1]
    simp [UHP.Geodesic.form, leftVertex, val_qsqrt]
    norm_num
  have w1 : (⟨1, 0, -1⟩ : UHP.Geodesic ℚ).form rightPoint = 0 := by
    rw [e2]
    simp [UHP.Geodesic.form, rightVertex, val_qsqrt]
    linear_combination h3 / 4
  have w2 : (⟨0, 1, 1 / 2⟩ : UHP.Geodesic ℚ).form rightPoint = 1 := by
    rw [e2]
    simp [UHP.Geodesic.form, rightVertex, val_qsqrt]
    norm_num
  have w3 : (⟨0, -1, 1 / 2⟩ : UHP.Geodesic ℚ).form rightPoint = 0 := by
    rw [e2]
    simp [UHP.Geodesic.form, rightVertex, val_qsqrt]
  rw [v1, v2, v3, w1, w2, w3]
  simp [hl, hr]

omit [AllNormal K] in
theorem ne_of_form {m : UHP.Geodesic ℚ} {z w : ℂ} (hz : m.form z = 0) (hw : 0 < m.form w) :
    m.a ≠ 0 ∨ m.b ≠ 0 := by
  by_contra hc
  push Not at hc
  simp only [UHP.Geodesic.form, hc.1, hc.2] at hz hw
  simp only [val_rat, Rat.cast_zero, zero_mul, zero_add] at hz hw
  exact hw.ne' hz

theorem act_im_pos (g : SL(2, ℤ)) :
    0 < val ((Mob.ofInt (ofSL g) : Mob _).act leftVertex).2 ∧
      0 < val ((Mob.ofInt (ofSL g) : Mob _).act rightVertex).2 := by
  constructor
  · rw [← point_im, point_act g leftVertex leftPoint rfl]
    exact (g • leftPoint).im_pos
  · rw [← point_im, point_act g rightVertex rightPoint rfl]
    exact (g • rightPoint).im_pos

/-- The tile of a matrix that moves infinity: its drawn path has the points of the border. -/
theorem mem_path_tile_of_ne (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) (top : QSqrt 3) (z : ℍ) :
    (z : ℂ) ∈ path (UHP.polygonPath (tile (ofSL g)) top) ↔ z ∈ g • (𝒟 \ 𝒟ᵒ : Set ℍ) := by
  rw [mem_border_iff, tile_eq, ite_eq_right hc]
  obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩⟩ := forms_vertices g
  obtain ⟨hP, hQ⟩ := act_im_pos g
  generalize (Mob.ofInt (ofSL g) : Mob _).act leftVertex = P at *
  generalize (Mob.ofInt (ofSL g) : Mob _).act rightVertex = Q at *
  set R : QSqrt 3 × QSqrt 3 := (Scalar.ofRat (g 0 0) / Scalar.ofRat (g 1 0), zero) with hR
  have hR1 : val R.1 = g 0 0 / g 1 0 := by simp [hR]
  have hR2 : val R.2 = 0 := by simp [hR]
  have r1 : 0 < (arcSide g).form (point R) := by
    rw [arcSide, form_cusp g _ hc hR1 hR2]
    have : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    simp only [Rat.cast_one]
    positivity
  have r2 : (leftSide g).form (point R) = 0 := by
    rw [leftSide, form_cusp g _ hc hR1 hR2]
    simp
  have r3 : (rightSide g).form (point R) = 0 := by
    rw [rightSide, form_cusp g _ hc hR1 hR2]
    simp
  have hz : 0 < (z : ℂ).im := z.im_pos
  have e : UHP.polygonPath [.at_ P, .at_ Q, .at_ R] top =
      .segs (.move (.pt P) :: (UHP.segsTo P Q ++ (UHP.segsTo Q R ++ (UHP.segsTo R P ++
        [.close])))) := by
    simp [UHP.polygonPath, UHP.Vertex.point?]
  rw [e, path, segs, UHP.segs_segsTo_append, UHP.segs_segsTo_append, UHP.segs_segsTo_append]
  simp only [segs, segment_same, Set.union_empty, Set.mem_union, Set.mem_singleton_iff]
  rw [UHP.mem_sideTrace_iff hP.le hQ.le (ne_of_form p1 r1) p1 q1 p2 q2 q3 p3 hz,
    UHP.mem_sideTrace_iff hQ.le hR2.ge (ne_of_form q3 p3) q3 r3 q1 r1 r2 q2 hz,
    UHP.mem_sideTrace_iff hR2.ge hP.le (ne_of_form p2 q2) r2 p2 r3 p3 p1 r1 hz]
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | h)
    · exact ⟨⟨a.ge, b, c⟩, .inl a⟩
    · exact ⟨⟨b, c, a.ge⟩, .inr (.inr a)⟩
    · exact ⟨⟨c, a.ge, b⟩, .inr (.inl a)⟩
    · rw [h]
      exact ⟨⟨p1.ge, p2.ge, p3.le⟩, .inl p1⟩
  · rintro ⟨⟨a, b, c⟩, h | h | h⟩
    · exact .inl ⟨h, b, c⟩
    · exact .inr (.inr (.inl ⟨h, c, a⟩))
    · exact .inr (.inl ⟨h, a, b⟩)


/-- The border of the domain moved by `n` and cut at the height `t`, in coordinates. -/
theorem strip_border {n s t x y : ℝ} (ht : 1 < t) (hs : 0 < s) (h3 : s ^ 2 = 3) (hy : 0 < y) :
    ((x = -1 / 2 + n ∧ y ∈ Set.Icc (s / 2) t) ∨
      ((x - n) ^ 2 + y ^ 2 - 1 = 0 ∧ 0 ≤ x - n + 1 / 2 ∧ 0 ≤ -(x - n) + 1 / 2) ∨
      (x = 1 / 2 + n ∧ y ∈ Set.Icc (s / 2) t)) ↔
    ((0 ≤ (x - n) ^ 2 + y ^ 2 - 1 ∧ 0 ≤ x - n + 1 / 2 ∧ 0 ≤ -(x - n) + 1 / 2) ∧
      ((x - n) ^ 2 + y ^ 2 - 1 = 0 ∨ x - n + 1 / 2 = 0 ∨ -(x - n) + 1 / 2 = 0)) ∧ y ≤ t := by
  have key : 3 ≤ 4 * y ^ 2 → s / 2 ≤ y := fun h =>
    abs_le_of_sq_le_sq' (by nlinarith) hy.le |>.2
  constructor
  · rintro (⟨rfl, b, c⟩ | ⟨a, b, c⟩ | ⟨rfl, b, c⟩)
    · have : 3 ≤ 4 * y ^ 2 := by nlinarith
      exact ⟨⟨⟨by ring_nf; linarith, by linarith, by linarith⟩, .inr (.inl (by ring))⟩, c⟩
    · refine ⟨⟨⟨a.ge, b, c⟩, .inl a⟩, ?_⟩
      by_contra hc
      push Not at hc
      have : 1 < y ^ 2 := by nlinarith
      linarith [sq_nonneg (x - n)]
    · have : 3 ≤ 4 * y ^ 2 := by nlinarith
      exact ⟨⟨⟨by ring_nf; linarith, by linarith, by linarith⟩, .inr (.inr (by ring))⟩, c⟩
  · rintro ⟨⟨⟨a, b, c⟩, h | h | h⟩, ht'⟩
    · exact .inr (.inl ⟨h, b, c⟩)
    · obtain rfl : x = -1 / 2 + n := by linarith
      exact .inl ⟨rfl, key (by ring_nf at a ⊢; linarith), ht'⟩
    · obtain rfl : x = 1 / 2 + n := by linarith
      exact .inr (.inr ⟨rfl, key (by ring_nf at a ⊢; linarith), ht'⟩)

/-- The tile of a matrix that fixes infinity: its drawn path has the points of the border up to the
cut. -/
theorem mem_path_tile_of_eq (g : SL(2, ℤ)) (hc : g 1 0 = 0) {top : QSqrt 3} (ht : 1 < val top)
    (z : ℍ) : (z : ℂ) ∈ path (UHP.polygonPath (tile (ofSL g)) top) ↔
      z ∈ g • (𝒟 \ 𝒟ᵒ : Set ℍ) ∧ z.im ≤ val top := by
  have h3 := sqrt_three_sq
  have hd := det_cast g
  rw [hc] at hd
  simp only [Int.cast_zero, mul_zero, sub_zero] at hd
  rw [mem_border_iff, tile_eq, ite_eq_left hc]
  obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩⟩ := forms_vertices g
  obtain ⟨hP, hQ⟩ := act_im_pos g
  have d2 : (g 1 1 : ℝ) ^ 2 ≠ 0 := by
    intro h
    rw [sq_eq_zero_iff.1 h] at hd
    simp at hd
  -- the matrix moves by `n`
  set n : ℝ := g 0 1 * g 1 1 with hn
  have aa : (g 0 0 : ℝ) ^ 2 = 1 := by
    have : (g 0 0 * g 1 1 : ℤ) = 1 := by exact_mod_cast hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> rw [h] <;> norm_num
  have dd : (g 1 1 : ℝ) ^ 2 = 1 := by
    have : (g 1 1 * g 0 0 : ℤ) = 1 := by rw [mul_comm]; exact_mod_cast hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> rw [h] <;> norm_num
  have act1 : ∀ p : QSqrt 3 × QSqrt 3, val ((Mob.ofInt (ofSL g) : Mob _).act p).1 = val p.1 + n ∧
      val ((Mob.ofInt (ofSL g) : Mob _).act p).2 = val p.2 := by
    intro p
    have h0 : ((Mob.ofInt (ofSL g) : Mob (QSqrt 3)).denom p) = Scalar.ofRat (g 1 1) *
        Scalar.ofRat (g 1 1) := by
      apply val_injective
      simp only [ofSL, hc, Mob.ofInt, Mob.denom, val_add, val_mul, val_ofRat]
      push_cast
      ring
    constructor
    · simp only [Mob.act, val_div]
      rw [h0]
      simp only [ofSL, hc, Mob.ofInt, val_add, val_mul, val_ofRat]
      push_cast
      rw [div_eq_iff (by rwa [← sq])]
      linear_combination val p.1 * hd - (val p.1 + n) * dd
    · simp only [Mob.act, val_div]
      rw [h0]
      simp only [ofSL, hc, Mob.det, Mob.ofInt, val_sub, val_mul, val_ofRat]
      push_cast
      rw [div_eq_iff (by rwa [← sq])]
      linear_combination val p.2 * hd - val p.2 * dd
  have fa : ∀ w : ℂ, (arcSide g).form w = (w.re - n) ^ 2 + w.im ^ 2 - 1 := by
    intro w
    simp only [arcSide, UHP.Geodesic.act, UHP.Geodesic.form, Mob.ofInt, ofSL, hc, Scalar.ofRat, id,
      val_rat]
    push_cast
    linear_combination (w.re ^ 2 + w.im ^ 2 - g 0 1 ^ 2 : ℝ) * dd - aa
  have fl : ∀ w : ℂ, (leftSide g).form w = w.re - n + 1 / 2 := by
    intro w
    simp only [leftSide, UHP.Geodesic.act, UHP.Geodesic.form, Mob.ofInt, ofSL, hc, Scalar.ofRat,
      id, val_rat]
    push_cast
    linear_combination (w.re + g 0 1 * g 0 0 : ℝ) * hd + (1 / 2 - g 0 1 * g 1 1 : ℝ) * aa
  have fr : ∀ w : ℂ, (rightSide g).form w = -(w.re - n) + 1 / 2 := by
    intro w
    simp only [rightSide, UHP.Geodesic.act, UHP.Geodesic.form, Mob.ofInt, ofSL, hc, Scalar.ofRat,
      id, val_rat]
    push_cast
    linear_combination -(w.re + g 0 1 * g 0 0 : ℝ) * hd + (1 / 2 + g 0 1 * g 1 1 : ℝ) * aa
  obtain ⟨P1, P2⟩ := act1 leftVertex
  obtain ⟨Q1, Q2⟩ := act1 rightVertex
  have l1 : val leftVertex.1 = -1 / 2 := by simp [leftVertex, val_qsqrt]
  have l2 : val leftVertex.2 = √3 / 2 := by simp [leftVertex, val_qsqrt]; ring
  have m1 : val rightVertex.1 = 1 / 2 := by simp [rightVertex, val_qsqrt]
  have m2 : val rightVertex.2 = √3 / 2 := by simp [rightVertex, val_qsqrt]; ring
  rw [l1] at P1
  rw [l2] at P2
  rw [m1] at Q1
  rw [m2] at Q2
  clear act1
  generalize (Mob.ofInt (ofSL g) : Mob _).act leftVertex = P at *
  generalize (Mob.ofInt (ofSL g) : Mob _).act rightVertex = Q at *
  have hs : √3 / 2 < 1 := by nlinarith [Real.sqrt_nonneg 3]
  have s0 : 0 < √(3 : ℝ) := by positivity
  have hz : 0 < (z : ℂ).im := z.im_pos
  have cut : UHP.cutHeight top [(P, P), (P, Q)] = top := by
    have b1 : UHP.below top P P = true := by
      have v : (UHP.Geodesic.through P P).vertical = true := by
        rw [UHP.Geodesic.vertical, UHP.Geodesic.through, isZero_iff, val_sub, sub_self]
      have : klt P.2 top = true := by
        rw [klt_iff, P2]
        linarith
      simp [UHP.below, UHP.Impl.peak, this, v]
    have b2 : UHP.below top P Q = true := by
      have h1 : klt P.2 top = true := by
        rw [klt_iff, P2]
        linarith
      have h2 : klt Q.2 top = true := by
        rw [klt_iff, Q2]
        linarith
      have v : (UHP.Geodesic.through P Q).vertical = false := by
        rw [UHP.Geodesic.vertical, UHP.Geodesic.through, isZero_eq_false_iff, val_sub, P1, Q1]
        norm_num
      have c : val (UHP.Geodesic.through P Q).center = n := by
        rw [UHP.Geodesic.center, v]
        simp only [UHP.Geodesic.through, Bool.false_eq_true, ite_false, val_div, val_mul, val_neg,
          val_sub, val_add, val_ofRat, P1, P2, Q1, Q2]
        push_cast
        ring
      have h4 : klt (Geo.radiusSq ((UHP.Geodesic.through P Q).center, zero) P) (top * top) =
          true := by
        rw [klt_iff, val_radiusSq, val_mul]
        simp only [c, val_zero, P1, P2]
        nlinarith
      simp [UHP.below, h1, h2, h4]
    simp [UHP.cutHeight, b1, b2]
  have e : UHP.polygonPath [.at_ P, .at_ Q, .infinity] top =
      .segs (.move (.pt (P.1, top)) :: .line (.pt P) :: (UHP.segsTo P Q ++
        [.line (.pt (Q.1, top))])) := by
    simp [UHP.polygonPath, UHP.Vertex.point?, cut]
  rw [e, path, segs, segs, UHP.segs_segsTo_append]
  simp only [segs, Set.union_empty, Set.mem_union]
  rw [UHP.mem_sideTrace_iff hP.le hQ.le (ne_of_form p1 (w := Complex.I * 2) (by
      rw [fa]
      simp
      nlinarith)) p1 q1 p2 q2 q3 p3 hz,
    UHP.mem_vertical_segment (p := point (P.1, top)) (q := point P) rfl,
    UHP.mem_vertical_segment (p := point Q) (q := point (Q.1, top)) rfl,
    fa, fl, fr]
  simp only [point_re, point_im, P1, P2, Q1, Q2, coe_re, coe_im]
  rw [Set.uIcc_of_ge (by linarith), Set.uIcc_of_le (by linarith)]
  exact strip_border ht s0 h3 z.im_pos

/-- **The drawn outline of a tile.** The path that is drawn for `g` has, above the axis, exactly the
points of the border of `g • 𝒟`. A tile that goes to infinity is cut at the height `top`. -/
theorem mem_path_tile (g : SL(2, ℤ)) {top : QSqrt 3} (ht : 1 < val top) (z : ℍ) :
    (z : ℂ) ∈ path (UHP.polygonPath (tile (ofSL g)) top) ↔
      z ∈ g • (𝒟 \ 𝒟ᵒ : Set ℍ) ∧ (g 1 0 = 0 → z.im ≤ val top) := by
  by_cases hc : g 1 0 = 0
  · rw [mem_path_tile_of_eq g hc ht]
    simp [hc]
  · rw [mem_path_tile_of_ne g hc]
    simp [hc]

/-! ### The outline of a tile in the disk -/

/-- The form in the disk of a geodesic of the half-plane. -/
def diskForm (s : UHP.Geodesic ℚ) : Disk.Geodesic ℚ := ⟨s.a + s.c, 2 * (s.a - s.c), -2 * s.b⟩

/-- **The map to the disk** is `z ↦ (z - i) / (z + i)`. -/
theorem point_toDisk (p : K × K) (h : 0 ≤ val p.2) :
    point (Disk.toDisk p) = (point p - Complex.I) / (point p + Complex.I) := by
  have hn : val p.1 * val p.1 + (val p.2 + 1) * (val p.2 + 1) ≠ 0 := by
    have : 0 < val p.2 + 1 := by linarith
    exact (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos this this)).ne'
  apply Complex.ext <;>
  simp only [point_re, point_im, Disk.toDisk, val_one, val_vnormSq, val_add, val_sub, val_neg,
    val_mul, val_div, val_ofRat, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    add_zero, sub_zero] <;>
  push_cast <;> field_simp <;> ring

theorem normSq_add_I_pos {z : ℂ} (h : 0 ≤ z.im) : 0 < Complex.normSq (z + Complex.I) := by
  rw [Complex.normSq_pos]
  intro h0
  have := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  linarith

/-- The form in the disk at the image of a point. -/
theorem form_diskForm (s : UHP.Geodesic ℚ) {z : ℂ} (h : 0 ≤ z.im) :
    (diskForm s).form ((z - Complex.I) / (z + Complex.I)) =
      4 * s.form z / Complex.normSq (z + Complex.I) := by
  have hn : z.re ^ 2 + (z.im + 1) ^ 2 ≠ 0 := by positivity
  simp only [diskForm, Disk.Geodesic.form, UHP.Geodesic.form, val_rat, Complex.div_re,
    Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im, add_zero, sub_zero, ← sq]
  push_cast
  field_simp
  ring

theorem form_toDisk (s : UHP.Geodesic ℚ) (p : K × K) (h : 0 ≤ val p.2) :
    (diskForm s).form (point (Disk.toDisk p)) =
      4 * s.form (point p) / Complex.normSq (point p + Complex.I) := by
  rw [point_toDisk p h, form_diskForm s h]

theorem form_toDisk_pos {s : UHP.Geodesic ℚ} (p : K × K) (h : 0 ≤ val p.2)
    (hs : 0 < s.form (point p)) : 0 < (diskForm s).form (point (Disk.toDisk p)) := by
  rw [form_toDisk s p h]
  exact div_pos (by linarith) (normSq_add_I_pos h)

theorem norm_toDisk_le (p : K × K) (h : 0 ≤ val p.2) : ‖point (Disk.toDisk p)‖ ≤ 1 := by
  rw [point_toDisk p h, norm_div]
  apply div_le_one_of_le₀ _ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, point_re, point_im, Complex.I_re, Complex.I_im]
  linarith

theorem diskForm_ne {m : Disk.Geodesic ℚ} {w : ℂ} (hw : 0 < m.form w) :
    m.a ≠ 0 ∨ m.b ≠ 0 ∨ m.c ≠ 0 := by
  by_contra hc
  push Not at hc
  simp only [Disk.Geodesic.form, hc.1, hc.2.1, hc.2.2] at hw
  simp at hw

/-- The ideal vertex of a tile in the disk. -/
theorem exists_cusp (g : SL(2, ℤ)) : ∃ R : QSqrt 3 × QSqrt 3,
    Disk.vertexToDisk (if g 1 0 = 0 then .infinity
      else .at_ (Scalar.ofRat (g 0 0) / Scalar.ofRat (g 1 0), zero)) = R ∧
      0 < (diskForm (arcSide g)).form (point R) ∧ (diskForm (leftSide g)).form (point R) = 0 ∧
      (diskForm (rightSide g)).form (point R) = 0 ∧ ‖point R‖ ≤ 1 := by
  refine ⟨_, rfl, ?_⟩
  by_cases hc : g 1 0 = 0
  · rw [ite_eq_left hc]
    have e : point (Disk.vertexToDisk (.infinity : UHP.Vertex (QSqrt 3))) = 1 := by
      apply Complex.ext <;> simp [Disk.vertexToDisk]
    rw [e]
    have hd := det_cast g
    have h1 : (g 1 1 : ℝ) ≠ 0 := by
      intro h
      rw [h, hc] at hd
      simp at hd
    simp only [Disk.Geodesic.form, diskForm, arcSide, leftSide, rightSide, UHP.Geodesic.act,
      Mob.ofInt, ofSL, hc, Scalar.ofRat, id, val_rat, Complex.one_re, Complex.one_im]
    push_cast
    refine ⟨?_, ?_, ?_, by simp⟩
    · have : 0 < (g 1 1 : ℝ) ^ 2 := by positivity
      linarith
    · ring
    · ring
  · rw [ite_eq_right hc]
    set r : QSqrt 3 × QSqrt 3 := (Scalar.ofRat (g 0 0) / Scalar.ofRat (g 1 0), zero) with hr
    have h1 : val r.1 = g 0 0 / g 1 0 := by simp [hr]
    have h2 : val r.2 = 0 := by simp [hr]
    refine ⟨form_toDisk_pos r h2.ge ?_, (form_toDisk _ r h2.ge).trans ?_,
      (form_toDisk _ r h2.ge).trans ?_, norm_toDisk_le r h2.ge⟩
    · rw [arcSide, form_cusp g _ hc h1 h2]
      have : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
      simp only [Rat.cast_one]
      positivity
    · rw [leftSide, form_cusp g _ hc h1 h2]
      simp
    · rw [rightSide, form_cusp g _ hc h1 h2]
      simp

end Modular

namespace Disk

/-- The Cayley transform `z ↦ (z - i) / (z + i)` from the half-plane to the disk. -/
noncomputable def cayley (z : ℍ) : Complex.UnitDisc :=
  .mk ((z - Complex.I) / (z + Complex.I)) (by
    have hz := z.im_pos
    have h : 0 < ‖(z : ℂ) + Complex.I‖ := by
      rw [norm_pos_iff]
      intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im, coe_im, Complex.I_im, Complex.zero_im] at this
      linarith
    rw [norm_div, div_lt_one h, Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_lt_sqrt (Complex.normSq_nonneg _)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, coe_re, coe_im, Complex.I_re, Complex.I_im]
    nlinarith)

theorem coe_cayley (z : ℍ) : (cayley z : ℂ) = (z - Complex.I) / (z + Complex.I) := rfl

/-- Different points of the half-plane have different images. -/
theorem cayley_injective : Function.Injective cayley := by
  intro z w h
  have h := congrArg Complex.UnitDisc.coe h
  rw [coe_cayley, coe_cayley, div_eq_div_iff (Complex.normSq_pos.1
    (Modular.normSq_add_I_pos z.im_pos.le)) (Complex.normSq_pos.1
    (Modular.normSq_add_I_pos w.im_pos.le))] at h
  apply UpperHalfPlane.ext
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  linear_combination h

/-- Every point of the disk is the image of a point of the half-plane. -/
theorem cayley_surjective : Function.Surjective cayley := by
  intro w
  have hw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 < 1 := by
    have := pow_lt_one₀ (norm_nonneg _) w.norm_lt_one two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have h1 : (1 : ℂ) - w ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hr
    nlinarith [sq_nonneg (w : ℂ).im]
  have him : 0 < (Complex.I * (1 + w) / (1 - w)).im := by
    rw [Complex.div_im]
    have hn : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h1
    rw [div_sub_div_same]
    apply div_pos _ hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
    linarith
  refine ⟨⟨_, him⟩, Complex.UnitDisc.coe_injective ?_⟩
  rw [coe_cayley]
  change (Complex.I * (1 + w) / (1 - w) - Complex.I) / (Complex.I * (1 + w) / (1 - w) + Complex.I) =
    (w : ℂ)
  have hI := Complex.I_ne_zero
  have h2 : Complex.I * (1 + w) + Complex.I * (1 - w) ≠ 0 := by
    have : Complex.I * (1 + w) + Complex.I * (1 - w) = 2 * Complex.I := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero hI
  field_simp
  ring

end Disk

namespace Modular

/-- The path that is drawn for the matrix `m` in the disk. -/
def tileDisk (m : Mob ℤ) : List (QSqrt 3 × QSqrt 3) := (tile m).map Disk.vertexToDisk

/-- **The drawn outline of a tile in the disk.** The path that is drawn for `g` has, inside the unit
circle, exactly the points of the image of the border of `g • 𝒟` under the Cayley transform. -/
theorem mem_path_tileDisk (g : SL(2, ℤ)) (w : Complex.UnitDisc) :
    (w : ℂ) ∈ path (Disk.polygonPath (tileDisk (ofSL g))) ↔
      w ∈ Disk.cayley '' (g • (𝒟 \ 𝒟ᵒ : Set ℍ)) := by
  obtain ⟨z, rfl⟩ := Disk.cayley_surjective w
  rw [Disk.cayley_injective.mem_set_image, mem_border_iff]
  obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩⟩ := forms_vertices g
  obtain ⟨hP, hQ⟩ := act_im_pos g
  obtain ⟨R, hR, r1, r2, r3, hRn⟩ := exists_cusp g
  have e : tileDisk (ofSL g) = [Disk.toDisk ((Mob.ofInt (ofSL g) : Mob _).act leftVertex),
      Disk.toDisk ((Mob.ofInt (ofSL g) : Mob _).act rightVertex), R] := by
    rw [tileDisk, tile_eq, ← hR]
    rfl
  rw [e]
  generalize (Mob.ofInt (ofSL g) : Mob _).act leftVertex = P at *
  generalize (Mob.ofInt (ofSL g) : Mob _).act rightVertex = Q at *
  have hz : ‖(Disk.cayley z : ℂ)‖ < 1 := (Disk.cayley z).norm_lt_one
  have hP1 := norm_toDisk_le P hP.le
  have hQ1 := norm_toDisk_le Q hQ.le
  replace p1 := (form_toDisk (arcSide g) P hP.le).trans (by rw [p1, mul_zero, zero_div])
  replace p2 := (form_toDisk (leftSide g) P hP.le).trans (by rw [p2, mul_zero, zero_div])
  replace p3 := form_toDisk_pos P hP.le p3
  replace q1 := (form_toDisk (arcSide g) Q hQ.le).trans (by rw [q1, mul_zero, zero_div])
  replace q2 := form_toDisk_pos Q hQ.le q2
  replace q3 := (form_toDisk (rightSide g) Q hQ.le).trans (by rw [q3, mul_zero, zero_div])
  have fz : ∀ s : UHP.Geodesic ℚ, ∃ k : ℝ, 0 < k ∧
      (diskForm s).form (Disk.cayley z) = k * s.form z := by
    intro s
    refine ⟨4 / Complex.normSq (z + Complex.I), div_pos (by norm_num) (normSq_add_I_pos ?_), ?_⟩
    · exact z.im_pos.le
    · rw [Disk.coe_cayley, form_diskForm _ (z.im_pos.le)]
      ring
  have zero : ∀ s : UHP.Geodesic ℚ, (diskForm s).form (Disk.cayley z) = 0 ↔ s.form z = 0 := by
    intro s
    obtain ⟨k, hk, e⟩ := fz s
    rw [e, mul_eq_zero, or_iff_right hk.ne']
  have nonneg : ∀ s : UHP.Geodesic ℚ,
      0 ≤ (diskForm s).form (Disk.cayley z) ↔ 0 ≤ s.form z := by
    intro s
    obtain ⟨k, hk, e⟩ := fz s
    rw [e, mul_nonneg_iff_of_pos_left hk]
  have e : Disk.polygonPath [Disk.toDisk P, Disk.toDisk Q, R] =
      .segs (.move (.pt (Disk.toDisk P)) :: (Disk.segsTo (Disk.toDisk P) (Disk.toDisk Q) ++
        (Disk.segsTo (Disk.toDisk Q) R ++ (Disk.segsTo R (Disk.toDisk P) ++ [.close])))) := by
    simp [Disk.polygonPath]
  rw [e, path, segs, Disk.segs_segsTo_append, Disk.segs_segsTo_append, Disk.segs_segsTo_append]
  simp only [segs, segment_same, Set.union_empty, Set.mem_union, Set.mem_singleton_iff]
  rw [Disk.mem_sideTrace_iff hP1 hQ1 (diskForm_ne r1) p1 q1 p2 q2 q3 p3 hz,
    Disk.mem_sideTrace_iff hQ1 hRn (diskForm_ne p3) q3 r3 q1 r1 r2 q2 hz,
    Disk.mem_sideTrace_iff hRn hP1 (diskForm_ne q2) r2 p2 r3 p3 p1 r1 hz]
  simp only [zero, nonneg]
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | h)
    · exact ⟨⟨a.ge, b, c⟩, .inl a⟩
    · exact ⟨⟨b, c, a.ge⟩, .inr (.inr a)⟩
    · exact ⟨⟨c, a.ge, b⟩, .inr (.inl a)⟩
    · rw [← h, zero] at p1 p2
      rw [← h] at p3
      exact ⟨⟨p1.ge, p2.ge, (nonneg _).1 p3.le⟩, .inl p1⟩
  · rintro ⟨⟨a, b, c⟩, h | h | h⟩
    · exact .inl ⟨h, b, c⟩
    · exact .inr (.inr (.inl ⟨h, c, a⟩))
    · exact .inr (.inl ⟨h, a, b⟩)

/-! ### Matrices -/

/-- The element of `SL(2, ℤ)` of a matrix with the determinant 1. -/
def toSL (m : Mob ℤ) (h : det m = 1) : SL(2, ℤ) :=
  ⟨!![m.a, m.b; m.c, m.d], by rw [Matrix.det_fin_two_of]; exact h⟩

theorem ofSL_toSL (m : Mob ℤ) (h) : ofSL (toSL m h) = m := rfl

theorem ofSL_injective : Function.Injective ofSL := by
  intro g h e
  simp only [ofSL, Mob.mk.injEq] at e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e.1, e.2.1, e.2.2.1, e.2.2.2]

theorem det_ofSL (g : SL(2, ℤ)) : det (ofSL g) = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

theorem ofSL_S : ofSL ModularGroup.S = S := rfl

theorem ofSL_T : ofSL ModularGroup.T = T := rfl

theorem ofSL_one : ofSL 1 = I := rfl

/-- The product of the core is that of `SL(2, ℤ)`. -/
theorem ofSL_mul (g h : SL(2, ℤ)) : ofSL (g * h) = mul (ofSL g) (ofSL h) := by
  simp [ofSL, mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem ofSL_inv (g : SL(2, ℤ)) : ofSL g⁻¹ = ⟨g 1 1, -g 0 1, -g 1 0, g 0 0⟩ := by
  simp [ofSL, Matrix.SpecialLinearGroup.SL2_inv_expl]

/-- The matrix `x y⁻¹`, for matrices with the determinant 1. -/
def quot (x y : Mob ℤ) : Mob ℤ := mul x ⟨y.d, -y.b, -y.c, y.a⟩

/-- The negative of a matrix, which acts in the same way. -/
def neg (q : Mob ℤ) : Mob ℤ := ⟨-q.a, -q.b, -q.c, -q.d⟩

theorem ofSL_quot (g h : SL(2, ℤ)) : ofSL (g * h⁻¹) = quot (ofSL g) (ofSL h) := by
  rw [ofSL_mul, ofSL_inv]
  rfl

theorem ofSL_neg (g : SL(2, ℤ)) : ofSL (-g) = neg (ofSL g) := by
  simp [ofSL, neg]

/-! ### Domains of subgroups -/

/-- A list of matrices that is closed under the generators up to `Γ` has a tile for each point of
`ℍ`, up to `Γ`. -/
theorem exists_smul_mem_tile (Γ : Subgroup SL(2, ℤ)) (L : List SL(2, ℤ)) (h1 : ∃ m ∈ L, m ∈ Γ)
    (hc : ∀ m ∈ L, ∀ s ∈ [ModularGroup.S, ModularGroup.T, ModularGroup.S⁻¹, ModularGroup.T⁻¹],
      ∃ m' ∈ L, m * s * m'⁻¹ ∈ Γ ∨ -(m * s * m'⁻¹) ∈ Γ)
    (z : ℍ) : ∃ γ ∈ Γ, ∃ m ∈ L, γ • z ∈ m • (𝒟 : Set ℍ) := by
  have key : ∀ g : SL(2, ℤ), ∃ m ∈ L, g * m⁻¹ ∈ Γ ∨ -(g * m⁻¹) ∈ Γ := by
    intro g
    have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    have step : ∀ x, ∀ s ∈ [ModularGroup.S, ModularGroup.T, ModularGroup.S⁻¹, ModularGroup.T⁻¹],
        (∃ m ∈ L, x * m⁻¹ ∈ Γ ∨ -(x * m⁻¹) ∈ Γ) →
        ∃ m ∈ L, x * s * m⁻¹ ∈ Γ ∨ -(x * s * m⁻¹) ∈ Γ := by
      rintro x s hs ⟨m, hm, hx⟩
      obtain ⟨m', hm', h⟩ := hc m hm s hs
      have e : x * s * m'⁻¹ = x * m⁻¹ * (m * s * m'⁻¹) := by group
      refine ⟨m', hm', ?_⟩
      rw [e]
      rcases hx with hx | hx <;> rcases h with h | h
      · exact .inl (Γ.mul_mem hx h)
      · right; rw [← mul_neg]; exact Γ.mul_mem hx h
      · right; rw [← neg_mul]; exact Γ.mul_mem hx h
      · left; rw [← neg_mul_neg]; exact Γ.mul_mem hx h
    induction hg using Subgroup.closure_induction_right with
    | one => obtain ⟨m, hm, h⟩ := h1; exact ⟨m, hm, .inl (by simpa using h)⟩
    | mul_right x _ y hy ih => exact step x y (by rcases hy with rfl | rfl <;> simp) ih
    | mul_inv_cancel x _ y hy ih => exact step x y⁻¹ (by rcases hy with rfl | rfl <;> simp) ih
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  obtain ⟨m, hm, h⟩ := key g⁻¹
  have hz : (m * g) • z ∈ m • (𝒟 : Set ℍ) := by
    rw [mul_smul]; exact Set.smul_mem_smul_set hg
  rcases h with h | h
  · exact ⟨m * g, by simpa using Γ.inv_mem h, m, hm, hz⟩
  · refine ⟨-(m * g), ?_, m, hm, by rwa [ModularGroup.SL_neg_smul]⟩
    have e : (-(g⁻¹ * m⁻¹))⁻¹ = -(m * g) := by
      rw [inv_eq_iff_mul_eq_one, neg_mul_neg]; group
    rw [← e]; exact Γ.inv_mem h

/-- When the matrices of `L` are in different cosets, the tiles do not overlap, also after a move
by `Γ`. -/
theorem disjoint_tiles (Γ : Subgroup SL(2, ℤ)) (L : List SL(2, ℤ))
    (hd : ∀ m ∈ L, ∀ m' ∈ L, m ≠ m' → m' * m⁻¹ ∉ Γ ∧ -(m' * m⁻¹) ∉ Γ)
    {m m' γ : SL(2, ℤ)} (hm : m ∈ L) (hm' : m' ∈ L) (hγ : γ ∈ Γ) {z : ℍ}
    (hz : z ∈ m • (𝒟ᵒ : Set ℍ)) (hz' : γ • z ∈ m' • (𝒟 : Set ℍ)) : m = m' ∧ (γ = 1 ∨ γ = -1) := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h : (m'⁻¹ * γ * m) • w ∈ 𝒟 := by
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz'
    simpa [mul_smul] using hz'
  have e : m = m' := by
    by_contra hne
    obtain ⟨h1, h2⟩ := hd m hm m' hm' hne
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fd hw h with h | h
    · apply h1
      have : γ = m' * m⁻¹ := by rw [mul_assoc, inv_mul_eq_one] at h; rw [h]; group
      rwa [← this]
    · apply h2
      have : γ = -(m' * m⁻¹) := by
        have h3 : m' * (m'⁻¹ * γ * m) * m⁻¹ = m' * (-1) * m⁻¹ := by rw [h]
        have h4 : m' * (m'⁻¹ * γ * m) * m⁻¹ = γ := by group
        rw [← h4, h3]; simp
      rwa [← this]
  subst e
  refine ⟨rfl, ?_⟩
  have h4 : m * (m⁻¹ * γ * m) * m⁻¹ = γ := by group
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fd hw h with h | h <;> rw [h] at h4
  · left; simpa using h4.symm
  · right; simpa using h4.symm

/-- The finite check that the tiles of `L` are a fundamental domain of the subgroup that `p`
decides: the determinants are 1, one tile is that of an element of the subgroup, each neighbor of a
tile is a translate of a tile, and no two tiles are translates of each other. -/
def isDomain (p : Mob ℤ → Bool) (L : List (Mob ℤ)) : Bool :=
  L.all (fun m => det m == 1) && L.any p &&
  L.all (fun m => [S, T, neg S, Tinv].all fun s =>
    L.any fun m' => p (quot (mul m s) m') || p (neg (quot (mul m s) m'))) &&
  L.all (fun m => L.all fun m' => m == m' || (!p (quot m' m) && !p (neg (quot m' m))))

/-- **A list that passes the check is a fundamental domain**: every point has a translate by `Γ` in
a tile, and a translate of an inner point of a tile is in no other tile, and in the same one only
for `±1`. -/
theorem isDomain_spec {Γ : Subgroup SL(2, ℤ)} {p : Mob ℤ → Bool}
    (hp : ∀ g, p (ofSL g) = true ↔ g ∈ Γ) {L : List (Mob ℤ)} (h : isDomain p L = true) :
    (∀ z : ℍ, ∃ γ ∈ Γ, ∃ g : SL(2, ℤ), ofSL g ∈ L ∧ γ • z ∈ g • (𝒟 : Set ℍ)) ∧
    ∀ g g' : SL(2, ℤ), ofSL g ∈ L → ofSL g' ∈ L → ∀ γ ∈ Γ, ∀ z ∈ g • (𝒟ᵒ : Set ℍ),
      γ • z ∈ g' • (𝒟 : Set ℍ) → g = g' ∧ (γ = 1 ∨ γ = -1) := by
  simp only [isDomain, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨hdet, m₀, hm₀, hp₀⟩, hc⟩, hd⟩ := h
  let L' := L.pmap toSL hdet
  have mem (g : SL(2, ℤ)) : g ∈ L' ↔ ofSL g ∈ L := by
    rw [List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hg; exact ⟨ofSL g, hg, ofSL_injective rfl⟩
  refine ⟨fun z => ?_, fun g g' hg hg' γ hγ z hz hz' => ?_⟩
  · obtain ⟨γ, hγ, m, hm, hz⟩ := exists_smul_mem_tile Γ L'
      ⟨toSL m₀ (hdet _ hm₀), (mem _).2 hm₀, (hp _).1 hp₀⟩
      (fun m hm s hs => by
        have hs' : ofSL s ∈ [S, T, neg S, Tinv] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl
          · simp [ofSL_S]
          · simp [ofSL_T]
          · rw [ofSL_inv]; decide
          · rw [ofSL_inv]; decide
        obtain ⟨m', hm', h⟩ := hc _ ((mem m).1 hm) _ hs'
        refine ⟨toSL m' (hdet _ hm'), (mem _).2 hm', ?_⟩
        rw [← hp]
        rw [← hp, ofSL_neg, ofSL_quot, ofSL_mul]; exact h) z
    exact ⟨γ, hγ, m, (mem m).1 hm, hz⟩
  · refine disjoint_tiles Γ L' (fun m hm m' hm' hne => ?_) ((mem _).2 hg) ((mem _).2 hg') hγ hz hz'
    have := (hd _ ((mem m).1 hm) _ ((mem m').1 hm')).resolve_left (fun e => hne (ofSL_injective e))
    rw [← hp, ← hp, ofSL_neg, ofSL_quot]; exact this


/-- The first matrices of the cosets `Γ g`, up to the sign, among the products of at most `n`
generators. The function `p` decides the subgroup `Γ`. -/
def cosets (p : Mob ℤ → Bool) : ℕ → List (Mob ℤ)
  | 0 => [I]
  | n + 1 =>
    let old := cosets p n
    old.foldl (fun acc m => [T, Tinv, S].foldl (fun acc g =>
      let x := mul m g
      if acc.any (fun y => p (quot x y) || p (neg (quot x y))) then acc else acc ++ [x]) acc) old

/-- True if the matrix is in the subgroup `Γ`. -/
def inSubgroup (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (m : Mob ℤ) : Bool :=
  if h : det m = 1 then decide (toSL m h ∈ Γ) else false

theorem inSubgroup_iff (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (g : SL(2, ℤ)) :
    inSubgroup Γ (ofSL g) = true ↔ g ∈ Γ := by
  rw [inSubgroup, dite_eq_left (det_ofSL g), decide_eq_true_eq,
    show toSL (ofSL g) (det_ofSL g) = g from ofSL_injective rfl]

/-- Membership in `Γ₀(N)` is decidable. -/
instance (N : ℕ) : DecidablePred (· ∈ CongruenceSubgroup.Gamma0 N) :=
  fun _ => decidable_of_iff _ CongruenceSubgroup.Gamma0_mem.symm

/-- Membership in `Γ₁(N)` is decidable. -/
instance (N : ℕ) : DecidablePred (· ∈ CongruenceSubgroup.Gamma1 N) :=
  fun _ => decidable_of_iff _ (CongruenceSubgroup.Gamma1_mem N _).symm

/-- Membership in `Γ(N)` is decidable. -/
instance (N : ℕ) : DecidablePred (· ∈ CongruenceSubgroup.Gamma N) :=
  fun _ => decidable_of_iff _ CongruenceSubgroup.Gamma_mem.symm

/-- Membership in the whole group is decidable. -/
instance : DecidablePred (· ∈ (⊤ : Subgroup SL(2, ℤ))) := fun g => .isTrue (Subgroup.mem_top g)

/-- Membership in the intersection of two subgroups is decidable. -/
instance (Γ Δ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] [DecidablePred (· ∈ Δ)] :
    DecidablePred (· ∈ Γ ⊓ Δ) := fun _ => decidable_of_iff _ Subgroup.mem_inf.symm

/-- The matrices of the tiles of a fundamental domain of `Γ`, among the products of at most `depth`
generators. -/
def domainTiles (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ := 12) :
    List (Mob ℤ) := cosets (inSubgroup Γ) depth

/-! ### Elements of a picture -/

/-- The segments of a path. -/
def segsOf {P : Type} : Picture.Path P → List (Seg P)
  | .segs ss _ => ss
  | _ => []

/-- The elements that draw the tiles with the outlines `outlines`: first the region, tinted, then
each outline as a thin line. When `ok` is false, the picture has a problem, for the reason `why`. -/
def drawTiles (ok : Bool) (outlines : List (Picture.Path (Coord (QSqrt 3))))
    (why : String := "the tiles do not cover it: give a larger depth") : Elem (QSqrt 3) :=
  .scope {} (Picture.Impl.checked ok s!"a fundamental domain of the subgroup ({why})"
      (.segs (outlines.flatMap segsOf)) { stroked := some false, fill := some (.flat (.accent 0)) }
    :: outlines.map fun p => (Picture.draw p).thin)

/-- A fundamental domain of the subgroup `Γ` in the upper half-plane. A tile that goes to infinity
is cut at the height `top`. When `top` is not more than 1, or when products of at most `depth`
generators do not give all tiles, the picture has a problem. -/
def drawDomain (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ := 12)
    (top : QSqrt 3 := ⟨2, 0⟩) : Elem (QSqrt 3) :=
  let outlines := (domainTiles Γ depth).map fun m => UHP.polygonPath (tile m) top
  if Scalar.pos (top - ⟨1, 0⟩) then
    drawTiles (isDomain (inSubgroup Γ) (domainTiles Γ depth)) outlines
  else drawTiles false outlines "the height of the cut is not more than 1: give a larger top"

/-- A fundamental domain of the subgroup `Γ` in the disk (`Modular.drawDomain`). -/
def drawDomainDisk (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ := 12) :
    Elem (QSqrt 3) :=
  drawTiles (isDomain (inSubgroup Γ) (domainTiles Γ depth))
    ((domainTiles Γ depth).map fun m => Disk.polygonPath (tileDisk m))

/-- The tiles of the matrices of `L` are a fundamental domain of `Γ`: every point of `ℍ` has a
translate by `Γ` in a tile, and when a translate by `γ ∈ Γ` of an inner point of a tile is in a tile
then this is the same tile, and `γ` is the identity up to the sign. -/
def IsDomain (Γ : Subgroup SL(2, ℤ)) (L : List SL(2, ℤ)) : Prop :=
  (∀ z : ℍ, ∃ γ ∈ Γ, ∃ g ∈ L, γ • z ∈ g • (𝒟 : Set ℍ)) ∧
    ∀ g ∈ L, ∀ g' ∈ L, ∀ γ ∈ Γ, ∀ z ∈ g • (𝒟ᵒ : Set ℍ),
      γ • z ∈ g' • (𝒟 : Set ℍ) → g = g' ∧ (γ = 1 ∨ γ = -1)

/-- The tiles are those of a list of elements of `SL(2, ℤ)` that is a fundamental domain. -/
theorem exists_domain {Γ : Subgroup SL(2, ℤ)} [DecidablePred (· ∈ Γ)] {L : List (Mob ℤ)}
    (h : isDomain (inSubgroup Γ) L = true) :
    ∃ L' : List SL(2, ℤ), L = L'.map ofSL ∧ IsDomain Γ L' := by
  have hdet : ∀ m ∈ L, det m = 1 := by
    simp only [isDomain, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  have e : L = (L.pmap toSL hdet).map ofSL := by
    rw [List.map_pmap]
    simp [ofSL_toSL]
  have mem (g : SL(2, ℤ)) : g ∈ L.pmap toSL hdet ↔ ofSL g ∈ L := by
    nth_rw 2 [e]
    rw [List.mem_map_of_injective ofSL_injective]
  obtain ⟨h1, h2⟩ := isDomain_spec (inSubgroup_iff Γ) h
  refine ⟨_, e, fun z => ?_, fun g hg g' hg' => h2 g g' ((mem g).1 hg) ((mem g').1 hg')⟩
  obtain ⟨γ, hγ, g, hg, hz⟩ := h1 z
  exact ⟨γ, hγ, g, (mem g).2 hg, hz⟩

/-- **What `drawDomain` draws.** When it is not a problem of the picture, there is a list `L` of
elements of `SL(2, ℤ)` whose tiles are a fundamental domain of `Γ`, and it draws the region inside
the outlines of these tiles and then the outlines, one path for each `g` of `L`. The points of this
path above the axis are the points of the border of `g • 𝒟`, up to the height `top` for a tile that
goes to infinity. -/
theorem drawDomain_spec (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ)
    (top : QSqrt 3) (h : isDomain (inSubgroup Γ) (domainTiles Γ depth) = true)
    (ht : 1 < val top) :
    ∃ L : List SL(2, ℤ), domainTiles Γ depth = L.map ofSL ∧ IsDomain Γ L ∧
      drawDomain Γ depth top =
        drawTiles true (L.map fun g => UHP.polygonPath (tile (ofSL g)) top) ∧
      ∀ g ∈ L, ∀ z : ℍ, (z : ℂ) ∈ path (UHP.polygonPath (tile (ofSL g)) top) ↔
        z ∈ g • (𝒟 \ 𝒟ᵒ : Set ℍ) ∧ (g 1 0 = 0 → z.im ≤ val top) := by
  obtain ⟨L, e, hL⟩ := exists_domain h
  refine ⟨L, e, hL, ?_, fun g _ => mem_path_tile g ht⟩
  have hp : Scalar.pos (top - ⟨1, 0⟩) = true := by
    rw [pos_iff, val_sub, show val (⟨1, 0⟩ : QSqrt 3) = 1 by simp [val_qsqrt], sub_pos]
    exact ht
  rw [drawDomain, hp, h, e, List.map_map]
  rfl

/-- **What `drawDomainDisk` draws.** When it is not a problem of the picture, there is a list `L` of
elements of `SL(2, ℤ)` whose tiles are a fundamental domain of `Γ`, and it draws the region inside
the outlines of these tiles and then the outlines, one path for each `g` of `L`. The points of this
path inside the unit circle are the images of the points of the border of `g • 𝒟`. -/
theorem drawDomainDisk_spec (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ)
    (h : isDomain (inSubgroup Γ) (domainTiles Γ depth) = true) :
    ∃ L : List SL(2, ℤ), domainTiles Γ depth = L.map ofSL ∧ IsDomain Γ L ∧
      drawDomainDisk Γ depth =
        drawTiles true (L.map fun g => Disk.polygonPath (tileDisk (ofSL g))) ∧
      ∀ g ∈ L, ∀ w : Complex.UnitDisc, (w : ℂ) ∈ path (Disk.polygonPath (tileDisk (ofSL g))) ↔
        w ∈ Disk.cayley '' (g • (𝒟 \ 𝒟ᵒ : Set ℍ)) := by
  obtain ⟨L, e, hL⟩ := exists_domain h
  refine ⟨L, e, hL, ?_, fun g _ => mem_path_tileDisk g⟩
  rw [drawDomainDisk, h, e, List.map_map]
  rfl

end Modular

end PILean.Hyperbolic
