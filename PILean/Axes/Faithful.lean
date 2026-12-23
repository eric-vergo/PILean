/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Axes.Map
import PILean.Picture.Faithful

/-!
# The resolution of elements written out in the coordinates of a picture

The induction behind `AxisMap.locs_elems` (`PILean.Axes.Proofs`). Elements are resolved in the
context `ctx` of a scope with the transformation of an axis map `m`, and their images under `m` in
the context `ctx'` outside it. The two resolutions go side by side, and these relations hold
between them:

* `Conj`: the map of a scope and of its image, `n'` is `m ∘ n ∘ m⁻¹`;
* `LocRel`, `SegRel`, `PathRel`: locations and paths;
* `EntryRel`, `NamesRel`: what a name stands for;
* `CtxRel`: the contexts;
* `StRel`: the states.

The results are `run_rel` (a coordinate), `resolvePath_rel` (a path), `addLeaf_rel` (a leaf),
`enter_rel` (the entry of a scope) and `elemList_rel` (the elements of a list). Everything is over
the rationals, where the kernel and the order of the numbers are at hand.
-/

namespace PILean.Picture

open Vec Geo Impl

mutual

/-- The number of scopes inside each other in an element: none in a leaf. -/
def Elem.nesting {K : Type} : Elem K → Nat
  | .leaf _ => 0
  | .scope _ body => Elem.nestingList body + 1

/-- The largest number of scopes inside each other in the elements of a list. -/
def Elem.nestingList {K : Type} : List (Elem K) → Nat
  | [] => 0
  | e :: es => max e.nesting (Elem.nestingList es)

end

namespace AxisMap.Impl

/-! ### The numbers -/

/-- Over the rationals, the test for zero is equality with zero. -/
theorem isZero_rat (a : Rat) : Scalar.isZero a = true ↔ a = 0 := by
  show (a == 0) = true ↔ _; simp

/-- Over the rationals, the test of the sign is the order. -/
theorem pos_rat (a : Rat) : Scalar.pos a = true ↔ 0 < a := by
  show decide (0 < a) = true ↔ _; simp

private theorem keq_rat (a b : Rat) : keq a b = true ↔ a = b := by
  rw [keq, isZero_rat]; constructor <;> intro h <;> grind

/-- A rational number read as a rational number is itself. -/
@[simp] theorem ofRat_rat (a : Rat) : (Scalar.ofRat a : Rat) = a := rfl
@[simp] private theorem zero_rat : (Vec.zero : Rat) = 0 := rfl
@[simp] private theorem one_rat : (Vec.one : Rat) = 1 := rfl

private theorem equal_iff (m : AxisMap Rat) : m.equal = true ↔ m.sx = m.sy := keq_rat ..
private theorem opposite_iff (m : AxisMap Rat) : m.opposite = true ↔ m.sx = -m.sy := keq_rat ..

private theorem flat_iff (m : AxisMap Rat) : m.flat = false ↔ m.sx ≠ 0 ∧ m.sy ≠ 0 := by
  have h1 := isZero_rat m.sx
  have h2 := isZero_rat m.sy
  rw [flat, Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, h1, h2]

private theorem conformal_iff (m : AxisMap Rat) :
    m.conformal = true ↔ m.sx = m.sy ∨ m.sx = -m.sy := by
  rw [conformal, Bool.or_eq_true, equal_iff, opposite_iff]

private theorem homothetic_iff (m : AxisMap Rat) :
    m.homothetic = true ↔ m.sx = m.sy ∧ 0 < m.sx := by
  rw [homothetic, Bool.and_eq_true, equal_iff, pos_rat]

/-! ### Affine maps -/

/-- The map of a context: `none` is the identity. -/
def affOf (a : Option (Aff Rat)) : Aff Rat := a.getD Aff.id

@[simp] private theorem affOf_some (a : Aff Rat) : affOf (some a) = a := rfl
@[simp] private theorem affOf_none : affOf none = Aff.id := rfl

private theorem aff_ext {m n : Aff Rat} (h1 : m.a = n.a) (h2 : m.b = n.b) (h3 : m.c = n.c)
    (h4 : m.d = n.d) (h5 : m.e = n.e) (h6 : m.f = n.f) : m = n := by
  cases m; cases n; simp_all

private theorem comp_id (n : Aff Rat) : n.comp Aff.id = n := by
  apply aff_ext <;> simp [Aff.comp, Aff.id] <;> grind

/-- The identity after a map is the map. -/
theorem id_comp (n : Aff Rat) : Aff.id.comp n = n := by
  apply aff_ext <;> simp [Aff.comp, Aff.id] <;> grind

private theorem comp_assoc (l m n : Aff Rat) : (l.comp m).comp n = l.comp (m.comp n) := by
  apply aff_ext <;> simp [Aff.comp] <;> grind

private theorem comp_apply (m n : Aff Rat) (p : Rat × Rat) :
    (m.comp n).apply p = m.apply (n.apply p) := by
  simp only [Aff.comp, Aff.apply]; ext <;> grind

private theorem comp_lin (m n : Aff Rat) (p : Rat × Rat) : (m.comp n).lin p = m.lin (n.lin p) := by
  simp only [Aff.comp, Aff.lin]; ext <;> grind

private theorem toAff_apply (m : AxisMap Rat) (p : Rat × Rat) : m.toAff.apply p = m.apply p := by
  simp only [toAff, Aff.apply, apply, zero_rat]; ext <;> grind

private theorem toAff_lin (m : AxisMap Rat) (p : Rat × Rat) : m.toAff.lin p = m.lin p := by
  simp only [toAff, Aff.lin, lin, zero_rat]; ext <;> grind

private theorem lin_vadd (m : Aff Rat) (p q : Rat × Rat) :
    m.apply (vadd p q) = vadd (m.apply p) (m.lin q) := by
  simp only [Aff.apply, Aff.lin, vadd]; ext <;> grind

private theorem conformal_aff (n : Aff Rat) :
    n.conformal = true ↔ n.a * n.a + n.b * n.b = n.c * n.c + n.d * n.d ∧
      n.a * n.c + n.b * n.d = 0 := by
  rw [Aff.conformal, Bool.and_eq_true, keq_rat, isZero_rat]

private theorem mirror_aff (n : Aff Rat) : n.mirror = true ↔ n.a * n.d - n.b * n.c < 0 := by
  rw [Aff.mirror, pos_rat, Aff.det]; constructor <;> intro h <;> grind

private theorem homothetic_aff (n : Aff Rat) :
    n.homothetic = true ↔ n.b = 0 ∧ n.c = 0 ∧ n.a = n.d ∧ 0 < n.a := by
  simp only [Aff.homothetic, Bool.and_eq_true, keq_rat, isZero_rat, pos_rat, and_assoc]

/-- `n'` is `m ∘ n ∘ m⁻¹`. -/
def Conj (m : AxisMap Rat) (n n' : Aff Rat) : Prop := n'.comp m.toAff = m.toAff.comp n

private theorem conj_iff (m : AxisMap Rat) (n n' : Aff Rat) : Conj m n n' ↔
    n'.a * m.sx = m.sx * n.a ∧ n'.b * m.sx = m.sy * n.b ∧ n'.c * m.sy = m.sx * n.c ∧
      n'.d * m.sy = m.sy * n.d ∧ n'.a * m.tx + n'.c * m.ty + n'.e = m.sx * n.e + m.tx ∧
      n'.b * m.tx + n'.d * m.ty + n'.f = m.sy * n.f + m.ty := by
  simp only [Conj, Aff.comp, toAff, zero_rat, Aff.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem conj_id (m : AxisMap Rat) : Conj m Aff.id Aff.id := by
  rw [Conj, comp_id, id_comp]

private theorem Conj.comp {m : AxisMap Rat} {n n' l l' : Aff Rat} (h : Conj m n n')
    (h' : Conj m l l') :
    Conj m (n.comp l) (n'.comp l') := by
  rw [Conj, comp_assoc, h', ← comp_assoc, h, comp_assoc]

variable {m : AxisMap Rat}

private theorem Conj.entries {n n' : Aff Rat} (h : Conj m n n') (h0 : m.flat = false) :
    n'.a = n.a ∧ n'.d = n.d ∧ n'.b * m.sx = m.sy * n.b ∧ n'.c * m.sy = m.sx * n.c := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  obtain ⟨h1, h2, h3, h4, -, -⟩ := (conj_iff ..).1 h
  exact ⟨by grind, by grind, h2, h3⟩

/-- In scales of one size the coefficients off the diagonal keep their sizes. -/
theorem Conj.signs {n n' : Aff Rat} (h : Conj m n n') (h0 : m.flat = false)
    (hc : m.conformal = true) : n'.a = n.a ∧ n'.d = n.d ∧
      (n'.b = n.b ∧ n'.c = n.c ∨ n'.b = -n.b ∧ n'.c = -n.c) := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  obtain ⟨h1, h2, h3, h4⟩ := h.entries h0
  refine ⟨h1, h2, ?_⟩
  rcases (conformal_iff m).1 hc with e | e
  · left; constructor <;> grind
  · right; constructor <;> grind

private theorem Conj.conformal {n n' : Aff Rat} (h : Conj m n n') (h0 : m.flat = false)
    (hc : m.conformal = true) : n'.conformal = n.conformal := by
  obtain ⟨h1, h2, h3⟩ := h.signs h0 hc
  rw [Bool.eq_iff_iff, conformal_aff, conformal_aff]
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
  constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> grind

private theorem Conj.mirror {n n' : Aff Rat} (h : Conj m n n') (h0 : m.flat = false)
    (hc : m.conformal = true) : n'.mirror = n.mirror := by
  obtain ⟨h1, h2, h3⟩ := h.signs h0 hc
  rw [Bool.eq_iff_iff, mirror_aff, mirror_aff]
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
  constructor <;> intro h5 <;> grind

/-- The two maps turn the plane over together, whatever the scales. -/
private theorem Conj.turns {n n' : Aff Rat} (h : Conj m n n') (h0 : m.flat = false) :
    n'.mirror = n.mirror := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  obtain ⟨h1, h2, h3, h4⟩ := h.entries h0
  have e : n'.b * n'.c = n.b * n.c := by
    have h5 : (n'.b * n'.c - n.b * n.c) * (m.sx * m.sy) = 0 := by
      have : (n'.b * m.sx) * (n'.c * m.sy) = (m.sy * n.b) * (m.sx * n.c) := by rw [h3, h4]
      grind
    have hxy : m.sx * m.sy ≠ 0 := fun e => (Rat.mul_eq_zero.1 e).elim hx hy
    rcases Rat.mul_eq_zero.1 h5 with h | h
    · grind
    · exact absurd h hxy
  rw [Bool.eq_iff_iff, mirror_aff, mirror_aff, h1, h2, e]

private theorem Conj.homothetic {n n' : Aff Rat} (h : Conj m n n') (h0 : m.flat = false) :
    n'.homothetic = n.homothetic := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  obtain ⟨h1, h2, h3, h4⟩ := h.entries h0
  rw [Bool.eq_iff_iff, homothetic_aff, homothetic_aff, h1, h2]
  constructor <;> rintro ⟨h5, h6, h7, h8⟩ <;> refine ⟨?_, ?_, h7, h8⟩ <;> grind

/-! ### Turns -/

private theorem unit?_neg (t : Turn) :
    Scalar.unit? (K := Rat) (-t) = (Scalar.unit? (K := Rat) t).map fun u => (u.1, -u.2) := by
  show quarterUnit? id (-t) = (quarterUnit? id t).map _
  have e : -t * 4 = -(t * 4) := by grind
  unfold quarterUnit?
  simp only [e, Rat.neg_den, Rat.neg_num]
  split
  · rfl
  · generalize (t * 4).num = n
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h | h
    · have h' : -n % 4 = 0 := by omega
      rw [h, h']; decide
    · have h' : -n % 4 = 3 := by omega
      rw [h, h']; decide
    · have h' : -n % 4 = 2 := by omega
      rw [h, h']; decide
    · have h' : -n % 4 = 1 := by omega
      rw [h, h']; decide

/-- The two maps of one step: both are maps that `Conj` relates, or the field holds neither. -/
inductive StepRel (m : AxisMap Rat) : Option (Aff Rat) → Option (Aff Rat) → Prop
  /-- The field holds both, and they are conjugate. -/
  | some {n n' : Aff Rat} (h : Conj m n n') : StepRel m (some n) (some n')
  /-- The field holds neither. -/
  | none : StepRel m none none

private theorem rotate_rel (h0 : m.flat = false) (t : Turn) (o : Rat × Rat)
    (hc : m.conformal = true) :
    StepRel m (Aff.ofStep? (.rotate t o))
      (Aff.ofStep? (.rotate (if m.equal then t else -t) (m.apply o))) := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  simp only [Aff.ofStep?]
  split
  · next e =>
    rw [equal_iff] at e
    cases Scalar.unit? (K := Rat) t with
    | none => exact .none
    | some u =>
      refine .some ((conj_iff ..).2 ?_)
      simp only [Aff.lin, apply]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · next e =>
    rw [equal_iff] at e
    have e : m.sx = -m.sy := by
      rcases (conformal_iff m).1 hc with h | h
      · exact absurd h e
      · exact h
    rw [unit?_neg]
    cases Scalar.unit? (K := Rat) t with
    | none => exact .none
    | some u =>
      refine .some ((conj_iff ..).2 ?_)
      simp only [Aff.lin, apply]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem reflect_rel (h0 : m.flat = false) (a b : Rat × Rat) (hc : m.conformal = true) :
    StepRel m (Aff.ofStep? (.reflect a b)) (Aff.ofStep? (.reflect (m.apply a) (m.apply b))) := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  have hs : m.sx * m.sx = m.sy * m.sy := by rcases (conformal_iff m).1 hc with h | h <;> grind
  have e : vdot (vsub (m.apply b) (m.apply a)) (vsub (m.apply b) (m.apply a)) =
      m.sx * m.sx * vdot (vsub b a) (vsub b a) := by
    simp only [vdot, vsub, apply]; grind
  by_cases hz : vdot (vsub b a) (vsub b a) = 0
  · have hz' := e; rw [hz, Rat.mul_zero] at hz'
    simp only [Aff.ofStep?, (isZero_rat _).2 hz, (isZero_rat _).2 hz', ite_true]
    exact .some (conj_id m)
  · have hz' : ¬ vdot (vsub (m.apply b) (m.apply a)) (vsub (m.apply b) (m.apply a)) = 0 := by
      rw [e]; intro h; rcases Rat.mul_eq_zero.1 h with h | h
      · rcases Rat.mul_eq_zero.1 h with h | h <;> exact hx h
      · exact hz h
    have hzb := mt (isZero_rat _).1 hz
    have hzb' := mt (isZero_rat _).1 hz'
    simp only [Aff.ofStep?, hzb, hzb']
    rw [e] at hz' ⊢
    refine .some ((conj_iff ..).2 ?_)
    generalize hn : vdot (vsub b a) (vsub b a) = n at hz hz' ⊢
    simp only [Aff.lin, apply, vsub]
    rcases (conformal_iff m).1 hc with h | h
    · rw [h] at hz' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
    · rw [h] at hz' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-! ### The steps of a scope -/

/-- The step is not the step that places a scope at a coordinate. -/
def plain : Xform.Step Rat → Prop
  | .origin _ => False
  | _ => True

private theorem stepsAff_cons {s : Xform.Step Rat} (hs : plain s) {n : Aff Rat}
    (h : Aff.ofStep? s = some n) (ss : List (Xform.Step Rat)) (a : Option (Aff Rat))
    (o : Option (Coord Rat)) :
    stepsAff (s :: ss) a o = stepsAff ss (some (n.comp (affOf a))) o := by
  cases s <;> first
    | exact hs.elim
    | (cases a <;> simp only [stepsAff, h, affOf_none, affOf_some, comp_id])

private theorem stepsAff_cons_none {s : Xform.Step Rat} (hs : plain s) (h : Aff.ofStep? s = none)
    (ss : List (Xform.Step Rat)) (a : Option (Aff Rat)) (o : Option (Coord Rat)) :
    stepsAff (s :: ss) a o = (.error .turn, lastOrigin ss o) := by
  cases s <;> first
    | exact hs.elim
    | (cases a <;> simp only [stepsAff, h])

private theorem lastOrigin_cons {s : Xform.Step Rat} (hs : plain s) (ss : List (Xform.Step Rat))
    (o : Option (Coord Rat)) : lastOrigin (s :: ss) o = lastOrigin ss o := by
  cases s <;> first
    | exact hs.elim
    | rfl

private theorem stepsAff_shift (v : Rat × Rat) (ss : List (Xform.Step Rat)) (a : Option (Aff Rat))
    (o : Option (Coord Rat)) : stepsAff (.shift v :: ss) a o =
      stepsAff ss (some (Aff.comp ⟨1, 0, 0, 1, v.1, v.2⟩ (affOf a))) o :=
  stepsAff_cons (s := .shift v) trivial rfl ss a o

private theorem conjugate_stepsAff (h0 : m.flat = false) (n : Aff Rat) (ss : List (Xform.Step Rat))
    (a : Option (Aff Rat)) (o : Option (Coord Rat)) :
    ∃ n', Conj m n n' ∧
      stepsAff (conjugate m n ++ ss) a o = stepsAff ss (some (n'.comp (affOf a))) o := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  simp only [conjugate, List.cons_append, List.nil_append]
  rw [stepsAff_shift, stepsAff_cons (s := .matrix ..) trivial rfl, stepsAff_shift]
  simp only [affOf_some, ← comp_assoc]
  refine ⟨_, (conj_iff ..).2 ?_, rfl⟩
  simp only [Aff.comp, lin, vadd, vneg, zero_rat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The coordinates of the last `origin` steps: the image of the coordinate, less the image of the
origin. -/
inductive OrgRel (m : AxisMap Rat) : Option (Coord Rat) → Option (Coord Rat) → Prop
  /-- No step places the scope. -/
  | none : OrgRel m none none
  /-- A step places it at a coordinate. -/
  | some {c c' : Coord Rat} (h : m.coord? c = some c') :
    OrgRel m (some c) (some (.shift c' (vneg (m.tx, m.ty))))

/-- What the image of one step does in a list of steps. -/
theorem step_rel (h0 : m.flat = false) {s : Xform.Step Rat} {l : List (Xform.Step Rat)}
    (h : m.step? s = some l) :
    (∃ c c', s = .origin c ∧ m.coord? c = some c' ∧
      l = [.origin (.shift c' (vneg (m.tx, m.ty)))]) ∨
    plain s ∧ (∀ ss o, lastOrigin (l ++ ss) o = lastOrigin ss o) ∧
      (Aff.ofStep? s = none ∧ (∀ ss a o, stepsAff (l ++ ss) a o = (.error .turn, lastOrigin ss o)) ∨
        ∃ n, Aff.ofStep? s = some n ∧ ∀ ss a o, ∃ n', Conj m n n' ∧
          stepsAff (l ++ ss) a o = stepsAff ss (some (n'.comp (affOf a))) o) := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  have conj {n : Aff Rat} (hs : plain s) (hn : Aff.ofStep? s = some n)
      (hl : l = conjugate m n) : plain s ∧ (∀ ss o, lastOrigin (l ++ ss) o = lastOrigin ss o) ∧
      (Aff.ofStep? s = none ∧ (∀ ss a o, stepsAff (l ++ ss) a o = (.error .turn, lastOrigin ss o)) ∨
        ∃ n, Aff.ofStep? s = some n ∧ ∀ ss a o, ∃ n', Conj m n n' ∧
          stepsAff (l ++ ss) a o = stepsAff ss (some (n'.comp (affOf a))) o) := by
    subst hl
    exact ⟨hs, fun _ _ => rfl, .inr ⟨n, hn, fun ss a o => conjugate_stepsAff h0 n ss a o⟩⟩
  have one {s' : Xform.Step Rat} (hs : plain s) (hs' : plain s') (hl : l = [s'])
      (hr : StepRel m (Aff.ofStep? s) (Aff.ofStep? s')) :
      plain s ∧ (∀ ss o, lastOrigin (l ++ ss) o = lastOrigin ss o) ∧
      (Aff.ofStep? s = none ∧ (∀ ss a o, stepsAff (l ++ ss) a o = (.error .turn, lastOrigin ss o)) ∨
        ∃ n, Aff.ofStep? s = some n ∧ ∀ ss a o, ∃ n', Conj m n n' ∧
          stepsAff (l ++ ss) a o = stepsAff ss (some (n'.comp (affOf a))) o) := by
    subst hl
    refine ⟨hs, fun ss o => lastOrigin_cons hs' ss o, ?_⟩
    generalize ha : Aff.ofStep? s = x at hr ⊢
    generalize hb : Aff.ofStep? s' = y at hr
    cases hr with
    | none => exact .inl ⟨rfl, fun ss a o => stepsAff_cons_none hs' hb ss a o⟩
    | some h => exact .inr ⟨_, rfl, fun ss a o => ⟨_, h, stepsAff_cons hs' hb ss a o⟩⟩
  cases s with
  | shift v =>
    cases h
    refine .inr (one (s' := .shift (m.lin v)) trivial trivial rfl (.some ((conj_iff ..).2 ?_)))
    simp only [lin, zero_rat, one_rat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  | scale a b =>
    cases h
    refine .inr ⟨trivial, fun _ _ => rfl, .inr ⟨_, rfl, fun ss c o => ?_⟩⟩
    simp only [List.cons_append, List.nil_append]
    rw [stepsAff_shift, stepsAff_cons (s := .scale ..) trivial rfl, stepsAff_shift]
    simp only [affOf_some, ← comp_assoc]
    refine ⟨_, (conj_iff ..).2 ?_, rfl⟩
    simp only [Aff.comp, vneg, zero_rat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  | matrix a b c d => cases h; exact .inr (conj trivial rfl rfl)
  | rotate t o =>
    refine .inr ?_
    by_cases hc : m.conformal = true
    · refine one (s' := .rotate (if m.equal then t else -t) (m.apply o)) trivial trivial ?_
        (rotate_rel h0 t o hc)
      simp only [step?] at h
      split at h
      · next he => cases h; simp [he]
      · next he =>
        have : m.opposite = true := by simpa [conformal, he] using hc
        simp only [this, ite_true, Option.some.injEq] at h
        simp [he, h]
    · have he : m.equal = false ∧ m.opposite = false := by simpa [conformal] using hc
      simp only [step?, he.1, he.2] at h
      obtain ⟨n, hn, rfl⟩ := by simpa using h
      exact conj trivial hn rfl
  | reflect a b =>
    refine .inr ?_
    by_cases hc : m.conformal = true
    · simp only [step?, hc, ite_true, Option.some.injEq] at h
      exact one (s' := .reflect (m.apply a) (m.apply b)) trivial trivial h.symm
        (reflect_rel h0 a b hc)
    · simp only [step?, hc] at h
      obtain ⟨n, hn, rfl⟩ := by simpa using h
      exact conj trivial hn rfl
  | origin c =>
    simp only [step?, Option.map_eq_some_iff] at h
    obtain ⟨c', hc, rfl⟩ := h
    exact .inl ⟨c, c', rfl, hc, rfl⟩

private theorem traverseList_cons {α β : Type} {f : α → Option β} {a : α} {as : List α}
    {bs : List β}
    (h : traverseList f (a :: as) = some bs) :
    ∃ b bs', f a = some b ∧ traverseList f as = some bs' ∧ bs = b :: bs' := by
  simp only [traverseList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨b, h1, bs', h2, rfl⟩ := h
  exact ⟨b, bs', h1, h2, rfl⟩

private theorem lastOrigin_rel (h0 : m.flat = false) : ∀ (ss : List (Xform.Step Rat))
    {sss : List (List (Xform.Step Rat))}, traverseList m.step? ss = some sss →
    ∀ {o o'}, OrgRel m o o' → OrgRel m (lastOrigin ss o) (lastOrigin sss.flatten o')
  | [], _, h, _, _, ho => by cases h; exact ho
  | s :: ss, _, h, o, o', ho => by
    obtain ⟨l, sss, hl, hs, rfl⟩ := traverseList_cons h
    rw [List.flatten_cons]
    rcases step_rel h0 hl with ⟨c, c', rfl, hc, rfl⟩ | ⟨hp, hlast, -⟩
    · exact lastOrigin_rel h0 ss hs (.some hc)
    · rw [hlast, lastOrigin_cons hp]; exact lastOrigin_rel h0 ss hs ho

/-- The transformation of a scope and of its image: both are maps that `Conj` relates, or the
field holds neither. -/
inductive MapRel (m : AxisMap Rat) : Except Reason (Option (Aff Rat)) →
    Except Reason (Option (Aff Rat)) → Prop
  /-- The field holds both, and they are conjugate. -/
  | ok {a a' : Option (Aff Rat)} (h : Conj m (affOf a) (affOf a')) : MapRel m (.ok a) (.ok a')
  /-- The field does not hold a turn of the steps. -/
  | error : MapRel m (.error .turn) (.error .turn)

private theorem stepsAff_rel (h0 : m.flat = false) : ∀ (ss : List (Xform.Step Rat))
    {sss : List (List (Xform.Step Rat))}, traverseList m.step? ss = some sss →
    ∀ {a a' o o'}, Conj m (affOf a) (affOf a') → OrgRel m o o' →
      MapRel m (stepsAff ss a o).1 (stepsAff sss.flatten a' o').1 ∧
        OrgRel m (stepsAff ss a o).2 (stepsAff sss.flatten a' o').2
  | [], _, h, _, _, _, _, ha, ho => by cases h; exact ⟨.ok ha, ho⟩
  | s :: ss, _, h, a, a', o, o', ha, ho => by
    obtain ⟨l, sss, hl, hs, rfl⟩ := traverseList_cons h
    rw [List.flatten_cons]
    rcases step_rel h0 hl with ⟨c, c', rfl, hc, rfl⟩ | ⟨hp, hlast, ⟨hn, hr⟩ | ⟨n, hn, hr⟩⟩
    · exact stepsAff_rel h0 ss hs ha (.some hc)
    · rw [hr, stepsAff_cons_none hp hn]
      exact ⟨.error, lastOrigin_rel h0 ss hs ho⟩
    · obtain ⟨n', hc, hr⟩ := hr sss.flatten a' o'
      rw [hr, stepsAff_cons hp hn]
      exact stepsAff_rel h0 ss hs (hc.comp ha) ho

/-- Steps that give no map and no place are no steps. -/
theorem stepsAff_eq_none : ∀ {ss : List (Xform.Step Rat)} {a : Option (Aff Rat)}
    {o : Option (Coord Rat)}, stepsAff ss a o = (.ok none, none) → ss = [] ∧ a = none ∧ o = none
  | [], a, o, h => by simpa [stepsAff] using h
  | s :: ss, a, o, h => by
    by_cases hp : plain s
    · cases hn : Aff.ofStep? s with
      | none => rw [stepsAff_cons_none hp hn] at h; cases h
      | some n =>
        rw [stepsAff_cons hp hn] at h
        exact absurd (stepsAff_eq_none h).2.1 (by simp)
    · cases s with
      | origin c => exact absurd (stepsAff_eq_none (ss := ss) (o := some c) h).2.2 (by simp)
      | _ => exact absurd trivial hp

private theorem step?_ne_nil (h0 : m.flat = false) {s : Xform.Step Rat} {l : List (Xform.Step Rat)}
    (h : m.step? s = some l) : l ≠ [] := by
  rintro rfl
  rcases step_rel h0 h with ⟨_, _, _, _, h⟩ | ⟨_, _, ⟨_, h⟩ | ⟨n, _, h⟩⟩
  · cases h
  · exact absurd (h [] none none) (by simp [stepsAff])
  · obtain ⟨n', _, h⟩ := h [] none none
    exact absurd h (by simp [stepsAff])

private theorem steps_isEmpty (h0 : m.flat = false) {ss : List (Xform.Step Rat)}
    {sss : List (List (Xform.Step Rat))} (h : traverseList m.step? ss = some sss) :
    sss.flatten.isEmpty = ss.isEmpty := by
  cases ss with
  | nil => cases h; rfl
  | cons s ss =>
    obtain ⟨l, sss, hl, -, rfl⟩ := traverseList_cons h
    cases l with
    | nil => exact absurd rfl (step?_ne_nil h0 hl)
    | cons => rfl

/-! ### Locations -/

/-- Two locations are one exact position, or both are left to the renderer for one reason. -/
inductive LocRel : SLoc Rat → SLoc Rat → Prop
  /-- One exact position. -/
  | exact (p : SPos Rat) : LocRel (.exact p) (.exact p)
  /-- Two locations left to the renderer for one reason. -/
  | deferred (w : Reason) (c c' : Coord Rat) (f f' : Xform Rat) :
    LocRel (.deferred w c f) (.deferred w c' f')

private theorem LocRel.world? {l l' : SLoc Rat} (h : LocRel l l') : l.world? = l'.world? := by
  cases h <;> rfl

private theorem LocRel.why? {l l' : SLoc Rat} (h : LocRel l l') : l.why? = l'.why? := by
  cases h <;> rfl

private theorem LocRel.worldPoints_cons {l l' : SLoc Rat} (h : LocRel l l')
    {ls ls' : List (SLoc Rat)}
    (hs : worldPoints ls = worldPoints ls') : worldPoints (l :: ls) = worldPoints (l' :: ls') := by
  cases h <;> simp only [worldPoints, hs]

/-- The reason of the first location that is not a world point. -/
def firstWhy : List (SLoc Rat) → Option Reason
  | [] => none
  | .exact p :: ls => if p.page.isZero then firstWhy ls else some .mixed
  | .deferred w .. :: _ => some w.input

private theorem worldPoints_firstWhy : ∀ ls : List (SLoc Rat),
    (∃ w, firstWhy ls = some w ∧ worldPoints ls = .error w) ∨
      firstWhy ls = none ∧ ∃ ps, worldPoints ls = .ok ps
  | [] => .inr ⟨rfl, [], rfl⟩
  | .exact p :: ls => by
    by_cases hp : p.page.isZero = true
    · simp only [firstWhy, worldPoints, hp, ite_true]
      rcases worldPoints_firstWhy ls with ⟨w, h1, h2⟩ | ⟨h1, ps, h2⟩
      · exact .inl ⟨w, h1, by rw [h2]; rfl⟩
      · exact .inr ⟨h1, _, by rw [h2]; rfl⟩
    · simp only [firstWhy, worldPoints, hp]
      exact .inl ⟨_, rfl, rfl⟩
  | .deferred .. :: _ => .inl ⟨_, rfl, rfl⟩

private theorem LocRel.firstWhy_cons {l l' : SLoc Rat} (h : LocRel l l') {ls ls' : List (SLoc Rat)}
    (hs : firstWhy ls = firstWhy ls') : firstWhy (l :: ls) = firstWhy (l' :: ls') := by
  cases h <;> simp only [firstWhy, hs]

private theorem firstWhy_append {ls ls' ks ks' : List (SLoc Rat)} (h : firstWhy ls = firstWhy ls')
    (hk : firstWhy ks = firstWhy ks') : firstWhy (ls ++ ks) = firstWhy (ls' ++ ks') := by
  have app (ls ks : List (SLoc Rat)) : firstWhy (ls ++ ks) = (firstWhy ls).or (firstWhy ks) := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      cases l with
      | exact p => simp only [List.cons_append, firstWhy]; split <;> simp [ih]
      | deferred => rfl
  rw [app, app, h, hk]

/-- What the picture core reads of a resolved path, and the exact locations of its coordinates. The
number of the coordinates is one number, unless the path has a floating coordinate. -/
structure PathRel (p p' : Path (SLoc Rat)) : Prop where
  /-- The paths of world points are the same. -/
  points : p.traverse SLoc.world? = p'.traverse SLoc.world?
  /-- The first location that is not a world point has one reason. -/
  first : firstWhy p.coords = firstWhy p'.coords
  /-- The exact locations are the same. -/
  exact : p.coords.filterMap SLoc.world? = p'.coords.filterMap SLoc.world?
  /-- All the locations are the same, or the image has a floating one. -/
  all : p.coords.map SLoc.world? = p'.coords.map SLoc.world? ∨
    p'.coords.flatMap LocOf.inexact ≠ []

private theorem PathRel.worldPath {p p' : Path (SLoc Rat)} (h : PathRel p p') :
    worldPath p = worldPath p' := by
  unfold PILean.Picture.Impl.worldPath
  rw [h.points]
  cases p'.traverse SLoc.world? with
  | some q => rfl
  | none =>
    rcases worldPoints_firstWhy p.coords with ⟨w, h1, h2⟩ | ⟨h1, ps, h2⟩ <;>
      rcases worldPoints_firstWhy p'.coords with ⟨w', h3, h4⟩ | ⟨h3, qs, h4⟩ <;>
        rw [h.first, h3] at h1
    · cases h1; rw [h2, h4]
    · cases h1
    · cases h1
    · rw [h2, h4]

private theorem PathRel.meetResult {p p' q q' : Path (SLoc Rat)} (h : PathRel p p')
    (k : PathRel q q') :
    meetResult p q = meetResult p' q' := by
  unfold PILean.Picture.Impl.meetResult; rw [h.worldPath, k.worldPath]

/-! ### Names -/

/-- What a name stands for in the scope and in the image. -/
inductive EntryRel : PEntry Rat → PEntry Rat → Prop
  /-- A node with one box, one shape and one text, at related centers. -/
  | node {c c' : SLoc Rat} (h : LocRel c c') (b : BoxRef) (s : NodeShape) (t : String) :
    EntryRel (.node c b s t) (.node c' b s t)
  /-- A named coordinate at related locations. -/
  | coord {c c' : SLoc Rat} (h : LocRel c c') : EntryRel (.coord c) (.coord c')
  /-- Related paths. -/
  | path {p p' : Path (SLoc Rat)} (h : PathRel p p') : EntryRel (.path p) (.path p')
  /-- A box around the same elements, for the same reason. -/
  | fit (a : List String) (w : Option Reason) : EntryRel (.fit a w) (.fit a w)
  /-- An element without a location. -/
  | other : EntryRel .other .other
  /-- A scope. -/
  | scope : EntryRel .scope .scope

/-- What a key gives in the two tables. -/
inductive FindRel : Option (PEntry Rat) → Option (PEntry Rat) → Prop
  /-- Neither table has the key. -/
  | none : FindRel none none
  /-- Both tables have the key. -/
  | some {e e' : PEntry Rat} (h : EntryRel e e') : FindRel (some e) (some e')

/-- The two tables of names have the same keys, with related entries. -/
def NamesRel (t t' : Trie (PEntry Rat)) : Prop := ∀ k, FindRel (t.find? k) (t'.find? k)

private theorem NamesRel.insert {t t' : Trie (PEntry Rat)} (h : NamesRel t t') (k : Key)
    {e e' : PEntry Rat} (he : EntryRel e e') : NamesRel (t.insert k e) (t'.insert k e') := by
  intro k'
  by_cases hk : k = k'
  · subst hk; rw [Trie.find?_insert_self, Trie.find?_insert_self]; exact .some he
  · rw [Trie.find?_insert_of_ne _ _ hk, Trie.find?_insert_of_ne _ _ hk]; exact h k'

/-- What a reference gives in the two tables: one id, with related entries. -/
inductive LookRel : Option (String × PEntry Rat) → Option (String × PEntry Rat) → Prop
  /-- Neither table has the name. -/
  | none : LookRel none none
  /-- Both tables have it, under one id. -/
  | some (n : String) {e e' : PEntry Rat} (h : EntryRel e e') : LookRel (some (n, e)) (some (n, e'))

private theorem FindRel.look {o o' : Option (PEntry Rat)} (h : FindRel o o') (n : String) :
    LookRel (o.map fun e => (n, e)) (o'.map fun e => (n, e)) := by
  cases h with
  | none => exact .none
  | some h => exact .some n h

private theorem NamesRel.lookupIn {t t' : Trie (PEntry Rat)} (h : NamesRel t t') (d : Trie Unit)
    (n : String) (nk : Key) :
      ∀ scopes, LookRel (lookupIn d t n nk scopes) (lookupIn d t' n nk scopes)
  | [] => (h nk).look n
  | (sid, sk) :: rest => by
    unfold PILean.Picture.Impl.lookupIn
    split
    · exact (h _).look _
    · exact h.lookupIn d n nk rest

/-! ### Contexts -/

/-- The context `ctx` in the scope with the transformation of `m`, and the context `ctx'` in the
image: the map of `ctx` is `m`, then the map of `ctx'`. -/
structure CtxRel (m : AxisMap Rat) (round : Bool) (ctx ctx' : Ctx Rat) : Prop where
  /-- The named scopes around. -/
  scopes : ctx.scopes = ctx'.scopes
  /-- The id of the nearest named scope. -/
  placeId : ctx.place.id = ctx'.place.id
  /-- The names of the whole picture. -/
  declared : ctx.declared = ctx'.declared
  /-- The node shapes. -/
  shapes : ctx.shapes = ctx'.shapes
  /-- The inherited style. -/
  style : ctx.style = ctx'.style
  /-- The named styles. -/
  styles : ctx.styles = ctx'.styles
  /-- The offset on the page. -/
  page : ctx.page = ctx'.page
  /-- The offset of the innermost scope of the author. -/
  basePage : ctx.basePage = ctx'.basePage
  /-- The reason that the map is not exact. -/
  why : ctx.why = ctx'.why
  /-- That reason is not a convention of drawing. -/
  whyFloating : ∀ w, ctx'.why = some w → w.conventional = false
  /-- The computed meeting points. -/
  meets : ctx.meets = ctx'.meets
  /-- How the wrappers move a named location. -/
  moved : ctx.moved = ctx'.moved
  /-- The scope has a map. -/
  affSome : ctx.aff.isSome
  /-- The map of the scope is `m`, then the map of the image. -/
  aff : affOf ctx.aff = (affOf ctx'.aff).comp m.toAff
  /-- The innermost scope of the author has a map. -/
  baseSome : ctx.base.isSome
  /-- It is `m`, then that of the image. -/
  base : affOf ctx.base = (affOf ctx'.base).comp m.toAff
  /-- The scope carries circles to circles when `m` and the image do. -/
  conformal : ctx.conformal = (m.conformal && ctx'.conformal)
  /-- In scales of one size, `round` tells whether the image does. -/
  round : m.conformal = true → ctx'.conformal = round
  /-- The scope turns the plane over when exactly one of `m` and the image does. -/
  mirror : m.conformal = true → ctx.mirror = (!m.equal != ctx'.mirror)
  /-- The same for all scales, by their signs. -/
  turns : ctx.mirror = (m.mirrors != ctx'.mirror)
  /-- Under a map that keeps directions, both keep them or neither does. -/
  homothetic : m.homothetic = true → ctx.homothetic = ctx'.homothetic

private theorem ctx_point (ctx : Ctx Rat) (p : Rat × Rat) :
    ctx.point p = ⟨(affOf ctx.aff).apply p, ctx.page⟩ := by
  unfold Ctx.point
  cases ctx.aff with
  | none =>
    simp only [affOf_none, Aff.id, Aff.apply, one_rat, zero_rat]
    congr 1; ext <;> grind
  | some a => rfl

private theorem ctx_lin (ctx : Ctx Rat) (v : Rat × Rat) : ctx.lin v = (affOf ctx.aff).lin v := by
  unfold Ctx.lin
  cases ctx.aff with
  | none => simp only [affOf_none, Aff.id, Aff.lin, one_rat, zero_rat]; ext <;> grind
  | some a => rfl

variable {round : Bool} {ctx ctx' : Ctx Rat}

private theorem CtxRel.point (h : CtxRel m round ctx ctx') (p : Rat × Rat) :
    ctx.point p = ctx'.point (m.apply p) := by
  rw [ctx_point, ctx_point, h.aff, h.page, comp_apply, toAff_apply]

private theorem CtxRel.lin (h : CtxRel m round ctx ctx') (v : Rat × Rat) :
    ctx.lin v = ctx'.lin (m.lin v) := by
  rw [ctx_lin, ctx_lin, h.aff, comp_lin, toAff_lin]

private theorem CtxRel.lookup (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t') (n : String) : LookRel (ctx.lookup t n) (ctx'.lookup t' n) := by
  unfold Ctx.lookup
  rw [h.scopes, h.declared]
  exact ht.lookupIn _ _ _ _

private theorem defer_rel (w : Reason) (c c' : Coord Rat) :
    LocRel (ctx.defer w c) (ctx'.defer w c') :=
  .deferred ..

private theorem CtxRel.named (h : CtxRel m round ctx ctx') {l l' : SLoc Rat} (hl : LocRel l l')
    (a a' : String) (c c' : Coord Rat) (ps ps' : List Problem) :
    LocRel (ctx.namedEval a c l ps).loc (ctx'.namedEval a' c' l' ps').loc := by
  unfold Ctx.namedEval Ctx.named
  rw [h.moved]
  cases ctx'.moved <;> cases hl
  all_goals first
    | exact .exact _
    | exact .deferred ..
    | (rename_i w _ _ _ _; cases w <;> exact .deferred ..)

private theorem lift1_rel {a a' : SLoc Rat} (h : LocRel a a') (c c' : Coord Rat)
    {f f' : SPos Rat → SLoc Rat} (hf : ∀ p, LocRel (f p) (f' p)) :
    LocRel (ctx.lift1 c a f) (ctx'.lift1 c' a' f') := by
  cases h with
  | exact p => exact hf p
  | deferred => exact .deferred ..

private theorem lift2_rel {a a' b b' : SLoc Rat} (h : LocRel a a') (k : LocRel b b')
    (c c' : Coord Rat)
    (f : SPos Rat → SPos Rat → SPos Rat) :
    LocRel (ctx.lift2 c a b fun p q => .exact (f p q))
      (ctx'.lift2 c' a' b' fun p q => .exact (f p q)) := by
  cases h <;> cases k <;> first
    | exact .exact _
    | exact .deferred ..

/-- The image of a coordinate has the location of the coordinate. -/
theorem run_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)} (ht : NamesRel t t')
    (a a' : String) : ∀ (c : Coord Rat) {c' : Coord Rat}, m.coord? c = some c' →
      LocRel (c.run t ctx a).loc (c'.run t' ctx' a').loc := by
  intro c
  induction c with
  | pt p =>
    intro c' hc; cases hc
    simp only [Coord.run, h.point]; exact .exact _
  | anchor n an =>
    intro c' hc; cases hc
    have hl := h.lookup ht n
    simp only [Coord.run]
    generalize ctx.lookup t n = x at hl
    generalize ctx'.lookup t' n = y at hl
    cases hl with
    | none => exact .deferred ..
    | some fid he =>
      cases he with
      | node hn b s tx =>
        rw [h.shapes]
        cases hn with
        | exact p =>
          simp only
          split
          · exact h.named (.exact _) ..
          · exact .deferred ..
          · exact h.named (.deferred ..) ..
        | deferred w =>
          simp only
          split
          · exact .deferred ..
          · exact h.named (.deferred ..) ..
      | coord hc => exact h.named hc ..
      | fit => exact h.named (.deferred ..) ..
      | path => exact .deferred ..
      | other => exact .deferred ..
      | scope => exact .deferred ..
  | border n c ih =>
    intro c' hc
    simp only [coord?, Option.map_eq_some_iff] at hc
    obtain ⟨c'', hc, rfl⟩ := hc
    have ih := ih hc
    have hl := h.lookup ht n
    simp only [Coord.run]
    generalize ctx.lookup t n = x at hl
    generalize ctx'.lookup t' n = y at hl
    cases hl with
    | none => exact .deferred ..
    | some fid he =>
      cases he with
      | node hn b s tx =>
        cases hn with
        | exact p => simp only [ih.why?]; exact h.named (.deferred ..) ..
        | deferred w => exact h.named (.deferred ..) ..
      | coord hc => exact h.named hc ..
      | fit => simp only [ih.why?]; exact h.named (.deferred ..) ..
      | path => exact .deferred ..
      | other => exact .deferred ..
      | scope => exact .deferred ..
  | shift c v ih =>
    intro c' hc
    simp only [coord?, Option.map_eq_some_iff] at hc
    obtain ⟨c'', hc, rfl⟩ := hc
    simp only [Coord.run, h.lin]
    exact lift1_rel (ih hc) _ _ fun p => .exact _
  | nudge c d ih =>
    intro c' hc
    simp only [coord?, Option.map_eq_some_iff] at hc
    obtain ⟨c'', hc, rfl⟩ := hc
    have ih := ih hc
    simp only [Coord.run]
    generalize (c.run t ctx a).loc = x at ih
    generalize (c''.run t' ctx' a').loc = y at ih
    cases ih with
    | exact => exact .exact _
    | deferred => exact .deferred ..
  | between p q r ihp ihq =>
    intro c' hc
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨p', hp, q', hq, rfl⟩ := hc
    exact lift2_rel (ihp hp) (ihq hq) _ _ _
  | corner p q ihp ihq =>
    intro c' hc
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨p', hp, q', hq, rfl⟩ := hc
    exact lift2_rel (ihp hp) (ihq hq) _ _ _
  | polar c r u ih =>
    intro c' hc
    have key {c'' : Coord Rat} (hc : m.coord? c = some c'') {r' : Rat} {u' : Turn}
        (hu : Scalar.unit? (K := Rat) u' = none ∧ Scalar.unit? (K := Rat) u = none ∨
          ∃ v v', Scalar.unit? (K := Rat) u' = some v' ∧ Scalar.unit? (K := Rat) u = some v ∧
            vsmul r' v' = m.lin (vsmul r v)) :
        LocRel ((Coord.polar c r u).run t ctx a).loc
          ((Coord.polar c'' r' u').run t' ctx' a').loc := by
      have ih := ih hc
      simp only [Coord.run]
      rcases hu with ⟨h1, h2⟩ | ⟨v, v', h1, h2, e⟩
      · rw [h1, h2, ih.why?]; exact .deferred ..
      · rw [h1, h2]; simp only [h.lin, e]
        exact lift1_rel ih _ _ fun p => .exact _
    simp only [coord?] at hc
    split at hc
    · next he =>
      rw [equal_iff] at he
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨c'', hc, rfl⟩ := hc
      refine key hc ?_
      cases hu : Scalar.unit? (K := Rat) u with
      | none => exact .inl ⟨rfl, rfl⟩
      | some v =>
        refine .inr ⟨v, v, rfl, rfl, ?_⟩
        simp only [vsmul, AxisMap.lin]; ext <;> grind
    · split at hc
      · next he =>
        rw [opposite_iff] at he
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨c'', hc, rfl⟩ := hc
        refine key hc ?_
        rw [unit?_neg]
        cases hu : Scalar.unit? (K := Rat) u with
        | none => exact .inl ⟨rfl, rfl⟩
        | some v =>
          refine .inr ⟨v, _, rfl, rfl, ?_⟩
          simp only [vsmul, AxisMap.lin]; ext <;> grind
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
        obtain ⟨v, hv, c'', hc, rfl⟩ := hc
        simp only [Coord.run, hv, h.lin]
        exact lift1_rel (ih hc) _ _ fun p => .exact _
  | foot p x y ihp ihx ihy =>
    intro c' hc
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨p', hp, x', hx, y', hy, rfl⟩ := hc
    have e := (ihp hp).worldPoints_cons ((ihx hx).worldPoints_cons
      ((ihy hy).worldPoints_cons (rfl : worldPoints [] = worldPoints [])))
    simp only [Coord.run, e]
    split
    · split
      · exact .deferred ..
      · exact .exact _
    · exact .deferred ..
    · exact .deferred ..
  | lineMeet p q x y ihp ihq ihx ihy =>
    intro c' hc
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨p', hp, q', hq, x', hx, y', hy, rfl⟩ := hc
    have e := (ihp hp).worldPoints_cons ((ihq hq).worldPoints_cons ((ihx hx).worldPoints_cons
      ((ihy hy).worldPoints_cons (rfl : worldPoints [] = worldPoints []))))
    simp only [Coord.run, e]
    split
    · split
      · exact .exact _
      · exact .deferred ..
    · exact .deferred ..
    · exact .deferred ..
  | meet p q k =>
    intro c' hc; cases hc
    have hp := h.lookup ht p
    have hq := h.lookup ht q
    simp only [Coord.run, h.meets]
    generalize ctx.lookup t p = x at hp
    generalize ctx'.lookup t' p = x' at hp
    generalize ctx.lookup t q = y at hq
    generalize ctx'.lookup t' q = y' at hq
    cases hp with
    | none => exact .deferred ..
    | some fp hp =>
      cases hq with
      | none => exact .deferred ..
      | some fq hq =>
        cases hp <;> cases hq
        case path.path p p' hp q q' hq =>
          simp only [hp.meetResult hq]
          split
          · split
            · exact h.named (.exact _) ..
            · exact .deferred ..
          · exact h.named (.deferred ..) ..
        all_goals first
          | exact h.named (.deferred ..) ..
          | exact .deferred ..
  | along p r =>
    intro c' hc; cases hc
    have hp := h.lookup ht p
    simp only [Coord.run]
    generalize ctx.lookup t p = x at hp
    generalize ctx'.lookup t' p = x' at hp
    cases hp with
    | none => exact .deferred ..
    | some fp hp =>
      cases hp with
      | path hp =>
        simp only [hp.worldPath]
        split
        · split
          · exact h.named (.exact _) ..
          · exact h.named (.deferred ..) ..
        · exact h.named (.deferred ..) ..
      | _ => exact .deferred ..

private theorem eval_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t')
    {c c' : Coord Rat} (hc : m.coord? c = some c') :
    LocRel (c.eval t ctx) (c'.eval t' ctx') := by
  have hr := run_rel h ht "" "" c hc
  simp only [Coord.eval, h.why]
  split
  · exact hr
  · rw [hr.why?]; exact .deferred ..

/-! ### Paths -/

/-- A resolved segment of the scope and of the image, as `PathRel` states it of paths. -/
structure SegRel (s s' : Seg (SLoc Rat)) : Prop where
  /-- The segments of world points are the same. -/
  points : s.traverse SLoc.world? = s'.traverse SLoc.world?
  /-- The first location that is not a world point has one reason. -/
  first : firstWhy s.coords = firstWhy s'.coords
  /-- The exact locations are the same. -/
  exact : s.coords.filterMap SLoc.world? = s'.coords.filterMap SLoc.world?
  /-- All the locations are the same, or the image has a floating one. -/
  all : s.coords.map SLoc.world? = s'.coords.map SLoc.world? ∨
    s'.coords.flatMap LocOf.inexact ≠ []

/-- A segment and its image with related locations. -/
theorem segRel_map {ev ev' : Coord Rat → SLoc Rat}
    (h : ∀ c c', m.coord? c = some c' → LocRel (ev c) (ev' c')) {s s' : Seg (Coord Rat)}
    (hs : s.traverse m.coord? = some s') : SegRel (s.map ev) (s'.map ev') := by
  cases s
  all_goals simp only [Seg.traverse, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.some.injEq] at hs
  case close => subst hs; exact ⟨rfl, rfl, rfl, .inl rfl⟩
  case move c | line c | hv c | vh c | bend c _ | outIn c _ _ _ | arcBy c _ =>
    obtain ⟨c', hc, rfl⟩ := hs
    have r := h _ _ hc
    simp only [Seg.map]
    generalize ev c = x at r ⊢
    generalize ev' c' = x' at r ⊢
    cases r <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩
  case quad c d | conic c d _ | arc c d _ | circle c d _ =>
    obtain ⟨c', hc, d', hd, rfl⟩ := hs
    have r := h _ _ hc
    have q := h _ _ hd
    simp only [Seg.map]
    generalize ev c = x at r ⊢
    generalize ev' c' = x' at r ⊢
    generalize ev d = y at q ⊢
    generalize ev' d' = y' at q ⊢
    cases r <;> cases q <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩
  case cubic c d e | ellipse c d e =>
    obtain ⟨c', hc, d', hd, e', he, rfl⟩ := hs
    have r := h _ _ hc
    have q := h _ _ hd
    have u := h _ _ he
    simp only [Seg.map]
    generalize ev c = x at r ⊢
    generalize ev' c' = x' at r ⊢
    generalize ev d = y at q ⊢
    generalize ev' d' = y' at q ⊢
    generalize ev e = z at u ⊢
    generalize ev' e' = z' at u ⊢
    cases r <;> cases q <;> cases u <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩

/-- In a context that is not exact, every location is left to the renderer, for a reason that is
not a convention of drawing. -/
theorem eval_deferred {w : Reason} (hw : ctx.why = some w) (hf : w.conventional = false)
    (t : Trie (PEntry Rat)) (c : Coord Rat) :
    ∃ w' c' f, c.eval t ctx = .deferred w' c' f ∧ w'.conventional = false := by
  simp only [Coord.eval, hw]
  refine ⟨_, _, _, rfl, ?_⟩
  cases (c.run t ctx "").loc.why? with
  | none => simp [Reason.worst, hf]
  | some v => unfold Reason.worst; cases hv : v.conventional <;> simp [hv, hf]

/-- In a context that is not exact, the location of a coordinate and of its image are left to the
renderer for one reason, which is not a convention of drawing. -/
theorem eval_deferred_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t') {w : Reason} (hw : ctx'.why = some w) {c c' : Coord Rat}
    (hc : m.coord? c = some c') : ∃ w' d d' f f', c.eval t ctx = .deferred w' d f ∧
      c'.eval t' ctx' = .deferred w' d' f' ∧ w'.conventional = false := by
  have r := eval_rel h ht hc
  obtain ⟨w', d, f, e, hf⟩ := eval_deferred (h.why.trans hw) (h.whyFloating w hw) t c
  obtain ⟨w'', d', f', e', -⟩ := eval_deferred hw (h.whyFloating w hw) t' c'
  rw [e, e'] at r
  cases r
  exact ⟨w', d, d', f, f', e, e', hf⟩

private theorem coord?_pt {c : Coord Rat} {p : Rat × Rat} (h : m.coord? c = some (.pt p)) :
    ∃ q, c = .pt q := by
  cases c with
  | pt q => exact ⟨q, rfl⟩
  | polar =>
    simp only [coord?] at h
    split at h
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at h
    · split at h <;> simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, reduceCtorEq,
        and_false, exists_false] at h
  | _ =>
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at h

private theorem pts_or (o c : Coord Rat) :
    (∀ a b, o = .pt a → c = .pt b → False) ∨ ∃ a b, o = .pt a ∧ c = .pt b := by
  cases o
  case pt a =>
    cases c
    case pt b => exact .inr ⟨a, b, rfl, rfl⟩
    all_goals exact .inl fun _ _ _ k => by cases k
  all_goals exact .inl fun _ _ h => by cases h

private theorem resolveSeg_circle {o c : Coord Rat} (hn : ∀ a b, o = .pt a → c = .pt b → False)
    (x : Bool)
    (t : Trie (PEntry Rat)) (ctx : Ctx Rat) : resolveSeg t ctx (.circle o c x) =
      if ctx.why.isSome then .circle (o.eval t ctx) (c.eval t ctx) x
      else if ctx.conformal then
        .circle (o.eval t ctx) (c.eval t ctx) (if ctx.mirror then !x else x)
      else .circle (ctx.defer .frame (o.run t ctx "").full) (ctx.defer .frame (c.run t ctx "").full)
        x := by
  cases o <;> cases c <;> first
    | exact (hn _ _ rfl rfl).elim
    | rfl

private theorem seg?_circle {o c : Coord Rat} (hn : ∀ a b, o = .pt a → c = .pt b → False)
    (x : Bool) :
    m.seg? round (.circle o c x) = if m.conformal then
      (m.coord? o).bind fun o => (m.coord? c).map (.circle o · (if m.equal then x else !x))
    else none := by
  cases o <;> cases c <;> first
    | exact (hn _ _ rfl rfl).elim
    | rfl

private theorem perp_apply (he : m.equal = true) (a b : Rat × Rat) :
    vadd (m.apply a) (vperp (vsub (m.apply b) (m.apply a))) =
      m.apply (vadd a (vperp (vsub b a))) := by
  rw [equal_iff] at he
  simp only [vadd, vperp, vsub, AxisMap.apply]; ext <;> grind

/-- The image of a segment has the locations of the segment. -/
theorem resolveSeg_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t') {s s' : Seg (Coord Rat)} (hs : m.seg? round s = some s') :
    SegRel (resolveSeg t ctx s) (resolveSeg t' ctx' s') := by
  have ev : ∀ c c', m.coord? c = some c' → LocRel (c.eval t ctx) (c'.eval t' ctx') :=
    fun c c' hc => eval_rel h ht hc
  have mirror : m.conformal = true → ctx.mirror = (!m.equal != ctx'.mirror) := h.mirror
  have opposite : m.conformal = true → m.equal = false → m.opposite = true := by
    intro h1 h2; simpa [AxisMap.conformal, h2] using h1
  cases s
  case bend c x =>
    simp only [seg?] at hs
    split at hs
    · next hm =>
      obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 hs
      simp only [resolveSeg, h.why, h.conformal, hm, Bool.true_and]
      cases hw : ctx'.why with
      | some w =>
        obtain ⟨w', d, d', f, f', e, e', -⟩ := eval_deferred_rel h ht hw hc
        simp only [Option.isSome_some, ite_true, Seg.map, e, e']
        exact ⟨rfl, rfl, rfl, .inl rfl⟩
      | none =>
        have r := ev _ _ hc
        simp only [Option.isSome_none, mirror hm]
        cases ctx'.conformal
        · exact ⟨rfl, rfl, rfl, .inl rfl⟩
        · have e : (if (!m.equal != ctx'.mirror) = true then -x else x) =
              if ctx'.mirror = true then -(if m.equal = true then x else -x)
                else if m.equal = true then x else -x := by
            cases m.equal <;> cases ctx'.mirror <;> simp [Rat.neg_neg]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, e]
          generalize Coord.eval t ctx c = y at r ⊢
          generalize Coord.eval t' ctx' c' = y' at r ⊢
          cases r <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · cases hs
  case arcBy c x =>
    simp only [seg?] at hs
    split at hs
    · next hm =>
      obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 hs
      simp only [resolveSeg, h.why, h.conformal, hm, Bool.true_and]
      cases hw : ctx'.why with
      | some w =>
        obtain ⟨w', d, d', f, f', e, e', -⟩ := eval_deferred_rel h ht hw hc
        simp only [Option.isSome_some, ite_true, Seg.map, e, e']
        exact ⟨rfl, rfl, rfl, .inl rfl⟩
      | none =>
        have r := ev _ _ hc
        simp only [Option.isSome_none, mirror hm]
        cases ctx'.conformal
        · exact ⟨rfl, rfl, rfl, .inl rfl⟩
        · have e : (if (!m.equal != ctx'.mirror) = true then -x else x) =
              if ctx'.mirror = true then -(if m.equal = true then x else -x)
                else if m.equal = true then x else -x := by
            cases m.equal <;> cases ctx'.mirror <;> simp [Rat.neg_neg]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, e]
          generalize Coord.eval t ctx c = y at r ⊢
          generalize Coord.eval t' ctx' c' = y' at r ⊢
          cases r <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · cases hs
  case arc o c x =>
    simp only [seg?] at hs
    split at hs
    · next hm =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨o', ho, c', hc, rfl⟩ := hs
      simp only [resolveSeg, h.why, h.conformal, hm, Bool.true_and]
      cases hw : ctx'.why with
      | some w =>
        obtain ⟨w', d, d', f, f', e, e', -⟩ := eval_deferred_rel h ht hw hc
        obtain ⟨w', d, d', f, f', i, i', -⟩ := eval_deferred_rel h ht hw ho
        simp only [Option.isSome_some, ite_true, Seg.map, e, e', i, i']
        exact ⟨rfl, rfl, rfl, .inl rfl⟩
      | none =>
        have r := ev _ _ hc
        have q := ev _ _ ho
        simp only [Option.isSome_none, mirror hm]
        cases ctx'.conformal
        · exact ⟨rfl, rfl, rfl, .inl rfl⟩
        · have e : (if (!m.equal != ctx'.mirror) = true then !x else x) =
              if ctx'.mirror = true then !(if m.equal = true then x else !x)
                else if m.equal = true then x else !x := by
            cases m.equal <;> cases ctx'.mirror <;> cases x <;> rfl
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, e]
          generalize Coord.eval t ctx c = y at r ⊢
          generalize Coord.eval t' ctx' c' = y' at r ⊢
          generalize Coord.eval t ctx o = z at q ⊢
          generalize Coord.eval t' ctx' o' = z' at q ⊢
          cases q <;> cases r <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · cases hs
  case outIn c x y l =>
    simp only [seg?] at hs
    split at hs
    · next hm =>
      obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 hs
      simp only [resolveSeg, h.why, h.homothetic hm]
      have r := segRel_map ev hs
      split
      · exact r
      · split
        · exact r
        · exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · cases hs
  case circle o c x =>
    rcases pts_or o c with hn | ⟨a, b, rfl, rfl⟩
    · rw [seg?_circle hn] at hs
      split at hs
      · next hm =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
        obtain ⟨o', ho, c', hc, rfl⟩ := hs
        have hn' : ∀ a b, o' = .pt a → c' = .pt b → False := by
          rintro a b rfl rfl
          obtain ⟨p, rfl⟩ := coord?_pt ho
          obtain ⟨q, rfl⟩ := coord?_pt hc
          exact hn _ _ rfl rfl
        rw [resolveSeg_circle hn, resolveSeg_circle hn']
        simp only [h.why, h.conformal, hm, Bool.true_and]
        cases hw : ctx'.why with
        | some w =>
          obtain ⟨w', d, d', f, f', e, e', -⟩ := eval_deferred_rel h ht hw hc
          obtain ⟨w', d, d', f, f', i, i', -⟩ := eval_deferred_rel h ht hw ho
          simp only [Option.isSome_some, ite_true, e, e', i, i']
          exact ⟨rfl, rfl, rfl, .inl rfl⟩
        | none =>
          have r := ev _ _ hc
          have q := ev _ _ ho
          simp only [Option.isSome_none, mirror hm]
          cases ctx'.conformal
          · exact ⟨rfl, rfl, rfl, .inl rfl⟩
          · have e : (if (!m.equal != ctx'.mirror) = true then !x else x) =
                if ctx'.mirror = true then !(if m.equal = true then x else !x)
                  else if m.equal = true then x else !x := by
              cases m.equal <;> cases ctx'.mirror <;> cases x <;> rfl
            simp only [Bool.false_eq_true, ite_false, ite_true, e]
            generalize Coord.eval t ctx c = y at r ⊢
            generalize Coord.eval t' ctx' c' = y' at r ⊢
            generalize Coord.eval t ctx o = z at q ⊢
            generalize Coord.eval t' ctx' o' = z' at q ⊢
            cases q <;> cases r <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩
      · cases hs
    · have hs : (if m.equal || (m.opposite && round) then
          some (.circle (.pt (m.apply a)) (.pt (m.apply b)) (if m.equal then x else !x))
        else some (oval m a b)) = some s' := hs
      have exact (hw : ctx'.why = none) (p : Rat × Rat) :
          Coord.eval t ctx (.pt p) = .exact (ctx'.point (m.apply p)) ∧
            Coord.eval t' ctx' (.pt (m.apply p)) = .exact (ctx'.point (m.apply p)) := by
        simp only [Coord.eval, h.why, hw, Coord.run, h.point, and_self]
      cases hw : ctx'.why with
      | some w =>
        obtain ⟨w', d, d', f, f', e, e', hf⟩ := eval_deferred_rel h ht hw (c := .pt a) rfl
        obtain ⟨u, g, g', k, k', i, i', -⟩ := eval_deferred_rel h ht hw (c := .pt b) rfl
        obtain ⟨_, _, v, _, l, _, j, _⟩ := eval_deferred_rel h ht hw
          (c := .pt (vadd a (vperp (vsub b a)))) rfl
        split at hs
        · cases hs
          simp only [resolveSeg, h.why, hw, Option.isSome_some, ite_true, Seg.map, e, e', i, i']
          exact ⟨rfl, rfl, rfl, .inl rfl⟩
        · cases hs
          simp only [oval, resolveSeg, h.why, hw, Option.isSome_some, ite_true, Seg.map, e, e', i,
            i', j]
          refine ⟨rfl, rfl, rfl, .inr ?_⟩
          simp [Seg.coords, LocOf.inexact, hf]
      | none =>
        have exact := exact hw
        have third (p : Rat × Rat) : ctx.point p = ctx'.point (m.apply p) := h.point p
        split at hs
        · next hr =>
          cases hs
          have hm : m.conformal = true := by
            cases h1 : m.equal <;> cases h2 : m.opposite <;> simp_all [AxisMap.conformal]
          simp only [resolveSeg, h.why, hw, Option.isSome_none, h.conformal, hm, Bool.true_and,
            exact, third, mirror hm]
          cases hc : ctx'.conformal with
          | false =>
            have he : m.equal = true := by
              have := h.round hm
              rw [hc] at this
              simpa [← this] using hr
            simp only [Bool.false_eq_true, ite_false, perp_apply he]
            exact ⟨rfl, rfl, rfl, .inl rfl⟩
          | true =>
            have e : (if (!m.equal != ctx'.mirror) = true then !x else x) =
                if ctx'.mirror = true then !(if m.equal = true then x else !x)
                  else if m.equal = true then x else !x := by
              cases m.equal <;> cases ctx'.mirror <;> cases x <;> rfl
            simp only [Bool.false_eq_true, ite_false, ite_true, e]
            exact ⟨rfl, rfl, rfl, .inl rfl⟩
        · next hr =>
          cases hs
          have hc : ctx.conformal = false := by
            rw [h.conformal]
            cases hm : m.conformal with
            | false => rfl
            | true =>
              rw [h.round hm]
              cases h1 : m.equal <;> cases h2 : m.opposite <;> simp_all [AxisMap.conformal]
          simp only [resolveSeg, h.why, hw, Option.isSome_none, hc, oval, Seg.map, exact, third,
            Bool.false_eq_true, ite_false]
          exact ⟨rfl, rfl, rfl, .inl rfl⟩
  all_goals
    simp only [seg?] at hs
    have r := segRel_map ev hs
    simp only [Seg.traverse, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq] at hs
    first
      | (obtain ⟨_, -, _, -, _, -, rfl⟩ := hs; simpa only [resolveSeg, ite_self] using r)
      | (obtain ⟨_, -, _, -, rfl⟩ := hs; simpa only [resolveSeg, ite_self] using r)
      | (obtain ⟨_, -, rfl⟩ := hs; simpa only [resolveSeg, ite_self] using r)
      | (subst hs; simpa only [resolveSeg, ite_self] using r)

private theorem map_or {ls ls' ks ks' : List (SLoc Rat)}
    (h : ls.map SLoc.world? = ls'.map SLoc.world? ∨ ls'.flatMap LocOf.inexact ≠ [])
    (k : ks.map SLoc.world? = ks'.map SLoc.world? ∨ ks'.flatMap LocOf.inexact ≠ []) :
    (ls ++ ks).map SLoc.world? = (ls' ++ ks').map SLoc.world? ∨
      (ls' ++ ks').flatMap LocOf.inexact ≠ [] := by
  rcases h with h | h
  · rcases k with k | k
    · left; rw [List.map_append, List.map_append, h, k]
    · right; rw [List.flatMap_append]; intro e; exact k (List.append_eq_nil_iff.1 e).2
  · right; rw [List.flatMap_append]; intro e; exact h (List.append_eq_nil_iff.1 e).1

private theorem PathRel.rfl (p : Path (SLoc Rat)) :
    PathRel p p := ⟨by rfl, by rfl, by rfl, .inl (by rfl)⟩

private theorem PathRel.nil (r : FillRule) : PathRel (.segs [] r) (.segs [] r) := .rfl _

private theorem PathRel.cons {s s' : Seg (SLoc Rat)} (h : SegRel s s')
    {ss ss' : List (Seg (SLoc Rat))}
    {r : FillRule} (k : PathRel (.segs ss r) (.segs ss' r)) :
    PathRel (.segs (s :: ss) r) (.segs (s' :: ss') r) where
  points := by
    have h1 := h.points
    have h2 := k.points
    simp only [Path.traverse, traverseList] at h2 ⊢
    rw [h1]
    cases s'.traverse SLoc.world? with
    | none => rfl
    | some x =>
      generalize traverseList (Seg.traverse SLoc.world?) ss = y at h2 ⊢
      generalize traverseList (Seg.traverse SLoc.world?) ss' = y' at h2 ⊢
      cases y <;> cases y' <;> simp_all
  first := by simpa only [Path.coords, List.flatMap_cons] using firstWhy_append h.first k.first
  exact := by
    have h2 := k.exact
    simp only [Path.coords, List.flatMap_cons, List.filterMap_append] at h2 ⊢
    rw [h.exact, h2]
  all := by simpa only [Path.coords, List.flatMap_cons] using map_or h.all k.all

private theorem PathRel.op {p p' q q' : Path (SLoc Rat)} (o : BoolOp) (h : PathRel p p')
    (k : PathRel q q') : PathRel (.op o p q) (.op o p' q') where
  points := by simp only [Path.traverse, h.points, k.points]
  first := firstWhy_append h.first k.first
  exact := by simp only [Path.coords, List.filterMap_append, h.exact, k.exact]
  all := map_or h.all k.all

/-- The image of a path has the locations of the path. -/
theorem resolvePath_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t') : ∀ {p p' : Path (Coord Rat)}, pathIn? m round p = some p' →
      PathRel (resolvePath t ctx p) (resolvePath t' ctx' p')
  | .segs ss r, p', hp => by
    simp only [pathIn?, Option.map_eq_some_iff] at hp
    obtain ⟨ss', hs, rfl⟩ := hp
    simp only [resolvePath]
    induction ss generalizing ss' with
    | nil => cases hs; exact .nil r
    | cons s ss ih =>
      obtain ⟨s', ss', h1, h2, rfl⟩ := traverseList_cons hs
      exact .cons (resolveSeg_rel h ht h1) (ih _ h2)
  | .ofName n, p', hp => by
    cases hp
    have hl := h.lookup ht n
    simp only [resolvePath]
    generalize ctx.lookup t n = x at hl
    generalize ctx'.lookup t' n = y at hl
    cases hl with
    | none => exact .rfl _
    | some fid he => cases he <;> first | exact .rfl _ | assumption
  | .op o p q, p', hp => by
    simp only [pathIn?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    exact .op o (resolvePath_rel h ht ha) (resolvePath_rel h ht hb)

/-! ### Marks -/

/-- The locations of two lists of marks: the exact ones are the same, and all are the same unless a
mark of the second list has a floating location. -/
structure MarksRel (ms ms' : List (PMark Rat)) : Prop where
  /-- The exact locations of each mark are the same. -/
  exact : ms.map (·.shape.locs.filterMap SLoc.world?) = ms'.map (·.shape.locs.filterMap SLoc.world?)
  /-- All of them are the same, or a mark of the image has a floating one. -/
  all : ms.map (·.shape.locs.map SLoc.world?) = ms'.map (·.shape.locs.map SLoc.world?) ∨
    ∃ mk ∈ ms', mk.shape.locs.flatMap LocOf.inexact ≠ []

private theorem MarksRel.cons {ms ms' : List (PMark Rat)} (h : MarksRel ms ms') {k k' : PMark Rat}
    (he : k.shape.locs.filterMap SLoc.world? = k'.shape.locs.filterMap SLoc.world?)
    (ha : k.shape.locs.map SLoc.world? = k'.shape.locs.map SLoc.world? ∨
      k'.shape.locs.flatMap LocOf.inexact ≠ []) : MarksRel (k :: ms) (k' :: ms') where
  exact := by rw [List.map_cons, List.map_cons, he, h.exact]
  all := by
    rcases ha with ha | ha
    · rcases h.all with h | ⟨mk, hm, h⟩
      · left; rw [List.map_cons, List.map_cons, ha, h]
      · right; exact ⟨mk, List.mem_cons_of_mem _ hm, h⟩
    · right; exact ⟨k', List.mem_cons_self, ha⟩

/-- Two lists of locations are related one by one. -/
inductive LocsRel : List (SLoc Rat) → List (SLoc Rat) → Prop
  /-- No location. -/
  | nil : LocsRel [] []
  /-- One more location in each list. -/
  | cons {l l' : SLoc Rat} {ls ls' : List (SLoc Rat)} (h : LocRel l l') (hs : LocsRel ls ls') :
    LocsRel (l :: ls) (l' :: ls')

/-- A mark with related locations. -/
theorem MarksRel.consLocs {ms ms' : List (PMark Rat)} (h : MarksRel ms ms') {k k' : PMark Rat}
    (hl : LocsRel k.shape.locs k'.shape.locs) : MarksRel (k :: ms) (k' :: ms') := by
  have e : k.shape.locs.map SLoc.world? = k'.shape.locs.map SLoc.world? := by
    generalize k.shape.locs = ls at hl ⊢
    generalize k'.shape.locs = ls' at hl ⊢
    induction hl with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.map_cons, h.world?, ih]
  refine h.cons ?_ (.inl e)
  have f (l : List (SLoc Rat)) :
      l.filterMap SLoc.world? = (l.map SLoc.world?).filterMap id := by
    rw [List.filterMap_map]; rfl
  rw [f, f, e]

private theorem MarksRel.labels {id id' : String} {why why' : Label → List Reason} :
    ∀ (ls : List Label) (k : Nat) {ms ms' : List (PMark Rat)}, MarksRel ms ms' →
      MarksRel (ctx.labelMarks id why k ls ms) (ctx'.labelMarks id' why' k ls ms')
  | [], _, _, _, h => h
  | _ :: ls, k, _, _, h => MarksRel.labels ls (k + 1) (h.cons rfl (.inl rfl))

/-! ### States -/

/-- The states after the elements of the scope and after their images. -/
structure StRel (st st' : St Rat) : Prop where
  /-- The names. -/
  names : NamesRel st.names st'.names
  /-- The number of nodes. -/
  nboxes : st.nboxes = st'.nboxes
  /-- The computed meeting points. -/
  meets : st.meets = st'.meets
  /-- The marks. -/
  marks : MarksRel st.marks st'.marks

variable {st st' : St Rat}

private theorem StRel.report (h : StRel st st') (ps ps' : List Problem) :
    StRel (st.report ps) (st'.report ps') := ⟨h.names, h.nboxes, h.meets, h.marks⟩

private theorem StRel.reportLeft (h : StRel st st') (ps : List Problem) :
    StRel (st.report ps) st' :=
  ⟨h.names, h.nboxes, h.meets, h.marks⟩

private theorem StRel.note (h : StRel st st') (id id' : String) (rs rs' : List Reason) :
    StRel (st.note id rs) (st'.note id' rs') := by
  cases rs <;> cases rs' <;> exact ⟨h.names, h.nboxes, h.meets, h.marks⟩

private theorem StRel.name (h : StRel st st') (hc : CtxRel m round ctx ctx') (n id id' : String)
    {e e' : PEntry Rat} (he : EntryRel e e') :
    StRel (st.name ctx n id e) (st'.name ctx' n id' e') := by
  unfold St.name
  rw [hc.scopes]
  split
  · split <;> exact ⟨h.names, h.nboxes, h.meets, h.marks⟩
  · next k _ =>
    have hf := h.names (Key.join ((ctx'.scopes.head?.map (·.2)).getD []) k)
    simp only
    generalize st.names.find? _ = x at hf
    generalize st'.names.find? _ = y at hf
    cases hf with
    | none => exact ⟨h.names.insert _ he, h.nboxes, h.meets, h.marks⟩
    | some => exact ⟨h.names, h.nboxes, h.meets, h.marks⟩

private theorem addGroup_nboxes (st : St Rat) (inner : Ctx Rat) (s : Scope Rat) (id : String) :
    (st.addGroup inner s id).nboxes = st.nboxes := by
  unfold St.addGroup; split <;> rfl

private theorem StRel.addGroup (h : StRel st st') (inner inner' : Ctx Rat) (s s' : Scope Rat)
    (id id' : String) : StRel (st.addGroup inner s id) (st'.addGroup inner' s' id') where
  names := by rw [St.addGroup_names, St.addGroup_names]; exact h.names
  nboxes := by rw [addGroup_nboxes, addGroup_nboxes]; exact h.nboxes
  meets := by rw [St.addGroup_meets, St.addGroup_meets]; exact h.meets
  marks := by rw [St.addGroup_marks, St.addGroup_marks]; exact h.marks

private theorem CtxRel.withMeets (h : CtxRel m round ctx ctx')
    (ms : List ((String × String) × Except Reason (List (Rat × Rat)))) :
    CtxRel m round (ctx.withMeets ms) (ctx'.withMeets ms) :=
  { scopes := h.scopes, placeId := h.placeId, declared := h.declared, shapes := h.shapes
    style := h.style, styles := h.styles, page := h.page, basePage := h.basePage, why := h.why
    whyFloating := h.whyFloating, meets := rfl, moved := h.moved, affSome := h.affSome
    aff := h.aff, baseSome := h.baseSome, base := h.base, conformal := h.conformal
    round := h.round, mirror := h.mirror, turns := h.turns, homothetic := h.homothetic }

private theorem meetPairs_coord? : ∀ (c : Coord Rat) {c' : Coord Rat}, m.coord? c = some c' →
    c'.meetPairs = c.meetPairs := by
  intro c
  induction c with
  | pt | anchor | meet | along => intro c' h; cases h; rfl
  | border _ c ih | shift c _ ih | nudge c _ ih =>
    intro c' h
    simp only [coord?, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    show a.meetPairs = c.meetPairs
    exact ih ha
  | between a b _ iha ihb | corner a b iha ihb =>
    intro c' h
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Coord.meetPairs, iha ha, ihb hb]
  | polar c _ _ ih =>
    intro c' h
    simp only [coord?] at h
    split at h
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      show a.meetPairs = c.meetPairs
      exact ih ha
    · split at h
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
        show a.meetPairs = c.meetPairs
        exact ih ha
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨u, -, a, ha, rfl⟩ := h
        show a.meetPairs = c.meetPairs
        exact ih ha
  | foot a b c iha ihb ihc =>
    intro c' h
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    simp only [Coord.meetPairs, iha ha, ihb hb, ihc hc]
  | lineMeet a b c d iha ihb ihc ihd =>
    intro c' h
    simp only [coord?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, c', hc, d', hd, rfl⟩ := h
    simp only [Coord.meetPairs, iha ha, ihb hb, ihc hc, ihd hd]

private theorem StRel.cacheMeets (h : StRel st st') (hc : CtxRel m round ctx ctx')
    {cs cs' : List (Coord Rat)} (hs : cs.flatMap Coord.meetPairs = cs'.flatMap Coord.meetPairs) :
    StRel (st.cacheMeets ctx cs) (st'.cacheMeets ctx' cs') := by
  refine ⟨h.names, h.nboxes, ?_, h.marks⟩
  simp only [St.cacheMeets, h.meets, hs]
  congr 1
  funext ms pq
  obtain ⟨p, q⟩ := pq
  have hp := hc.lookup h.names p
  have hq := hc.lookup h.names q
  simp only
  generalize ctx.lookup st.names p = x at hp ⊢
  generalize ctx'.lookup st'.names p = x' at hp ⊢
  generalize ctx.lookup st.names q = y at hq ⊢
  generalize ctx'.lookup st'.names q = y' at hq ⊢
  cases hp with
  | none => rfl
  | some fp hp =>
    cases hq with
    | none => cases hp <;> rfl
    | some fq hq =>
      cases hp <;> cases hq
      case path.path hp _ _ hq => simp only [hp.meetResult hq]
      all_goals rfl

private theorem CtxRel.styleOf (h : CtxRel m round ctx ctx') (d : StyleDelta)
    (every : List String) :
    ctx.styleOf d every = ctx'.styleOf d every := by
  simp only [Ctx.styleOf, h.style, h.styles]

private theorem locsRel_annot (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t') {a a' : Annot (Coord Rat)} (ha : m.annot? a = some a') :
    LocsRel
      (if ctx.mirror then (a.map (Coord.eval t ctx)).mirrored else a.map (Coord.eval t ctx)).coords
      (if ctx'.mirror then (a'.map (Coord.eval t' ctx')).mirrored
        else a'.map (Coord.eval t' ctx')).coords := by
  rw [h.turns]
  cases a <;>
    simp only [annot?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  case corner =>
    obtain ⟨p, hp, q, hq, rfl⟩ := ha
    cases m.mirrors <;> cases ctx'.mirror <;>
      exact .cons (eval_rel h ht hp) (.cons (eval_rel h ht hq) .nil)
  case rightAngle =>
    obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := ha
    cases m.mirrors <;> cases ctx'.mirror <;>
      exact .cons (eval_rel h ht hp) (.cons (eval_rel h ht hq) (.cons (eval_rel h ht hr) .nil))
  case angle =>
    obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := ha
    cases m.mirrors <;> cases ctx'.mirror <;> first
      | exact .cons (eval_rel h ht hp) (.cons (eval_rel h ht hq) (.cons (eval_rel h ht hr) .nil))
      | exact .cons (eval_rel h ht hr) (.cons (eval_rel h ht hq) (.cons (eval_rel h ht hp) .nil))

/-! ### Problems -/

private theorem reportRev_eq_nil : ∀ {ps seen acc : List Problem},
    reportRev ps seen acc = [] → acc = []
  | [], _, _, h => h
  | p :: ps, seen, acc, h => by
    unfold reportRev at h
    split at h
    · exact reportRev_eq_nil h
    · exact absurd (reportRev_eq_nil h) (by simp)

/-- If there is no problem after a report, there was none before it, and none is reported. -/
theorem report_eq_nil {st : St Rat} {ps : List Problem} (h : (st.report ps).problems = []) :
    st.problems = [] ∧ ps = [] := by
  have h : reportRev ps [] st.problems = [] := h
  refine ⟨reportRev_eq_nil h, ?_⟩
  cases ps with
  | nil => rfl
  | cons p ps =>
    unfold reportRev at h
    exact absurd (reportRev_eq_nil (by simpa using h)) (by simp)

/-- If there is no problem after a name is stored, there was none before. -/
theorem name_eq_nil {st : St Rat} {ctx : Ctx Rat} {n id : String} {e : PEntry Rat}
    (h : (st.name ctx n id e).problems = []) : st.problems = [] := by
  unfold St.name at h
  split at h
  · split at h
    · exact h
    · cases h
  · simp only at h
    split at h
    · cases h
    · exact h

private theorem note_problems (st : St Rat) (id : String) (rs : List Reason) :
    (st.note id rs).problems = st.problems := by cases rs <;> rfl

/-- If there is no problem after a scope is recorded, there was none before. -/
theorem addGroup_eq_nil {st : St Rat} {inner : Ctx Rat} {s : Scope Rat} {id : String}
    (h : (st.addGroup inner s id).problems = []) : st.problems = [] := by
  unfold St.addGroup at h
  split at h
  · exact h
  · exact (report_eq_nil h).1

/-- An element that is marked as misused has a problem. -/
theorem misused_ne_nil (ctx : Ctx Rat) (id w : String) (l : Leaf Rat) (st : St Rat) :
    (st.addLeaf ctx id (.misused w l)).problems ≠ [] := by
  intro h
  simp only [St.addLeaf] at h
  split at h
  · next hc => rw [h] at hc; cases hc
  · exact absurd (report_eq_nil h).2 (by simp)

private theorem addLeaf_eq_nil {ctx : Ctx Rat} {id : String} : ∀ {l : Leaf Rat} {st : St Rat},
    (st.addLeaf ctx id l).problems = [] → st.problems = []
  | .path .., _, h | .node .., _, h | .fit .., _, h | .annot .., _, h | .raster .., _, h => by
    simp only [St.addLeaf] at h
    exact (report_eq_nil (name_eq_nil h)).1
  | .coord .., st, h => by
    simp only [St.addLeaf] at h
    have := (report_eq_nil (name_eq_nil h)).1
    rwa [note_problems] at this
  | .misused .., _, h => absurd h (misused_ne_nil _ _ _ _ _)

mutual

private theorem resolveInto_eq_nil {ctx : Ctx Rat} {i : Nat} : ∀ {e : Elem Rat} {st : St Rat},
    (e.resolveInto ctx i st).problems = [] → st.problems = []
  | .leaf l, st, h => by
    rw [Elem.resolveInto] at h
    have h := addLeaf_eq_nil h
    exact h
  | .scope s body, st, h => by
    unfold Elem.resolveInto at h
    simp only at h
    split at h
    · exact (report_eq_nil h).1
    · exact (report_eq_nil (name_eq_nil (addGroup_eq_nil (resolveListInto_eq_nil h)))).1

/-- If there is no problem after a list of elements is resolved, there was none before. -/
theorem resolveListInto_eq_nil {ctx : Ctx Rat} {i : Nat} : ∀ {es : List (Elem Rat)}
    {st : St Rat},
    (Elem.resolveListInto ctx i es st).problems = [] → st.problems = []
  | [], _, h => h
  | _ :: _, _, h => by
    rw [Elem.resolveListInto] at h
    exact resolveInto_eq_nil (resolveListInto_eq_nil h)

end

/-! ### Leaves -/

private theorem meetCoords_leaf {l : Leaf Rat} (h : ∀ w l', leaf m round l ≠ .misused w l') :
    l.meetCoords.flatMap Coord.meetPairs = (leaf m round l).meetCoords.flatMap Coord.meetPairs := by
  cases l with
  | path n p st ls =>
    simp only [leaf] at h ⊢
    cases hp : pathIn? m round p with
    | none => rw [hp] at h; exact absurd rfl (h _ _)
    | some => rfl
  | node n c t a st ls ps =>
    simp only [leaf] at h ⊢
    cases hp : m.coord? c with
    | none => rw [hp] at h; exact absurd rfl (h _ _)
    | some c' => simp [Leaf.meetCoords, meetPairs_coord? c hp]
  | coord n c =>
    simp only [leaf] at h ⊢
    cases hp : m.coord? c with
    | none => rw [hp] at h; exact absurd rfl (h _ _)
    | some c' => simp [Leaf.meetCoords, meetPairs_coord? c hp]
  | fit => rfl
  | annot n a st =>
    simp only [leaf] at h ⊢
    cases hp : m.annot? a with
    | none => rw [hp] at h; exact absurd rfl (h _ _)
    | some a' =>
      cases a <;> simp only [annot?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      case corner =>
        obtain ⟨p, hp, q, hq, rfl⟩ := hp
        simp [Leaf.meetCoords, Annot.coords, meetPairs_coord? _ hp, meetPairs_coord? _ hq]
      case rightAngle =>
        obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := hp
        simp [Leaf.meetCoords, Annot.coords, meetPairs_coord? _ hp, meetPairs_coord? _ hq,
          meetPairs_coord? _ hr]
      case angle =>
        obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := hp
        cases m.mirrors <;> simp [Leaf.meetCoords, meetPairs_coord? _ hq]
  | raster n lo hi im =>
    simp only [leaf] at h ⊢
    cases hp : m.coord? lo with
    | none => rw [hp] at h; exact absurd rfl (h _ _)
    | some lo' =>
      cases hq : m.coord? hi with
      | none => rw [hp, hq] at h; exact absurd rfl (h _ _)
      | some hi' => simp [Leaf.meetCoords, meetPairs_coord? _ hp, meetPairs_coord? _ hq]
  | misused w l => exact absurd rfl (h _ _)

private theorem leaf_name (l : Leaf Rat) : (leaf m round l).name = l.name := by
  cases l with
  | path n p st ls => simp only [leaf]; cases pathIn? m round p <;> rfl
  | node n c t a st ls ps => simp only [leaf]; cases m.coord? c <;> rfl
  | coord n c => simp only [leaf]; cases m.coord? c <;> rfl
  | annot n a st => simp only [leaf]; cases m.annot? a <;> rfl
  | raster n lo hi im =>
    simp only [leaf]
    cases m.coord? lo <;> cases m.coord? hi <;> rfl
  | fit | misused => rfl

/-- The id of a reference of a box that fits around elements; `part` has the ids of parts of
texts. -/
def fitId (part : String → Option String) (x : String × Option (String × PEntry Rat)) : String :=
  ((x.2.map (·.1)).orElse fun _ => part x.1).getD x.1

/-- The reason of a reference of a box that fits around elements; `part` has the ids of parts of
texts. -/
def fitWhy (part : String → Option String) (x : String × Option (String × PEntry Rat)) :
    Option Reason :=
  match x.2 with
  | none => (part x.1).map fun _ => .declared partWhy
  | some (_, .path _) => some .outline
  | some (_, .node c ..) | some (_, .coord c) => c.why?.map Reason.input
  | some (_, .fit _ w) => w
  | _ => none

private theorem partOf_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)} (ht : NamesRel t t')
    (n : String) : ctx.partOf t n = ctx'.partOf t' n := by
  unfold Ctx.partOf
  congr 1
  funext ⟨node, part⟩
  have hl := h.lookup ht node
  dsimp only
  generalize ctx.lookup t node = x at hl ⊢
  generalize ctx'.lookup t' node = y at hl ⊢
  cases hl with
  | none => rfl
  | some fid he => cases he <;> rfl

private theorem fit_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t') (part : String → Option String) (ns : List String) :
    (ns.map fun n => (n, ctx.lookup t n)).map (fitId part) =
        (ns.map fun n => (n, ctx'.lookup t' n)).map (fitId part) ∧
      (ns.map fun n => (n, ctx.lookup t n)).filterMap (fitWhy part) =
        (ns.map fun n => (n, ctx'.lookup t' n)).filterMap (fitWhy part) := by
  induction ns with
  | nil => exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    have hl := h.lookup ht n
    simp only [List.map_cons, List.filterMap_cons, ih.1, ih.2]
    generalize ctx.lookup t n = x at hl ⊢
    generalize ctx'.lookup t' n = y at hl ⊢
    cases hl with
    | none => exact ⟨rfl, rfl⟩
    | some fid he =>
      refine ⟨rfl, ?_⟩
      cases he with
      | node hn => simp only [fitWhy, hn.why?]
      | coord hn => simp only [fitWhy, hn.why?]
      | _ => rfl

private theorem filterMap_ext {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x) (l : List α) :
    l.filterMap f = l.filterMap g := by rw [funext h]

private theorem EntryRel.ofEq {a a' : List String} {w w' : Option Reason} (ha : a = a')
    (hw : w = w') :
    EntryRel (.fit a w) (.fit a' w') := by subst ha hw; exact .fit ..

/-- The image of a leaf has the marks of the leaf. -/
theorem addLeaf_rel (h : CtxRel m round ctx ctx') (hs : StRel st st') (id id' : String)
    (l : Leaf Rat) (hp : (st'.addLeaf ctx' id' (leaf m round l)).problems = []) :
    StRel (st.addLeaf ctx id l) (st'.addLeaf ctx' id' (leaf m round l)) := by
  cases l with
  | path n p sty ls =>
    simp only [leaf] at hp ⊢
    cases hq : pathIn? m round p with
    | none => rw [hq] at hp; exact absurd hp (misused_ne_nil _ _ _ _ _)
    | some p' =>
      have r := resolvePath_rel h hs.names hq
      simp only [Option.map_some, Option.getD_some, St.addLeaf]
      refine StRel.name ?_ h _ _ _ (.path r)
      refine StRel.report ?_ _ _
      exact ⟨hs.names, hs.nboxes, hs.meets, .labels _ _ (hs.marks.cons r.exact r.all)⟩
  | node n c t a sty ls ps =>
    simp only [leaf] at hp ⊢
    cases hq : m.coord? c with
    | none => rw [hq] at hp; exact absurd hp (misused_ne_nil _ _ _ _ _)
    | some c' =>
      have r := eval_rel h hs.names hq
      simp only [Option.map_some, Option.getD_some, St.addLeaf, h.styleOf, h.shapes, hs.nboxes]
      generalize c.eval st.names ctx = x at r ⊢
      generalize c'.eval st'.names ctx' = y at r ⊢
      cases r with
      | exact p =>
        dsimp only
        cases anchorOffset? ctx'.shapes st'.nboxes
          ((ctx'.styleOf sty ["every node"]).shape.getD .plain) a with
        | some off =>
          refine StRel.name (StRel.report ?_ _ _) h _ _ _ (.node (.exact _) ..)
          exact ⟨hs.names, rfl, hs.meets, .labels _ _ (hs.marks.consLocs (.cons (.exact _) .nil))⟩
        | none =>
          refine StRel.name (StRel.report ?_ _ _) h _ _ _ (.node (.deferred ..) ..)
          exact ⟨hs.names, rfl, hs.meets,
            .labels _ _ (hs.marks.consLocs (.cons (.deferred ..) .nil))⟩
      | deferred =>
        dsimp only
        refine StRel.name (StRel.report ?_ _ _) h _ _ _ (.node (.deferred ..) ..)
        exact ⟨hs.names, rfl, hs.meets,
          .labels _ _ (hs.marks.consLocs (.cons (.deferred ..) .nil))⟩
  | coord n c =>
    simp only [leaf] at hp ⊢
    cases hq : m.coord? c with
    | none => rw [hq] at hp; exact absurd hp (misused_ne_nil _ _ _ _ _)
    | some c' =>
      simp only [Option.map_some, Option.getD_some, St.addLeaf]
      exact ((hs.note ..).report ..).name h _ _ _ (.coord (eval_rel h hs.names hq))
  | fit n around sep sty =>
    have r := fit_rel h hs.names (fun n => ctx'.partOf st'.names n) around
    simp only [leaf, Option.getD_some, St.addLeaf, partOf_rel h hs.names]
    refine StRel.name ?_ h _ _ _ (.ofEq r.1 (congrArg List.head?
      ((filterMap_ext ?_ _).trans (r.2.trans (filterMap_ext ?_ _).symm))))
    rotate_left
    · rintro ⟨n, _ | ⟨_, e⟩⟩ <;> first | rfl | (cases e <;> rfl)
    · rintro ⟨n, _ | ⟨_, e⟩⟩ <;> first | rfl | (cases e <;> rfl)
    refine StRel.report ?_ _ _
    exact ⟨hs.names, hs.nboxes, hs.meets, hs.marks.cons rfl (.inl rfl)⟩
  | annot n a sty =>
    simp only [leaf] at hp ⊢
    cases hq : m.annot? a with
    | none => rw [hq] at hp; exact absurd hp (misused_ne_nil _ _ _ _ _)
    | some a' =>
      simp only [Option.map_some, Option.getD_some, St.addLeaf]
      refine StRel.name ?_ h _ _ _ .other
      refine StRel.report ?_ _ _
      exact ⟨hs.names, hs.nboxes, hs.meets, hs.marks.consLocs (locsRel_annot h hs.names hq)⟩
  | raster n lo hi im =>
    simp only [leaf] at hp ⊢
    cases hq : m.coord? lo with
    | none => rw [hq] at hp; exact absurd hp (misused_ne_nil _ _ _ _ _)
    | some lo' =>
      cases hr : m.coord? hi with
      | none => rw [hq, hr] at hp; exact absurd hp (misused_ne_nil _ _ _ _ _)
      | some hi' =>
        simp only [Option.bind_some, Option.map_some, Option.getD_some, St.addLeaf]
        refine StRel.name ?_ h _ _ _ .other
        refine StRel.report ?_ _ _
        exact ⟨hs.names, hs.nboxes, hs.meets, hs.marks.consLocs
          (.cons (eval_rel h hs.names hq) (.cons (eval_rel h hs.names hr) .nil))⟩
  | misused w l => exact absurd hp (misused_ne_nil _ _ _ _ _)

/-! ### Entering a scope -/

private theorem id_conformal : (Aff.id : Aff Rat).conformal = true := by decide +kernel
private theorem id_homothetic : (Aff.id : Aff Rat).homothetic = true := by decide +kernel
private theorem id_mirror : (Aff.id : Aff Rat).mirror = false := by decide +kernel
private theorem id_inv? : (Aff.id : Aff Rat).inv? = some Aff.id := by decide +kernel

private theorem isNone_or_conformal (a : Option (Aff Rat)) :
    (a.isNone || (affOf a).conformal) = (affOf a).conformal := by
  cases a with
  | none => exact id_conformal.symm
  | some => rfl

private theorem isNone_or_homothetic (a : Option (Aff Rat)) :
    (a.isNone || (affOf a).homothetic) = (affOf a).homothetic := by
  cases a with
  | none => exact id_homothetic.symm
  | some => rfl

private theorem isSome_and_mirror (a : Option (Aff Rat)) :
    (a.isSome && (affOf a).mirror) = (affOf a).mirror := by
  cases a with
  | none => exact id_mirror.symm
  | some => rfl

/-- The two coordinates that place the scope and its image, resolved in the contexts around. -/
inductive PlaceRel (m : AxisMap Rat) (ctx' : Ctx Rat) : Option (SLoc Rat) → Option (SLoc Rat) → Prop
  /-- No coordinate places the scope. -/
  | none : PlaceRel m ctx' none none
  /-- An exact position, moved by the image of the origin. -/
  | exact (p : SPos Rat) : PlaceRel m ctx' (some (.exact p))
      (some (.exact { p with world := vadd p.world (ctx'.lin (vneg (m.tx, m.ty))) }))
  /-- A place left to the renderer, for one reason unless the context is not exact already. -/
  | deferred {w w' : Reason} (h : ctx'.why = none → w.input = w'.input) (c c' : Coord Rat)
      (f f' : Xform Rat) : PlaceRel m ctx' (some (.deferred w c f)) (some (.deferred w' c' f'))

private theorem input_input (w : Reason) : w.input.input = w.input := by cases w <;> rfl

private theorem input_conventional (w : Reason) : w.input.conventional = false := by cases w <;> rfl

private theorem place_rel (h : CtxRel m round ctx ctx') {t t' : Trie (PEntry Rat)}
    (ht : NamesRel t t')
    {o o' : Option (Coord Rat)} (ho : OrgRel m o o') :
    PlaceRel m ctx' (o.map (Coord.eval t ctx)) (o'.map (Coord.eval t' ctx')) := by
  cases ho with
  | none => exact .none
  | some hc =>
    have hr := run_rel h ht "" "" _ hc
    simp only [Option.map_some, Coord.eval, h.why]
    cases hw : ctx'.why with
    | some w => exact .deferred (by simp [hw]) ..
    | none =>
      simp only [Coord.run]
      generalize (Coord.run t ctx "" _).loc = x at hr ⊢
      generalize Coord.run t' ctx' "" _ = y at hr ⊢
      obtain ⟨y, f, ps⟩ := y
      dsimp only at hr ⊢
      cases hr with
      | exact p => exact .exact p
      | deferred => exact .deferred (fun _ => (input_input _).symm) ..

private theorem inv?_eq_none (b : Aff Rat) : b.inv? = none ↔ b.a * b.d - b.b * b.c = 0 := by
  simp only [Aff.inv?]
  split
  · next hz => exact ⟨fun _ => (isZero_rat _).1 hz, fun _ => rfl⟩
  · next hz => exact ⟨fun h => (nomatch h), fun h => absurd ((isZero_rat _).2 h) hz⟩

private theorem inv?_comp {b bi : Aff Rat} (h : b.inv? = some bi) :
    b.comp bi = Aff.id ∧ bi.comp b = Aff.id := by
  simp only [Aff.inv?] at h
  split at h
  · cases h
  · next hz =>
    rw [isZero_rat] at hz
    cases h
    simp only [Aff.det] at hz ⊢
    generalize hd : b.a * b.d - b.b * b.c = d at hz ⊢
    constructor <;> apply aff_ext <;> simp only [Aff.comp, Aff.id, one_rat, zero_rat] <;> grind

private theorem det_comp_eq_zero {b b' : Aff Rat} (h0 : m.flat = false) (h : b = b'.comp m.toAff) :
    b.a * b.d - b.b * b.c = 0 ↔ b'.a * b'.d - b'.b * b'.c = 0 := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  have e : b.a * b.d - b.b * b.c = m.sx * m.sy * (b'.a * b'.d - b'.b * b'.c) := by
    subst h; simp only [Aff.comp, toAff, zero_rat]; grind
  rw [e]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.1 h with h | h
    · rcases Rat.mul_eq_zero.1 h with h | h
      · exact absurd h hx
      · exact absurd h hy
    · exact h
  · intro h; rw [h, Rat.mul_zero]

/-- The map of a wrapper, carried to the coordinates of the picture, is one map in the scope and in
the image. -/
theorem carried {a a' b b' bi bi' : Aff Rat} (ha : a = a'.comp m.toAff) (hb : b = b'.comp m.toAff)
    (h : b.inv? = some bi) (h' : b'.inv? = some bi') : a.comp bi = a'.comp bi' := by
  have e : m.toAff.comp bi = bi' := by
    calc m.toAff.comp bi = (bi'.comp b').comp (m.toAff.comp bi) := by
          rw [(inv?_comp h').2, id_comp]
      _ = bi'.comp ((b'.comp m.toAff).comp bi) := by rw [comp_assoc, comp_assoc]
      _ = bi' := by rw [← hb, (inv?_comp h).1, comp_id]
  rw [ha, comp_assoc, e]

/-- The map and the offset on the page of the scope, from the context, the map of its steps and the
place of its origin. -/
def enterAff (ctx : Ctx Rat) (l : Option (Aff Rat)) (at_ : Option (SLoc Rat)) :
    Option (Aff Rat) × Page :=
  let composed : Option (Aff Rat) := match ctx.aff, l with
    | some m, some n => some (m.comp n)
    | some m, none => some m
    | none, n => n
  match at_ with
  | some (.exact p) =>
    (some ((composed.getD Aff.id).withOrigin
      (vadd (ctx.lin ((l.getD Aff.id).apply origin)) p.world)), p.page)
  | _ => (composed, ctx.page)

private theorem affOf_composed (ctx : Ctx Rat) (l : Option (Aff Rat)) :
    affOf (match ctx.aff, l with
      | some m, some n => some (m.comp n)
      | some m, none => some m
      | none, n => n) = (affOf ctx.aff).comp (affOf l) := by
  cases ctx.aff <;> cases l <;> simp only [affOf_none, affOf_some, comp_id, id_comp]

private theorem enterAff_rel (h : CtxRel m round ctx ctx') {l l' : Option (Aff Rat)}
    (hl : Conj m (affOf l) (affOf l')) {a a' : Option (SLoc Rat)} (ha : PlaceRel m ctx' a a') :
    affOf (enterAff ctx l a).1 = (affOf (enterAff ctx' l' a').1).comp m.toAff ∧
      (enterAff ctx l a).2 = (enterAff ctx' l' a').2 ∧ (enterAff ctx l a).1.isSome := by
  have key : (affOf ctx.aff).comp (affOf l) = ((affOf ctx'.aff).comp (affOf l')).comp m.toAff := by
    rw [h.aff, comp_assoc, comp_assoc, hl]
  have some_ : (match ctx.aff, l with
      | some m, some n => some (m.comp n)
      | some m, none => some m
      | none, n => n).isSome := by
    have := h.affSome
    cases h1 : ctx.aff with
    | none => rw [h1] at this; cases this
    | some => cases l <;> rfl
  cases ha with
  | none =>
    simp only [enterAff, affOf_composed]
    exact ⟨key, h.page, some_⟩
  | deferred =>
    simp only [enterAff, affOf_composed]
    exact ⟨key, h.page, some_⟩
  | exact p =>
    refine ⟨?_, rfl, rfl⟩
    have e1 := affOf_composed ctx l
    have e2 := affOf_composed ctx' l'
    simp only [enterAff]
    simp only [affOf_some, ctx_lin]
    simp only [affOf] at e1 e2 key hl h ⊢
    rw [e1, e2, key]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (conj_iff ..).1 hl
    have ha := h.aff
    simp only [affOf] at ha
    rw [ha]
    generalize ctx'.aff.getD Aff.id = A
    generalize l.getD Aff.id = n at *
    generalize l'.getD Aff.id = n' at *
    simp only [Aff.withOrigin, Aff.comp, Aff.lin, Aff.apply, toAff, vadd, vneg, origin, ofRat_rat,
      zero_rat, Aff.mk.injEq, true_and]
    constructor
    · grind
    · grind

/-- How the wrappers of an element move a named location, from what the context of the wrapper
has. -/
def movedOf (empty lost : Bool) (before : Moved Rat) (a b : Option (Aff Rat)) (d : Page) :
    Moved Rat :=
  if empty then before
  else if lost then .lost
  else match a, b with
    | none, _ => .fixed
    | some a, none => .by_ a d
    | some a, some b =>
      match b.inv? with
      | some bi => .by_ (a.comp bi) d
      | none => .lost

private theorem movedOf_rel (h0 : m.flat = false) {empty lost : Bool} {before : Moved Rat}
    {a a' b b' : Option (Aff Rat)} (d : Page) (ha : affOf a = (affOf a').comp m.toAff)
    (hb : affOf b = (affOf b').comp m.toAff) (sa : a.isSome) (sb : b.isSome)
    (hn : a' = none → empty = true ∨ lost = true) :
    movedOf empty lost before a b d = movedOf empty lost before a' b' d := by
  cases empty with
  | true => rfl
  | false =>
    cases lost with
    | true => rfl
    | false =>
      cases a' with
      | none => simp at hn
      | some a' =>
        obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 sa
        obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 sb
        simp only [movedOf, Bool.false_eq_true, ite_false]
        have hd := (inv?_eq_none b).trans
          ((det_comp_eq_zero h0 hb).trans (inv?_eq_none (affOf b')).symm)
        cases hi : b.inv? with
        | none =>
          have hi' := hd.1 hi
          cases b' with
          | none => rw [affOf_none, id_inv?] at hi'; cases hi'
          | some b' => rw [affOf_some] at hi'; simp only [hi']
        | some bi =>
          cases hi' : (affOf b').inv? with
          | none => rw [hd.2 hi'] at hi; cases hi
          | some bi' =>
            have e := carried ha hb hi hi'
            simp only [affOf_some] at e
            cases b' with
            | none =>
              rw [affOf_none, id_inv?] at hi'; cases hi'
              simp only [e, comp_id]
            | some b' => rw [affOf_some] at hi'; simp only [hi', e]

/-- The map of the steps of a scope; none when the field does not hold it. -/
def mapOf (x : Except Reason (Option (Aff Rat))) : Option (Aff Rat) :=
  match x with
  | .ok m => m
  | .error _ => none

/-- The reason that the field does not hold the map of the steps of a scope. -/
def whyOf (x : Except Reason (Option (Aff Rat))) : Option Reason :=
  match x with
  | .ok _ => none
  | .error why => some why

/-- The reason of the place of a scope as a reason of the scope. -/
def placeWhy (a : Option (SLoc Rat)) : Option Reason := (a.bind LocOf.why?).map Reason.input

private theorem PlaceRel.whyIsSome {a a' : Option (SLoc Rat)} (h : PlaceRel m ctx' a a') :
    (placeWhy a).isSome = (placeWhy a').isSome := by cases h <;> rfl

private theorem PlaceRel.whyEq {a a' : Option (SLoc Rat)} (h : PlaceRel m ctx' a a')
    (hn : ctx'.why = Option.none) :
    placeWhy a = placeWhy a' := by
  cases h with
  | none => rfl
  | exact => rfl
  | deferred hw => exact congrArg some (hw hn)

private theorem placeWhy_conventional {a : Option (SLoc Rat)} {v : Reason}
    (h : placeWhy a = some v) :
    v.conventional = false := by
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact input_conventional u

section Enter

variable (t : Trie (PEntry Rat)) (s : Scope Rat) (i : Nat) (id : String)
  {l : Except Reason (Option (Aff Rat))} {o : Option (Coord Rat)}

/-- The map and the place on the page of the context inside a scope, from the steps of the scope. -/
theorem enter_aff_page
    (e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = (l, o)) :
    (ctx.enter t s i id).aff = (enterAff ctx (mapOf l) (o.map (Coord.eval t ctx))).1 ∧
      (ctx.enter t s i id).page = (enterAff ctx (mapOf l) (o.map (Coord.eval t ctx))).2 := by
  simp only [Ctx.enter, e, enterAff]
  generalize o.map (Coord.eval t ctx) = a
  generalize ctx.aff = b
  rcases l with _ | _ | _ <;> rcases a with _ | _ | _ <;> cases b <;> exact ⟨rfl, rfl⟩

/-- The reason why the locations inside a scope are not exact: that of the context, of the steps,
or of the place, whichever is first. -/
theorem enter_why (e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = (l, o)) :
    (ctx.enter t s i id).why =
      (ctx.why.or (whyOf l)).or (placeWhy (o.map (Coord.eval t ctx))) := by
  simp only [Ctx.enter, e]
  cases l <;> rfl

/-- The maps inside a scope are conformal if those of the context and that of the scope are. -/
theorem enter_conformal
    (e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = (l, o)) :
    (ctx.enter t s i id).conformal = (ctx.conformal && (affOf (mapOf l)).conformal) := by
  simp only [Ctx.enter, e]
  rw [← isNone_or_conformal]
  cases l <;> rfl

/-- The maps inside a scope are homothetic if those of the context and that of the scope are. -/
theorem enter_homothetic
    (e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = (l, o)) :
    (ctx.enter t s i id).homothetic = (ctx.homothetic && (affOf (mapOf l)).homothetic) := by
  simp only [Ctx.enter, e]
  rw [← isNone_or_homothetic]
  cases l <;> rfl

/-- The maps inside a scope turn the plane over if one of the two maps does, and not both. -/
theorem enter_mirror (e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = (l, o)) :
    (ctx.enter t s i id).mirror = (ctx.mirror != (affOf (mapOf l)).mirror) := by
  simp only [Ctx.enter, e]
  rw [← isSome_and_mirror]
  cases l <;> rfl

private theorem enter_moved (e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = (l, o)) :
    (ctx.enter t s i id).moved = if !s.wrapper then .fixed else
      movedOf s.xform.steps.isEmpty (ctx.why.isSome || (whyOf l).isSome ||
          (placeWhy (o.map (Coord.eval t ctx))).isSome) ctx.moved
        (ctx.enter t s i id).aff ctx.base ((ctx.enter t s i id).page - ctx.basePage) := by
  have key : (ctx.enter t s i id).moved = if !s.wrapper then .fixed else
      if s.xform.steps.isEmpty then ctx.moved
      else if ctx.why.isSome || (whyOf l).isSome ||
          (placeWhy (o.map (Coord.eval t ctx))).isSome then .lost
      else match (ctx.enter t s i id).aff, ctx.base with
        | none, _ => .fixed
        | some a, none => .by_ a ((ctx.enter t s i id).page - ctx.basePage)
        | some a, some b =>
          match b.inv? with
          | some bi => .by_ (a.comp bi) ((ctx.enter t s i id).page - ctx.basePage)
          | none => .lost := by
    simp only [Ctx.enter, e]
    rcases l with _ | _ | _ <;> generalize o.map (Coord.eval t ctx) = a <;>
      generalize ctx.aff = b <;> generalize ctx.base = d <;>
      rcases a with _ | _ | _ <;> cases b <;> cases d <;>
      first | rfl | (dsimp only; generalize Aff.inv? (K := Rat) _ = bi; cases bi <;> rfl)
  rw [key]
  generalize (ctx.enter t s i id).aff = a
  generalize ctx.base = b
  cases a <;> cases b <;>
    first | rfl | (unfold movedOf; generalize Aff.inv? (K := Rat) _ = bi; cases bi <;> rfl)

end Enter

/-- The context of the image of a scope is related to the context of the scope. -/
theorem enter_rel (h : CtxRel m round ctx ctx') (h0 : m.flat = false)
    {t t' : Trie (PEntry Rat)} (ht : NamesRel t t') {s : Scope Rat}
    {sss : List (List (Xform.Step Rat))} (hs : traverseList m.step? s.xform.steps = some sss)
    (c : Option (Path (Coord Rat))) (i : Nat) (id id' : String)
    (hid : (nameKey? s.name).isSome → id = id') :
    CtxRel m (round && AxisMap.Impl.round s.xform) (ctx.enter t s i id)
      (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id') := by
  obtain ⟨hm, ho⟩ := stepsAff_rel h0 s.xform.steps hs (a := none) (a' := none) (o := none)
    (o' := none) (conj_id m) .none
  have hnil := @stepsAff_eq_none sss.flatten none none
  have hempty := steps_isEmpty h0 hs
  have hround : AxisMap.Impl.round s.xform =
      match (stepsAff s.xform.steps (none : Option (Aff Rat)) none).1 with
      | .ok a => (affOf a).conformal
      | .error _ => true := by
    unfold AxisMap.Impl.round
    generalize (stepsAff s.xform.steps (none : Option (Aff Rat)) none).1 = x
    match x with
    | .ok none => exact id_conformal.symm
    | .ok (some _) => rfl
    | .error _ => rfl
  generalize e : stepsAff s.xform.steps (none : Option (Aff Rat)) none = x at hm ho hround
  generalize e' : stepsAff sss.flatten (none : Option (Aff Rat)) none = x' at hm ho hnil
  obtain ⟨l, o⟩ := x
  obtain ⟨l', o'⟩ := x'
  have hp := place_rel h ht ho
  -- the maps of the steps, the identity when the field does not hold them
  obtain ⟨k, k', w, hk, hkk, hkk', hwf, hl, hl', hrd⟩ :
      ∃ (k k' : Option (Aff Rat)) (w : Option Reason),
      Conj m (affOf k) (affOf k') ∧
      mapOf l = k ∧
      mapOf l' = k' ∧
      (∀ v, w = some v → v.conventional = false) ∧
      whyOf l = w ∧
      whyOf l' = w ∧
      (AxisMap.Impl.round s.xform = (affOf k).conformal) := by
    dsimp only at hm
    cases hm with
    | ok hc => exact ⟨_, _, none, hc, rfl, rfl, by simp, rfl, rfl, hround⟩
    | error =>
      refine ⟨none, none, some .turn, conj_id m, rfl, rfl, ?_, rfl, rfl, ?_⟩
      · intro v hv; cases hv; rfl
      · rw [hround]; exact id_conformal.symm
  have ha := enterAff_rel h hk hp
  have haff : (ctx.enter t s i id).aff = (enterAff ctx k (o.map (Coord.eval t ctx))).1 ∧
      (ctx.enter t s i id).page = (enterAff ctx k (o.map (Coord.eval t ctx))).2 := by
    subst hkk; exact enter_aff_page t s i id e
  have haff' : (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').aff =
        (enterAff ctx' k' (o'.map (Coord.eval t' ctx'))).1 ∧
      (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').page =
        (enterAff ctx' k' (o'.map (Coord.eval t' ctx'))).2 := by
    subst hkk'; exact enter_aff_page t' _ i id' e'
  have hA : affOf (ctx.enter t s i id).aff =
      (affOf (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').aff).comp
        m.toAff := by rw [haff.1, haff'.1]; exact ha.1
  have hP : (ctx.enter t s i id).page =
      (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').page := by
    rw [haff.2, haff'.2]; exact ha.2.1
  have hS : (ctx.enter t s i id).aff.isSome := by rw [haff.1]; exact ha.2.2
  have w2 : (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').why =
      (ctx'.why.or w).or (placeWhy (o'.map (Coord.eval t' ctx'))) := by
    subst hl'; exact enter_why t' _ i id' e'
  have c1 : (ctx.enter t s i id).conformal = (ctx.conformal && (affOf k).conformal) := by
    subst hkk; exact enter_conformal t s i id e
  have c2 : (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').conformal =
      (ctx'.conformal && (affOf k').conformal) := by
    subst hkk'; exact enter_conformal t' _ i id' e'
  have d1 : (ctx.enter t s i id).homothetic = (ctx.homothetic && (affOf k).homothetic) := by
    subst hkk; exact enter_homothetic t s i id e
  have d2 : (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').homothetic =
      (ctx'.homothetic && (affOf k').homothetic) := by
    subst hkk'; exact enter_homothetic t' _ i id' e'
  have m1 : (ctx.enter t s i id).mirror = (ctx.mirror != (affOf k).mirror) := by
    subst hkk; exact enter_mirror t s i id e
  have m2 : (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').mirror =
      (ctx'.mirror != (affOf k').mirror) := by
    subst hkk'; exact enter_mirror t' _ i id' e'
  constructor
  case scopes =>
    simp only [Ctx.enter, h.scopes]
    split
    · next k hk => rw [hid (by rw [hk]; rfl)]
    · rfl
  case placeId =>
    simp only [Ctx.enter, Where.enter]
    cases hv : validSegment s.name with
    | true => simp only [ite_true, Where.idOf, hv, h.placeId]
    | false => simpa using h.placeId
  case declared => exact h.declared
  case shapes => exact h.shapes
  case style => simp only [Ctx.enter, h.style]
  case styles => simp only [Ctx.enter, h.styles]
  case page => exact hP
  case basePage =>
    show (if s.wrapper then ctx.basePage else (ctx.enter t s i id).page) =
      if s.wrapper then ctx'.basePage else (ctx'.enter t' _ i id').page
    rw [h.basePage, hP]
  case why =>
    have e1 : (ctx.enter t s i id).why =
        (ctx.why.or w).or (placeWhy (o.map (Coord.eval t ctx))) := by
      subst hl; exact enter_why t s i id e
    rw [e1, w2, h.why]
    cases hn : ctx'.why with
    | some => rfl
    | none => rw [hp.whyEq hn]
  case whyFloating =>
    intro v hv
    rw [w2] at hv
    cases hn : ctx'.why with
    | some u =>
      rw [hn] at hv; simp only [Option.some_or, Option.some.injEq] at hv
      exact h.whyFloating v (hv ▸ hn)
    | none =>
      rw [hn] at hv
      cases w with
      | some u => simp only [Option.none_or, Option.some_or, Option.some.injEq] at hv
                  exact hwf v (by rw [hv])
      | none => simp only [Option.none_or] at hv; exact placeWhy_conventional hv
  case meets => rfl
  case moved =>
    have e1 : (ctx.enter t s i id).moved = if !s.wrapper then .fixed else
        movedOf s.xform.steps.isEmpty (ctx.why.isSome || w.isSome ||
            (placeWhy (o.map (Coord.eval t ctx))).isSome) ctx.moved
          (ctx.enter t s i id).aff ctx.base ((ctx.enter t s i id).page - ctx.basePage) := by
      subst hl; exact enter_moved t s i id e
    have e2 : (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').moved =
        if !s.wrapper then .fixed else
        movedOf sss.flatten.isEmpty (ctx'.why.isSome || w.isSome ||
            (placeWhy (o'.map (Coord.eval t' ctx'))).isSome) ctx'.moved
          (ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').aff ctx'.base
          ((ctx'.enter t' { s with xform := ⟨sss.flatten⟩, clip := c } i id').page -
            ctx'.basePage) := by
      subst hl'; exact enter_moved t' _ i id' e'
    rw [e1, e2, hempty, h.why, hp.whyIsSome, h.moved, hP, h.basePage]
    split
    · rfl
    · refine movedOf_rel h0 _ hA h.base hS h.baseSome fun hn => ?_
      rw [haff'.1] at hn
      generalize hy : o'.map (Coord.eval t' ctx') = y at hn ⊢
      cases y with
      | some loc =>
        cases loc with
        | exact => cases hn
        | deferred => right; simp [placeWhy, LocOf.why?]
      | none =>
        have ho' : o' = none := by simpa using hy
        subst ho'
        cases hw : w with
        | some => right; simp
        | none =>
          rw [hw] at hl'
          cases l' with
          | error => cases hl'
          | ok l' =>
            subst hkk'
            have hl0 : l' = none := by
              simp only [mapOf, enterAff] at hn
              cases l' with
              | none => rfl
              | some => cases h1 : ctx'.aff <;> rw [h1] at hn <;> cases hn
            subst hl0
            left
            have := (hnil rfl).1
            rw [← hempty, this]; rfl
  case affSome => exact hS
  case aff => exact hA
  case baseSome =>
    show (if s.wrapper then ctx.base else (ctx.enter t s i id).aff).isSome
    split
    · exact h.baseSome
    · exact hS
  case base =>
    show affOf (if s.wrapper then ctx.base else (ctx.enter t s i id).aff) =
      (affOf (if s.wrapper then ctx'.base else (ctx'.enter t' _ i id').aff)).comp m.toAff
    split
    · exact h.base
    · exact hA
  case conformal =>
    rw [c1, c2, h.conformal]
    cases hm : m.conformal with
    | false => rfl
    | true => rw [hk.conformal h0 hm, Bool.true_and, Bool.true_and]
  case round =>
    intro hm
    rw [c2, h.round hm, hrd, hk.conformal h0 hm]
  case mirror =>
    intro hm
    rw [m1, m2, h.mirror hm, hk.mirror h0 hm]
    cases m.equal <;> cases ctx'.mirror <;> cases (affOf k).mirror <;> rfl
  case turns =>
    rw [m1, m2, h.turns, hk.turns h0]
    cases m.mirrors <;> cases ctx'.mirror <;> cases (affOf k).mirror <;> rfl
  case homothetic =>
    intro hm
    rw [d1, d2, h.homothetic hm, hk.homothetic h0]

/-! ### Elements -/

private theorem scope_name (m : AxisMap Rat) (round : Bool) (s : Scope Rat) :
    (scope m round s).name = s.name := by
  unfold scope; split <;> rfl

/-- The options of the image of a scope: with the image of the transformation, or misused. -/
theorem scope_cases (m : AxisMap Rat) (round : Bool) (s : Scope Rat) :
    (∃ sss c, traverseList m.step? s.xform.steps = some sss ∧
      scope m round s = { s with xform := ⟨sss.flatten⟩, clip := c }) ∨
    (scope m round s).misused ≠ [] := by
  unfold scope
  split
  · next ss h _ => exact .inl ⟨ss, s.clip, h, rfl⟩
  · next ss p h _ => exact .inl ⟨ss, some p, h, rfl⟩
  · exact .inr (by simp)

/-- A scope is resolved as its elements in the context inside it, after its own problems, its name
and its record. -/
theorem resolve_scope {ctx : Ctx Rat} {d : Nat} (hd : ctx.place.depth = d + 1)
    (s : Scope Rat) (body : List (Elem Rat)) (i : Nat) (st : St Rat) :
    ∃ ps, (ps = [] → s.misused = []) ∧ Elem.resolveInto ctx i (.scope s body) st =
      Elem.resolveListInto (ctx.enter st.names s i (ctx.place.idOf s.name i)) 0 body
        (((st.report ps).name ctx s.name (ctx.place.idOf s.name i) .scope).addGroup
          (ctx.enter st.names s i (ctx.place.idOf s.name i)) s (ctx.place.idOf s.name i)) := by
  refine ⟨s.misused.map (.misused (ctx.place.idOf s.name i)) ++ (if s.styles.isEmpty then []
    else (StyleDelta.cyclic
      (ctx.enter st.names s i (ctx.place.idOf s.name i)).styles).eraseDups.filter
        fun n => !(StyleDelta.cyclic ctx.styles).contains n).map .styleCycle ++
    s.originProblems st.names ctx (ctx.place.idOf s.name i), ?_, ?_⟩
  · intro h
    have := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1
    simpa using this
  · rw [Elem.resolveInto, hd]

/-- A scope below the last level of nesting has a problem. -/
theorem resolve_tooDeep {ctx : Ctx Rat} (hd : ctx.place.depth = 0) (s : Scope Rat)
    (body : List (Elem Rat)) (i : Nat) (st : St Rat) :
    (Elem.resolveInto ctx i (.scope s body) st).problems ≠ [] := by
  intro h
  rw [Elem.resolveInto, hd] at h
  exact absurd (report_eq_nil h).2 (by simp)

mutual

/-- The image of an element has the marks of the element. -/
theorem elem_rel (h0 : m.flat = false) : ∀ (e : Elem Rat) {round : Bool} {ctx ctx' : Ctx Rat}
    {st st' : St Rat} (i : Nat), CtxRel m round ctx ctx' → StRel st st' →
    e.nesting ≤ ctx.place.depth → ((elem m round e).resolveInto ctx' i st').problems = [] →
    StRel (e.resolveInto ctx i st) ((elem m round e).resolveInto ctx' i st')
  | .leaf l, round, ctx, ctx', st, st', i, h, hs, _, hp => by
    rw [elem, Elem.resolveInto] at hp ⊢
    rw [Elem.resolveInto]
    have hm : ∀ w l', leaf m round l ≠ .misused w l' := by
      intro w l' e; rw [e] at hp; exact misused_ne_nil _ _ _ _ _ hp
    have hc := hs.cacheMeets h (meetCoords_leaf hm)
    rw [hc.meets]
    exact addLeaf_rel (h.withMeets _) hc _ _ l hp
  | .scope s body, round, ctx, ctx', st, st', i, h, hs, hd, hp => by
    rw [elem] at hp ⊢
    cases hd' : ctx'.place.depth with
    | zero => exact absurd hp (resolve_tooDeep hd' _ _ _ _)
    | succ d' =>
      rw [Elem.nesting] at hd
      obtain ⟨d, hdd⟩ : ∃ d, ctx.place.depth = d + 1 := ⟨ctx.place.depth - 1, by omega⟩
      obtain ⟨ps, -, e⟩ := resolve_scope hdd s body i st
      obtain ⟨ps', hps, e'⟩ := resolve_scope hd' (scope m (round && AxisMap.Impl.round s.xform) s)
        (elemList m (round && AxisMap.Impl.round s.xform) body) i st'
      rw [e'] at hp
      have hmis := hps (report_eq_nil (name_eq_nil (addGroup_eq_nil (resolveListInto_eq_nil hp)))).2
      rw [e, e']
      rcases scope_cases m (round && AxisMap.Impl.round s.xform) s with ⟨sss, c, h1, h2⟩ | h2
      · rw [h2] at hp ⊢
        have hid : (nameKey? s.name).isSome →
            ctx.place.idOf s.name i = ctx'.place.idOf s.name i := by
          intro hv
          rw [Where.idOf_named _ _ _ hv, Where.idOf_named _ _ _ hv, h.placeId]
        have hc := enter_rel h h0 hs.names h1 c i _ _ hid
        refine elemList_rel h0 body 0 hc ?_ ?_ hp
        · exact (((hs.report _ _).name h _ _ _ .scope).addGroup ..)
        · rw [Ctx.enter_place]; simp only [Where.enter]; omega
      · exact absurd hmis h2

/-- The images of the elements of a list have the marks of the elements. -/
theorem elemList_rel (h0 : m.flat = false) : ∀ (es : List (Elem Rat)) {round : Bool}
    {ctx ctx' : Ctx Rat} {st st' : St Rat} (i : Nat), CtxRel m round ctx ctx' → StRel st st' →
    Elem.nestingList es ≤ ctx.place.depth →
    (Elem.resolveListInto ctx' i (elemList m round es) st').problems = [] →
    StRel (Elem.resolveListInto ctx i es st)
      (Elem.resolveListInto ctx' i (elemList m round es) st')
  | [], _, _, _, _, _, _, _, hs, _, _ => by
    rw [elemList, Elem.resolveListInto, Elem.resolveListInto]; exact hs
  | e :: es, _, _, _, _, _, i, h, hs, hd, hp => by
    rw [elemList, Elem.resolveListInto] at hp ⊢
    rw [Elem.resolveListInto]
    rw [Elem.nestingList] at hd
    exact elemList_rel h0 es (i + 1) h
      (elem_rel h0 e i h hs (by omega) (resolveListInto_eq_nil hp)) (by omega) hp

end

/-! ### The names of the picture -/

mutual

private theorem declare_elem : ∀ (e : Elem Rat) (round : Bool) (k : Key) (d d' : Nat)
    (acc : Trie Unit),
    e.nesting ≤ d → e.nesting ≤ d' →
    (elem m round e).declareInto k d acc = e.declareInto k d' acc
  | .leaf l, round, k, d, d', acc, _, _ => by
    rw [elem, Elem.declareInto, Elem.declareInto, leaf_name]
  | .scope s body, round, k, d, d', acc, h, h' => by
    rw [Elem.nesting] at h h'
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n, d' = n + 1 := ⟨d' - 1, by omega⟩
    rw [elem, Elem.declareInto, Elem.declareInto, scope_name]
    dsimp only
    split
    · exact declare_list body _ _ _ _ _ (by omega) (by omega)
    · exact declare_list body _ _ _ _ _ (by omega) (by omega)

/-- The elements in the coordinates of the data declare the same names as the elements. -/
theorem declare_list : ∀ (es : List (Elem Rat)) (round : Bool) (k : Key) (d d' : Nat)
    (acc : Trie Unit), Elem.nestingList es ≤ d → Elem.nestingList es ≤ d' →
    Elem.declareListInto k d (elemList m round es) acc = Elem.declareListInto k d' es acc
  | [], _, _, _, _, _, _, _ => by rw [elemList, Elem.declareListInto, Elem.declareListInto]
  | e :: es, round, k, d, d', acc, h, h' => by
    rw [Elem.nestingList] at h h'
    rw [elemList, Elem.declareListInto, Elem.declareListInto,
      declare_elem e round k d d' acc (by omega) (by omega)]
    exact declare_list es _ _ _ _ _ (by omega) (by omega)

end

/-! ### The picture -/

/-- The map of the axes is conformal exactly if its scales are equal or opposite. -/
theorem toAff_conformal (h0 : m.flat = false) : m.toAff.conformal = m.conformal := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  rw [Bool.eq_iff_iff, conformal_aff, conformal_iff]
  simp only [toAff, zero_rat]
  constructor
  · rintro ⟨h, -⟩
    have : (m.sx - m.sy) * (m.sx + m.sy) = 0 := by grind
    rcases Rat.mul_eq_zero.1 this with h | h
    · left; grind
    · right; grind
  · rintro (h | h) <;> constructor <;> grind

/-- A conformal map of the axes turns the plane over exactly if its scales are not equal. -/
theorem toAff_mirror (h0 : m.flat = false) (hc : m.conformal = true) :
    m.toAff.mirror = !m.equal := by
  obtain ⟨hx, hy⟩ := (flat_iff m).1 h0
  have hsq : 0 < m.sy * m.sy := by
    have : m.sy < 0 ∨ 0 < m.sy := by grind
    rcases this with h | h
    · have h' : 0 < -m.sy := by grind
      have := Rat.mul_pos h' h'; grind
    · exact Rat.mul_pos h h
  rcases (conformal_iff m).1 hc with h | h
  · rw [(equal_iff m).2 h, Bool.not_true, ← Bool.not_eq_true, mirror_aff]
    simp only [toAff, zero_rat, h]; grind
  · have he : m.equal = false := by
      rw [← Bool.not_eq_true, equal_iff]; intro e; grind
    rw [he, Bool.not_false, mirror_aff]
    simp only [toAff, zero_rat, h]; grind

/-- The map of the axes turns the plane over exactly if one scale is negative. -/
theorem toAff_mirrors (m : AxisMap Rat) : m.toAff.mirror = m.mirrors := by
  rw [Bool.eq_iff_iff, mirror_aff, mirrors, pos_rat]
  simp only [toAff, zero_rat]
  constructor <;> intro h <;> grind

/-- The map of axes with one positive scale is homothetic. -/
theorem toAff_homothetic (h : m.homothetic = true) : m.toAff.homothetic = true := by
  rw [homothetic_iff] at h
  rw [homothetic_aff]
  exact ⟨rfl, rfl, h.1, h.2⟩

/-- The scope with the transformation of the axes has the map of the axes. -/
theorem xform_stepsAff (m : AxisMap Rat) :
    stepsAff m.xform.steps (none : Option (Aff Rat)) none = (.ok (some m.toAff), none) := by
  simp only [xform, stepsAff, Aff.ofStep?]
  congr 3
  apply aff_ext <;> simp only [Aff.comp, toAff, zero_rat, one_rat] <;> grind

end AxisMap.Impl

end PILean.Picture
