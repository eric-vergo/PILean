/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Axes.Faithful
import PILean.Axes.Series

/-!
# What is proved about axes

`AxisMap.elems` writes elements out in the coordinates of a picture. The theorems of this module
say that nothing moves by it: the marks of the elements that it gives have the locations of the
marks that the elements have in a scope with the transformation `AxisMap.xform`, for a map over the
rationals, when the picture has no problem.

* `AxisMap.exactLocs_elems`: the exact locations are the same.
* `AxisMap.locs_elems`: every location is the same, the ones left to the renderer too, when the
  picture has no floating part.

Both have a hypothesis on the depth of the elements. A picture resolves `maxDepth` scopes inside
each other, and the scope that the theorem speaks about is one more: elements of the full depth are
a picture without it, and have the problem `tooDeep` with it. The hypothesis has no variable for a
given picture, so the kernel decides it.

The second theorem needs its second hypothesis for one case: the image of a circle in unequal
scales is an ellipse, which has three locations where the circle has two. The exact ones among them
are computed alike; in a scope at a place that only the renderer gives, all of them are left to the
renderer, and their numbers differ.

`Axes.cut_mem` is about data: every point of the parts of a polyline that `Axes.cut` gives is
between the ends of the axes, over the rationals.
-/

namespace PILean.Picture

open Vec Geo Impl AxisMap.Impl

namespace AxisMap

variable {m : AxisMap Rat} {es : List (Elem Rat)}

/-- The context in a scope with the transformation of the map, and the context outside it. -/
theorem Impl.root_rel (h0 : m.flat = false) (pic pic' : Picture Rat) (hs : pic.shapes = pic'.shapes)
    (hy : pic.styles = pic'.styles) (hn : pic.rootCtx.declared = pic'.rootCtx.declared)
    (id : String) :
    CtxRel m true (pic.rootCtx.enter .nil { xform := m.xform } 0 id) pic'.rootCtx := by
  have e : stepsAff ({ xform := m.xform } : Scope Rat).xform.steps (none : Option (Aff Rat)) none =
      (.ok (some m.toAff), none) := xform_stepsAff m
  have ha := enter_aff_page (ctx := pic.rootCtx) .nil { xform := m.xform } 0 id e
  have hA : (pic.rootCtx.enter .nil { xform := m.xform } 0 id).aff = some m.toAff := ha.1
  constructor
  case scopes => rfl
  case placeId => rfl
  case declared => exact hn
  case shapes => exact hs
  case style => rfl
  case styles => exact hy
  case page => exact ha.2
  case basePage => exact ha.2
  case why => exact enter_why .nil _ 0 id e
  case whyFloating => intro w hw; cases hw
  case meets => rfl
  case moved => rfl
  case affSome => rw [hA]; rfl
  case aff => rw [hA]; exact (id_comp _).symm
  case baseSome =>
    show (pic.rootCtx.enter .nil { xform := m.xform } 0 id).aff.isSome
    rw [hA]; rfl
  case base =>
    show affOf (pic.rootCtx.enter .nil { xform := m.xform } 0 id).aff = _
    rw [hA]; exact (id_comp _).symm
  case conformal =>
    rw [enter_conformal .nil _ 0 id e]
    show (true && m.toAff.conformal) = (m.conformal && true)
    rw [toAff_conformal h0, Bool.true_and, Bool.and_true]
  case round => intro _; rfl
  case mirror =>
    intro hc
    rw [enter_mirror .nil _ 0 id e]
    show (false != m.toAff.mirror) = (!m.equal != false)
    rw [toAff_mirror h0 hc]; cases m.equal <;> rfl
  case turns =>
    rw [enter_mirror .nil _ 0 id e]
    show (false != m.toAff.mirror) = (m.mirrors != false)
    rw [toAff_mirrors]; cases m.mirrors <;> rfl
  case homothetic =>
    intro hc
    rw [enter_homothetic .nil _ 0 id e]
    exact toAff_homothetic hc

/-- An element that a map with a scale of zero gives has a problem. -/
theorem Impl.flat_problems (h0 : m.flat = true) (ctx : Ctx Rat) (st : St Rat) (e : Elem Rat)
    (es : List (Elem Rat)) : (Elem.resolveListInto ctx 0 (m.elems (e :: es)) st).problems ≠ [] := by
  intro h
  rw [elems, h0, ite_eq_left rfl, List.map_cons, Elem.resolveListInto] at h
  have h := resolveListInto_eq_nil h
  cases e with
  | leaf l => rw [Elem.resolveInto] at h; exact misused_ne_nil _ _ _ _ _ h
  | scope s body =>
    cases hd : ctx.place.depth with
    | zero => exact resolve_tooDeep hd _ _ _ _ h
    | succ d =>
      obtain ⟨ps, hps, e⟩ := resolve_scope hd
        { s with misused := s.misused ++ [flatText] } body 0 st
      simp only at h
      rw [e] at h
      have := hps (report_eq_nil (name_eq_nil (addGroup_eq_nil (resolveListInto_eq_nil h)))).2
      simp at this

/-- The states after the elements in a scope with the transformation of the map, and after their
images. -/
theorem Impl.states (h : ({ elems := m.elems es } : Picture Rat).problems = [])
    (hd : Elem.nestingList es < maxDepth) :
    StRel (Elem.resolveListInto
        (Picture.rootCtx { elems := [(PILean.Picture.scope es).xform m.xform] }) 0
        [(PILean.Picture.scope es).xform m.xform] {})
      (Elem.resolveListInto (Picture.rootCtx { elems := m.elems es }) 0 (m.elems es) {}) := by
  have hp : (Elem.resolveListInto (Picture.rootCtx { elems := m.elems es }) 0 (m.elems es)
      {}).problems = [] := by
    have h := (List.append_eq_nil_iff.1 h).1
    have h := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1
    exact List.reverse_eq_nil_iff.1 h
  have e0 : (PILean.Picture.scope es).xform m.xform = .scope { xform := m.xform } es := rfl
  have hdepth : (Picture.rootCtx
      { elems := [(PILean.Picture.scope es).xform m.xform] }).place.depth = 255 + 1 := rfl
  rw [Elem.resolveListInto, Elem.resolveListInto, e0]
  rw [e0] at hdepth
  obtain ⟨ps, -, e⟩ := resolve_scope hdepth { xform := m.xform } es 0 {}
  rw [e]
  have hn : nameKey? "" = none := by decide +kernel
  have base (ctx inner : Ctx Rat) (id : String) :
      StRel (((({} : St Rat).report ps).name ctx "" id .scope).addGroup inner
        { xform := m.xform } id) {} := by
    have e1 : ((({} : St Rat).report ps).name ctx "" id .scope) = ({} : St Rat).report ps := by
      unfold St.name; rw [hn]; rfl
    rw [e1]
    exact ⟨fun k => by cases k <;> exact .none, rfl, rfl, ⟨rfl, .inl rfl⟩⟩
  cases h0 : m.flat with
  | true =>
    cases es with
    | nil => rw [Elem.resolveListInto]; rw [elems, h0]; exact base ..
    | cons e es => exact absurd hp (Impl.flat_problems h0 _ _ _ _)
  | false =>
    have he : m.elems es = elemList m true es := by rw [elems, h0]; rfl
    rw [he] at hp ⊢
    have hroot := Impl.root_rel h0 { elems := [.scope { xform := m.xform } es] }
      { elems := elemList m true es } rfl rfl ?_
        ((Picture.rootCtx { elems := [.scope { xform := m.xform } es] }).place.idOf "" 0)
    refine elemList_rel h0 es 0 hroot (base ..) ?_ hp
    · rw [Ctx.enter_place]
      show Elem.nestingList es ≤ 255
      unfold maxDepth at hd; omega
    · show Elem.declareListInto [] maxDepth [.scope { xform := m.xform } es] .nil =
        Elem.declareListInto [] maxDepth (elemList m true es) .nil
      rw [declare_list es true [] maxDepth 255 .nil (by omega) (by unfold maxDepth at hd; omega)]
      rw [Elem.declareListInto, Elem.declareListInto]
      show Elem.declareInto [] (255 + 1) _ _ = _
      rw [Elem.declareInto]
      dsimp only
      rw [hn]

/-- The marks of the elements in the coordinates of the picture have the exact locations of the
marks that the elements have in a scope with the transformation of the map. -/
theorem exactLocs_elems (h : ({ elems := m.elems es } : Picture Rat).problems = [])
    (hd : Elem.nestingList es < maxDepth) :
    ({ elems := m.elems es } : Picture Rat).plan.marks.map
        (·.shape.locs.filterMap SLoc.world?) =
      ({ elems := [(scope es).xform m.xform] } : Picture Rat).plan.marks.map
        (·.shape.locs.filterMap SLoc.world?) := by
  have := (Impl.states h hd).marks.exact
  show List.map _ (List.reverse _) = List.map _ (List.reverse _)
  rw [List.map_reverse, List.map_reverse]
  exact congrArg List.reverse this.symm

/-- The marks of the elements in the coordinates of the picture have the locations of the marks that
the elements have in a scope with the transformation of the map, when the picture has no floating
part. -/
theorem locs_elems (h : ({ elems := m.elems es } : Picture Rat).problems = [])
    (hi : ({ elems := m.elems es } : Picture Rat).inexact = [])
    (hd : Elem.nestingList es < maxDepth) :
    ({ elems := m.elems es } : Picture Rat).plan.marks.map (·.shape.locs.map SLoc.world?) =
      ({ elems := [(scope es).xform m.xform] } : Picture Rat).plan.marks.map
        (·.shape.locs.map SLoc.world?) := by
  have := (Impl.states h hd).marks.all
  show List.map _ (List.reverse _) = List.map _ (List.reverse _)
  rw [List.map_reverse, List.map_reverse]
  refine congrArg List.reverse (Eq.symm ?_)
  rcases this with h | ⟨mk, hm, hk⟩
  · exact h
  · have h1 := ((Picture.inexact_eq_nil_iff _).1 hi).2.1 mk (List.mem_reverse.2 hm)
    exact absurd (List.append_eq_nil_iff.1 h1).2 hk

end AxisMap

/-! ### The part of a polyline inside the axes -/

namespace Axes

private theorem Impl.Half.has_iff (h : Half Rat) (p : Rat × Rat) :
    h.has p = true ↔ 0 ≤ h.value p := by
  rw [Half.has, klt, Bool.not_eq_true', ← Bool.not_eq_true, pos_rat, ofRat_rat]
  constructor <;> intro h <;> grind

private theorem Impl.Half.isZero_iff (h : Half Rat) (p : Rat × Rat) :
    Scalar.isZero (h.value p) = true ↔ h.value p = 0 := isZero_rat _

/-- The parameter of the crossing is between 0 and 1 when the two points are on two sides. -/
theorem Impl.cross_param {x y : Rat} (h : 0 ≤ x ∧ y < 0 ∨ x < 0 ∧ 0 ≤ y) :
    0 ≤ x / (x - y) ∧ x / (x - y) ≤ 1 ∧ x / (x - y) * (x - y) = x := by
  have hd : x - y ≠ 0 := by grind
  have e : x / (x - y) * (x - y) = x := Rat.div_mul_cancel hd
  generalize x / (x - y) = t at e
  refine ⟨?_, ?_, e⟩
  · by_cases ht : 0 ≤ t
    · exact ht
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := Rat.mul_pos (a := -t) (b := x - y) (by grind) (by grind); grind
      · have := Rat.mul_pos (a := -t) (b := y - x) (by grind) (by grind); grind
  · by_cases ht : t ≤ 1
    · exact ht
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := Rat.mul_pos (a := t - 1) (b := x - y) (by grind) (by grind); grind
      · have := Rat.mul_pos (a := t - 1) (b := y - x) (by grind) (by grind); grind

private theorem Impl.Half.value_cross (g h : Half Rat) (p q : Rat × Rat) :
    g.value (h.cross p q) = g.value p +
      h.value p / (h.value p - h.value q) * (g.value q - g.value p) := by
  simp only [Half.cross]
  generalize h.value p / (h.value p - h.value q) = t
  simp only [Half.value, vadd, vsmul, vsub]
  grind

/-- A crossing is in the half plane that it is a crossing of, and in each half plane that has the
two points. -/
theorem Impl.Half.has_cross {g h : Half Rat} {p q : Rat × Rat}
    (hs : h.has p = true ∧ h.has q = false ∨ h.has p = false ∧ h.has q = true) :
    h.has (h.cross p q) = true ∧
      (g.has p = true → g.has q = true → g.has (h.cross p q) = true) := by
  have hn (p : Rat × Rat) : h.has p = false ↔ h.value p < 0 := by
    rw [← Bool.not_eq_true, has_iff]; constructor <;> intro h <;> grind
  rw [has_iff, hn, hn, has_iff] at hs
  obtain ⟨h0, h1, he⟩ := cross_param hs
  rw [has_iff, has_iff, has_iff, has_iff, value_cross, value_cross]
  generalize h.value p / (h.value p - h.value q) = t at h0 h1 he
  refine ⟨by grind, fun hp hq => ?_⟩
  have a := Rat.mul_nonneg h0 hq
  have b := Rat.mul_nonneg (a := 1 - t) (by grind) hp
  grind

private theorem Impl.Half.parts_has (h : Half Rat) (gs : List (Half Rat)) :
    ∀ (qs : List (Rat × Rat)) (p : Rat × Rat) (part : List (Rat × Rat)),
    (∀ g ∈ gs, g.has p = true) → (∀ q ∈ qs, ∀ g ∈ gs, g.has q = true) →
    (∀ a ∈ part, ∀ g ∈ h :: gs, g.has a = true) →
    ∀ l ∈ h.parts p part qs, ∀ a ∈ l, ∀ g ∈ h :: gs, g.has a = true
  | [], p, part, _, _, hpart, l, hl, a, ha => by
    simp only [Half.parts, List.mem_singleton] at hl
    subst hl
    exact hpart a (List.mem_reverse.1 ha)
  | q :: qs, p, part, hp, hqs, hpart, l, hl, a, ha => by
    have hq := hqs q List.mem_cons_self
    have hqs' : ∀ q ∈ qs, ∀ g ∈ gs, g.has q = true := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    have both {r : Rat × Rat} (h1 : h.has r = true) (h2 : ∀ g ∈ gs, g.has r = true) :
        ∀ g ∈ h :: gs, g.has r = true := by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h1
      · exact h2 g hg
    have crossed (hs : h.has p = true ∧ h.has q = false ∨ h.has p = false ∧ h.has q = true) :
        ∀ g ∈ h :: gs, g.has (h.cross p q) = true :=
      both (has_cross (g := h) hs).1 fun g hg => (has_cross hs).2 (hp g hg) (hq g hg)
    rw [Half.parts] at hl
    split at hl
    · next h1 =>
      split at hl
      · refine parts_has h gs qs q (q :: part) hq hqs' ?_ l hl a ha
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact both h1 hq
        · exact hpart b hb
      · next h2 =>
        have h2 : h.has p = false := by
          rw [Bool.or_eq_true, not_or] at h2; simpa using h2.1
        refine parts_has h gs qs q [q, h.cross p q] hq hqs' ?_ l hl a ha
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact both h1 hq
        · exact crossed (.inr ⟨h2, h1⟩)
    · next h1 =>
      have h1 : h.has q = false := by simpa using h1
      split at hl
      · next h2 =>
        rw [Bool.and_eq_true] at h2
        rcases List.mem_cons.1 hl with rfl | hl
        · rcases List.mem_cons.1 (List.mem_reverse.1 ha) with rfl | hb
          · exact crossed (.inl ⟨h2.1, h1⟩)
          · exact hpart a hb
        · exact parts_has h gs qs q [] hq hqs' (by simp) l hl a ha
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact hpart a (List.mem_reverse.1 ha)
        · exact parts_has h gs qs q [] hq hqs' (by simp) l hl a ha

private theorem Impl.Half.cut_has (h : Half Rat) (gs : List (Half Rat)) {ps : List (Rat × Rat)}
    (hs : ∀ a ∈ ps, ∀ g ∈ gs, g.has a = true) {l : List (Rat × Rat)} (hl : l ∈ h.cut ps) :
    ∀ a ∈ l, ∀ g ∈ h :: gs, g.has a = true := by
  cases ps with
  | nil => simp [Half.cut] at hl
  | cons p ps =>
    rw [Half.cut, List.mem_filter] at hl
    refine parts_has h gs ps p _ (hs p List.mem_cons_self)
      (fun q hq => hs q (List.mem_cons_of_mem _ hq)) ?_ l hl.1
    intro a ha g hg
    split at ha
    · next hp =>
      rw [List.mem_singleton] at ha
      subst ha
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hp
      · exact hs a List.mem_cons_self g hg
    · simp at ha

private theorem Impl.foldl_cut_has : ∀ (hs gs : List (Half Rat)) (parts : List (List (Rat × Rat))),
    (∀ l ∈ parts, ∀ a ∈ l, ∀ g ∈ gs, g.has a = true) →
    ∀ l ∈ hs.foldl (fun parts h => parts.flatMap h.cut) parts, ∀ a ∈ l,
      (∀ g ∈ gs, g.has a = true) ∧ ∀ g ∈ hs, g.has a = true
  | [], _, _, h, l, hl, a, ha => ⟨h l hl a ha, by simp⟩
  | k :: hs, gs, parts, h, l, hl, a, ha => by
    rw [List.foldl_cons] at hl
    have := foldl_cut_has hs (k :: gs) (parts.flatMap k.cut) (by
      intro l' hl' b hb
      obtain ⟨ps, hps, hl'⟩ := List.mem_flatMap.1 hl'
      exact Half.cut_has k gs (h ps hps) hl' b hb) l hl a ha
    refine ⟨fun g hg => this.1 g (List.mem_cons_of_mem _ hg), fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact this.1 _ List.mem_cons_self
    · exact this.2 g hg

private theorem Impl.le_of_mul {d x : Rat} (hd : 0 < d) (h : 0 ≤ d * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have := Rat.mul_pos hd (b := -x) (by grind); grind

/-- Every point of the parts of a polyline that `Axes.cut` gives is between the ends of the two
axes. -/
theorem cut_mem (A : Axes Rat) (hx : A.x.lo < A.x.hi) (hy : A.y.lo < A.y.hi)
    {ps l : List (Rat × Rat)} (hl : l ∈ A.cut ps) {p : Rat × Rat} (hp : p ∈ l) :
    (A.x.lo ≤ p.1 ∧ p.1 ≤ A.x.hi) ∧ A.y.lo ≤ p.2 ∧ p.2 ≤ A.y.hi := by
  have h := (Impl.foldl_cut_has A.halves [] [ps] (by simp) l hl p hp).2
  simp only [halves, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Impl.Half.has_iff, Impl.Half.value, ofRat_rat] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 := Impl.le_of_mul (d := A.x.hi - A.x.lo) (x := p.1 - A.x.lo) (by grind) (by grind)
  have a2 := Impl.le_of_mul (d := A.x.hi - A.x.lo) (x := A.x.hi - p.1) (by grind) (by grind)
  have a3 := Impl.le_of_mul (d := A.y.hi - A.y.lo) (x := p.2 - A.y.lo) (by grind) (by grind)
  have a4 := Impl.le_of_mul (d := A.y.hi - A.y.lo) (x := A.y.hi - p.2) (by grind) (by grind)
  grind

end Axes

end PILean.Picture
