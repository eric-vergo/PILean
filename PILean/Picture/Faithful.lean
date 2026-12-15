/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Marks
import PILean.Picture.Build

/-!
# What is proved of every picture

The statements of this module hold for every picture, every field of numbers and every measure.
They say what the exact marks of a picture are in terms of the authored picture, so that a
statement about one picture rests on them and on a computation that the kernel checks.

## Main results

Ids:

* `Picture.marks_ids`: the ids of the marks are `Picture.ids`, in order, for every measure. The
  ids are a function of the authored picture alone.
* `Elem.idsRev_mapStyle`: a change of style does not change an id.
* `Where.idOf_named`, `Where.enter_id_of_unnamed`, `Elem.idsRev_scope_singleton`: the id of a
  named element does not depend on the scopes without a name around it.

Measures:

* `Picture.resolve_problems`: the problems do not depend on the measure.
* `Picture.center?_resolve`, `Picture.pathOf?_resolve`, `Picture.textOf?_resolve`: what is read
  back from the picture resolved by a measure is what is read back from the plan, with the
  measure applied.
* `Picture.center?_of_plan`: a position without an offset on the page in the plan is that
  position for every measure.

Floating parts:

* `Picture.inexact_eq_nil_iff`, `Picture.inexact_sound`: a picture with no floating part has, for
  every measure: no mark that is a declared illustration or a raster, that has a transformation
  or an arc that the field does not hold, that fits around a floating element, or that has a
  location left to the renderer for a reason other than a convention of drawing; no clip path of
  that kind; no named coordinate that is floating; and no floating part in a small picture.
* `segsWhy_cons`, `segStep_arcBy`, `segStep_arc`, `segStep_outIn`: the reasons of a path are those
  of its segments in order, and an arc or a curve by directions with no reason of its own, whose
  center is not floating itself, starts, turns and ends at points of the field. That the renderer
  draws the same arc is by construction and test.

Coordinates and placement:

* `Coord.eval_between`, `Coord.eval_corner`, `Coord.eval_anchor`, `Picture.pathOf?_path`,
  `Picture.textOf?_node`, `Plan.anchor?_node`, `Picture.center?_node_anchor`,
  `St.addLeaf_node_find?`: read-backs of the other coordinates, of paths, texts and anchors, of a
  node placed by an anchor, and of a node in any scope.
* `Coord.eval_pt`, `Coord.eval_shift`, `Coord.eval_nudge`: the location of an absolute point, of a
  point moved in the world and of a point moved on the page.
* `Picture.plan_names_mono`: an element keeps what its name stands for, whatever comes after it.
* `Picture.center?_coord_pt`, `Picture.center?_node_pt`: an element placed at a world point is
  there, for every measure.
* `Picture.center?_node`: a node is at the location of its coordinate in the context that
  resolution reads (`Picture.ctxAt`), also at an intersection of two named paths.
* `Picture.center?_moved`, `center?_rightOf`, `center?_leftOf`, `center?_aboveOf`,
  `center?_belowOf`: a node placed from the center of a node by a vector is at that center moved
  by the vector, whatever its style and its labels. These statements are for a node outside every
  scope; `beside` and `pos` with an anchor have no such statement (the kernel checks them for one
  picture through the plan).

Finding and changing:

* `Picture.modify_id`: changing an element by the identity changes nothing.
* `Picture.find?_modify`: after a change that keeps names, the element found is the changed
  element.

Drawing order:

* `Picture.drawOrder_perm`, `Picture.drawOrder_sorted`, `Picture.drawOrder_stable`: the drawing
  order is the marks, sorted by layer, and in the order of the picture inside a layer.

Meeting points:

* `Coord.eval_meet`: outside every named scope, the intersection number `k` of two named paths of
  world points is element `k` of `Path.meets?`. The order of `Path.meets?` (along the first path,
  each point once) is tested, not proved.
* `Picture.planUpTo_meets`, `Picture.ctxAt_meets`, `Elem.resolveInto_meetsFrom`: every kept
  meeting point is `Impl.meetResult` of two named paths of the picture, under the ids that a
  lookup gives them (`MeetsFrom`). That an id is of one element is tested, not proved.
-/

namespace PILean.Picture

open Vec Geo Impl

/-! ### Linear forms -/

/-- Adding the form zero changes nothing. -/
theorem Lin.add_zero (x : Lin) : x + 0 = x := by
  show Lin.add x 0 = x
  cases x with
  | mk c ts => simp only [Lin.add, List.foldr]; congr 1; exact Rat.add_zero c

/-- Subtracting the form zero changes nothing. -/
theorem Lin.sub_zero (x : Lin) : x - 0 = x := by
  show Lin.add x (Lin.neg 0) = x
  have h : Lin.neg 0 = 0 := by decide +kernel
  rw [h]; exact Lin.add_zero x

/-- Adding the offset zero changes nothing. -/
theorem Page.add_zero (p : Page) : p + 0 = p := by
  show Page.add p 0 = p
  cases p with
  | mk x y => simp only [Page.add]; congr 1 <;> exact Lin.add_zero _

/-- Subtracting the offset zero changes nothing. -/
theorem Page.sub_zero (p : Page) : p - 0 = p := by
  show Page.sub p 0 = p
  cases p with
  | mk x y => simp only [Page.sub]; congr 1 <;> exact Lin.sub_zero _

/-! ### Names -/

/-- The key of a name that an author can give is the key of the string. -/
theorem segKey?_eq : ∀ {bs : List Nat} {k : Key}, segKey? bs = some k → k = bytesKey bs
  | [], _, h => by cases h; rfl
  | b :: bs, k, h => by
    unfold segKey? at h
    split at h
    · cases h
    · cases hk : segKey? bs with
      | none => rw [hk] at h; cases h
      | some k' =>
        rw [hk] at h; cases h
        rw [segKey?_eq hk]; rfl

/-- The key of a name that an author can give is the key of the string. -/
theorem nameKey?_eq {s : String} {k : Key} (h : nameKey? s = some k) : k = keyOf s := by
  unfold nameKey? at h
  split at h
  · cases h
  · next b bs hb =>
    split at h
    · cases h
    · rw [keyOf, hb]; exact segKey?_eq h

section

variable {K : Type} [Scalar K]

/-! ### Ids -/

omit [Scalar K] in
/-- A report of problems does not change the marks. -/
@[simp] theorem St.report_marks (st : St K) (ps : List Problem) :
    (st.report ps).marks = st.marks := rfl

omit [Scalar K] in
/-- A report of problems does not change the names. -/
@[simp] theorem St.report_names (st : St K) (ps : List Problem) :
    (st.report ps).names = st.names := rfl

omit [Scalar K] in
/-- Naming an element does not change the marks. -/
@[simp] theorem St.name_marks (st : St K) (ctx : Ctx K) (name id : String) (e : PEntry K) :
    (st.name ctx name id e).marks = st.marks := by
  unfold St.name
  split
  · split <;> rfl
  · dsimp only
    split <;> rfl

omit [Scalar K] in
/-- A note does not change the marks. -/
@[simp] theorem St.note_marks (st : St K) (id : String) (rs : List Reason) :
    (st.note id rs).marks = st.marks := by
  cases rs <;> rfl

omit [Scalar K] in
/-- A note does not change the names. -/
@[simp] theorem St.note_names (st : St K) (id : String) (rs : List Reason) :
    (st.note id rs).names = st.names := by
  cases rs <;> rfl

/-- The group of a scope does not change the marks. -/
@[simp] theorem St.addGroup_marks (st : St K) (inner : Ctx K) (s : Scope K) (id : String) :
    (st.addGroup inner s id).marks = st.marks := by
  unfold St.addGroup
  split <;> rfl

/-- The group of a scope does not change the names. -/
@[simp] theorem St.addGroup_names (st : St K) (inner : Ctx K) (s : Scope K) (id : String) :
    (st.addGroup inner s id).names = st.names := by
  unfold St.addGroup
  split <;> rfl

omit [Scalar K] in
/-- A mark has the id that it is made with. -/
@[simp] theorem Ctx.mark_id (ctx : Ctx K) (id : String) (shape : Mark.ShapeOf (SPos K) BoxRef K)
    (d : StyleDelta) (parts : List (String × StyleDelta)) (why : List Reason)
    (every : List String) : (ctx.mark id shape d parts why every).id = id := rfl

omit [Scalar K] in
/-- The ids of the marks of labels are the ids of the labels. -/
theorem Ctx.labelMarks_ids (ctx : Ctx K) (id : String) (why : Label → List Reason) :
    ∀ (k : Nat) (ls : List Label) (acc : List (PMark K)),
      (ctx.labelMarks id why k ls acc).map (·.id) = labelIdsRev id k ls (acc.map (·.id))
  | _, [], _ => rfl
  | k, l :: ls, acc => by
    simp only [Ctx.labelMarks, labelIdsRev]
    rw [Ctx.labelMarks_ids ctx id why (k + 1) ls]
    rfl

/-- The ids of the marks that a leaf adds are the ids of the leaf. -/
theorem St.addLeaf_ids (ctx : Ctx K) (id : String) : ∀ (l : Leaf K) (st : St K),
    (st.addLeaf ctx id l).marks.map (·.id) = l.idsRev id (st.marks.map (·.id))
  | .path .., st => by
    simp only [St.addLeaf, Leaf.idsRev, St.name_marks, St.report_marks, Ctx.labelMarks_ids,
      List.map_cons, Ctx.mark_id]
  | .node .., st => by
    simp only [St.addLeaf, Leaf.idsRev, St.name_marks, St.report_marks, Ctx.labelMarks_ids,
      List.map_cons, Ctx.mark_id]
  | .coord .., st => by
    simp only [St.addLeaf, Leaf.idsRev, St.name_marks, St.report_marks, St.note_marks]
  | .fit .., st => by
    simp only [St.addLeaf, Leaf.idsRev, St.name_marks, St.report_marks, List.map_cons,
      Ctx.mark_id]
  | .annot .., st => by
    simp only [St.addLeaf, Leaf.idsRev, St.name_marks, St.report_marks, List.map_cons,
      Ctx.mark_id]
  | .raster .., st => by
    simp only [St.addLeaf, Leaf.idsRev, St.name_marks, St.report_marks, List.map_cons,
      Ctx.mark_id]
  | .misused m l, st => by
    simp only [St.addLeaf, Leaf.idsRev]
    split
    · exact St.addLeaf_ids ctx id l st
    · rw [St.report_marks]
      exact St.addLeaf_ids ctx id l st

/-- The computed meeting points do not change the names. -/
@[simp] theorem St.cacheMeets_names (st : St K) (ctx : Ctx K) (cs : List (Coord K)) :
    (st.cacheMeets ctx cs).names = st.names := rfl

/-- The computed meeting points do not change the number of nodes. -/
@[simp] theorem St.cacheMeets_nboxes (st : St K) (ctx : Ctx K) (cs : List (Coord K)) :
    (st.cacheMeets ctx cs).nboxes = st.nboxes := rfl

omit [Scalar K] in
/-- The computed meeting points do not change the style of an element. -/
@[simp] theorem Ctx.withMeets_styleOf (ctx : Ctx K)
    (ms : List ((String × String) × Except Reason (List (K × K)))) (d : StyleDelta)
    (every : List String) : (ctx.withMeets ms).styleOf d every = ctx.styleOf d every := rfl

omit [Scalar K] in
/-- The computed meeting points do not change the node shapes. -/
@[simp] theorem Ctx.withMeets_shapes (ctx : Ctx K)
    (ms : List ((String × String) × Except Reason (List (K × K)))) :
    (ctx.withMeets ms).shapes = ctx.shapes := rfl

/-- The place of the elements of a scope is the place of the scope, entered. -/
@[simp] theorem Ctx.enter_place (ctx : Ctx K) (tbl : Trie (PEntry K)) (s : Scope K) (i : Nat)
    (id : String) : (ctx.enter tbl s i id).place = ctx.place.enter s.name i := rfl

mutual

/-- The ids of the marks that an element adds are the ids of the element. -/
theorem Elem.resolveInto_ids (ctx : Ctx K) (i : Nat) : ∀ (e : Elem K) (st : St K),
    (Elem.resolveInto ctx i e st).marks.map (·.id) =
      Elem.idsRev ctx.place i e (st.marks.map (·.id))
  | .leaf l, st => by
    simp only [Elem.resolveInto, Elem.idsRev]
    exact St.addLeaf_ids (ctx.withMeets _) _ l (st.cacheMeets ctx l.meetCoords)
  | .scope s body, st => by
    simp only [Elem.resolveInto, Elem.idsRev]
    split
    · next h => simp only [h, St.report_marks]
    · next n h =>
      simp only [h]
      rw [Elem.resolveListInto_ids]
      simp only [Ctx.enter_place, St.addGroup_marks, St.name_marks, St.report_marks]

/-- The ids of the marks that elements add are the ids of the elements. -/
theorem Elem.resolveListInto_ids (ctx : Ctx K) (i : Nat) : ∀ (es : List (Elem K)) (st : St K),
    (Elem.resolveListInto ctx i es st).marks.map (·.id) =
      Elem.idsListRev ctx.place i es (st.marks.map (·.id))
  | [], _ => rfl
  | e :: es, st => by
    simp only [Elem.resolveListInto, Elem.idsListRev]
    rw [Elem.resolveListInto_ids ctx (i + 1) es, Elem.resolveInto_ids ctx i e st]

end

end

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type} [Scalar K]

/-- The ids of the marks of the plan are the ids of the picture, in order. -/
theorem plan_marks_ids (pic : Picture K) : pic.plan.marks.map (·.id) = pic.ids := by
  show (Elem.resolveListInto pic.rootCtx 0 pic.elems {}).marks.reverse.map (·.id) = _
  simp only [Picture.ids, List.map_reverse]
  rw [Elem.resolveListInto_ids]
  rfl

/-- The ids of the marks are the ids of the picture, in order, for every measure: the ids are a
function of the authored picture alone. -/
theorem marks_ids (pic : Picture K) (m : Measure) : (pic.marks m).map (·.id) = pic.ids := by
  rw [← plan_marks_ids]
  simp only [Picture.marks, Picture.resolve, Plan.apply, ResolvedOf.map, List.map_map]
  rfl

/-- The problems of a picture do not depend on the measure. -/
theorem resolve_problems (pic : Picture K) (m : Measure) :
    (pic.resolve m).problems = pic.problems := rfl

/-- `Picture.MarksExactly` unfolded. -/
theorem marksExactly_iff (pic : Picture K) (ms : Measure → List (Mark K)) :
    pic.MarksExactly ms ↔ ∀ m, pic.marks m = ms m := Iff.rfl

/-- Two pictures that draw the same have the same marks for every measure: `Picture.SameDrawing`
is stronger than `Picture.MarksExactly`. -/
theorem SameDrawing.marksExactly {pic pic' : Picture K} (h : pic.SameDrawing pic') :
    pic.MarksExactly pic'.marks := by
  intro m
  simp only [Picture.marks, Picture.resolve, h.1]

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

/-! ### Measures -/

section Measures

variable {P Q B C K : Type}

/-- What an id stands for in a mapped resolved picture is the mapped entry. -/
theorem ResolvedOf.entry?_map (f : P → Q) (g : B → C) (r : ResolvedOf P B K) (id : String) :
    (r.map f g).entry? id = (r.entry? id).map (·.map f g) := by
  simp only [ResolvedOf.entry?, ResolvedOf.map, Trie.find?_map]

/-- The center read from a mapped resolved picture is the mapped center. -/
theorem ResolvedOf.center?_map (f : P → Q) (g : B → C) (r : ResolvedOf P B K) (id : String) :
    (r.map f g).center? id = (r.center? id).map (LocOf.map f) := by
  simp only [ResolvedOf.center?, ResolvedOf.entry?_map]
  cases r.entry? id with
  | none => rfl
  | some e => cases e <;> rfl

/-- The path read from a mapped resolved picture is the mapped path. -/
theorem ResolvedOf.pathOf?_map (f : P → Q) (g : B → C) (r : ResolvedOf P B K) (id : String) :
    (r.map f g).pathOf? id = (r.pathOf? id).map (·.map (LocOf.map f)) := by
  simp only [ResolvedOf.pathOf?, ResolvedOf.entry?_map]
  cases r.entry? id with
  | none => rfl
  | some e => cases e <;> rfl

/-- The text read from a mapped resolved picture is the text. -/
theorem ResolvedOf.textOf?_map (f : P → Q) (g : B → C) (r : ResolvedOf P B K) (id : String) :
    (r.map f g).textOf? id = r.textOf? id := by
  simp only [ResolvedOf.textOf?, ResolvedOf.entry?_map]
  cases r.entry? id with
  | none => rfl
  | some e => cases e <;> rfl

/-- The locations of a mapped shape are the mapped locations. -/
theorem Mark.ShapeOf.locs_map (f : P → Q) (g : B → C) (s : Mark.ShapeOf P B K) :
    (s.map f g).locs = s.locs.map (LocOf.map f) := by
  cases s with
  | path p => exact Path.coords_map _ p
  | annot a => exact Annot.coords_map _ a
  | _ => rfl

end Measures

section Floating

variable {P Q B C K : Type} [Scalar K]

/-- The reasons that a mark is floating do not depend on the measure. -/
theorem MarkOf.inexact_map (f : P → Q) (g : B → C) (mk : MarkOf P B K) :
    (mk.map f g).inexact = mk.inexact := by
  have hl : (mk.shape.map f g).locs.flatMap LocOf.inexact =
      mk.shape.locs.flatMap LocOf.inexact := by
    rw [Mark.ShapeOf.locs_map, List.flatMap_map]
    congr 1
    funext l
    exact LocOf.inexact_map f l
  have hr : (mk.shape.map f g).rasterReason = mk.shape.rasterReason := by
    cases mk.shape <;> rfl
  show _ ++ (mk.shape.map f g).rasterReason ++ mk.why ++
    (mk.shape.map f g).locs.flatMap LocOf.inexact = _
  rw [hl, hr]
  rfl

omit [Scalar K] in
/-- A location with no reason to be floating is exact, or left to the renderer by a convention of
drawing. -/
theorem LocOf.sound {l : LocOf P K} (h : l.inexact = []) :
    ∀ w, l.why? = some w → w.conventional = true := by
  intro w hw
  cases l with
  | exact p => cases hw
  | deferred why c fr =>
    cases hw
    simp only [LocOf.inexact] at h
    cases hc : w.conventional with
    | true => rfl
    | false => simp [hc] at h

/-- A mark with no reason to be floating is not declared an illustration, is not of floating
numbers, has a transformation that the field holds, is not a raster, has no reason of its own
(`MarkOf.why`), and has each location exact or left to the renderer by a convention of drawing.

What an empty `MarkOf.why` means for a path is stated for each segment: its reasons are those of
its segments in order (`segsWhy_cons`), and an arc or a curve by directions with no reason starts,
turns and ends at points of the field (`segStep_arcBy`, `segStep_arc`, `segStep_outIn`). For a
box that fits around elements, and for a label or a marking along a path, that resolution puts
the reason in `MarkOf.why` is by construction and test. -/
theorem MarkOf.sound {mk : MarkOf P B K} (h : mk.inexact = []) :
    mk.illustration = none ∧ Scalar.floating K = false ∧
      (∀ w, mk.frameWhy = some w → w.conventional = true) ∧
      mk.shape.rasterReason = [] ∧ mk.why = [] ∧
      ∀ l ∈ mk.shape.locs, ∀ w, l.why? = some w → w.conventional = true := by
  unfold MarkOf.inexact at h
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_, h4, h6, fun l hl => LocOf.sound (h5 l hl)⟩
  · cases hi : mk.illustration with
    | none => rfl
    | some s => rw [hi] at h1; cases h1
  · cases hf : Scalar.floating K with
    | false => rfl
    | true => rw [hf] at h2; cases h2
  · intro w hw
    rw [hw] at h3
    cases hc : w.conventional with
    | true => rfl
    | false => simp [Option.filter, hc] at h3

omit [Scalar K] in
/-- A group with no reason to be floating has no reason of its own, and each location of its clip
path is exact or left to the renderer by a convention of drawing. -/
theorem GroupOf.sound {g : GroupOf P K} (h : g.inexact = []) :
    g.why = [] ∧ ∀ p, g.clip = some p → ∀ l ∈ p.coords, ∀ w, l.why? = some w →
      w.conventional = true := by
  unfold GroupOf.inexact at h
  simp only [List.append_eq_nil_iff] at h
  refine ⟨h.1, fun p hp l hl => LocOf.sound ?_⟩
  have h2 := h.2
  rw [hp] at h2
  simp only [Option.map_some, Option.getD_some, List.flatMap_eq_nil_iff] at h2
  exact h2 l hl

/-- A resolved picture has no floating part exactly when its numbers are not floating point and no
mark, no group and no note of it has a reason. The first condition does not depend on the marks:
a picture over a floating field with no mark is floating too. -/
theorem ResolvedOf.inexact_eq_nil_iff (r : ResolvedOf P B K) :
    r.inexact = [] ↔ Scalar.floating K = false ∧ (∀ mk ∈ r.marks, mk.inexact = []) ∧
      (∀ g ∈ r.groups, g.inexact = []) ∧ ∀ n ∈ r.notes, n.2 = [] := by
  simp only [ResolvedOf.inexact, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    refine ⟨?_, fun mk hm => ?_, fun g hg => ?_, fun n hn => ?_⟩
    · cases hf : Scalar.floating K with
      | false => rfl
      | true => rw [hf] at h0; cases h0
    · have := h1 mk hm
      cases hx : mk.inexact with
      | nil => rfl
      | cons r rs => rw [hx] at this; cases this
    · have := h2 g hg
      cases hx : g.inexact with
      | nil => rfl
      | cons r rs => rw [hx] at this; cases this
    · have := h3 n hn
      cases hx : n.2 with
      | nil => rfl
      | cons r rs => rw [hx] at this; cases this
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨⟨⟨?_, fun mk hm => ?_⟩, fun g hg => ?_⟩, fun n hn => ?_⟩
    · rw [h0]; rfl
    · rw [h1 mk hm]
    · rw [h2 g hg]
    · rw [h3 n hn]

end Floating

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type} [Scalar K]

/-- What is read back from the picture resolved by a measure is what is read back from the plan,
with the measure applied to the offsets on the page. -/
theorem center?_resolve (pic : Picture K) (m : Measure) (id : String) :
    (pic.resolve m).center? id =
      (pic.plan.center? id).map (LocOf.map (SPos.apply (pic.plan.env m))) :=
  ResolvedOf.center?_map ..

/-- The path read back from the picture resolved by a measure is the path of the plan, with the
measure applied. -/
theorem pathOf?_resolve (pic : Picture K) (m : Measure) (id : String) :
    (pic.resolve m).pathOf? id =
      (pic.plan.pathOf? id).map (·.map (LocOf.map (SPos.apply (pic.plan.env m)))) :=
  ResolvedOf.pathOf?_map ..

/-- The text of a node does not depend on the measure. -/
theorem textOf?_resolve (pic : Picture K) (m : Measure) (id : String) :
    (pic.resolve m).textOf? id = pic.plan.textOf? id :=
  ResolvedOf.textOf?_map ..

/-- A position without an offset on the page in the plan is that position for every measure. The
hypothesis has no variable, so the kernel decides it (`decide +kernel`). -/
theorem center?_of_plan {pic : Picture K} {id : String} {w : K × K}
    (h : pic.plan.center? id = some (.exact ⟨w, 0⟩)) (m : Measure) :
    (pic.resolve m).center? id = some (.exact { world := w }) := by
  rw [center?_resolve, h]
  simp only [Option.map_some, LocOf.map_exact, SPos.apply, Page.eval_zero]

/-- A picture has no floating part exactly when its numbers are not floating point and no mark,
no group (a scope with a clip) and no note (a named coordinate, a part of a small picture) of its
plan has a reason to be floating. -/
theorem inexact_eq_nil_iff (pic : Picture K) :
    pic.inexact = [] ↔ Scalar.floating K = false ∧
      (∀ mk ∈ pic.plan.marks, mk.inexact = []) ∧
      (∀ g ∈ pic.plan.groups, g.inexact = []) ∧ ∀ n ∈ pic.plan.notes, n.2 = [] :=
  ResolvedOf.inexact_eq_nil_iff pic.plan

/-- A picture with no floating part has numbers that are not floating point, whatever marks it
has, and, for every measure: only marks that are not declared illustrations, not rasters, with
transformations that the field holds, with no reason of their own (`MarkOf.why`, `GroupOf.why`:
see `MarkOf.sound` for what that means for an arc), and whose locations are exact or left to the
renderer by a convention of drawing; only clip paths of the same kind; no named coordinate that is
floating; and no floating part in a small picture. -/
theorem inexact_sound {pic : Picture K} (h : pic.inexact = []) (m : Measure) :
    Scalar.floating K = false ∧
    (∀ mk ∈ pic.marks m, mk.illustration = none ∧ Scalar.floating K = false ∧
      (∀ w, mk.frameWhy = some w → w.conventional = true) ∧
      mk.shape.rasterReason = [] ∧ mk.why = [] ∧
      ∀ l ∈ mk.shape.locs, ∀ w, l.why? = some w → w.conventional = true) ∧
    (∀ g ∈ (pic.resolve m).groups, g.why = [] ∧ ∀ p, g.clip = some p → ∀ l ∈ p.coords,
      ∀ w, l.why? = some w → w.conventional = true) ∧
    ∀ n ∈ (pic.resolve m).notes, n.2 = [] := by
  obtain ⟨h0, h1, h2, h3⟩ := (inexact_eq_nil_iff pic).mp h
  refine ⟨h0, fun mk hm => ?_, fun g hg => ?_, h3⟩
  · simp only [Picture.marks, Picture.resolve, Plan.apply, ResolvedOf.map, List.mem_map] at hm
    obtain ⟨pm, hpm, rfl⟩ := hm
    apply MarkOf.sound
    rw [MarkOf.inexact_map]
    exact h1 pm hpm
  · simp only [Picture.resolve, Plan.apply, ResolvedOf.map, List.mem_map] at hg
    obtain ⟨pg, hpg, rfl⟩ := hg
    have hs := GroupOf.sound (h2 pg hpg)
    refine ⟨hs.1, fun p hp l hl w hw => ?_⟩
    cases hc : pg.clip with
    | none => rw [hc] at hp; cases hp
    | some q =>
      rw [hc] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      subst hp
      rw [Path.coords_map, List.mem_map] at hl
      obtain ⟨l0, hl0, rfl⟩ := hl
      cases l0 with
      | exact p => cases hw
      | deferred why c fr => exact hs.2 q hc _ hl0 w hw

/-- The drawing order is the marks in another order. -/
theorem drawOrder_perm (pic : Picture K) (m : Measure) :
    (pic.drawOrder m).Perm (pic.marks m) :=
  List.mergeSort_perm _ _

/-- In the drawing order, a mark is not after a mark of a lower layer. -/
theorem drawOrder_sorted (pic : Picture K) (m : Measure) :
    (pic.drawOrder m).Pairwise fun a b => a.layer.rank ≤ b.layer.rank := by
  have := List.pairwise_mergeSort (le := fun (a b : Mark K) => decide (a.layer.rank ≤ b.layer.rank))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact Int.le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Int.le_total _ _) (pic.marks m)
  simpa only [Picture.drawOrder, decide_eq_true_eq] using this

/-- Inside a layer, the drawing order is the order of the picture: two marks that are in this
order in the picture, the first not on a higher layer than the second, are in this order in the
drawing. -/
theorem drawOrder_stable (pic : Picture K) (m : Measure) {a b : Mark K}
    (hab : a.layer.rank ≤ b.layer.rank) (h : [a, b].Sublist (pic.marks m)) :
    [a, b].Sublist (pic.drawOrder m) :=
  List.pair_sublist_mergeSort (le := fun (a b : Mark K) => decide (a.layer.rank ≤ b.layer.rank))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact Int.le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Int.le_total _ _) (by simpa using hab) h

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

section Placement

variable {K : Type} [Scalar K]

/-! ### Coordinates -/

/-- An absolute point resolves to the point of the picture that the transformation of its scope
gives, with the offset of the scope: outside every scope, to itself. -/
theorem Coord.eval_pt (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none) (p : K × K) :
    (Coord.pt p).eval tbl ctx = .exact (ctx.point p) := by
  simp only [Coord.eval, Coord.run, h]

/-- A coordinate moved by a vector resolves to its position moved by the vector, as the
transformation of the scope carries it. -/
theorem Coord.eval_shift (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none) (c : Coord K)
    (v : K × K) {p : SPos K} (hc : c.eval tbl ctx = .exact p) :
    (Coord.shift c v).eval tbl ctx = .exact { p with world := vadd p.world (ctx.lin v) } := by
  simp only [Coord.eval, h] at hc ⊢
  simp only [Coord.run, Ctx.lift1, hc]

/-- A coordinate moved on the page resolves to its position with the move added to its offset. -/
theorem Coord.eval_nudge (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none) (c : Coord K)
    (d : Rat × Rat) {p : SPos K} (hc : c.eval tbl ctx = .exact p) :
    (Coord.nudge c d).eval tbl ctx = .exact { p with page := p.page + Page.ofPts d } := by
  simp only [Coord.eval, h] at hc ⊢
  simp only [Coord.run, hc]

/-- The center of a node, as a coordinate outside every named scope, resolves to the center that
the names give. -/
theorem Coord.eval_anchor_center (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none)
    (hs : ctx.scopes = []) (hf : ctx.moved = .fixed) (n : String) {q : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String}
    (ho : tbl.find? (keyOf n) = some (.node (.exact q) box shape t)) :
    (Coord.anchor n .center).eval tbl ctx = .exact q := by
  simp only [Coord.eval, h, Coord.run, Ctx.lookup, hs, lookupIn, ho, Option.map_some,
    anchorOffset?, Page.add_zero, Ctx.namedEval, Ctx.named, hf]

/-- The intersection number `k` of two named paths of world points, outside every named scope, is
element `k` of `Path.meets?`: the order of the intersections is the order of the first path. -/
theorem Coord.eval_meet (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none)
    (hs : ctx.scopes = []) (p q : String) (k : Nat) {pp qq : Path (SLoc K)}
    {wp wq : Path (K × K)} {ps qs : List (Piece K)} {xs : List (K × K)} {x : K × K}
    (hp : tbl.find? (keyOf p) = some (.path pp)) (hq : tbl.find? (keyOf q) = some (.path qq))
    (hwp : worldPath pp = .ok wp) (hwq : worldPath qq = .ok wq)
    (hps : wp.pieces? = some ps) (hqs : wq.pieces? = some qs)
    (hm : wp.meets? wq = some xs) (hx : xs[k]? = some x)
    (hc : ctx.meets.lookup (p, q) = none) (hf : ctx.moved = .fixed) :
    (Coord.meet p q k).eval tbl ctx = .exact ⟨x, 0⟩ := by
  simp only [Coord.eval, h, Coord.run, Ctx.lookup, hs, lookupIn, hp, hq, Option.map_some, hc,
    Option.getD_none, meetResult, hwp, hwq, hps, hqs, hm, hx, Ctx.namedEval, Ctx.named, hf]

/-! ### Names stay -/

omit [Scalar K] in
/-- A name keeps what it stands for when another element is named. -/
theorem St.name_find? (st : St K) (ctx : Ctx K) (name id : String) (e : PEntry K) {k : Key}
    {v : PEntry K} (h : st.names.find? k = some v) :
    (st.name ctx name id e).names.find? k = some v := by
  unfold St.name
  split
  · split <;> exact h
  · dsimp only
    split
    · exact h
    · next hn =>
      show (st.names.insert _ e).find? k = some v
      rw [Trie.find?_insert_of_ne _ _ (fun eq => by rw [eq] at hn; rw [hn] at h; cases h)]
      exact h

omit [Scalar K] in
/-- An element with a name that is free, outside every named scope, gets the name. -/
theorem St.name_find?_self (st : St K) (ctx : Ctx K) (name id : String) (e : PEntry K)
    (hs : ctx.scopes = []) (hv : validSegment name = true)
    (hn : st.names.find? (keyOf name) = none) :
    (st.name ctx name id e).names.find? (keyOf name) = some e := by
  unfold validSegment at hv
  cases hk : nameKey? name with
  | none => rw [hk] at hv; cases hv
  | some k =>
    have := nameKey?_eq hk
    subst this
    unfold St.name
    simp only [hk, hs, List.head?_nil, Option.map_none, Option.getD_none, Key.join, hn,
      Trie.find?_insert_self]

/-- A name keeps what it stands for when a leaf is added. -/
theorem St.addLeaf_find? (ctx : Ctx K) (id : String) : ∀ (l : Leaf K) (st : St K) {k : Key}
    {v : PEntry K}, st.names.find? k = some v → (st.addLeaf ctx id l).names.find? k = some v
  | .path .., st, _, _, h => by simp only [St.addLeaf]; exact St.name_find? _ _ _ _ _ h
  | .node .., st, _, _, h => by simp only [St.addLeaf]; exact St.name_find? _ _ _ _ _ h
  | .coord .., st, _, _, h => by
    simp only [St.addLeaf]
    exact St.name_find? _ _ _ _ _ (by rw [St.report_names, St.note_names]; exact h)
  | .fit .., st, _, _, h => by simp only [St.addLeaf]; exact St.name_find? _ _ _ _ _ h
  | .annot .., st, _, _, h => by simp only [St.addLeaf]; exact St.name_find? _ _ _ _ _ h
  | .raster .., st, _, _, h => by simp only [St.addLeaf]; exact St.name_find? _ _ _ _ _ h
  | .misused _ l, st, _, _, h => by
    simp only [St.addLeaf]
    split
    · exact St.addLeaf_find? ctx id l st h
    · rw [St.report_names]; exact St.addLeaf_find? ctx id l st h

mutual

/-- A name keeps what it stands for when an element is added. -/
theorem Elem.resolveInto_find? (ctx : Ctx K) (i : Nat) : ∀ (e : Elem K) (st : St K) {k : Key}
    {v : PEntry K}, st.names.find? k = some v →
      (Elem.resolveInto ctx i e st).names.find? k = some v
  | .leaf l, st, _, _, h => by
    simp only [Elem.resolveInto]
    exact St.addLeaf_find? (ctx.withMeets _) _ l (st.cacheMeets ctx l.meetCoords) h
  | .scope s body, st, _, _, h => by
    simp only [Elem.resolveInto]
    split
    · exact h
    · apply Elem.resolveListInto_find?
      rw [St.addGroup_names]
      exact St.name_find? _ _ _ _ _ h

/-- A name keeps what it stands for when elements are added. -/
theorem Elem.resolveListInto_find? (ctx : Ctx K) (i : Nat) : ∀ (es : List (Elem K)) (st : St K)
    {k : Key} {v : PEntry K}, st.names.find? k = some v →
      (Elem.resolveListInto ctx i es st).names.find? k = some v
  | [], _, _, _, h => h
  | e :: es, st, _, _, h => by
    simp only [Elem.resolveListInto]
    exact Elem.resolveListInto_find? ctx (i + 1) es _ (Elem.resolveInto_find? ctx i e st h)

end

/-- Resolving a list of elements is resolving its first part, then the rest. -/
theorem Elem.resolveListInto_append (ctx : Ctx K) : ∀ (xs ys : List (Elem K)) (i : Nat)
    (st : St K), Elem.resolveListInto ctx i (xs ++ ys) st =
      Elem.resolveListInto ctx (i + xs.length) ys (Elem.resolveListInto ctx i xs st)
  | [], _, _, _ => rfl
  | x :: xs, ys, i, st => by
    simp only [List.cons_append, Elem.resolveListInto, List.length_cons]
    rw [Elem.resolveListInto_append ctx xs ys (i + 1)]
    congr 1
    omega

/-! ### The kept meeting points -/

omit [Scalar K] in
/-- A lookup finds the same entry in names that keep every entry of `tbl`. -/
theorem Impl.lookupIn_mono {α : Type} (declared : Trie Unit) {tbl tbl' : Trie α}
    (h : ∀ k v, tbl.find? k = some v → tbl'.find? k = some v) (n : String) (nk : Key) :
    ∀ (scopes : List (String × Key)) {x : String × α},
      lookupIn declared tbl n nk scopes = some x → lookupIn declared tbl' n nk scopes = some x
  | [], x, hx => by
    simp only [lookupIn, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨v, h _ _ hv, rfl⟩
  | (sid, sk) :: rest, x, hx => by
    simp only [lookupIn] at hx ⊢
    cases hd : declared.find? (Key.join sk nk) with
    | none =>
      simp only [hd] at hx ⊢
      exact lookupIn_mono declared h n nk rest hx
    | some u =>
      simp only [hd, Option.map_eq_some_iff] at hx ⊢
      obtain ⟨v, hv, rfl⟩ := hx
      exact ⟨v, h _ _ hv, rfl⟩

/-- The kept meeting points `ms` are computed from the names `names`: each is the result of
`meetResult` for two paths that a lookup in `names` gives under the two ids of its key. -/
def MeetsFrom (names : Trie (PEntry K))
    (ms : List ((String × String) × Except Reason (List (K × K)))) : Prop :=
  ∀ e ∈ ms, ∃ (ctx : Ctx K) (p q : String) (pp qq : Path (SLoc K)),
    ctx.lookup names p = some (e.1.1, .path pp) ∧ ctx.lookup names q = some (e.1.2, .path qq) ∧
      e.2 = meetResult pp qq

/-- Kept meeting points that are computed from names are computed from names that keep every
entry. -/
theorem MeetsFrom.mono {names names' : Trie (PEntry K)}
    {ms : List ((String × String) × Except Reason (List (K × K)))}
    (hm : MeetsFrom names ms)
    (h : ∀ k v, names.find? k = some v → names'.find? k = some v) : MeetsFrom names' ms := by
  intro e he
  obtain ⟨ctx, p, q, pp, qq, h1, h2, h3⟩ := hm e he
  exact ⟨ctx, p, q, pp, qq, lookupIn_mono _ h _ _ _ h1, lookupIn_mono _ h _ _ _ h2, h3⟩

/-- The meeting points that `St.cacheMeets` adds are computed from the names of the state. -/
theorem St.cacheMeets_meetsFrom (st : St K) (ctx : Ctx K) (cs : List (Coord K))
    (h : MeetsFrom st.names st.meets) : MeetsFrom st.names (st.cacheMeets ctx cs).meets := by
  have key : ∀ (pairs : List (String × String))
      (ms : List ((String × String) × Except Reason (List (K × K)))), MeetsFrom st.names ms →
      MeetsFrom st.names (pairs.foldl (fun ms (pq : String × String) =>
        match ctx.lookup st.names pq.1, ctx.lookup st.names pq.2 with
        | some (fp, .path pp), some (fq, .path qq) =>
          if (ms.lookup (fp, fq)).isSome then ms else ((fp, fq), meetResult pp qq) :: ms
        | _, _ => ms) ms) := by
    intro pairs
    induction pairs with
    | nil => exact fun _ h => h
    | cons pq pairs ih =>
      intro ms hms
      simp only [List.foldl_cons]
      apply ih
      split
      · next fp pp fq qq hp hq =>
        split
        · exact hms
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨ctx, pq.1, pq.2, pp, qq, hp, hq, rfl⟩
          · exact hms e he
      · exact hms
  exact key _ _ h

omit [Scalar K] in
/-- A report does not change the kept meeting points. -/
@[simp] theorem St.report_meets (st : St K) (ps : List Problem) :
    (st.report ps).meets = st.meets := rfl

omit [Scalar K] in
/-- A name does not change the kept meeting points. -/
@[simp] theorem St.name_meets (st : St K) (ctx : Ctx K) (name id : String) (e : PEntry K) :
    (st.name ctx name id e).meets = st.meets := by
  unfold St.name
  split
  · split <;> rfl
  · dsimp only
    split <;> rfl

omit [Scalar K] in
/-- A note does not change the kept meeting points. -/
@[simp] theorem St.note_meets (st : St K) (id : String) (rs : List Reason) :
    (st.note id rs).meets = st.meets := by
  cases rs <;> rfl

/-- The group of a scope does not change the kept meeting points. -/
@[simp] theorem St.addGroup_meets (st : St K) (inner : Ctx K) (s : Scope K) (id : String) :
    (st.addGroup inner s id).meets = st.meets := by
  unfold St.addGroup
  split <;> rfl

/-- A leaf does not change the kept meeting points. -/
theorem St.addLeaf_meets (ctx : Ctx K) (id : String) : ∀ (l : Leaf K) (st : St K),
    (st.addLeaf ctx id l).meets = st.meets
  | .path .., st => by simp only [St.addLeaf, St.name_meets, St.report_meets]
  | .node .., st => by simp only [St.addLeaf, St.name_meets, St.report_meets]
  | .coord .., st => by simp only [St.addLeaf, St.name_meets, St.report_meets, St.note_meets]
  | .fit .., st => by simp only [St.addLeaf, St.name_meets, St.report_meets]
  | .annot .., st => by simp only [St.addLeaf, St.name_meets, St.report_meets]
  | .raster .., st => by simp only [St.addLeaf, St.name_meets, St.report_meets]
  | .misused _ l, st => by
    simp only [St.addLeaf]
    split
    · exact St.addLeaf_meets ctx id l st
    · rw [St.report_meets]; exact St.addLeaf_meets ctx id l st

mutual

/-- Resolution of an element keeps the invariant of the kept meeting points: each is computed
from the names (`MeetsFrom`). -/
theorem Elem.resolveInto_meetsFrom (ctx : Ctx K) (i : Nat) : ∀ (e : Elem K) (st : St K),
    MeetsFrom st.names st.meets →
      MeetsFrom (Elem.resolveInto ctx i e st).names (Elem.resolveInto ctx i e st).meets
  | .leaf l, st, h => by
    simp only [Elem.resolveInto]
    rw [St.addLeaf_meets]
    exact (St.cacheMeets_meetsFrom st ctx _ h).mono fun k v hk =>
      St.addLeaf_find? _ _ l (st.cacheMeets ctx l.meetCoords) hk
  | .scope s body, st, h => by
    simp only [Elem.resolveInto]
    split
    · exact h
    · apply Elem.resolveListInto_meetsFrom
      rw [St.addGroup_names, St.addGroup_meets, St.name_meets, St.report_meets]
      exact h.mono fun k v hk => St.name_find? _ _ _ _ _ hk

/-- Resolution of elements keeps the invariant of the kept meeting points. -/
theorem Elem.resolveListInto_meetsFrom (ctx : Ctx K) (i : Nat) :
    ∀ (es : List (Elem K)) (st : St K), MeetsFrom st.names st.meets →
      MeetsFrom (Elem.resolveListInto ctx i es st).names (Elem.resolveListInto ctx i es st).meets
  | [], _, h => h
  | e :: es, st, h => by
    simp only [Elem.resolveListInto]
    exact Elem.resolveListInto_meetsFrom ctx (i + 1) es _ (Elem.resolveInto_meetsFrom ctx i e st h)

end

/-! ### The reasons of segments -/

/-- The reasons of segments after the reasons `acc` are `acc`, then the reasons of the
segments. -/
theorem segsWhyGo_eq : ∀ (ss : List (Seg (SLoc K))) (cur start : Cur K) (acc : List Reason),
    segsWhyGo ss cur start acc = acc.reverse ++ segsWhyGo ss cur start []
  | [], _, _, acc => by simp [segsWhyGo]
  | s :: ss, cur, start, acc => by
    simp only [segsWhyGo, List.append_nil]
    rw [segsWhyGo_eq ss _ _ (_ ++ acc), segsWhyGo_eq ss _ _ (List.reverse _)]
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- No segment has no reason. -/
@[simp] theorem segsWhy_nil (cur start : Cur K) :
    segsWhy ([] : List (Seg (SLoc K))) cur start = [] := rfl

/-- The reasons of segments are the reasons of the first segment (`segStep`), then the reasons
of the rest from the points after it. -/
theorem segsWhy_cons (s : Seg (SLoc K)) (ss : List (Seg (SLoc K))) (cur start : Cur K) :
    segsWhy (s :: ss) cur start = (segStep s cur start).why ++
      segsWhy ss (segStep s cur start).cur (segStep s cur start).start := by
  simp only [segsWhy, segsWhyGo, List.append_nil]
  rw [segsWhyGo_eq]
  simp only [List.reverse_reverse]

omit [Scalar K] in
/-- A location that is not floating itself and has no reason as the center of an arc is a point
of the field. -/
theorem SLoc.world?_of_centerWhy {o : SLoc K} (h : o.centerWhy = []) (ho : o.inexact = []) :
    ∃ c, o.world? = some c := by
  cases o with
  | exact p =>
    simp only [SLoc.centerWhy] at h
    simp only [SLoc.world?]
    split
    · exact ⟨_, rfl⟩
    · next hp => simp [hp] at h
  | deferred why c f =>
    simp only [SLoc.centerWhy, LocOf.inexact] at h ho
    cases hc : why.conventional <;> simp [hc] at h ho

/-- An arc through a turn that has no reason of its own, about a center that is not floating
itself: it starts at a point of the field, its center is a point of the field, and the field
holds its end, which is the current point after it. So an arc that leaves the field has a reason
in `Mark.why` or at its center. -/
theorem segStep_arcBy {o : SLoc K} {sweep : Turn} {cur start : Cur K}
    (h : (segStep (.arcBy o sweep) cur start).why = []) (ho : o.inexact = []) :
    ∃ a c e, cur = .at_ a ∧ o.world? = some c ∧ rotate? sweep c a = some e ∧
      (segStep (.arcBy o sweep) cur start).cur = .at_ e := by
  have none_ : o.world? = none → o.centerWhy = [] → False := fun hn hw => by
    obtain ⟨c, hc⟩ := SLoc.world?_of_centerWhy hw ho
    rw [hn] at hc
    cases hc
  cases cur with
  | at_ a =>
    cases hc : o.world? with
    | some c =>
      cases he : rotate? sweep c a with
      | some e => exact ⟨a, c, e, rfl, rfl, he, by simp only [segStep, hc, he]⟩
      | none => simp [segStep, hc, he] at h
    | none => exact (none_ hc (by simpa [segStep, hc] using h)).elim
  | given => simp [segStep] at h
  | other =>
    cases hc : o.world? with
    | some c => simp [segStep, hc] at h
    | none => exact (none_ hc (by simpa [segStep, hc] using h)).elim

/-- An arc toward a point that has no reason of its own, about a center and toward a point that
are not floating themselves: it starts at a point of the field, its center and the point are
points of the field, and the field holds its end, which is the current point after it. -/
theorem segStep_arc {o to : SLoc K} {ccw : Bool} {cur start : Cur K}
    (h : (segStep (.arc o to ccw) cur start).why = []) (ho : o.inexact = [])
    (ht : to.inexact = []) :
    ∃ a c t e, cur = .at_ a ∧ o.world? = some c ∧ to.world? = some t ∧
      (segStep (.arc o to ccw) cur start).cur = .at_ e := by
  have none_ : (o.world? = none ∨ to.world? = none) → o.centerWhy ++ to.centerWhy = [] → False :=
    fun hn hw => by
      simp only [List.append_eq_nil_iff] at hw
      obtain ⟨c, hc⟩ := SLoc.world?_of_centerWhy hw.1 ho
      obtain ⟨t, ht'⟩ := SLoc.world?_of_centerWhy hw.2 ht
      rcases hn with hn | hn
      · rw [hn] at hc; cases hc
      · rw [hn] at ht'; cases ht'
  cases cur with
  | at_ a =>
    cases hc : o.world? with
    | some c =>
      cases htt : to.world? with
      | some t =>
        simp only [segStep, hc, htt] at h ⊢
        by_cases hk : keq (radiusSq c a) (radiusSq c t) = true
        · exact ⟨a, c, t, t, rfl, rfl, rfl, by simp only [hk, ite_true]⟩
        · by_cases hz : Scalar.isZero (radiusSq c t) = true
          · simp [hk, hz] at h
          · cases hs : Scalar.sqrt? (radiusSq c a / radiusSq c t) with
            | some k =>
              exact ⟨a, c, t, homothety c k t, rfl, rfl, rfl, by simp only [hk, hz]; rfl⟩
            | none => simp [hk, hz, hs] at h
      | none => exact (none_ (.inr htt) (by simpa [segStep, hc, htt] using h)).elim
    | none =>
      cases htt : to.world? with
      | some t => exact (none_ (.inl hc) (by simpa [segStep, hc, htt] using h)).elim
      | none => exact (none_ (.inl hc) (by simpa [segStep, hc, htt] using h)).elim
  | given => simp [segStep] at h
  | other =>
    cases hc : o.world? with
    | some c =>
      cases htt : to.world? with
      | some t => simp [segStep, hc, htt] at h
      | none => exact (none_ (.inr htt) (by simpa [segStep, hc, htt] using h)).elim
    | none =>
      cases htt : to.world? with
      | some t => exact (none_ (.inl hc) (by simpa [segStep, hc, htt] using h)).elim
      | none => exact (none_ (.inl hc) (by simpa [segStep, hc, htt] using h)).elim

/-- A curve by directions that has no reason of its own: the field holds its two directions, and
between two points of the field it holds their distance, which gives the control points. -/
theorem segStep_outIn {c : SLoc K} {o i : Turn} {loose : Rat} {cur start : Cur K}
    (h : (segStep (.outIn c o i loose) cur start).why = []) :
    (Scalar.unit? (K := K) o).isSome ∧ (Scalar.unit? (K := K) i).isSome ∧
      ∀ a b, cur = .at_ a → c.cur = .at_ b → (dist? a b).isSome := by
  simp only [segStep, List.append_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases hu : Scalar.unit? (K := K) o <;> simp [hu] at h1 ⊢
  · cases hu : Scalar.unit? (K := K) i <;> simp [hu] at h1 ⊢
  · intro a b ha hb
    rw [ha, hb] at h2
    cases hd : dist? a b <;> simp [hd] at h2 ⊢

end Placement

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type} [Scalar K]

/-- An element keeps what its name stands for, whatever comes after it: what the names give after
the first `n` elements, the plan gives. -/
theorem plan_names_mono (pic : Picture K) (n : Nat) {k : Key} {v : PEntry K}
    (h : (pic.planUpTo n).names.find? k = some v) : pic.plan.names.find? k = some v := by
  have key : Elem.resolveListInto pic.rootCtx 0 pic.elems {} =
      Elem.resolveListInto pic.rootCtx (0 + (pic.elems.take n).length) (pic.elems.drop n)
        (pic.planUpTo n) := by
    rw [Picture.planUpTo, ← Elem.resolveListInto_append, List.take_append_drop]
  show (Elem.resolveListInto pic.rootCtx 0 pic.elems {}).names.find? k = some v
  rw [key]
  exact Elem.resolveListInto_find? _ _ _ _ h

/-- The state after element number `n` is the state before it with the element added. -/
theorem planUpTo_succ (pic : Picture K) (n : Nat) {e : Elem K} (he : pic.elems[n]? = some e) :
    pic.planUpTo (n + 1) =
      Elem.resolveInto pic.rootCtx (0 + (pic.elems.take n).length) e (pic.planUpTo n) := by
  simp only [Picture.planUpTo, List.take_add_one, he, Option.toList_some,
    Elem.resolveListInto_append, Elem.resolveListInto]

/-- The meeting points that resolution has kept after the first `n` elements are computed from
its names: each kept entry is `Impl.meetResult` of two named paths of the picture, under the ids
that a lookup gives them. (That an id is of one element only is not proved here: it is tested.) -/
theorem planUpTo_meets (pic : Picture K) (n : Nat) :
    MeetsFrom (pic.planUpTo n).names (pic.planUpTo n).meets :=
  Elem.resolveListInto_meetsFrom _ _ _ _ (fun _ h => by cases h)

/-- The meeting points in the context in which element number `n` is resolved are computed from
the names by then. -/
theorem ctxAt_meets (pic : Picture K) (n : Nat) (cs : List (Coord K)) :
    MeetsFrom (pic.planUpTo n).names (pic.ctxAt n cs).meets :=
  St.cacheMeets_meetsFrom _ _ _ (planUpTo_meets pic n)

/-- A named coordinate at a world point, outside every scope, is at that point: the element
number `n` of the picture is `coord name at(x, y)`, and no earlier element has the name. -/
theorem center?_coord_pt (pic : Picture K) (n : Nat) (name : String) (p : K × K)
    (he : pic.elems[n]? = some (coord name (.pt p))) (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) :
    pic.plan.center? name = some (.exact ⟨p, 0⟩) := by
  have h1 : (pic.planUpTo (n + 1)).names.find? (keyOf name) = some (.coord (.exact ⟨p, 0⟩)) := by
    rw [planUpTo_succ pic n he]
    simp only [coord, Elem.resolveInto, St.addLeaf]
    exact St.name_find?_self _ _ _ _ _ rfl hv (by rw [St.report_names, St.note_names]; exact hn)
  simp only [ResolvedOf.center?, ResolvedOf.entry?, plan_names_mono pic (n + 1) h1]

/-- A node whose center is placed at a coordinate, outside every scope, has its center at the
location of the coordinate: the element number `n` of the picture is the node, no earlier element
has its name, and the coordinate resolves to the exact position `q` after the elements before
it, in the context in which resolution reads it (`Picture.ctxAt`: the meeting points that are
kept by then are those of `Picture.planUpTo_meets`). For a closed picture the hypothesis `hq` is
proved by evaluation, also for a node placed at an intersection of two named paths. -/
theorem center?_node (pic : Picture K) (n : Nat) (name : String) (pos : Coord K) (text : String)
    (style : StyleDelta) (labels : List Label) (parts : List (String × StyleDelta))
    (he : pic.elems[n]? = some (.leaf (.node name pos text .center style labels parts)))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K}
    (hq : pos.eval (pic.planUpTo n).names (pic.ctxAt n [pos]) = .exact q) :
    pic.plan.center? name = some (.exact q) := by
  have h1 : ∃ box shape, (pic.planUpTo (n + 1)).names.find? (keyOf name) =
      some (.node (.exact q) box shape text) := by
    rw [planUpTo_succ pic n he]
    simp only [Picture.ctxAt] at hq
    simp only [Elem.resolveInto, St.addLeaf, St.cacheMeets_names, Leaf.meetCoords, hq,
      anchorOffset?, Page.sub_zero]
    exact ⟨_, _, St.name_find?_self _ _ _ _ _ rfl hv (by exact hn)⟩
  obtain ⟨box, shape, h1⟩ := h1
  simp only [ResolvedOf.center?, ResolvedOf.entry?, plan_names_mono pic (n + 1) h1]

/-- A node placed at a world point, outside every scope, is there, for every measure. -/
theorem center?_node_pt (pic : Picture K) (n : Nat) (name : String) (p : K × K) (text : String)
    (style : StyleDelta) (labels : List Label) (parts : List (String × StyleDelta))
    (he : pic.elems[n]? = some (.leaf (.node name (.pt p) text .center style labels parts)))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) (m : Measure) :
    (pic.resolve m).center? name = some (.exact { world := p }) :=
  center?_of_plan (center?_node pic n name _ text style labels parts he hv hn
    (Coord.eval_pt _ _ rfl p)) m

/-- A node whose center is placed at the center of the node `of` moved by the vector `v`, outside
every scope, has its center there, with the offset on the page of `of`: whatever its style, its
labels and its parts. `rightOf`, `leftOf`, `aboveOf` and `belowOf` place a node so. -/
theorem center?_moved (pic : Picture K) (n : Nat) (name of text : String) (v : K × K)
    (style : StyleDelta) (labels : List Label) (parts : List (String × StyleDelta))
    (he : pic.elems[n]? =
      some (.leaf (.node name (.shift (.anchor of) v) text .center style labels parts)))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String}
    (ho : (pic.planUpTo n).names.find? (keyOf of) = some (.node (.exact q) box shape t)) :
    pic.plan.center? name = some (.exact { q with world := vadd q.world v }) :=
  center?_node pic n name _ text style labels parts he hv hn
    (Coord.eval_shift _ _ rfl _ _ (Coord.eval_anchor_center _ _ rfl rfl rfl of ho))

/-- A node placed `d` world units to the right of the node `of`, outside every scope, has its
center at the center of `of` moved by `(d, 0)`, with the same offset on the page. -/
theorem center?_rightOf (pic : Picture K) (n : Nat) (name of text : String) (d : K)
    (he : pic.elems[n]? = some (node name text |>.rightOf of d))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String}
    (ho : (pic.planUpTo n).names.find? (keyOf of) = some (.node (.exact q) box shape t)) :
    pic.plan.center? name =
      some (.exact { q with world := vadd q.world (d, Scalar.ofRat 0) }) :=
  center?_moved pic n name of text _ {} [] [] he hv hn ho

/-- A node placed `d` world units to the left of the node `of`: its center is the center of `of`
moved by `(-d, 0)`. -/
theorem center?_leftOf (pic : Picture K) (n : Nat) (name of text : String) (d : K)
    (he : pic.elems[n]? = some (node name text |>.leftOf of d))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String}
    (ho : (pic.planUpTo n).names.find? (keyOf of) = some (.node (.exact q) box shape t)) :
    pic.plan.center? name =
      some (.exact { q with world := vadd q.world (-d, Scalar.ofRat 0) }) :=
  center?_moved pic n name of text _ {} [] [] he hv hn ho

/-- A node placed `d` world units above the node `of`: its center is the center of `of` moved by
`(0, d)`. -/
theorem center?_aboveOf (pic : Picture K) (n : Nat) (name of text : String) (d : K)
    (he : pic.elems[n]? = some (node name text |>.aboveOf of d))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String}
    (ho : (pic.planUpTo n).names.find? (keyOf of) = some (.node (.exact q) box shape t)) :
    pic.plan.center? name =
      some (.exact { q with world := vadd q.world (Scalar.ofRat 0, d) }) :=
  center?_moved pic n name of text _ {} [] [] he hv hn ho

/-- A node placed `d` world units below the node `of`: its center is the center of `of` moved by
`(0, -d)`. -/
theorem center?_belowOf (pic : Picture K) (n : Nat) (name of text : String) (d : K)
    (he : pic.elems[n]? = some (node name text |>.belowOf of d))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String}
    (ho : (pic.planUpTo n).names.find? (keyOf of) = some (.node (.exact q) box shape t)) :
    pic.plan.center? name =
      some (.exact { q with world := vadd q.world (Scalar.ofRat 0, -d) }) :=
  center?_moved pic n name of text _ {} [] [] he hv hn ho

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

section Change

variable {K : Type}

/-! ### Finding and changing one element -/

mutual

/-- Changing by the identity changes no element. -/
theorem Elem.modifyAt_id (id : String) (w : Where) (i : Nat) :
    ∀ e : Elem K, Elem.modifyAt id (fun x => x) w i e = e
  | .leaf l => by simp only [Elem.modifyAt, ite_self]
  | .scope s body => by
    simp only [Elem.modifyAt]
    split
    · rfl
    · split
      · rfl
      · rw [Elem.modifyListAt_id]; rfl

/-- Changing by the identity changes no element of a list. -/
theorem Elem.modifyListAt_id (id : String) (w : Where) (i : Nat) :
    ∀ (es acc : List (Elem K)),
      Elem.modifyListAt id (fun x => x) w i es acc = acc.reverse ++ es
  | [], acc => by simp only [Elem.modifyListAt, List.append_nil]
  | e :: es, acc => by
    simp only [Elem.modifyListAt]
    rw [Elem.modifyListAt_id id w (i + 1) es, Elem.modifyAt_id id w i e]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

end

/-- The elements changed after `acc` are `acc` in order, then the elements changed. -/
theorem Elem.modifyListAt_acc (id : String) (f : Elem K → Elem K) (w : Where) :
    ∀ (es acc : List (Elem K)) (i : Nat),
      Elem.modifyListAt id f w i es acc = acc.reverse ++ Elem.modifyListAt id f w i es []
  | [], acc, _ => by simp only [Elem.modifyListAt, List.reverse_nil, List.append_nil]
  | e :: es, acc, i => by
    simp only [Elem.modifyListAt]
    rw [Elem.modifyListAt_acc id f w es (_ :: acc), Elem.modifyListAt_acc id f w es [_]]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]

/-- The search of an element looks at the id of the element first. -/
theorem Elem.findAt_of_id (id : String) (w : Where) (i : Nat) (e : Elem K)
    (h : w.idOf e.name i = id) : Elem.findAt id w i e = some e := by
  cases e with
  | leaf l => simp only [Elem.findAt]; exact ite_eq_left h
  | scope s body => simp only [Elem.findAt]; exact ite_eq_left h

mutual

/-- After a change that keeps names, the element found in an element is the changed element. -/
theorem Elem.findAt_modifyAt (id : String) (f : Elem K → Elem K)
    (hf : ∀ e, (f e).name = e.name) (w : Where) (i : Nat) :
    ∀ e : Elem K, Elem.findAt id w i (Elem.modifyAt id f w i e) = (Elem.findAt id w i e).map f
  | .leaf l => by
    simp only [Elem.modifyAt, Elem.findAt]
    split
    · next h =>
      rw [Elem.findAt_of_id id w i _ (by rw [hf]; exact h)]
      rfl
    · next h => simp only [Elem.findAt, ite_eq_right h, Option.map_none]
  | .scope s body => by
    simp only [Elem.modifyAt, Elem.findAt]
    split
    · next h =>
      rw [Elem.findAt_of_id id w i _ (by rw [hf]; exact h)]
      rfl
    · next h =>
      split
      · next hd => simp only [Elem.findAt, ite_eq_right h, hd, Option.map_none]
      · next n hd =>
        simp only [Elem.findAt, ite_eq_right h, hd]
        exact Elem.findListAt_modifyListAt id f hf _ 0 body

/-- After a change that keeps names, the element found in a list is the changed element. -/
theorem Elem.findListAt_modifyListAt (id : String) (f : Elem K → Elem K)
    (hf : ∀ e, (f e).name = e.name) (w : Where) (i : Nat) :
    ∀ es : List (Elem K), Elem.findListAt id w i (Elem.modifyListAt id f w i es []) =
      (Elem.findListAt id w i es).map f
  | [] => rfl
  | e :: es => by
    simp only [Elem.modifyListAt]
    rw [Elem.modifyListAt_acc]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Elem.findListAt]
    rw [Elem.findAt_modifyAt id f hf w i e, Elem.findListAt_modifyListAt id f hf w (i + 1) es]
    cases Elem.findAt id w i e <;> rfl

end

/-! ### Ids that do not move -/

/-- A change of style does not change the name of a leaf. -/
theorem Elem.mapStyle.go_name (f : StyleDelta → StyleDelta) :
    ∀ l : Leaf K, (Elem.mapStyle.go f l).name = l.name
  | .path .. | .node .. | .fit .. | .annot .. | .coord .. | .raster .. => rfl
  | .misused _ l => Elem.mapStyle.go_name f l

/-- A change of style does not change the ids of the marks of a leaf. -/
theorem Elem.mapStyle.go_idsRev (f : StyleDelta → StyleDelta) (id : String) :
    ∀ (l : Leaf K) (acc : List String), (Elem.mapStyle.go f l).idsRev id acc = l.idsRev id acc
  | .path .., _ | .node .., _ | .fit .., _ | .annot .., _ | .coord .., _ | .raster .., _ => rfl
  | .misused _ l, acc => Elem.mapStyle.go_idsRev f id l acc

/-- A modifier of an element that keeps names keeps the name of what it is applied to, through
the wrappers. -/
theorem Elem.onElement_name (f : Elem K → Elem K) (hf : ∀ e, (f e).name = e.name) (e : Elem K) :
    (e.onElement f).name = e.name := by
  cases e with
  | leaf l => simp only [Elem.onElement]; exact hf _
  | scope s body =>
    simp only [Elem.onElement]
    split
    · rfl
    · exact hf _

mutual

/-- A modifier of an element that keeps the ids of what it is applied to keeps them through the
wrappers. -/
theorem Elem.idsRev_onElement (f : Elem K → Elem K)
    (hf : ∀ w i e acc, Elem.idsRev w i (f e) acc = Elem.idsRev w i e acc) (w : Where) (i : Nat) :
    ∀ (e : Elem K) (acc : List String),
      Elem.idsRev w i (e.onElement f) acc = Elem.idsRev w i e acc
  | .leaf l, acc => by simp only [Elem.onElement]; exact hf w i _ acc
  | .scope s body, acc => by
    simp only [Elem.onElement]
    split
    · simp only [Elem.idsRev]
      split
      · rfl
      · exact Elem.idsListRev_onFirst f hf _ 0 body acc
    · exact hf w i _ acc

/-- The same for the first element of a list. -/
theorem Elem.idsListRev_onFirst (f : Elem K → Elem K)
    (hf : ∀ w i e acc, Elem.idsRev w i (f e) acc = Elem.idsRev w i e acc) (w : Where) (i : Nat) :
    ∀ (es : List (Elem K)) (acc : List String),
      Elem.idsListRev w i (Elem.onFirst f es) acc = Elem.idsListRev w i es acc
  | [], _ => rfl
  | e :: es, acc => by
    simp only [Elem.onFirst, Elem.idsListRev]
    rw [Elem.idsRev_onElement f hf w i e acc]

end

/-- A change of style does not change the name of an element. -/
theorem Elem.mapStyle_name (f : StyleDelta → StyleDelta) (e : Elem K) :
    (e.mapStyle f).name = e.name := by
  apply Elem.onElement_name
  intro e
  cases e with
  | leaf l => exact Elem.mapStyle.go_name f l
  | scope s body => rfl

/-- A change of style does not change the ids of the marks of an element. -/
theorem Elem.idsRev_mapStyle (f : StyleDelta → StyleDelta) (w : Where) (i : Nat) (e : Elem K)
    (acc : List String) : Elem.idsRev w i (e.mapStyle f) acc = Elem.idsRev w i e acc := by
  apply Elem.idsRev_onElement
  intro w i e acc
  cases e with
  | leaf l =>
    simp only [Elem.idsRev, Elem.mapStyle.go_name]
    exact Elem.mapStyle.go_idsRev f _ l acc
  | scope s body => simp only [Elem.idsRev]

/-- The empty text is not a name. -/
theorem validSegment_empty : validSegment "" = false := by decide +kernel

/-- The id of a named element is its name under the id of the nearest named scope: it does not
depend on the number of the element or on the scopes without a name around it. -/
theorem Where.idOf_named (w : Where) (name : String) (i : Nat) (hv : validSegment name = true) :
    w.idOf name i = joinId w.id name := by
  simp only [Where.idOf, hv, ite_true]

/-- Inside a scope without a name, the nearest named scope is the one outside it. -/
theorem Where.enter_id_of_unnamed (w : Where) (name : String) (i : Nat)
    (hs : validSegment name = false) : (w.enter name i).id = w.id := by
  simp [Where.enter, hs]

/-- A named element keeps its id when it is put in any scope without a name: its id is its name
under the names of the named scopes around it. -/
theorem Elem.idsRev_scope_singleton (w : Where) (i : Nat) (s : Scope K) (l : Leaf K)
    (acc : List String) (hs : validSegment s.name = false) (hv : validSegment l.name = true)
    (hd : w.depth ≠ 0) :
    Elem.idsRev w i (.scope s [.leaf l]) acc = Elem.idsRev w i (.leaf l) acc := by
  cases hw : w.depth with
  | zero => exact absurd hw hd
  | succ d =>
    simp only [Elem.idsRev, hw, Elem.idsListRev, Where.idOf_named _ _ _ hv,
      Where.enter_id_of_unnamed _ _ _ hs]

end Change

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type}

/-- Changing an element by the identity changes nothing. -/
theorem modify_id (pic : Picture K) (id : String) : pic.modify id (fun e => e) = pic := by
  simp only [Picture.modify, Elem.modifyListAt_id, List.reverse_nil, List.nil_append]

/-- After a change that keeps names, the element found is the changed element. -/
theorem find?_modify (pic : Picture K) (id : String) (f : Elem K → Elem K)
    (hf : ∀ e, (f e).name = e.name) : (pic.modify id f).find? id = (pic.find? id).map f :=
  Elem.findListAt_modifyListAt id f hf {} 0 pic.elems

/-- A picture with one element, changed in its style, has the ids that it had. -/
theorem ids_mapStyle_singleton (e : Elem K) (f : StyleDelta → StyleDelta) (pic : Picture K)
    (h : pic.elems = [e]) :
    ({ pic with elems := [e.mapStyle f] } : Picture K).ids = pic.ids := by
  simp only [Picture.ids, h, Elem.idsListRev, Elem.idsRev_mapStyle]

end PILean.Picture

namespace PILean.Picture

open Vec Geo Impl

section Read

variable {K : Type} [Scalar K]

/-- The point between two exact positions: between the world points, and between the offsets on
the page. -/
theorem Coord.eval_between (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none)
    (a b : Coord K) (t : Rat) {p q : SPos K} (ha : a.eval tbl ctx = .exact p)
    (hb : b.eval tbl ctx = .exact q) :
    (Coord.between a b t).eval tbl ctx =
      .exact ⟨vlerp p.world q.world t, Page.smul (1 - t) p.page + Page.smul t q.page⟩ := by
  simp only [Coord.eval, h] at ha hb ⊢
  simp only [Coord.run, Ctx.lift2, ha, hb]

/-- The corner of two exact positions: the abscissa of the first and the ordinate of the second,
in the world and on the page. -/
theorem Coord.eval_corner (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none)
    (a b : Coord K) {p q : SPos K} (ha : a.eval tbl ctx = .exact p)
    (hb : b.eval tbl ctx = .exact q) :
    (Coord.corner a b).eval tbl ctx =
      .exact ⟨(p.world.1, q.world.2), ⟨p.page.x, q.page.y⟩⟩ := by
  simp only [Coord.eval, h] at ha hb ⊢
  simp only [Coord.run, Ctx.lift2, ha, hb]

/-- An anchor of a node that its box gives, as a coordinate outside every named scope: the center
of the node moved on the page by the offset of the anchor. -/
theorem Coord.eval_anchor (tbl : Trie (PEntry K)) (ctx : Ctx K) (h : ctx.why = none)
    (hs : ctx.scopes = []) (hf : ctx.moved = .fixed) (n : String) (a : Anchor) {q : SPos K}
    {box : BoxRef}
    {shape : NodeShape} {t : String} {off : Page}
    (ho : tbl.find? (keyOf n) = some (.node (.exact q) box shape t))
    (hoff : anchorOffset? ctx.shapes box.index shape a = some off) :
    (Coord.anchor n a).eval tbl ctx = .exact { q with page := q.page + off } := by
  simp only [Coord.eval, h, Coord.run, Ctx.lookup, hs, lookupIn, ho, Option.map_some, hoff,
    Ctx.namedEval, Ctx.named, hf]

omit [Scalar K] in
/-- An element with a name that is free in its scope gets the name under the key of its scope. -/
theorem St.name_find?_key (st : St K) (ctx : Ctx K) (name id : String) (e : PEntry K) {k : Key}
    (hk : nameKey? name = some k)
    (hn : st.names.find? (Key.join ((ctx.scopes.head?.map (·.2)).getD []) k) = none) :
    (st.name ctx name id e).names.find? (Key.join ((ctx.scopes.head?.map (·.2)).getD []) k) =
      some e := by
  unfold St.name
  simp only [hk, hn, Trie.find?_insert_self]

/-- A node in any scope, named or not, transformed or not: when its coordinate resolves in the
context of the scope to the exact position `q` (the transformation of the scope applied), the
names have the node at `q` under the key of its scope. -/
theorem St.addLeaf_node_find? (ctx : Ctx K) (id name : String) (pos : Coord K) (text : String)
    (style : StyleDelta) (labels : List Label) (parts : List (String × StyleDelta)) (st : St K)
    {k : Key} (hk : nameKey? name = some k)
    (hn : st.names.find? (Key.join ((ctx.scopes.head?.map (·.2)).getD []) k) = none)
    {q : SPos K} (hq : pos.eval st.names ctx = .exact q) :
    ∃ box shape, (st.addLeaf ctx id (.node name pos text .center style labels parts)).names.find?
        (Key.join ((ctx.scopes.head?.map (·.2)).getD []) k) =
      some (.node (.exact q) box shape text) := by
  simp only [St.addLeaf, hq, anchorOffset?, Page.sub_zero]
  exact ⟨_, _, St.name_find?_key _ _ _ _ _ hk hn⟩

end Read

end PILean.Picture

namespace PILean.Picture

open PILean.Picture

open Vec Geo Impl

variable {K : Type} [Scalar K]

omit [Scalar K] in
/-- The anchor of a node that the plan reads back is its center moved on the page by the offset of
the anchor. -/
theorem Plan.anchor?_node (r : Plan K) (id : String) (a : Anchor) {p : SPos K} {box : BoxRef}
    {shape : NodeShape} {t : String} {off : Page}
    (h : r.names.find? (keyOf id) = some (.node (.exact p) box shape t))
    (hoff : anchorOffset? r.shapes box.index shape a = some off) :
    r.anchor? id a = some { p with page := p.page + off } := by
  simp only [Plan.anchor?, ResolvedOf.entry?, h, hoff, Option.map_some]

/-- A named path, outside every scope, is read back as its resolved path: the element number `n`
of the picture is the path, and no earlier element has its name. -/
theorem pathOf?_path (pic : Picture K) (n : Nat) (name : String) (p : Path (Coord K))
    (style : StyleDelta) (labels : List Label)
    (he : pic.elems[n]? = some (.leaf (.path name p style labels)))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) :
    pic.plan.pathOf? name = some (resolvePath (pic.planUpTo n).names
      (pic.rootCtx.withMeets (pic.planUpTo n).meets) p) := by
  have h1 : (pic.planUpTo (n + 1)).names.find? (keyOf name) =
      some (.path (resolvePath (pic.planUpTo n).names
        (pic.rootCtx.withMeets (pic.planUpTo n).meets) p)) := by
    rw [planUpTo_succ pic n he]
    simp only [Elem.resolveInto, St.addLeaf]
    exact St.name_find?_self _ _ _ _ _ rfl hv hn
  simp only [ResolvedOf.pathOf?, ResolvedOf.entry?, plan_names_mono pic (n + 1) h1]

/-- The text of a named node, outside every scope, is read back as written, for every measure. -/
theorem textOf?_node (pic : Picture K) (n : Nat) (name : String) (pos : Coord K) (text : String)
    (a : Anchor) (style : StyleDelta) (labels : List Label) (parts : List (String × StyleDelta))
    (he : pic.elems[n]? = some (.leaf (.node name pos text a style labels parts)))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) (m : Measure) :
    (pic.resolve m).textOf? name = some text := by
  have h1 : ∃ c box shape, (pic.planUpTo (n + 1)).names.find? (keyOf name) =
      some (.node c box shape text) := by
    rw [planUpTo_succ pic n he]
    simp only [Elem.resolveInto, St.addLeaf]
    exact ⟨_, _, _, St.name_find?_self _ _ _ _ _ rfl hv hn⟩
  obtain ⟨c, box, shape, h1⟩ := h1
  rw [textOf?_resolve]
  simp only [ResolvedOf.textOf?, ResolvedOf.entry?, plan_names_mono pic (n + 1) h1]

/-- A node whose anchor `a` is placed at a coordinate (`pos c a`), outside every scope, has its
center at the location of the coordinate moved back on the page by the offset of the anchor in
its own box: the coordinate resolves to the exact position `q` after the elements before the
node, and the box of the node gives the anchor. -/
theorem center?_node_anchor (pic : Picture K) (n : Nat) (name : String) (pos : Coord K)
    (text : String) (a : Anchor) (style : StyleDelta) (labels : List Label)
    (parts : List (String × StyleDelta))
    (he : pic.elems[n]? = some (.leaf (.node name pos text a style labels parts)))
    (hv : validSegment name = true)
    (hn : (pic.planUpTo n).names.find? (keyOf name) = none) {q : SPos K} {off : Page}
    (hq : pos.eval (pic.planUpTo n).names (pic.ctxAt n [pos]) = .exact q)
    (hoff : anchorOffset? pic.shapes (pic.planUpTo n).nboxes
      ((pic.rootCtx.styleOf style ["every node"]).shape.getD .plain) a = some off) :
    pic.plan.center? name = some (.exact { q with page := q.page - off }) := by
  have h1 : ∃ box shape, (pic.planUpTo (n + 1)).names.find? (keyOf name) =
      some (.node (.exact { q with page := q.page - off }) box shape text) := by
    rw [planUpTo_succ pic n he]
    have hoff' : anchorOffset? pic.rootCtx.shapes (pic.planUpTo n).nboxes
        ((pic.rootCtx.styleOf style ["every node"]).shape.getD .plain) a = some off := hoff
    simp only [Picture.ctxAt] at hq
    simp only [Elem.resolveInto, St.addLeaf, St.cacheMeets_names, St.cacheMeets_nboxes,
      Ctx.withMeets_styleOf, Ctx.withMeets_shapes, Leaf.meetCoords, hq, hoff']
    exact ⟨_, _, St.name_find?_self _ _ _ _ _ rfl hv (by exact hn)⟩
  obtain ⟨box, shape, h1⟩ := h1
  simp only [ResolvedOf.center?, ResolvedOf.entry?, plan_names_mono pic (n + 1) h1]

end PILean.Picture
