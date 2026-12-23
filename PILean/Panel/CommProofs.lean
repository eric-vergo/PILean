/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Panel.CommDiagram

/-!
# What the panel of a commutative diagram draws

Two read-backs take a panel apart by the names and the coordinates of its elements, without the
diagram: `Panel.drawnObjects` lists the nodes with a name of an object, and `Panel.drawnArrows` the
arrows, each with the object that its first line starts at and the object that its last line ends
at. The theorems say that for a panel of a `CommDiagram` they give back the data, for every diagram
and for all options.

They are about the elements of the panel. That the core draws an element where its coordinates say
is the subject of `PILean.Picture.Resolve` and `PILean.Picture.Place`; that no two names collide,
and that each arrow ends at an object that exists, is `Picture.problems`, which is computed for a
picture.

## Main results

* `CommDiagram.drawnObjects_panelWith`: the named nodes are the objects at their positions, in
  order.
* `CommDiagram.drawnArrows_panelWith`: the edges are the arrows, in order, but for those that the
  options do not draw.
* `Impl.Wire.start_object`, `Impl.Wire.finish_object`: every shaft of an arrow starts at the
  source and ends at the target.
* `cdObject_injective`, `cdArrow_injective`: different objects and arrows have different names.
* `CommDiagram.panelWith_lo_le`, `CommDiagram.le_panelWith_hi`: the box of the panel has the
  position of each object in it.
-/

namespace PILean.Diagram

open Picture (Elem Coord Seg)

/-! ### Names -/

/-- True for the name of an object: it starts with `v`. -/
def Impl.isObject (s : String) : Bool := s.toList.head? == some 'v'

/-- True for the name of an arrow or of a piece of one: it starts with `a`, and has no `t`, as the
names of tips and tails have. -/
def Impl.isArrow (s : String) : Bool := s.toList.head? == some 'a' && !s.toList.contains 't'

/-- The part of a name before the first hyphen. -/
def Impl.baseName (s : String) : String := String.ofList (s.toList.takeWhile (· != '-'))

private theorem Impl.toList_toString (n : Nat) : (toString n).toList = Nat.toDigits 10 n := by
  change (Nat.repr n).toList = _
  simp

private theorem Impl.digit_ne {n : Nat} {c d : Char} (h : c ∈ (toString n).toList)
    (hd : d.isDigit = false) : c ≠ d := by
  rintro rfl
  rw [toList_toString] at h
  have := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) h
  simp [hd] at this

@[simp] private theorem cdObject_toList (i : Nat) :
    (cdObject i).toList = 'v' :: (toString i).toList := by
  simp [cdObject, String.toList_append, show toString "v" = "v" from rfl]

@[simp] private theorem cdArrow_toList (k : Nat) :
    (cdArrow k).toList = 'a' :: (toString k).toList := by
  simp [cdArrow, String.toList_append, show toString "a" = "a" from rfl]

/-- Different objects have different names. -/
theorem cdObject_injective {i j : Nat} (h : cdObject i = cdObject j) : i = j := by
  have := congrArg String.toList h
  simp only [cdObject_toList, List.cons.injEq, true_and, Impl.toList_toString] at this
  have := congrArg (Nat.ofDigitChars 10 · 0) this
  simpa using this

/-- Different arrows have different names. -/
theorem cdArrow_injective {i j : Nat} (h : cdArrow i = cdArrow j) : i = j := by
  have := congrArg String.toList h
  simp only [cdArrow_toList, List.cons.injEq, true_and, Impl.toList_toString] at this
  have := congrArg (Nat.ofDigitChars 10 · 0) this
  simpa using this

namespace Impl

private theorem isObject_cdObject (i : Nat) : isObject (cdObject i) = true := by simp [isObject]

private theorem numbered_toList (s : String) (j : Nat) :
    (numbered s j).toList = s.toList ++ if j = 0 then [] else '-' :: (toString j).toList := by
  unfold numbered
  split
  · simp
  · simp [String.toList_append, show toString s = s from rfl, show toString "-" = "-" from rfl]

private theorem head?_numbered {s : String} (h : s.toList ≠ []) (j : Nat) :
    (numbered s j).toList.head? = s.toList.head? := by
  rw [numbered_toList]
  cases hs : s.toList <;> simp_all

private theorem head?_append {s : String} (h : s.toList ≠ []) (t : String) :
    (s ++ t).toList.head? = s.toList.head? := by
  rw [String.toList_append]
  cases hs : s.toList <;> simp_all

private theorem not_contains_digits (n : Nat) : 't' ∉ (toString n).toList :=
  fun h => digit_ne h (by decide) rfl

private theorem isArrow_numbered (k j : Nat) : isArrow (numbered (cdArrow k) j) = true := by
  have h1 := not_contains_digits k
  have h2 := not_contains_digits j
  unfold isArrow
  rw [head?_numbered (by simp), numbered_toList]
  by_cases hj : j = 0 <;> simp [hj] <;> simp_all

private theorem baseName_numbered (k j : Nat) : baseName (numbered (cdArrow k) j) = cdArrow k := by
  have h : ∀ c ∈ (cdArrow k).toList, (c != '-') = true := by
    intro c hc
    rw [cdArrow_toList] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · simpa using digit_ne hc (d := '-') (by decide)
  unfold baseName
  rw [numbered_toList, List.takeWhile_append_of_pos h]
  by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false, List.takeWhile_nil, List.append_nil,
    String.ofList_toList]
  simp only [List.takeWhile, bne_self_eq_false, List.append_nil, String.ofList_toList]

/-- A name of an arrow with a hyphen and an ending is not that of an object. -/
theorem isObject_label (k j : Nat) (t : String) :
    isObject (numbered (cdArrow k ++ t) j) = false := by
  unfold isObject
  rw [head?_numbered (by simp [String.toList_append]), head?_append (by simp)]
  simp

/-- The names of tips and tails are not those of pieces. -/
theorem isArrow_append (k j : Nat) {t : String} (h : 't' ∈ t.toList) :
    isArrow (numbered (cdArrow k ++ t) j) = false := by
  simp [isArrow, numbered_toList, String.toList_append, h]

/-- A name that starts with another letter is not that of an arrow. -/
theorem isArrow_of_head {s : String} (h : s.toList.head? ≠ some 'a') : isArrow s = false := by
  simp [isArrow, h]

end Impl

/-! ### Read-backs -/

/-- The object that a coordinate is at, when it is the border or an anchor of one, or moved from
there on the page. -/
def _root_.PILean.Picture.Coord.objectAt? : Coord Rat → Option String
  | .border n _ => if Impl.isObject n then some n else none
  | .anchor n _ => if Impl.isObject n then some n else none
  | .nudge c _ => c.objectAt?
  | _ => none

/-- The name, the place and the text of a node that is an object. -/
def _root_.PILean.Picture.Elem.object? : Elem Rat → Option (String × Coord Rat × String)
  | .leaf (.node n c t ..) => if Impl.isObject n then some (n, c, t) else none
  | _ => none

/-- The arrow that a path is of, and the object that its first line starts at. -/
def _root_.PILean.Picture.Elem.arrowStart? : Elem Rat → Option (String × String)
  | .leaf (.path n (.segs (.move c :: _)) ..) =>
    if Impl.isArrow n then c.objectAt?.map (Impl.baseName n, ·) else none
  | _ => none

/-- The end of a line. -/
def Impl.segEnd : Seg (Coord Rat) → Option (Coord Rat)
  | .line c | .quad _ c | .cubic _ _ c | .bend c _ | .outIn c .. => some c
  | _ => none

/-- The arrow that a path is of, and the object that its last line ends at. -/
def _root_.PILean.Picture.Elem.arrowEnd? : Elem Rat → Option (String × String)
  | .leaf (.path n (.segs ss) ..) =>
    if Impl.isArrow n then
      ((ss.getLast?.bind Impl.segEnd).bind Coord.objectAt?).map (Impl.baseName n, ·)
    else none
  | _ => none

/-- The objects that a panel draws: their names, places and texts, in the order of the elements. -/
def _root_.PILean.Picture.Panel.drawnObjects (p : Picture.Panel Rat) :
    List (String × Coord Rat × String) := p.body.filterMap Elem.object?

/-- The objects that the arrows of a panel start at, with the names of the arrows. -/
def _root_.PILean.Picture.Panel.arrowStarts (p : Picture.Panel Rat) : List (String × String) :=
  p.body.filterMap Elem.arrowStart?

/-- The objects that the arrows of a panel end at, with the names of the arrows. -/
def _root_.PILean.Picture.Panel.arrowEnds (p : Picture.Panel Rat) : List (String × String) :=
  p.body.filterMap Elem.arrowEnd?

/-- The arrows that a panel draws, in order: the name of each, the object that it starts at, and the
name and the object of the end that is at the same place of the list. The two names are those of one
arrow in the panel of a diagram, as `CommDiagram.drawnArrows_panelWith` says. -/
def _root_.PILean.Picture.Panel.drawnArrows (p : Picture.Panel Rat) :
    List ((String × String) × String × String) := p.arrowStarts.zip p.arrowEnds

/-! ### One arrow -/

namespace Impl

@[simp] private theorem objectAt?_nudged (c : Coord Rat) (d : QPoint) :
    (nudged c d).objectAt? = c.objectAt? := by
  unfold nudged
  split <;> rfl

/-- The object of an end, by its name. -/
def objectOf (o : Option String) : Option String :=
  o.bind fun n => if isObject n then some n else none

namespace Wire

@[simp] private theorem objectAt?_endAt (o : Option String) (a : Option Picture.Anchor) (p : QPoint)
    (c : Coord Rat) : (endAt o a p c).objectAt? = objectOf o := by
  cases o <;> cases a <;> rfl

@[simp] private theorem objectAt?_place (w : Wire) (u : Rat) : (w.place u).objectAt? = none := by
  unfold place
  split <;> rfl

/-- A stop at an end of a piece is not at an object. -/
theorem objectAt?_pieceEnd_some (w : Wire) (s : Stop) (o a p i f r cut c b)
    (h : ∀ u n, s = .text u n → isObject n = false) :
    (w.pieceEnd (some s) o a p i f r cut c b).objectAt? = none := by
  cases s <;> simp [pieceEnd, Coord.objectAt?]
  exact h _ _ rfl

@[simp] private theorem objectAt?_pieceEnd_none (w : Wire) (o a p i f r cut c b) :
    (w.pieceEnd none o a p i f r cut c b).objectAt? = objectOf o := by
  simp [pieceEnd]

/-- Every shaft of the first piece of an arrow starts at the source. -/
theorem start_object (w : Wire) (pc : Piece) (rail : Rat) (cut : Rat × Rat) (h : pc.first = none) :
    (w.ends pc rail cut).1.1.objectAt? = objectOf w.source := by
  simp [ends, h]

/-- Every shaft of the last piece of an arrow ends at the target. -/
theorem finish_object (w : Wire) (pc : Piece) (rail : Rat) (cut : Rat × Rat) (h : pc.last = none) :
    (w.ends pc rail cut).2.1.objectAt? = objectOf w.target := by
  simp [ends, h]

@[simp] private theorem segEnd_segTo (mid : List (Coord Rat)) (c : Coord Rat) :
    segEnd (segTo mid c) = some c := by
  match mid with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

private theorem body_end (w : Wire) (pc : Piece) (rail : Rat) (c : Coord Rat) :
    (w.body pc rail c).getLast?.bind segEnd = some c := by
  unfold body
  dsimp only
  split
  · rfl
  · rfl
  · simp

private theorem loopBody_end (w : Wire) (n side size rail c) :
    segEnd (w.loopBody n side size rail c) = some c := rfl

/-- The first and the last shaft: there is one. -/
theorem rails_cases (s : CDShaft) :
    (∃ r rs, s.rails = r :: rs) ∧ ∃ rs r, s.rails = rs ++ [r] := by
  cases s
  · exact ⟨⟨_, _, rfl⟩, ⟨[], _, rfl⟩⟩
  · exact ⟨⟨_, _, rfl⟩, ⟨[_], _, rfl⟩⟩
  · exact ⟨⟨_, _, rfl⟩, ⟨[_, _], _, rfl⟩⟩

/-- A stop that is not at an object. -/
def _root_.PILean.Diagram.Impl.Stop.Free (s : Stop) : Prop :=
  ∀ u n, s = .text u n → isObject n = false

private theorem pieceElem_start (w : Wire) (l : Rat) (pc : Piece) (k j : Nat)
    (hn : w.name = cdArrow k)
    (hs : ∀ s, pc.first = some s → s.Free) :
    (w.pieceElem l pc j).arrowStart? =
      if pc.first = none then (objectOf w.source).map (cdArrow k, ·) else none := by
  obtain ⟨⟨r, rs, hr⟩, _⟩ := rails_cases w.style.shaft
  simp only [pieceElem, shaftElem, hr, List.flatMap_cons, List.cons_append, Elem.arrowStart?, hn,
    isArrow_numbered, baseName_numbered, ite_true]
  cases h : pc.first with
  | none => simp [start_object w pc r _ h]
  | some s =>
    have := objectAt?_pieceEnd_some w s
    simp [ends, h, this _ _ _ _ _ _ _ _ _ (hs s h)]

private theorem pieceElem_end (w : Wire) (l : Rat) (pc : Piece) (k j : Nat)
    (hn : w.name = cdArrow k)
    (hs : ∀ s, pc.last = some s → s.Free) :
    (w.pieceElem l pc j).arrowEnd? =
      if pc.last = none then (objectOf w.target).map (cdArrow k, ·) else none := by
  obtain ⟨_, ⟨rs, r, hr⟩⟩ := rails_cases w.style.shaft
  have hb : ∀ c d, (Seg.move d :: w.body pc r c).getLast?.bind segEnd = some c := by
    intro c d
    have := body_end w pc r c
    cases hw : w.body pc r c with
    | nil => simp [hw] at this
    | cons a as => rw [hw] at this; simpa [List.getLast?_cons_cons] using this
  have hl : ∀ (as bs : List (Seg (Coord Rat))) c, bs.getLast?.bind segEnd = some c →
      (as ++ bs).getLast?.bind segEnd = some c := by
    intro as bs c h
    cases hbs : bs.getLast? with
    | none => simp [hbs] at h
    | some b => simpa [List.getLast?_append, hbs] using h
  simp only [pieceElem, shaftElem, hr, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Elem.arrowEnd?, hn, isArrow_numbered, baseName_numbered, ite_true]
  rw [hl _ _ _ (hb _ _)]
  cases h : pc.last with
  | none => simp [finish_object w pc r _ h]
  | some s =>
    have := objectAt?_pieceEnd_some w s
    simp [ends, h, this _ _ _ _ _ _ _ _ _ (hs s h)]

/-- The first piece starts where the arrow does, and each other one at a stop. -/
theorem pieces_first (ss : List Stop) (first : Option Stop) (js : List Rat) :
    ∃ p ps, pieces first js ss = p :: ps ∧ p.first = first ∧
      ∀ q ∈ ps, ∃ s ∈ ss, q.first = some s := by
  induction ss generalizing first js with
  | nil => exact ⟨_, [], rfl, rfl, by simp⟩
  | cons s ss ih =>
    have go : ∀ f j, ∃ p ps, pieces f j ss = p :: ps ∧ p.first = f ∧
        ∀ q ∈ ps, ∃ t ∈ s :: ss, q.first = some t := by
      intro f j
      obtain ⟨p, ps, h, hp, hq⟩ := ih f j
      refine ⟨p, ps, h, hp, fun q hm => ?_⟩
      obtain ⟨t, ht, h'⟩ := hq q hm
      exact ⟨t, List.mem_cons_of_mem _ ht, h'⟩
    cases s with
    | joint u => exact go first (u :: js)
    | _ =>
      obtain ⟨p, ps, h, hp, hq⟩ := go (some _) []
      refine ⟨_, p :: ps, by rw [pieces, h] <;> simp, rfl, fun q hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨_, List.mem_cons_self .., hp⟩
      · exact hq q hm

/-- The last piece ends where the arrow does, and each other one at a stop. -/
theorem pieces_last (ss : List Stop) (first : Option Stop) (js : List Rat) :
    ∃ ps p, pieces first js ss = ps ++ [p] ∧ p.last = none ∧
      ∀ q ∈ ps, ∃ s ∈ ss, q.last = some s := by
  induction ss generalizing first js with
  | nil => exact ⟨[], _, rfl, rfl, by simp⟩
  | cons s ss ih =>
    have go : ∀ f j, ∃ ps p, pieces f j ss = ps ++ [p] ∧ p.last = none ∧
        ∀ q ∈ ps, ∃ t ∈ s :: ss, q.last = some t := by
      intro f j
      obtain ⟨p, ps, h, hp, hq⟩ := ih f j
      refine ⟨p, ps, h, hp, fun q hm => ?_⟩
      obtain ⟨t, ht, h'⟩ := hq q hm
      exact ⟨t, List.mem_cons_of_mem _ ht, h'⟩
    cases s with
    | joint u => exact go first (u :: js)
    | gap u b a =>
      obtain ⟨ps, p, h, hp, hq⟩ := go (some (.gap u b a)) []
      refine ⟨⟨first, js.reverse, some (.gap u b a)⟩ :: ps, p, by simp [pieces, h], hp,
        fun q hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact hq q hm
    | text u n =>
      obtain ⟨ps, p, h, hp, hq⟩ := go (some (.text u n)) []
      refine ⟨⟨first, js.reverse, some (.text u n)⟩ :: ps, p, by simp [pieces, h], hp,
        fun q hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact hq q hm

private theorem mem_insert {s t : Stop} {ss : List Stop} (h : t ∈ s.insert ss) :
    t = s ∨ t ∈ ss := by
  induction ss with
  | nil => simpa [Stop.insert] using h
  | cons a ss ih =>
    rw [Stop.insert] at h
    split at h
    · simpa using h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · rcases ih h with h | h <;> simp [h]

private theorem mem_sort {t : Stop} {ss : List Stop} (h : t ∈ Stop.sort ss) : t ∈ ss := by
  induction ss with
  | nil => simp [Stop.sort] at h
  | cons a ss ih =>
    rcases mem_insert (show t ∈ a.insert (Stop.sort ss) from h) with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

private theorem mem_push {s : Span} {acc : List Span} {t : Span} (h : t ∈ push s acc) :
    t = s ∨ t ∈ acc ∨ ∃ u b a, t.1 = .gap u b a := by
  induction acc with
  | nil => exact .inl (List.mem_singleton.1 h)
  | cons p acc ih =>
    have go : t ∈ push s acc → t = s ∨ t ∈ p :: acc ∨ ∃ u b a, t.1 = .gap u b a := fun h => by
      rcases ih h with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr h)
    unfold push at h
    split at h
    · exact (List.mem_cons.1 h).imp_right .inl
    · split at h
      · exact go h
      · exact .inr (.inl h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (.inr ⟨_, _, _, rfl⟩)
        · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inl h)
      · exact go h
      · exact (List.mem_cons.1 h).imp_right .inl

/-- The stops that there is room for are at no object, when all stops are at none. -/
theorem free_stops (w : Wire) (scale : Rat) (ss : List Stop)
    (h : ∀ s ∈ w.textStops ++ ss, s.Free) : ∀ s ∈ w.stops scale ss, s.Free := by
  have hf (acc xs : List Span) (ha : ∀ t ∈ acc, t.1.Free) (hx : ∀ t ∈ xs, t.1.Free) :
      ∀ t ∈ xs.foldl (fun acc s => push s acc) acc, t.1.Free := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons x xs ih =>
      refine ih _ (fun t ht => ?_) fun t ht => hx t (List.mem_cons_of_mem _ ht)
      rcases mem_push ht with rfl | ht | ⟨u, b, a, ht⟩
      · exact hx _ (List.mem_cons_self ..)
      · exact ha t ht
      · intro u n h
        cases ht.symm.trans h
  intro s hs
  unfold stops at hs
  split at hs
  · simp at hs
  · simp only [spans, List.mem_map, List.mem_reverse] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    refine hf _ _ (by simp) (fun t ht => ?_) t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ht).1
    have := h s (mem_sort hs)
    cases s <;> exact this

private theorem free_gaps (w v : Wire) (r : Rat) : ∀ s ∈ w.gaps v r, s.Free := by
  intro s hs u n h
  simp only [gaps, List.mem_map] at hs
  obtain ⟨_, _, rfl⟩ := hs
  cases h

private theorem free_joints (w v : Wire) : ∀ s ∈ w.joints v, s.Free := by
  intro s hs u n h
  unfold joints at hs
  split at hs
  · simp at hs
  · simp only [List.mem_map] at hs
    obtain ⟨_, _, rfl⟩ := hs
    cases h

private theorem free_textStops (w : Wire) (k : Nat) (hn : w.name = cdArrow k) :
    ∀ s ∈ w.textStops, s.Free := by
  intro s hs u n h
  simp only [textStops, List.mem_map] at hs
  obtain ⟨_, _, rfl⟩ := hs
  cases h
  rw [hn]
  exact isObject_label ..

private theorem textElems_none {β : Type} (w : Wire) (l : Rat) (f : Elem Rat → Option β)
    (h : ∀ n c t s d, f (.leaf (.node n c t s d)) = none) : (w.textElems l).filterMap f = [] := by
  simp [textElems, List.filterMap_eq_nil_iff, h]

private theorem stub_none {β : Type} (w : Wire) (n c d e b l) (f : Elem Rat → Option β)
    (h : ∀ j ss st, f (.leaf (.path (numbered n j) (.segs ss) st)) = none) :
    (w.stub n c d e b l).filterMap f = [] := by
  unfold stub
  dsimp only
  split
  · rfl
  · simp [h]

private theorem arrowStart?_of (n : String) (h : isArrow n = false) (ss st) :
    Elem.arrowStart? (.leaf (.path n (.segs ss) st)) = none := by
  unfold Elem.arrowStart?
  split <;> simp_all

private theorem arrowEnd?_of (n : String) (h : isArrow n = false) (ss st) :
    Elem.arrowEnd? (.leaf (.path n (.segs ss) st)) = none := by
  simp [Elem.arrowEnd?, h]

/-- The elements of an arrow have one start: that of the arrow, at its source. -/
theorem elems_start (w : Wire) (l c : Rat) (ss : List Stop) (k : Nat) (hn : w.name = cdArrow k)
    (hs : ∀ s ∈ ss, s.Free) :
    (w.elems l c ss).filterMap Elem.arrowStart? =
      if w.style.phantom then [] else ((objectOf w.source).map (cdArrow k, ·)).toList := by
  have h1 j := arrowStart?_of _ (isArrow_append k j (t := "-tail") (by decide))
  have h2 j := arrowStart?_of _ (isArrow_append k j (t := "-tip") (by decide))
  unfold elems
  split
  · simp [textElems_none w l Elem.arrowStart? fun _ _ _ _ _ => rfl]
  dsimp only
  split
  · next side size n _ hw =>
    obtain ⟨⟨r, rs, hr⟩, _⟩ := rails_cases w.style.shaft
    simp only [List.filterMap_append, hn, stub_none _ _ _ _ _ _ _ _ h1,
      stub_none _ _ _ _ _ _ _ _ h2, List.append_nil]
    have hb := baseName_numbered k 0
    have ha := isArrow_numbered k 0
    simp only [numbered, ite_true] at ha hb
    simp only [shaftElem, hr, List.flatMap_cons, List.cons_append, List.filterMap_cons,
      Elem.arrowStart?, ha, hb, ite_true, loopEnds, objectAt?_nudged, hw, objectOf, Option.bind,
      Coord.objectAt?, List.filterMap_nil]
    split <;> simp_all
  · obtain ⟨p, ps, hp, h0, hq⟩ := pieces_first (w.stops c ss) none []
    have hf : ∀ s ∈ w.stops c ss, s.Free := by
      refine free_stops w c ss fun s h => ?_
      rcases List.mem_append.1 h with h | h
      · exact free_textStops w k hn s h
      · exact hs s h
    rw [hp]
    simp only [List.filterMap_append, hn, stub_none _ _ _ _ _ _ _ _ h1,
      stub_none _ _ _ _ _ _ _ _ h2, textElems_none w l Elem.arrowStart? fun _ _ _ _ _ => rfl,
      List.append_nil, List.nil_append, List.zipIdx_cons, List.map_cons, List.filterMap_cons]
    rw [pieceElem_start w l p k 0 hn (by simp [h0])]
    have : (List.map (fun x => w.pieceElem l x.1 x.2) (ps.zipIdx (0 + 1))).filterMap
        Elem.arrowStart? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      obtain ⟨⟨q, j⟩, hm, rfl⟩ := List.mem_map.1 he
      obtain ⟨s, hs, h⟩ := hq q (List.fst_mem_of_mem_zipIdx hm)
      rw [pieceElem_start w l q k j hn (by rintro t ht; cases h.symm.trans ht; exact hf _ hs)]
      simp [h]
    rw [this, h0]
    cases objectOf w.source <;> simp

/-- The elements of an arrow have one end: that of the arrow, at its target. A loop ends at its
source. -/
theorem elems_end (w : Wire) (l c : Rat) (ss : List Stop) (k : Nat) (hn : w.name = cdArrow k)
    (hs : ∀ s ∈ ss, s.Free) (hl : w.style.path.isLoop = true → w.source = w.target) :
    (w.elems l c ss).filterMap Elem.arrowEnd? =
      if w.style.phantom then [] else ((objectOf w.target).map (cdArrow k, ·)).toList := by
  have h1 j := arrowEnd?_of _ (isArrow_append k j (t := "-tail") (by decide))
  have h2 j := arrowEnd?_of _ (isArrow_append k j (t := "-tip") (by decide))
  unfold elems
  split
  · simp [textElems_none w l Elem.arrowEnd? fun _ _ _ _ _ => rfl]
  dsimp only
  split
  · next side size n hpath hw =>
    obtain ⟨_, ⟨rs, r, hr⟩⟩ := rails_cases w.style.shaft
    simp only [List.filterMap_append, hn, stub_none _ _ _ _ _ _ _ _ h1,
      stub_none _ _ _ _ _ _ _ _ h2, List.append_nil]
    have hb := baseName_numbered k 0
    have ha := isArrow_numbered k 0
    simp only [numbered, ite_true] at ha hb
    rw [← hl (by simp [hpath, CDPath.isLoop]), hw]
    simp only [shaftElem, hr, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.filterMap_cons, Elem.arrowEnd?, ha, hb, ite_true, List.getLast?_append,
      List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or, Option.bind_some,
      loopBody_end, loopEnds, objectAt?_nudged, objectOf, Coord.objectAt?, List.filterMap_nil]
    split <;> simp_all
  · obtain ⟨ps, p, hp, h0, hq⟩ := pieces_last (w.stops c ss) none []
    have hf : ∀ s ∈ w.stops c ss, s.Free := by
      refine free_stops w c ss fun s h => ?_
      rcases List.mem_append.1 h with h | h
      · exact free_textStops w k hn s h
      · exact hs s h
    rw [hp]
    simp only [List.filterMap_append, hn, stub_none _ _ _ _ _ _ _ _ h1,
      stub_none _ _ _ _ _ _ _ _ h2, textElems_none w l Elem.arrowEnd? fun _ _ _ _ _ => rfl,
      List.append_nil, List.nil_append, List.zipIdx_append, List.map_append, List.zipIdx_cons,
      List.zipIdx_nil, List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
    rw [pieceElem_end w l p k _ hn (by simp [h0])]
    have : (List.map (fun x => w.pieceElem l x.1 x.2) ps.zipIdx).filterMap
        Elem.arrowEnd? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      obtain ⟨⟨q, j⟩, hm, rfl⟩ := List.mem_map.1 he
      obtain ⟨s, hs, h⟩ := hq q (List.fst_mem_of_mem_zipIdx hm)
      rw [pieceElem_end w l q k j hn (by rintro t ht; cases h.symm.trans ht; exact hf _ hs)]
      simp [h]
    rw [this, h0]
    cases objectOf w.target <;> simp

end Wire

end Impl

/-! ### The panel of a diagram -/

namespace CommDiagram

private theorem isLoop_fit (st : CDStyle) (a : CDArrow) (h : (st.fit a).path.isLoop = true) :
    a.src = a.tgt := by
  have ho : (CDStyle.ofArrow a).path.isLoop = (a.src == a.tgt) := by
    unfold CDStyle.ofArrow
    dsimp only
    by_cases h : a.src = a.tgt
    · simp [h, CDPath.isLoop]
    · by_cases h' : a.bend = 0 <;> simp [h, h', CDPath.isLoop]
  unfold CDStyle.fit at h
  dsimp only at h
  split at h
  · simpa [ho] using h
  · next hn =>
    simp only [not_or, ne_eq, Decidable.not_not] at hn
    simpa [hn.2] using h

private theorem styleOf_loop (D : CommDiagram) (o : CDOptions) {k : Nat} {a : CDArrow}
    (ha : D.arrows[k]? = some a) (h : (D.styleOf o k).path.isLoop = true) : a.src = a.tgt := by
  simp only [styleOf, ha] at h
  exact isLoop_fit _ a h

private theorem free_stops (o : CDOptions) (ws : List (Diagram.Impl.Wire × Nat))
    (w : Diagram.Impl.Wire)
    (i : Nat) : ∀ s ∈ Impl.stops o ws w i, Diagram.Impl.Stop.Free s := by
  intro s hs
  simp only [Impl.stops, List.mem_flatMap, List.mem_append] at hs
  obtain ⟨⟨v, j⟩, _, h | h⟩ := hs
  · split at h
    · exact Diagram.Impl.Wire.free_gaps _ _ _ s h
    · simp at h
  · split at h
    · exact Diagram.Impl.Wire.free_joints _ _ s h
    · simp at h

/-- The arrows that are drawn, with their numbers: those whose style is not a phantom. -/
def drawn (D : CommDiagram) (o : CDOptions := {}) : List (CDArrow × Nat) :=
  D.arrows.zipIdx.filter fun (_, k) => !(D.styleOf o k).phantom

/-- Reads one thing back from each arrow. -/
theorem arrowElems_filterMap {β : Type} (D : CommDiagram) (o : CDOptions)
    (f : Elem Rat → Option β) (g : CDArrow × Nat → β)
    (h : ∀ a k, D.arrows[k]? = some a → ∀ ss : List Diagram.Impl.Stop, (∀ s ∈ ss, s.Free) →
      ((Impl.wire D o k a).elems o.labelSize o.scale ss).filterMap f =
        if (D.styleOf o k).phantom then [] else [g (a, k)]) :
    (D.arrowElems o).filterMap f = (D.drawn o).map g := by
  unfold arrowElems drawn
  dsimp only
  generalize D.arrows.zipIdx.map (fun x => (Impl.wire D o x.2 x.1, x.2)) = ws
  have : ∀ l : List (CDArrow × Nat), (∀ x ∈ l, D.arrows[x.2]? = some x.1) →
      (l.flatMap fun x => (Impl.wire D o x.2 x.1).elems o.labelSize o.scale
        (Impl.stops o ws (Impl.wire D o x.2 x.1) x.2)).filterMap f =
      (l.filter fun x => !(D.styleOf o x.2).phantom).map g := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih fun y hy => hl y (List.mem_cons_of_mem _ hy),
        h _ _ (hl x (List.mem_cons_self ..)) _ (free_stops o ws _ _)]
      by_cases hp : (D.styleOf o x.2).phantom = true <;> simp [hp]
  exact this _ fun x hx => by simpa using List.mem_zipIdx_iff_getElem?.1 hx

/-- The 2-cells and the corner marks have neither the names of objects nor those of arrows. -/
theorem rest_filterMap {β : Type} (D : CommDiagram) (o : CDOptions) (f : Elem Rat → Option β)
    (hn : ∀ n c t s d, Diagram.Impl.isObject n = false → f (.leaf (.node n c t s d)) = none)
    (hp : ∀ n ss st ls, Diagram.Impl.isArrow n = false →
      f (.leaf (.path n (.segs ss) st ls)) = none)
    (ha : ∀ n a, f (.leaf (.annot n a)) = none) :
    (D.cellElems o ++ cornerElems o).filterMap f = [] := by
  have hc (k : Nat) (t : String) (j : Nat) :
      (Diagram.Impl.numbered (cdCell k ++ t) j).toList.head? = some 'c' := by
    have : (cdCell k).toList = "cell".toList ++ (toString k).toList := by
      simp [cdCell, String.toList_append, show toString "cell" = "cell" from rfl]
    rw [Diagram.Impl.numbered_toList, String.toList_append, this]
    rfl
  have hc' (k : Nat) (j : Nat) : (Diagram.Impl.numbered (cdCell k) j).toList.head? = some 'c' := by
    simpa using hc k "" j
  rw [List.filterMap_append, List.append_eq_nil_iff]
  constructor
  · rw [List.filterMap_eq_nil_iff]
    intro e he
    simp only [cellElems, List.mem_flatMap] at he
    obtain ⟨⟨c, k⟩, _, he⟩ := he
    have hw : (Impl.cellWire D o k c).name = cdCell k := rfl
    have hs' : (Impl.cellWire D o k c).source = none := rfl
    dsimp only at he
    revert he
    generalize Impl.cellWire D o k c = w at hw hs'
    unfold Diagram.Impl.Wire.elems
    have text (w : Diagram.Impl.Wire) (hw : w.name = cdCell k) :
        ∀ e ∈ w.textElems o.labelSize, f e = none := by
      intro e he
      simp only [Diagram.Impl.Wire.textElems, List.mem_map] at he
      obtain ⟨⟨l, j⟩, _, rfl⟩ := he
      exact hn _ _ _ _ _ (by rw [hw]; simp [Diagram.Impl.isObject, hc])
    have stub (w : Diagram.Impl.Wire) (hw : w.name = cdCell k) (t c d g b l) :
        ∀ e ∈ w.stub (w.name ++ t) c d g b l, f e = none := by
      intro e he
      unfold Diagram.Impl.Wire.stub at he
      dsimp only at he
      split at he
      · simp at he
      · obtain ⟨⟨⟨x, y⟩, j⟩, _, rfl⟩ := List.mem_map.1 he
        exact hp _ _ _ _ (Diagram.Impl.isArrow_of_head (by rw [hw, hc]; decide))
    split
    · exact text w hw e
    · dsimp only
      split
      · next h => cases hs'.symm.trans h
      · intro he
        simp only [List.mem_append, List.mem_map] at he
        rcases he with ((he | ⟨⟨p, j⟩, _, rfl⟩) | he) | he
        · exact text w hw e he
        · exact hp _ _ _ _ (Diagram.Impl.isArrow_of_head (by rw [hw, hc']; decide))
        · exact stub w hw _ _ _ _ _ _ e he
        · exact stub w hw _ _ _ _ _ _ e he
  · simp [cornerElems, List.filterMap_eq_nil_iff, ha]

private theorem objectElems_none {β : Type} (D : CommDiagram) (o : CDOptions)
    (f : Elem Rat → Option β)
    (h : ∀ n c t s d, f (.leaf (.node n c t s d)) = none) : (D.objectElems o).filterMap f = [] := by
  simp [objectElems, List.filterMap_eq_nil_iff, h]

/-- **The nodes with names of objects are the objects**, in order: each has the text of its object,
and is at `unit` times the position of it. -/
theorem drawnObjects_panelWith (D : CommDiagram) (o : CDOptions) :
    (D.panelWith o).drawnObjects = (List.range D.n).map fun i =>
      (cdObject i, .pt (qscale o.unit (D.pos.getD i (0, 0))), cdText (D.objectLabel i)) := by
  have h1 : (D.objectElems o).filterMap Elem.object? = (List.range D.n).map fun i =>
      (cdObject i, .pt (qscale o.unit (D.pos.getD i (0, 0))), cdText (D.objectLabel i)) := by
    unfold objectElems
    rw [List.filterMap_map, ← List.filterMap_eq_map]
    congr 1
    funext i
    simp [Elem.object?, Diagram.Impl.isObject_cdObject, place]
  have h2 : (D.arrowElems o).filterMap Elem.object? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he
    simp only [arrowElems, List.mem_flatMap] at he
    obtain ⟨⟨a, k⟩, _, he⟩ := he
    revert he
    have text (w : Diagram.Impl.Wire) (hw : w.name = cdArrow k) :
        ∀ e ∈ w.textElems o.labelSize, Elem.object? e = none := by
      intro e he
      simp only [Diagram.Impl.Wire.textElems, List.mem_map] at he
      obtain ⟨⟨l, j⟩, _, rfl⟩ := he
      simp [Elem.object?, hw, Diagram.Impl.isObject_label]
    have stub (w : Diagram.Impl.Wire) (n c d g b l) :
        ∀ e ∈ w.stub n c d g b l, Elem.object? e = none := by
      intro e he
      unfold Diagram.Impl.Wire.stub at he
      dsimp only at he
      split at he
      · simp at he
      · obtain ⟨⟨⟨x, y⟩, j⟩, _, rfl⟩ := List.mem_map.1 he
        rfl
    unfold Diagram.Impl.Wire.elems
    split
    · exact fun he => text _ (by rfl) e he
    · dsimp only
      split <;> intro he <;> simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
      · rcases he with (rfl | he) | he
        · rfl
        · exact stub _ _ _ _ _ _ _ e he
        · exact stub _ _ _ _ _ _ _ e he
      · rcases he with ((he | ⟨⟨p, j⟩, _, rfl⟩) | he) | he
        · exact text _ (by rfl) e he
        · rfl
        · exact stub _ _ _ _ _ _ _ e he
        · exact stub _ _ _ _ _ _ _ e he
  have h3 := rest_filterMap D o Elem.object? (fun n c t s d h => by simp [Elem.object?, h])
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
  rw [List.filterMap_append, List.append_eq_nil_iff] at h3
  simp [Picture.Panel.drawnObjects, panelWith, List.filterMap_append, h1, h2, h3]

/-- The arrows start at their sources, in order. -/
theorem arrowStarts_panelWith (D : CommDiagram) (o : CDOptions) :
    (D.panelWith o).arrowStarts = (D.drawn o).map fun (a, k) => (cdArrow k, cdObject a.src) := by
  have h1 := arrowElems_filterMap D o Elem.arrowStart?
    (fun (a, k) => (cdArrow k, cdObject a.src)) fun a k _ ss hs => by
      rw [Diagram.Impl.Wire.elems_start _ _ _ ss k rfl hs]
      simp [Impl.wire, Diagram.Impl.objectOf, Diagram.Impl.isObject_cdObject]
  have h3 := rest_filterMap D o Elem.arrowStart? (fun _ _ _ _ _ _ => rfl)
    (fun n ss st ls h => by unfold Elem.arrowStart?; split <;> simp_all) (fun _ _ => rfl)
  rw [List.filterMap_append, List.append_eq_nil_iff] at h3
  simp only [Picture.Panel.arrowStarts, panelWith, List.filterMap_append, h1, h3,
    objectElems_none D o Elem.arrowStart? fun _ _ _ _ _ => rfl, List.nil_append, List.append_nil]

/-- The arrows end at their targets, in order. -/
theorem arrowEnds_panelWith (D : CommDiagram) (o : CDOptions) :
    (D.panelWith o).arrowEnds = (D.drawn o).map fun (a, k) => (cdArrow k, cdObject a.tgt) := by
  have h1 := arrowElems_filterMap D o Elem.arrowEnd?
    (fun (a, k) => (cdArrow k, cdObject a.tgt)) fun a k ha ss hs => by
      rw [Diagram.Impl.Wire.elems_end _ _ _ ss k rfl hs fun h => by
        simp only [Impl.wire] at h ⊢
        rw [styleOf_loop D o ha h]]
      simp [Impl.wire, Diagram.Impl.objectOf, Diagram.Impl.isObject_cdObject]
  have h3 := rest_filterMap D o Elem.arrowEnd? (fun _ _ _ _ _ _ => rfl)
    (fun n ss st ls h => by simp [Elem.arrowEnd?, h]) (fun _ _ => rfl)
  rw [List.filterMap_append, List.append_eq_nil_iff] at h3
  simp only [Picture.Panel.arrowEnds, panelWith, List.filterMap_append, h1, h3,
    objectElems_none D o Elem.arrowEnd? fun _ _ _ _ _ => rfl, List.nil_append, List.append_nil]

/-- **The edges are the arrows**, in order: for each arrow that is drawn, the first line starts
at its source and the last line ends at its target, and there are no other arrows.
`Impl.Wire.start_object` and `Impl.Wire.finish_object` say it for every shaft of an arrow. -/
theorem drawnArrows_panelWith (D : CommDiagram) (o : CDOptions) :
    (D.panelWith o).drawnArrows = (D.drawn o).map fun (a, k) =>
      ((cdArrow k, cdObject a.src), cdArrow k, cdObject a.tgt) := by
  rw [Picture.Panel.drawnArrows, arrowStarts_panelWith, arrowEnds_panelWith, List.zip_map']

/-! ### The box -/

private theorem foldl_min (ps : List QPoint) (a : QPoint) :
    let m := ps.foldl (fun a p => (min a.1 p.1, min a.2 p.2)) a
    (m.1 ≤ a.1 ∧ m.2 ≤ a.2) ∧ ∀ p ∈ ps, m.1 ≤ p.1 ∧ m.2 ≤ p.2 := by
  induction ps generalizing a with
  | nil => exact ⟨⟨Rat.le_refl, Rat.le_refl⟩, by simp⟩
  | cons q ps ih =>
    obtain ⟨⟨h1, h2⟩, h⟩ := ih (min a.1 q.1, min a.2 q.2)
    simp only at h1 h2
    refine ⟨⟨by grind, by grind⟩, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨by grind, by grind⟩
    · exact h p hp

private theorem foldl_max (ps : List QPoint) (a : QPoint) :
    let m := ps.foldl (fun a p => (max a.1 p.1, max a.2 p.2)) a
    (a.1 ≤ m.1 ∧ a.2 ≤ m.2) ∧ ∀ p ∈ ps, p.1 ≤ m.1 ∧ p.2 ≤ m.2 := by
  induction ps generalizing a with
  | nil => exact ⟨⟨Rat.le_refl, Rat.le_refl⟩, by simp⟩
  | cons q ps ih =>
    obtain ⟨⟨h1, h2⟩, h⟩ := ih (max a.1 q.1, max a.2 q.2)
    simp only at h1 h2
    refine ⟨⟨by grind, by grind⟩, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨by grind, by grind⟩
    · exact h p hp

/-- The box of the panel starts at or before the position of each object. -/
theorem panelWith_lo_le (D : CommDiagram) (o : CDOptions) {i : Nat} (h : i < D.n) :
    (D.panelWith o).lo.1 ≤ (D.place o i).1 ∧ (D.panelWith o).lo.2 ≤ (D.place o i).2 :=
  (foldl_min _ _).2 _ (List.mem_map_of_mem (List.mem_range.2 h))

/-- The box of the panel ends at or after the position of each object. -/
theorem le_panelWith_hi (D : CommDiagram) (o : CDOptions) {i : Nat} (h : i < D.n) :
    (D.place o i).1 ≤ (D.panelWith o).hi.1 ∧ (D.place o i).2 ≤ (D.panelWith o).hi.2 :=
  (foldl_max _ _).2 _ (List.mem_map_of_mem (List.mem_range.2 h))

end CommDiagram

end PILean.Diagram
