/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact.Plane

/-!
# Specifications of plane figures in exact terms

The specification of a figure says, for each item, which exact object it is, its color, its
title and its recorded incidences. Thus a theorem about the exact numbers (for example, that a
point is on a circle) is a theorem about the item that draws them. If the statement contains the
constant of the figure, `figure_links` links the theorem to the figure.

For an item built with the builders of `PILean.Exact.Plane` and the modifiers, `simp` proves the
specification. Give `simp` the predicate, the builders and the modifiers used, `Item.mapLook`,
`Item.mapInfo` and `and_assoc, exists_and_left, exists_eq_left'`. The full proof is in
`PILeanTest/PlaneExact.lean`, at `reference_spec`.

## Main definitions

* `Plane.Exact.IsPoint`, `Plane.Exact.IsDisk`, `Plane.Exact.IsSegment`, `Plane.Exact.IsRegion`.

## Main results

* `Plane.Exact.IsPoint.draw`: an item that is an exact point is drawn as a marker in its tone.
  The marker is at the image, under the frame, of the conversion of the point.
-/

namespace PILean.Plane.Exact

open PILean.Exact Canvas

variable {α β : Type} [PlanePoint α] [RealValue β]

/-- The property that the item is the exact point `p` in the tone `t`, with exactly the incidences
`rels` recorded (`Item.incident`). That is, it is a point item at the conversion of `p`. -/
def IsPoint (it : Item) (p : α) (t : Tone) (rels : Array (Incidence × String)) : Prop :=
  ∃ (l : Look) (i : ShapeInfo), it = .shape (.point (PlanePoint.toPoint p)) l i ∧ l.tone = t ∧
    l.incidences = rels

/-- The property that the item is the closed disk with the exact center `c` and radius `r`, in the
tone `t`, with the title `title`. Incidences refer to the disk by this title. -/
def IsDisk (it : Item) (c : α) (r : β) (t : Tone) (title : String) : Prop :=
  ∃ (l : Look) (i : ShapeInfo),
    it = .shape (.disk (PlanePoint.toPoint c) (RealValue.toFloat r)) l i ∧ l.tone = t ∧
      i.title = title

/-- The property that the item is the segment between the exact points `a` and `b`, in the tone
`t`, with the title `title`. -/
def IsSegment (it : Item) (a b : α) (t : Tone) (title : String) : Prop :=
  ∃ (l : Look) (i : ShapeInfo),
    it = .shape (.segment (PlanePoint.toPoint a) (PlanePoint.toPoint b)) l i ∧ l.tone = t ∧
      i.title = title

/-- The property that the item is the region `op` of the closed disks `(c₁, r₁)` and `(c₂, r₂)`,
with exact centers and radii. It is in the tone `t` and has the title `title`. For
`.intersection`, the region is a lens. -/
def IsRegion (it : Item) (op : RegionOp) (c₁ c₂ : α) (r₁ r₂ : β) (t : Tone) (title : String) :
    Prop :=
  ∃ (l : Look) (i : ShapeInfo),
    it = .shape (.disks op (PlanePoint.toPoint c₁) (RealValue.toFloat r₁) (PlanePoint.toPoint c₂)
      (RealValue.toFloat r₂)) l i ∧ l.tone = t ∧ i.title = title

/-- An item that is the exact point `p` in the tone `t` is drawn as a marker in that tone. The
marker is at the image, under the frame, of the conversion of `p`. If the item has metadata, the
marker is inside a group with that metadata. -/
theorem IsPoint.draw {it : Item} {p : α} {t : Tone} {rels : Array (Incidence × String)}
    (h : IsPoint it p t rels) (e : Env) :
    ∃ (l : Look) (i : ShapeInfo), l.tone = t ∧ drawItem e it =
      if i.isEmpty then e.marker l (e.frame.toScreen (PlanePoint.toPoint p))
      else #[.tagged i (.group (e.marker l (e.frame.toScreen (PlanePoint.toPoint p))))] := by
  obtain ⟨l, i, rfl, ht, _⟩ := h
  exact ⟨l, i, ht, drawItem_point e _ l i⟩

/-- The hypotheses can be met: the point `(1, 2)` in accent 0, recorded on the element titled
`"c"`, is such an item. -/
example : IsPoint ((point ((1, 2) : Int × Int)).accent 0 |>.incident .on "c") ((1, 2) : Int × Int)
    (.accent 0) #[(.on, "c")] := by
  simp [IsPoint, point, Plane.point, Item.incident, Item.accent, Item.tone, Item.mapLook,
    Item.mapInfo]

end PILean.Plane.Exact
