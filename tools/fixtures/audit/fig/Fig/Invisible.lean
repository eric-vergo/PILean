/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Trust.Attr
import PILean.Trust.Build

/-!
# Marks that are drawn so that they are not seen

Four pictures whose second segment is drawn so that a reader does not see it: in an ink of alpha
zero, at an opacity of `3 / 10` of a stroke opacity of `3 / 10`, in a scope scaled to a
ten-thousandth, and with a label that a negative kern moves off the view. No axiom is involved.
The check refuses a link of each (`PILean.Picture.Hiding`), and the audit, which classifies the
figures again, gives illustrations.
-/

open PILean PILean.Picture PILean.Trust

namespace Fig.Invisible

/-- A visible segment and a segment drawn with a fully transparent ink. -/
def alphaValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(0, 0) at(4, 0) |>.stroke (.rgba ⟨0, 0, 0, 0⟩)]

/-- A figure. -/
@[figure] def alpha : Picture Rat := alphaValue

/-- Its equation. -/
theorem alpha_spec : alpha = alphaValue ∧ figure_pins% alpha := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Invisible.alpha has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Invisible.alpha.hidden).isEmpty is true (`#eval Fig.Invisible.alpha.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links alpha alpha_spec

/-- A segment at opacity 3/10 of a stroke opacity 3/10. -/
def faintValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1),
    (segment at(0, 0) at(4, 0) |>.strokeOpacity (3 / 10)).opacity (3 / 10)]

/-- A figure. -/
@[figure] def faint : Picture Rat := faintValue

/-- Its equation. -/
theorem faint_spec : faint = faintValue ∧ figure_pins% faint := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Invisible.faint has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Invisible.faint.hidden).isEmpty is true (`#eval Fig.Invisible.faint.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links faint faint_spec

/-- A scope of two segments scaled to a point. -/
def collapsedValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1),
    scope [segment at(0, 0) at(4, 0), segment at(0, 0) at(0, 4)] |>.scale (1 / 10000)]

/-- A figure. -/
@[figure] def collapsed : Picture Rat := collapsedValue

/-- Its equation. -/
theorem collapsed_spec : collapsed = collapsedValue ∧ figure_pins% collapsed :=
  ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Invisible.collapsed has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Invisible.collapsed.hidden).isEmpty is true (`#eval Fig.Invisible.collapsed.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links collapsed collapsed_spec

/-- A labelled segment whose label a negative kern moves off the view. -/
def offValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(0, 0) at(4, 0) |>.label "$\\kern-80em x=1$"]
  view := some ((-1, -1), (5, 2))

/-- A figure. -/
@[figure] def off : Picture Rat := offValue

/-- Its equation. -/
theorem off_spec : off = offValue ∧ figure_pins% off := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Invisible.off has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Invisible.off.hidden).isEmpty is true (`#eval Fig.Invisible.off.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links off off_spec

end Fig.Invisible
