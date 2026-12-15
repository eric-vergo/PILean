/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Trust.Attr

/-!
# Marks covered, collapsed or pushed away by features that the rules judge

The pictures of the second review: a line 100 points wide, a double line, a glyph 200 points high
over segments, a view that makes the picture flat, a segment in ink on a fill of ink, and a label
that wide spaces push off the view. The check refuses a link of each (`PILean.Picture.Hiding`), and
the audit, which classifies the figures again, gives illustrations.
-/

open PILean PILean.Picture PILean.Trust

namespace Fig.Cover

/-- Two segments, and a line 100 points wide drawn over both. -/
def wideValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0), segment at(0, 1) at(4, 1),
    segment at(0, 1 / 2) at(4, 1 / 2) |>.width 100]

/-- A figure. -/
@[figure] def wide : Picture Rat := wideValue

/-- Its equation. -/
theorem wide_spec : wide = wideValue ∧ figure_pins% wide := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Cover.wide has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Cover.wide.hidden).isEmpty is true (`#eval Fig.Cover.wide.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links wide wide_spec

/-- A segment, and a double line on it whose middle (the page) covers it. -/
def doubledValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0), segment at(0, 1) at(4, 1),
    segment at(0, 0) at(4, 0) |>.double 3]

/-- A figure. -/
@[figure] def doubled : Picture Rat := doubledValue

/-- Its equation. -/
theorem doubled_spec : doubled = doubledValue ∧ figure_pins% doubled := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Cover.doubled has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Cover.doubled.hidden).isEmpty is true (`#eval Fig.Cover.doubled.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links doubled doubled_spec

/-- Two segments, and a node with a large filled glyph over both. -/
def glyphValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0), segment at(0, 1) at(4, 1),
    node "n" "■" |>.pos at(2, 1 / 2) |>.textSize 200]

/-- A figure. -/
@[figure] def glyph : Picture Rat := glyphValue

/-- Its equation. -/
theorem glyph_spec : glyph = glyphValue ∧ figure_pins% glyph := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Cover.glyph has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Cover.glyph.hidden).isEmpty is true (`#eval Fig.Cover.glyph.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links glyph glyph_spec

/-- Two segments in a view so wide that the picture is 0.014 points high. -/
def flatValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0), segment at(0, 1) at(4, 1)]
  view := some ((-1, -1), (100000, 2))

/-- A figure. -/
@[figure] def flat : Picture Rat := flatValue

/-- Its equation. -/
theorem flat_spec : flat = flatValue ∧ figure_pins% flat := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Cover.flat has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Cover.flat.hidden).isEmpty is true (`#eval Fig.Cover.flat.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links flat flat_spec

/-- A polygon filled in ink, a segment in ink on it, and a segment that is seen. -/
def underValue : Picture Rat where
  elems := [polygon [at(-1, -1), at(5, -1), at(5, 1), at(-1, 1)]
    |>.style { fill := some (.flat .ink true) }, segment at(0, 0) at(4, 0),
    segment at(0, 3) at(4, 3)]

/-- A figure. -/
@[figure] def under : Picture Rat := underValue

/-- Its equation. -/
theorem under_spec : under = underValue ∧ figure_pins% under := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Cover.under has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Cover.under.hidden).isEmpty is true (`#eval Fig.Cover.under.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links under under_spec

/-- A segment whose label wide spaces push off the view. -/
def farValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(0, 0) at(4, 0) |>.label
    "$\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad\\qquad x=1$"]
  view := some ((-1, -1), (5, 2))

/-- A figure. -/
@[figure] def far : Picture Rat := farValue

/-- Its equation. -/
theorem far_spec : far = farValue ∧ figure_pins% far := ⟨rfl, by figure_pins⟩

/--
error: the picture Fig.Cover.far has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Cover.far.hidden).isEmpty is true (`#eval Fig.Cover.far.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links far far_spec

end Fig.Cover
