/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Trust.Attr

/-!
# A mark that the rules do not find and the render check does

A segment ten thousand times shorter than a unit has no feature of `PILean.Picture.Hiding`, so its
theorem is linked, but the segment is not seen when the picture is drawn. A build refuses to write
the figure (`PILean.Trust.standingRenderProblems`), so this module builds none; the audit draws the
picture with its own renderer and does not establish the label. The picture `floaty` is over
`Float`: the audit cannot rebuild it from the kernel's term, and does not establish its label.
-/

open PILean PILean.Picture PILean.Trust

namespace Fig.Unseen

/-- A segment that is seen and a segment too short to see. -/
def shortValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(2, 0) at(2 + 1 / 10000, 0)]
  view := some ((-1, -1), (5, 2))

/-- A figure. -/
@[figure] def short : Picture Rat := shortValue

/-- Its equation. -/
theorem short_spec : short = shortValue ∧ figure_pins% short := ⟨rfl, by figure_pins⟩

figure_links short short_spec

/-- A segment over `Float`, whose numbers the kernel does not compute. -/
def floatyValue : Picture Float where
  elems := [segment at(0, 1) at(4, 1)]

/-- A figure over `Float`. -/
@[figure] def floaty : Picture Float := floatyValue

/-- Its equation. -/
theorem floaty_spec : floaty = floatyValue ∧ figure_pins% floaty := ⟨rfl, by figure_pins⟩

figure_links floaty floaty_spec

end Fig.Unseen
