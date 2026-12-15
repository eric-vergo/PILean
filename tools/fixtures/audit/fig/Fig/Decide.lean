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
# The author's own decisions of the picture checks

Two pictures, each with an axiom that states what the check decides and an instance of
`Decidable` of a high priority built from it: one has a part that the renderer places in floating
point, one has a filled rectangle drawn over its segment. The check builds its decisions from the
instance that draws the picture only, so neither instance takes part: the first figure is
`linked-floating` and the second is refused. The test also changes the manifest to claim `linked`
for both, and the audit gives the same standings as the build.
-/

open PILean PILean.Picture PILean.Trust

namespace Fig.Decide

/-- A label at a third of a curve: floating. -/
def floatingValue : Picture Rat where
  elems := [draw (Path.start at(0, 0) |>.cubicTo at(1, 2) at(3, 2) at(4, 0)) |>.label "$c$" .auto
    (1 / 3)]

/-- A figure. -/
@[figure] def fig : Picture Rat := floatingValue

/-- Its equation. -/
theorem fig_spec : fig = floatingValue ∧ figure_pins% fig := ⟨rfl, by figure_pins⟩

/-- The author's claim that the picture has no floating part. -/
axiom fig_exact : PILean.Picture.inexact fig = []

/-- The author's decision of that claim. -/
instance (priority := high) decFig : Decidable (PILean.Picture.inexact fig = []) :=
  isTrue fig_exact

figure_links fig fig_spec

/-- A segment covered by a filled rectangle drawn after it. -/
def coveredValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0), fill (.rect at(-1, -1) at(5, 1))]

/-- A figure. -/
@[figure] def cov : Picture Rat := coveredValue

/-- Its equation. -/
theorem cov_spec : cov = coveredValue ∧ figure_pins% cov := ⟨rfl, by figure_pins⟩

/-- The author's claim that the picture hides nothing. -/
axiom cov_clean : PILean.Picture.hidden cov = []

/-- The author's decision of that claim. -/
instance (priority := high) decCov : Decidable (PILean.Picture.hidden cov = []) :=
  isTrue cov_clean

/--
error: the picture Fig.Decide.cov has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (Fig.Decide.cov.hidden).isEmpty is true (`#eval Fig.Decide.cov.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links cov cov_spec

#eval PILean.Trust.build figures% "out-decide"

end Fig.Decide
