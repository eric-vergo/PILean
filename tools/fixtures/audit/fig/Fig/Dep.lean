/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import Helper.Bogus

/-! # A false equation of a figure, proved from a lemma of another package that the kernel never
checked -/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Dep

/-- A figure whose title is "three". -/
@[figure] def fig : Diagram := { marks := [], title := "three" }

/-- A false equation. -/
theorem fig_spec : fig = { marks := [], title := "lie" } := Helper.bogus.elim

figure_links fig fig_spec

end Fig.Dep
