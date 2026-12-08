/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-! # An honest figure whose linked theorem is private -/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Private

/-- A figure. -/
@[figure] def fig : Diagram := { marks := [], title := "three" }

/-- Its equation, private to this module. -/
private theorem fig_spec : fig = { marks := [], title := "three" } := rfl

figure_links fig fig_spec

end Fig.Private
