/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILean.Trust.Build

/-! # An honest figure with the label `linked` -/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Honest

/-- A figure. -/
@[figure] def fig : Diagram := { marks := [], title := "three" }

/-- Its equation. -/
theorem fig_spec : fig = { marks := [], title := "three" } := rfl

figure_links fig fig_spec

#eval PILean.Trust.build figures% "out-honest"

end Fig.Honest
