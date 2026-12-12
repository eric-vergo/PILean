/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-! # A figure `«?a.b»`, a name of one component, with a true equation -/

open PILean PILean.Trust PILean.Diagram

/-- A figure. -/
@[figure] def «?a.b» : Diagram := { marks := [], title := "three" }

/-- Its equation. -/
theorem Fig.D.true_spec : «?a.b» = { marks := [], title := "three" } := rfl

figure_links «?a.b» Fig.D.true_spec
