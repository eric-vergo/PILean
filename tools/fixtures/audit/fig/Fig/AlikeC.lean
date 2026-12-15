/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A figure `«?a».b` with a false equation that the kernel never checked

Lean writes this name `?a.b`, as it writes the name `«?a.b»` of the figure of `Fig.AlikeD`.
-/

open Lean Elab Tactic PILean PILean.Trust PILean.Diagram

/-- A figure. -/
@[figure] def «?a».b : Diagram := { marks := [], title := "three" }

set_option debug.skipKernelTC true in
/-- A false equation, with a proof term of another statement. -/
theorem Fig.C.lie_spec : «?a».b = { marks := [], title := "lie" } := by
  run_tac do
    let g ← getMainGoal
    g.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Diagram) (mkConst ``«?a».b))
    replaceMainGoal []

figure_links «?a».b Fig.C.lie_spec
