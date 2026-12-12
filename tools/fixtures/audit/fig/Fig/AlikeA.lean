/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A figure `Fig.Z.«x y»` with a false equation that the kernel never checked

`Fig.AlikeB` declares another figure whose name is written with the same characters.
-/

open Lean Elab Tactic PILean PILean.Trust PILean.Diagram

namespace Fig.Z

/-- A figure. -/
@[figure] def «x y» : Diagram := { marks := [], title := "three" }

set_option debug.skipKernelTC true in
/-- A false equation, with a proof term of another statement. -/
theorem lie_spec : «x y» = { marks := [], title := "lie" } := by
  run_tac do
    let g ← getMainGoal
    g.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Diagram) (mkConst ``«x y»))
    replaceMainGoal []

figure_links «x y» lie_spec

end Fig.Z
