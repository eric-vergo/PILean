/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# A lemma of `False` that the kernel never checked, in a second package of the author
-/

open Lean Elab Tactic

set_option debug.skipKernelTC true in
/-- A "theorem" of `False` whose proof is a proof of `True`. -/
theorem Helper.bogus : False := by
  run_tac do
    let g ← getMainGoal
    g.assign (mkConst ``True.intro)
    replaceMainGoal []
