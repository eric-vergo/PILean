/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Fig.AlikeA
import Fig.AlikeB

/-!
# Two figures whose names are written alike, one with a false equation

The table of figures refuses them.
-/

open Lean Elab Command Term

run_cmd do
  let accepted ← try
      discard <| liftTermElabM (withoutErrToSorry (elabTerm (← `(figures%)) none))
      pure true
    catch _ => pure false
  if accepted then throwError "figures% accepted two figures whose names are written alike"
