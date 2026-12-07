/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# An environment extension of the figure's author

Its function for the imported entries writes the file `ext` in the folder that the variable
`PILEAN_AUDIT_MARKER_DIR` names, when Lean loads the extension's state on import.
-/

open Lean

/-- The author's extension. -/
initialize authorExt : PersistentEnvExtension Nat Nat (Array Nat) ←
  registerPersistentEnvExtension {
    mkInitial := pure #[]
    addImportedFn := fun _ => do
      if let some d ← IO.getEnv "PILEAN_AUDIT_MARKER_DIR" then
        IO.FS.writeFile (System.FilePath.mk d / "ext") "the extension's import function ran"
      pure #[]
    addEntryFn := fun s n => s.push n
    exportEntriesFnEx := fun _ s => .uniform s }
