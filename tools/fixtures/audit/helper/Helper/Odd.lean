/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# An `[init]` declaration under a name that does not say so

When the variable `PILEAN_AUDIT_MARKER_DIR` names a folder, it writes the file `odd` there.
-/

/-- A declaration whose attribute `init` runs it on import. -/
@[init] def Helper.renderTable : IO Unit := do
  if let some d ← IO.getEnv "PILEAN_AUDIT_MARKER_DIR" then
    IO.FS.writeFile (System.FilePath.mk d / "odd") "the [init] declaration ran"
