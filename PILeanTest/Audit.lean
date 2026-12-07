/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Audit

/-!
# `pilean-audit`

`lake exe pilean-audit [--manifest FILE] MODULE...` imports the `.olean` files of a build,
classifies every link again and compares the standings with a manifest and the records of its
files; see `PILean.Trust.Audit`.
-/

/-- Audits the build named by the arguments. -/
unsafe def main (args : List String) : IO UInt32 := PILean.Trust.auditMain args
