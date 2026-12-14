/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.AuditSources

/-!
# `pilean-audit`

`pilean-audit (--project DIR | --lib DIR)... [--manifest FILE] [--trust ROOT=PACKAGE]...`
establishes the standings of a project's figures again from its `.olean` files, with the Lean and
the PILean that this program was built with; see `PILean.Trust.Audit`. `pilean-audit --identity`
prints the identity of its sources (`PILean.Trust.auditIdentity`).
-/

open PILean.Trust in
/-- Audits the project named by the arguments. -/
def main (args : List String) : IO UInt32 :=
  auditMain {
    identity := auditIdentity, sources := auditSources.size, lean := leanVersionLine
    sourcePaths := auditSources.map (·.1)
    toolchainDir := buildToolchainDir, pileanDir := buildPileanDir,
    leantexDir := buildLeantexDir } args
