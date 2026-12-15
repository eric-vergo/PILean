/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Audit

/-!
# `pilean-audit-emit`: lines through the audit's emitter, for the tests of its bounds

`pilean-audit-emit (top|work) [CxB]...` prints lines of the work as a process of the audit prints
them (`PILean.Trust.AuditOut.relay`), with the bounds of the first process (`top`) or of the
confined process (`work`): for each argument `CxB`, `C` lines `ok` of `B` bytes each. Then it
prints the summary and ends with the summary's exit code. The lines `ok` are counted by the summary
and not written to the standard output; every other line is written. So a test reads which lines
the emitter printed without reading their bytes.

The emitter ends the process when a line passes a bound, so the tests run it in a process of its
own (`PILeanTest.AuditRelay.boundChecks`).
-/

open PILean.Trust

/-- The `main` of `pilean-audit-emit`. -/
def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let digest : IO.FS.Stream := { out with
    putStr := fun t => if t.startsWith "ok: " then pure () else out.putStr t }
  let o ← AuditOut.ofStream digest (args.head? == some "top")
  for spec in args.drop 1 do
    if let [c, b] := spec.splitOn "x" then
      let line := "ok: " ++ String.ofList (List.replicate (b.toNat?.getD 5 - 4) 'a')
      for _ in [0:c.toNat?.getD 0] do o.relay line .ok
  o.finish
