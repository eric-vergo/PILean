/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibExport

/-!
# `pilean-mathlib-export`

Writes the example code of `pilean-mathlib` for the manual into `../examples/code/`, run from this
folder. With `--check`, compares the files and writes nothing.
-/

open PILeanMathlibExport

/-- Writes the files, or compares them with `--check`; exit status 1 if a file is not current. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [] => writeAll; return 0
  | ["--check"] =>
    let problems ← checkAll
    for p in problems do IO.eprintln p
    if problems.isEmpty then
      IO.println s!"the stored code of {entries.length} examples is current"
    else IO.eprintln "Run `lake exe pilean-mathlib-export` in `with-mathlib/export`."
    return if problems.isEmpty then 0 else 1
  | _ => IO.eprintln "usage: pilean-mathlib-export [--check]"; return 2
