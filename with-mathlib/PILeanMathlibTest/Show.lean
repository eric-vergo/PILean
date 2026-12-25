/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Pictures

/-!
# `pilean-mathlib-show`

`lake exe pilean-mathlib-show DIR MODULE NAME…` draws the pictures `NAME` of the compiled module
`MODULE`, light and dark, and writes them as SVG and PNG into the folder `DIR`. A `NAME` is the full
name of a `Picture`, of a `Diagram`, of a `Plot.Figure`, or of a list of pictures or diagrams
(`PILeanMathlibTest.evalPictures`). It works in each project that requires this package. The program has the compiled code of PILean in it, so it
is much faster than `#eval`, and it does not compile Mathlib.
-/

open PILeanMathlibTest in
/-- Reads the pictures and writes their files. A message that several files of a picture have is
printed one time. -/
def main (args : List String) : IO UInt32 := do
  let dir :: module :: name :: names := args
    | IO.eprintln "usage: pilean-mathlib-show DIR MODULE NAME…"; return 1
  let names := name :: names
  let dir : System.FilePath := dir
  try
    let pictures ← readPictures #[module.toName] (names.map String.toName).toArray
    IO.FS.createDirAll dir
    let mut messages : Array String := #[]
    for (name, bytes) in filesOf pictures do
      match bytes with
      | .ok b => IO.FS.writeBinFile (dir / name) b; IO.println s!"{dir / name}"
      | .error e =>
        unless messages.contains e do IO.eprintln s!"{name}: {e}"
        messages := messages.push e
    return if messages.isEmpty then 0 else 1
  catch e => IO.eprintln e; return 1
