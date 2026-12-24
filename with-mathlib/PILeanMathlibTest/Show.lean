/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILean

/-!
# Pictures of modules that import Mathlib

A figure whose object is written with Mathlib's constants is in a module that imports Mathlib. This
program draws such figures without linking Mathlib: it has PILean's compiled code in it, loads the
module that is named, and evaluates the figures there.

`pilean-mathlib-show DIR MODULE NAME…` writes the pictures of the lists `NAME` of the module, light
and dark, as SVG and PNG into the folder `DIR`. A list has the type
`List (String × (Theme → Drawing))`.
-/

open Lean PILean PILean.Picture

/-- Loads the module and writes the pictures. -/
unsafe def main (args : List String) : IO UInt32 := do
  let dir :: mod :: names := args | IO.eprintln "DIR MODULE NAME…"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
  let mut bad := false
  for n in names do
    let figs ← IO.ofExcept
      (env.evalConst (List (String × (Theme → Drawing))) {} n.toName)
    for (stem, draw) in figs do
      for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
        let d := draw theme
        match d.toSvg, d.toPng with
        | .ok svg, .ok png =>
          IO.FS.writeFile (System.FilePath.mk dir / s!"{stem}{suffix}.svg") svg
          IO.FS.writeBinFile (System.FilePath.mk dir / s!"{stem}{suffix}.png") png
          IO.println s!"{stem}{suffix}"
        | .error e, _ | _, .error e => IO.eprintln s!"{stem}{suffix}: {e}"; bad := true
  return if bad then 1 else 0
