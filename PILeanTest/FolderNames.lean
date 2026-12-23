/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The names at the top of the repository

Lean and Mathlib's `lake exe cache` look for the source of a module `M` or `M.N` in the first folder
of the source path that holds `M/` or `M.lean`. PILean's top folder is on that path in every project
that requires PILean, and the usual disk of a Mac ignores capitals in names. Thus a folder of PILean
whose name is `Mathlib` but for capitals is taken for Mathlib's sources in a project that requires
PILean before Mathlib: `lake exe cache get` then fetches nothing, and Lake compiles Mathlib.
The check here refuses such names.

## Main definitions

* `clashes`: the names among those given that a disk ignoring capitals takes for a root module of
  Mathlib or of a package that Mathlib requires.
* `checks`, `ioChecks`: the checks, on planted names and on the repository's top folder.
-/

namespace PILeanTest.FolderNames

/-- The root modules of Mathlib and of the packages that it requires. -/
def mathlibRoots : Array String :=
  #["Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "ImportGraph", "LeanSearchClient",
    "Plausible", "Cli"]

/-- The names that equal, ignoring capitals, `M` or `M.lean` for a module `M` of `mathlibRoots`. -/
def clashes (names : Array String) : Array String :=
  names.filter fun name => mathlibRoots.any fun root =>
    name.toLower == root.toLower || name.toLower == root.toLower ++ ".lean"

/-- The checks of `clashes` on planted names. -/
def checks : Array (String × Bool) :=
  #[("folder names: a name that differs from a root module of Mathlib in capitals only is refused",
      clashes #["mathlib", "QQ", "Cli.lean", "importgraph.lean"] ==
        #["mathlib", "QQ", "Cli.lean", "importgraph.lean"]),
    ("folder names: other names are accepted",
      clashes #["with-mathlib", "PILean", "PILean.lean", "mathlib.md", "docs"] == #[])]

/-- The check of the top folder of the repository, from which `lake test` runs. -/
def ioChecks : IO (Array (String × Bool)) := do
  let names := (← System.FilePath.readDir ".").map (·.fileName)
  let bad := clashes names
  for name in bad do
    IO.eprintln s!"folder names: {name} has the name of a root module of Mathlib or its \
      dependencies, but for capitals"
  return #[("folder names: no name at the top of the repository is that of a root module of \
    Mathlib or its dependencies", names.contains "PILean.lean" && bad.isEmpty)]

end PILeanTest.FolderNames
