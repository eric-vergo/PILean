/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lake

/-!
# PILean figures in Verso's Manual genre

The library `PILeanVersoManual` puts PILean figures into documents of Verso's Manual genre: the
directive `figure`, the figures page, references to figures and the generator wrapper that
renders every figure a document uses, writes the files with a manifest and checks them. It also
holds what the Verso Blueprint adapter (`pilean-verso`, the parent folder) builds on: the site's
rendering, the light and dark outputs, the table of figures, the stylesheet and the shared parts
of the figure blocks.

It needs Verso only (no Verso Blueprint), at the commits the Blueprint adapter uses (the Lean
4.36.0 line of Verso and SubVerso).
-/

open Lake DSL

require subverso from git "https://github.com/eric-vergo/subverso" @
  "a8378f20849c32687244f802c72311fc550df371"
require verso from git "https://github.com/eric-vergo/verso" @
  "9d7378959389dd1c2b5af27c95ba552feba8c36d"
require pilean from "../.."

package «pilean-verso-manual» where
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

/-- The adapter's style sheets, which `PILeanVersoManual` reads with `include_str`: an input of
its build, so that an edit of a sheet builds the library again. -/
input_dir pileanStatic where
  path := "static"
  text := true

@[default_target]
lean_lib PILeanVersoManual where
  needs := #[pileanStatic]

/-- Checks of the adapter that are made where a module is compiled (`#guard_msgs`): a table of
figures that `site_figures%` refuses. No module of the adapter imports them, and the build compiles
them. -/
@[default_target]
lean_lib PILeanVersoManualChecks where
  globs := #[.submodules `PILeanVersoManualChecks]

/-- A small manual with three figures (`ManualExample`), its figures and what they show. -/
lean_lib ManualExample where
  roots := #[`ManualExample]

/-- The example manual's generator: `lake exe pilean-verso-manual-example --output _out`. -/
lean_exe «pilean-verso-manual-example» where
  root := `ManualExampleMain
  supportInterpreter := true

/-- Checks the links of a built site: `lake exe pilean-site-links SITE [--all]`
(`PILeanVerso.siteLinkProblems`). -/
lean_exe «pilean-site-links» where
  root := `SiteLinksMain

/-- The checks of scenes in pages, a part of the test driver. -/
lean_lib SceneChecks

/-- The checks of the Manual-genre adapter (`lake test`): the example manual is generated twice
and its pages and files are inspected. -/
@[test_driver]
lean_exe «pilean-verso-manual-test» where
  root := `PILeanVersoManualTest
  needs := #[«pilean-verso-manual-example»]
