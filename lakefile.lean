/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lake

/-!
# PILean's package

The library `PILean` (`import PILean` reaches `Init`, `Std` and LeAnTeX only; `PILean.Trust.Attr`,
which imports `Lean`, is imported separately), the gallery generator `pilean-gallery` (writes
`examples/*.svg`), the tool `pilean-info` (shows the source information of an image), the build
tools `pilean-build`, `pilean-verify` and `pilean-audit`, and the test driver `lake test` runs,
with the small programs that it starts (`pilean-probe`, `pilean-audit-emit`).
-/

open Lake DSL

/-- LeAnTeX, which sets the text of figures (`PILean.Text.TeX`), at a fixed revision. -/
require leantex from git "https://github.com/eric-vergo/LeAnTeX" @
  "cfc71d513fdc6c2d364cc618d2cdd922aab20f11"

package pilean where
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩]

@[default_target]
lean_lib PILean

/-- The source files of PILean's library, whose texts `PILean.Trust.AuditSources` holds. -/
input_dir pileanSourceFiles where
  path := "PILean"

/-- The root module of PILean's library, whose text `PILean.Trust.AuditSources` holds. -/
input_file pileanRootFile where
  path := "PILean.lean"

/-- The root of the program `pilean-audit`, whose text `PILean.Trust.AuditSources` holds. -/
input_file auditMainFile where
  path := "PILeanTest/Audit.lean"

/-- This file, whose text `PILean.Trust.AuditSources` holds. -/
input_file lakefileFile where
  path := "lakefile.lean"

/-- The toolchain file, whose text `PILean.Trust.AuditSources` holds. -/
input_file toolchainFile where
  path := "lean-toolchain"

/-- The Verso adapters' `site_figures%`, whose text `PILean.Trust.Attr` holds. -/
input_file siteFiguresFile where
  path := "verso/manual/PILeanVersoManual/Table.lean"

/-- Writes the record of LeAnTeX's sources, fonts and `.olean` files (`pilean-leantex-build`). -/
lean_exe «pilean-leantex-build» where
  root := `PILeanTest.LeantexBuild

/-- The record of the LeAnTeX that PILean's workspace builds (`.lake/build/leantex/BUILD`), which
`PILean.Trust.LeantexBuild` holds: LeAnTeX's revision, and the SHA-256 of each of its source
files, font files and `.olean` files, computed from the bytes by `pilean-leantex-build`
(`PILeanTest.LeantexBuild`). The target runs after LeAnTeX's libraries are built, and again when
one of their `.olean` files, a source file or a font file changes, or the manifest or the commit of
LeAnTeX's folder (`.git/HEAD`) changes: a new pin is a new revision even when no file of LeAnTeX's
libraries changed.

The LeAnTeX is that of the workspace of PILean's package, with its manifest, when that package has
one built (`.lake/packages/leantex` in it), as `PILean.Trust.ownLeantexDir?` finds it for the
audit: a project inside PILean's repository that requires PILean by its path writes this record in
PILean's own build folder, so it records the same LeAnTeX as PILean's workspace. Otherwise (a
project that requires PILean as a package) it is the LeAnTeX of the workspace that builds. -/
target leantexBuild pkg : System.FilePath := do
  let exe ← «pilean-leantex-build».fetch
  let ws ← getWorkspace
  let some tex := ws.findPackageByName? `leantex
    | error "the workspace has no package leantex"
  let own := pkg.dir / ".lake" / "packages" / "leantex"
  let ownLib := own / ".lake" / "build" / "lib" / "lean"
  let ownReal ← if ← own.pathExists then some <$> IO.FS.realPath own else pure none
  let useOwn := ownReal.isSome && ownReal != some (← IO.FS.realPath tex.dir) &&
    (← (ownLib / "LeAnTeX.olean").pathExists)
  let texDir := if useOwn then own else tex.dir
  let texLib := if useOwn then ownLib else tex.leanLibDir
  let mut oleans : Array (Job Unit) := #[]
  if useOwn then
    oleans := #[(← inputDir ownLib false (fun p => p.extension == some "olean")).map (fun _ => ())]
  else
    for n in [`LeAnTeX, `LeAnTeXFonts] do
      let some lib := tex.findLeanLib? n | error s!"LeAnTeX has no library {n}"
      let mods ← (← lib.modules.fetch).await
      for m in mods do oleans := oleans.push ((← m.olean.fetch).map (fun _ => ()))
  let sources ← inputDir (texDir / "LeAnTeX") false (fun p => p.extension == some "lean")
  let fontSources ← inputDir (texDir / "LeAnTeXFonts") false
    (fun p => p.extension == some "lean")
  let fonts ← inputDir (texDir / "fonts") false (fun _ => true)
  let manifest := (if useOwn then pkg.dir else ws.root.dir) / "lake-manifest.json"
  let head := texDir / ".git" / "HEAD"
  let mut revs := #[← inputFile manifest true]
  if ← head.pathExists then revs := revs.push (← inputFile head true)
  let deps := (Job.collectArray oleans).mix (sources.mix (fontSources.mix fonts)) |>.mix
    (Job.collectArray revs)
  let out := pkg.buildDir / "leantex" / "BUILD"
  buildFileAfterDep out (exe.zipWith (fun e _ => e) deps) (text := true) fun exe =>
    proc { cmd := exe.toString,
           args := #[out.toString, texDir.toString, texLib.toString, manifest.toString] }

/-- The module of PILean's library that holds the build's record of LeAnTeX (`include_str`),
`PILean.Trust.LeantexBuild`. Lake compiles a module again when its own file or the `.olean` files
that it imports change, not when a file that it reads with `include_str` changes; so the record is
an input of this library (`needs`), and Lake compiles the module again when the record changes.
The module imports no module of PILean: PILean's modules import it, and the shared library of a
library links the shared libraries of the libraries that its modules import, so a package that
loads PILean's shared library (Verso Blueprint precompiles its modules) loads this one first.
This library is declared after `PILean`, so the module is its module. -/
lean_lib PILeanLeantexBuild where
  roots := #[`PILean.Trust.LeantexBuild]
  needs := #[leantexBuild]

/-- The two modules of PILean's library that hold the texts of files (`include_str`):
`PILean.Trust.AuditSources` (the audit's identity) and `PILean.Trust.Attr` (the checker's identity).
Lake compiles a module again when its own file or the `.olean` files that it imports change, not
when a file that it reads with `include_str` changes. So every file whose text these modules hold
is an input of this library (`needs`): Lake compiles them again when one of those files changes, and
the identities that they hold are always those of the files. This library is declared after
`PILean`, so these two modules are its modules. -/
lean_lib PILeanEmbedded where
  roots := #[`PILean.Trust.AuditSources, `PILean.Trust.Attr]
  needs := #[pileanSourceFiles, pileanRootFile, auditMainFile, lakefileFile, toolchainFile,
    siteFiguresFile, leantexBuild]

/-- The test modules, each built on its own (the executables' roots among them, so there is no
single root module that imports them all). -/
lean_lib PILeanTest where
  globs := #[.submodules `PILeanTest]

/-- A second module root of this package for the tests of the trust boundary: PILean trusts none
of its code, as it trusts none of any root other than its library `PILean`. -/
lean_lib PILeanTestAux

/-- Writes the example gallery `examples/*.svg` from the specs in `PILean.Examples`. -/
lean_exe «pilean-gallery» where
  root := `PILeanTest.Gallery

/-- Prints the source information (module, declaration, file, line, ...) recorded in an SVG, PNG,
APNG, GIF or PDF file written with `PILean.Trust.withSource`. -/
lean_exe «pilean-info» where
  root := `PILeanTest.Info

/-- Renders the figures of the gallery that carry `@[figure]` into a directory with a manifest, or
checks a directory against what the build produces (`--check`). -/
lean_exe «pilean-build» where
  root := `PILeanTest.Build

/-- Checks a directory written by `pilean-build` against its `manifest.json` and the source
information inside each file. -/
lean_exe «pilean-verify» where
  root := `PILeanTest.Verify

/-- Establishes the standings of a project's figures again from its `.olean` files, with the Lean
and the PILean that it was built with, and compares them with a manifest and the source records of
its files (`PILean.Trust.Audit`). -/
lean_exe «pilean-audit» where
  root := `PILeanTest.Audit

/-- Prints lines through the audit's emitter; the test driver runs it to check the bounds of the
audit's output at their exact values (`PILeanTest.AuditEmit`). -/
lean_exe «pilean-audit-emit» where
  root := `PILeanTest.AuditEmit

/-- Decodes one file with a reader's default limits; the test driver runs it under CPU and memory
limits on hostile inputs. -/
lean_exe «pilean-probe» where
  root := `PILeanTest.Probe

/-- Draws a figure whose title is a hostile label with the LeAnTeX engine; the test driver runs it
under CPU and memory limits (`PILeanTest.TeX`). -/
lean_exe «pilean-tex-probe» where
  root := `PILeanTest.TeXProbe

/-- Times the compositor (`PILean.Compositor`) on editor-shaped display lists at Retina size. -/
lean_exe «pilean-compositor-bench» where
  root := `PILeanTest.CompositorBench

/-- The test driver: `lake test` runs it from the repository root. It runs the tools, so they are
built first, and the audit's tests read `PILeanTest.TrustSkipKernel`, `PILeanTest.Build` and the
audit's program `PILeanTest.Audit`, which no test module imports, so their `.olean` files are built
first too. -/
@[test_driver]
lean_exe «pilean-test» where
  root := `PILeanTest.Main
  needs := #[«pilean-probe», «pilean-tex-probe», «pilean-info», «pilean-verify», «pilean-audit»,
    «pilean-audit-emit», «pilean-leantex-build»,
    `+PILeanTest.TrustSkipKernel:olean, `+PILeanTest.Build:olean, `+PILeanTest.Audit:olean]
