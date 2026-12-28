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
  "d39f4b58e46b519233b930ac60da6ea7e5bfa28c"

package pilean where
  version := v!"0.1.0"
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

/-- Track the bytes and names used by the record writer, including the two root modules. -/
private def leantexInputs (dir manifest : System.FilePath) : SpawnM (Job Unit) := do
  let mut files := #[← inputBinFile manifest]
  for name in ["LeAnTeX.lean", "LeAnTeXFonts.lean", "lakefile.lean", "lean-toolchain"] do
    files := files.push (← inputBinFile (dir / name))
  let head := dir / ".git" / "HEAD"
  if ← head.pathExists then files := files.push (← inputBinFile head)
  let sources ← inputDir (dir / "LeAnTeX") false (fun p => p.extension == some "lean")
  let fontSources ← inputDir (dir / "LeAnTeXFonts") false (fun p => p.extension == some "lean")
  let fonts ← inputDir (dir / "fonts") false (fun _ => true)
  let paths := (sources.zipWith (· ++ ·) fontSources).zipWith (· ++ ·) fonts
  let inputs := paths.zipWith (· ++ ·) (Job.collectArray files)
  inputs.mapM fun ps => addTrace (.ofHash (pureHash (ps.map toString)))

/-- Include extra modules and file renames in the trace of each compiled library. -/
private def leantexOleans (lib : System.FilePath) : SpawnM (Job Unit) := do
  let files ← inputDir lib false (fun p => p.extension == some "olean")
  files.mapM fun ps => addTrace (.ofHash (pureHash (ps.map toString)))

/-- Record the workspace dependency that Lake builds for PILean. A separate build inside the
package directory cannot supply its revision, source files, fonts or compiled modules. -/
target leantexBuild pkg : System.FilePath := do
  let exe ← «pilean-leantex-build».fetch
  let ws ← getWorkspace
  let some tex := ws.findPackageByName? `leantex
    | error "the workspace has no package leantex"
  let mut oleans : Array (Job Unit) := #[]
  for n in [`LeAnTeX, `LeAnTeXFonts] do
    let some lib := tex.findLeanLib? n | error s!"LeAnTeX has no library {n}"
    let mods ← (← lib.modules.fetch).await
    for m in mods do oleans := oleans.push ((← m.olean.fetch).map (fun _ => ()))
  let manifest := ws.root.dir / "lake-manifest.json"
  let inputs ← leantexInputs tex.dir manifest
  let built := Job.collectArray oleans
  let _ ← built.await
  let deps := (built.mix inputs).mix (← leantexOleans tex.leanLibDir)
  let out := pkg.buildDir / "leantex" / "BUILD"
  buildFileAfterDep out (exe.zipWith (fun e _ => e) deps) (text := true) fun exe =>
    proc { cmd := exe.toString,
           args := #[out.toString, tex.dir.toString, tex.leanLibDir.toString, manifest.toString] }

/-- A separate checkout with enough inputs to attempt an independent comparison. -/
private def comparisonDir? (own lib manifest : System.FilePath) : IO (Option System.FilePath) := do
  try
    for file in [manifest, own / ".git" / "HEAD", lib / "LeAnTeX.olean",
        lib / "LeAnTeXFonts.olean", own / "LeAnTeX.lean", own / "LeAnTeXFonts.lean",
        own / "lakefile.lean", own / "lean-toolchain"] do
      unless (← file.metadata).type == .file do return none
    for dir in ["LeAnTeX", "LeAnTeXFonts", "fonts"] do
      unless ← (own / dir).isDir do return none
    return some (← IO.FS.realPath lib)
  catch _ => return none

/-- Local audit path, separate from the portable record. A path consumer may compile PILean's
audit in PILean's build folder. Keep the stable folder of that checkout only when the full
record writer gives exactly the same bytes for both builds. -/
target leantexAuditDir pkg : System.FilePath := do
  let record ← leantexBuild.fetch
  let ws ← getWorkspace
  let some tex := ws.findPackageByName? `leantex
    | error "the workspace has no package leantex"
  let own := pkg.dir / ".lake" / "packages" / "leantex"
  let lib := own / ".lake" / "build" / "lib" / "lean"
  let _ ← record.await
  let actual ← IO.FS.realPath tex.leanLibDir
  let out := pkg.buildDir / "leantex" / "AUDIT_DIR"
  let manifest := pkg.dir / "lake-manifest.json"
  let candidate ← comparisonDir? own lib manifest
  let paths := (actual.toString, candidate.map toString)
  let trace : JobM BuildTrace := pure (.ofHash (pureHash paths))
  let write := fun (selected : System.FilePath) =>
    IO.FS.writeFile out s!"{actual}\n{selected}"
  unless candidate.isSome && candidate != some actual do
    return ← buildFileAfterDep out record (extraDepTrace := trace) fun _ => write actual
  let exe ← «pilean-leantex-build».fetch
  let inputs ← leantexInputs own manifest
  let names ← leantexOleans lib
  let deps := (exe.zipWith Prod.mk record).zipWith (fun pair _ => pair) (inputs.mix names)
  buildFileAfterDep out deps (extraDepTrace := trace) fun (exe, record) => do
    let other := pkg.buildDir / "leantex" / "NESTED"
    let result ← IO.Process.output {
      cmd := exe.toString
      args := #[other.toString, own.toString, lib.toString, manifest.toString] }
    unless result.exitCode == 0 do return ← write actual
    let head := (← IO.FS.readFile (own / ".git" / "HEAD")).trimAscii.toString
    let portable ← IO.FS.readFile record
    if portable.startsWith s!"PILean leantex-build 1\nrevision {head}\n"
        && (← IO.FS.readFile other) == portable then
      write (candidate.getD actual)
    else
      write actual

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
    siteFiguresFile, leantexBuild, leantexAuditDir]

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
