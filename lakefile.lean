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
  "4963eacb35ab5dbfd7b220b45b765d8c5b0e6045"

package pilean where
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩]

/-- The modules of LeAnTeX's fonts that PILean imports and that LeAnTeX's library `LeAnTeXFonts`
leaves out of its shared library (whose root imports only the default fonts). -/
def leantexFontModules : Array Lean.Name :=
  #[`LeAnTeXFonts.Small, `LeAnTeXFonts.Sans, `LeAnTeXFonts.Figure, `LeAnTeXFonts.Mono,
    `LeAnTeXFonts.Full, `LeAnTeXFonts.NewCM08Book, `LeAnTeXFonts.NewCM08BookItalic,
    `LeAnTeXFonts.NewCMSans08Book, `LeAnTeXFonts.NewCMSans08BookOblique,
    `LeAnTeXFonts.NewCMSans10Book, `LeAnTeXFonts.NewCMSans10BookOblique,
    `LeAnTeXFonts.NewCMSans10Bold, `LeAnTeXFonts.NewCMSans10BoldOblique,
    `LeAnTeXFonts.NewCMSansMathRegular, `LeAnTeXFonts.NewCMMono10Book,
    `LeAnTeXFonts.NewCMMono10BookItalic, `LeAnTeXFonts.NewCMMono10Bold,
    `LeAnTeXFonts.NewCMMono10BoldOblique]

/-- The object files of `leantexFontModules` as one static library. PILean's shared library links
it, so that a package which precompiles its modules and imports PILean (Verso Blueprint) loads
the fonts for figures with it. The linker takes from it only what is not defined elsewhere, so a
program that links these modules itself gets them once. -/
target leantexFonts pkg : System.FilePath := do
  let ws ← getWorkspace
  let jobs ← leantexFontModules.mapM fun n => do
    let some m := ws.findModule? n | error s!"LeAnTeX has no module {n}"
    m.oExport.fetch
  buildStaticLib (pkg.staticLibDir / "libpilean_leantexfonts.a") jobs

@[default_target]
lean_lib PILean where
  moreLinkObjs := #[leantexFonts]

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

/-- The two modules of PILean's library that hold the texts of source files (`include_str`):
`PILean.Trust.AuditSources` (the audit's identity) and `PILean.Trust.Attr` (the checker's identity).
Lake compiles a module again when its own file or the `.olean` files that it imports change, not
when a file that it reads with `include_str` changes. So every file whose text these modules hold
is an input of this library (`needs`): Lake compiles them again when one of those files changes, and
the identities that they hold are always those of the files. This library is declared after
`PILean`, so these two modules are its modules. -/
lean_lib PILeanEmbedded where
  roots := #[`PILean.Trust.AuditSources, `PILean.Trust.Attr]
  needs := #[pileanSourceFiles, pileanRootFile, auditMainFile, lakefileFile, toolchainFile,
    siteFiguresFile]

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
    «pilean-audit-emit»,
    `+PILeanTest.TrustSkipKernel:olean, `+PILeanTest.Build:olean, `+PILeanTest.Audit:olean]
