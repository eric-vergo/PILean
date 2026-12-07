/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.AuditSources

/-!
# The checks of `pilean-audit`

* `sourcesChecks`: the files that the audit's identity covers (`PILean.Trust.auditSources`) are
  every source file of PILean's library, the audit's executable and the package's build
  configuration, with their current texts, and `PILean.Trust.AuditSources` imports every other
  module of the library.
* `fixtureChecks`: the audit as a third party runs it. The fixture `tools/fixtures/audit` is copied
  to a temporary folder outside the repository and built there with this PILean: a figure package
  `fig` and a second package of its author, `helper`. Its modules hold an initializer, a
  `builtin_initialize`, an `[init]` declaration under another name, an environment extension whose
  import function writes a file, a lemma of `False` that the kernel never checked, a link that
  trusts a library, a figure whose value uses a `match`, and a statement that takes the
  classification almost forever. The audit runs from this
  repository's build, on the fixture's `.olean` folders.
* `refusalChecks`: folders that the audit refuses before it imports anything, and a run with the
  project's own copy of PILean.
-/

open Lean PILean.Trust

namespace PILeanTest.AuditChecks

/-- The files that the audit's identity must cover, as they are in the repository now:
`PILean.lean`, every `.lean` file below `PILean`, the audit's executable, the lakefile and the
toolchain file. -/
partial def expectedSources : IO (Array String) := do
  let rec walk (dir : System.FilePath) (rel : String) : IO (Array String) := do
    let mut out := #[]
    for e in ← dir.readDir do
      if ← e.path.isDir then out := out ++ (← walk e.path s!"{rel}/{e.fileName}")
      else if e.fileName.endsWith ".lean" then out := out.push s!"{rel}/{e.fileName}"
    return out
  let files := (← walk "PILean" "PILean") ++
    #["PILean.lean", "PILeanTest/Audit.lean", "lakefile.lean", "lean-toolchain"]
  return files.qsort (· < ·)

/-- The list of the audit's sources is the list of the files, sorted, each with its current text,
and the module that holds it imports every other module of the library. -/
def sourcesChecks : IO (Array (String × Bool)) := do
  let want ← expectedSources
  let have_ := auditSources.map (·.1)
  let missing := want.filter (!have_.contains ·)
  let extra := have_.filter (!want.contains ·)
  unless missing.isEmpty do
    IO.eprintln s!"add to PILean.Trust.auditSources:\n{"\n".intercalate (missing.toList.map
      fun p => s!"  (\"{p}\", include_str \"../../{p}\"),")}"
  let mut stale := #[]
  for (p, t) in auditSources do
    if (← System.FilePath.pathExists p) then
      unless (← IO.FS.readFile p) == t do stale := stale.push p
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PILean.Trust.AuditSources }] {} (loadExts := false)
  let imported := env.header.moduleNames
  let library := want.filter fun p => p == "PILean.lean" || p.startsWith "PILean/"
  let notImported := library.filterMap
    fun p =>
      let m := (p.dropEnd 5).toString.replace "/" "."
      if imported.contains m.toName then none else some m
  return #[
    (s!"audit: the identity covers every source file (missing {missing}, extra {extra})",
      missing.isEmpty && extra.isEmpty && have_ == have_.qsort (· < ·)),
    (s!"audit: the identity covers the current text of each file (stale {stale}); build \
      pilean-audit again after a change", stale.isEmpty),
    (s!"audit: PILean.Trust.AuditSources imports every module of the library (not {notImported})",
      notImported.isEmpty),
    ("audit: the identity is a SHA-256 of the sources and the version of Lean",
      isFingerprint auditIdentity &&
        auditIdentity == auditIdentityOf leanVersionLine auditSources &&
        auditIdentity != auditIdentityOf "Lean 0" auditSources)]

/-- The program `pilean-audit` next to the test driver. -/
def auditProgram : IO System.FilePath :=
  return ((← IO.appPath).parent.getD ".") / "pilean-audit"

/-- Runs `pilean-audit` with `args` in the folder `cwd`, with the variable that tells the fixture's
code where to write its files set to `markers`. -/
def audit (args : Array String) (cwd : System.FilePath) (markers : System.FilePath) :
    IO IO.Process.Output := do
  IO.Process.output {
    cmd := (← auditProgram).toString, args, cwd
    env := #[("PILEAN_AUDIT_MARKER_DIR", some markers.toString)] }

/-- True if `s` contains `part`. -/
def has (s part : String) : Bool := (s.splitOn part).length > 1

/-- The lakefile of a fixture package. -/
def lakefileOf (pkg lib : String) (reqs : List String) : String :=
  "import Lake\nopen Lake DSL\n" ++ s!"package {pkg}\n" ++ String.join reqs ++
    s!"lean_lib {lib} where\n  globs := #[.submodules `{lib}]\n"

/-- Copies the folder `src` to `dst`, recursively. -/
partial def copyTree (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if ← e.path.isDir then copyTree e.path (dst / e.fileName)
    else IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)

/-- The audit as a third party runs it, on the fixture built in a temporary folder. -/
def fixtureChecks : IO (Array (String × Bool)) := do
  let repo ← IO.FS.realPath "."
  IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let markers := tmp / "markers"
    IO.FS.createDirAll markers
    copyTree ("tools" / "fixtures" / "audit") tmp
    let toolchain ← IO.FS.readFile "lean-toolchain"
    for p in ["fig", "helper"] do IO.FS.writeFile (tmp / p / "lean-toolchain") toolchain
    IO.FS.writeFile (tmp / "helper" / "lakefile.lean") (lakefileOf "helper" "Helper" [])
    IO.FS.writeFile (tmp / "fig" / "lakefile.lean") (lakefileOf "fig" "Fig"
      [s!"require pilean from \"{repo}\"\n", "require helper from \"../helper\"\n"])
    let lake := (← IO.getEnv "LAKE").getD "lake"
    let built ← IO.Process.output {
      cmd := lake, args := #["build", "Fig"], cwd := tmp / "fig"
      env := #[("PILEAN_AUDIT_MARKER_DIR", some markers.toString)] }
    unless built.exitCode == 0 do
      IO.eprintln (built.stdout ++ built.stderr)
      return #[("audit: the fixture builds", false)]
    -- the build ran the author's code; the audit must not
    for f in ← markers.readDir do IO.FS.removeFile f.path
    let libs := #["--lib", (tmp / "fig" / ".lake" / "build" / "lib" / "lean").toString,
      "--lib", (tmp / "helper" / ".lake" / "build" / "lib" / "lean").toString]
    let run := fun (args : Array String) => audit (libs ++ args) tmp markers
    let honest ← run #["--module", "Fig.Honest", "--manifest",
      (tmp / "fig" / "out-honest" / "manifest.json").toString]
    let matcher ← run #["--module", "Fig.Match", "--manifest",
      (tmp / "fig" / "out-match" / "manifest.json").toString]
    let forged := tmp / "fig" / "out-lie" / "forged.json"
    let m ← IO.FS.readFile (tmp / "fig" / "out-lie" / "manifest.json")
    IO.FS.writeFile forged (m.replace "\"standing\":\"illustration\""
      "\"standing\":\"linked\",\"theorems\":[\"Fig.Lie.fig_spec\"]")
    let lie ← run #["--module", "Fig.Lie", "--manifest", forged.toString]
    let ran := (← markers.readDir).map (·.fileName)
    let dep ← run #["--module", "Fig.Dep"]
    let noTrust ← run #["--module", "Fig.Trusting"]
    let trusted ← run #["--module", "Fig.Trusting", "--trust", "Helper=helper"]
    let ownPkg ← run #["--module", "Fig.Trusting", "--trust", "Fig=fig"]
    let slowBeats ← run #["--module", "Fig.Slow", "--heartbeats", "50"]
    let slowWall ← run #["--module", "Fig.Slow", "--timeout", "2"]
    let identity ← audit #["--identity"] tmp markers
    -- as `lake exe pilean-audit` in the project starts it: LEAN_PATH names this PILean and the
    -- project's folders
    let byLake ← IO.Process.output {
      cmd := (← auditProgram).toString, args := libs ++ #["--module", "Fig.Honest"], cwd := tmp
      env := #[("LEAN_PATH", some s!"{repo}/.lake/build/lib/lean:{libs[1]!}:{libs[3]!}")] }
    -- folders that the audit refuses before it imports anything
    let lib := tmp / "fig" / ".lake" / "build" / "lib" / "lean"
    let copy := tmp / "copy"
    copyTree lib copy
    let twice ← audit (libs ++ #["--lib", copy.toString, "--module", "Fig.Honest"]) tmp markers
    let squat := tmp / "squat"
    IO.FS.createDirAll (squat / "PILean")
    IO.FS.writeBinFile (squat / "PILean" / "Evil.olean")
      (← IO.FS.readBinFile (lib / "Fig" / "Honest.olean"))
    let pileanRoot ← audit (libs ++ #["--lib", squat.toString]) tmp markers
    IO.FS.createDirAll (squat / "Lean")
    IO.FS.removeFile (squat / "PILean" / "Evil.olean")
    IO.FS.writeBinFile (squat / "Lean" / "Evil.olean")
      (← IO.FS.readBinFile (lib / "Fig" / "Honest.olean"))
    let leanRoot ← audit (libs ++ #["--lib", squat.toString]) tmp markers
    let cut := tmp / "cut"
    copyTree lib cut
    let whole ← IO.FS.readBinFile (cut / "Fig" / "Honest.olean")
    IO.FS.writeBinFile (cut / "Fig" / "Honest.olean") (whole.extract 0 (whole.size / 2))
    let truncated ← audit #["--lib", cut.toString, "--lib",
      (tmp / "helper" / ".lake" / "build" / "lib" / "lean").toString, "--module", "Fig.Honest"]
      tmp markers
    let show_ := fun (o : IO.Process.Output) => s!"exit {o.exitCode}\n{o.stdout}{o.stderr}"
    let checks := #[
      ("audit: an honest figure is established, its theorem printed raw, and what is not checked \
        is said", honest.exitCode == 0 && has honest.stdout "ok: Fig.Honest.fig [linked]" &&
          has honest.stdout "Fig.Honest.fig_spec, as the audit prints it: Eq.{1}" &&
          has honest.stdout "not checked: the picture, the page, and the statement that a page \
            shows" && has honest.stdout s!"pilean-audit, identity {auditIdentity}", honest),
      ("audit: a figure whose value uses a match is linked to the audit as to the build (the \
        matcher needs no pin)",
        matcher.exitCode == 0 && has matcher.stdout "ok: Fig.Match.fig [linked]", matcher),
      ("audit: a manifest that claims a standing the build does not give differs, and none of the \
        author's initializers, [init] declarations, builtin initializers or extensions runs",
        lie.exitCode == 1 && has lie.stdout "standing some \"linked\", the audit gives illustration"
          && ran.isEmpty && has lie.stdout "not run: the initializers of 3 modules", lie),
      ("audit: a lemma of another package that the kernel never checked is refused by the kernel",
        dep.exitCode == 1 && has dep.stdout "while replaying declaration 'Helper.bogus'", dep),
      ("audit: a library that the author chose to trust needs the auditor's --trust",
        noTrust.exitCode == 1 && has noTrust.stdout "--trust Helper=helper" &&
          !has noTrust.stdout "established for", noTrust),
      ("audit: with --trust, the library is taken as given and named",
        trusted.exitCode == 0 && has trusted.stdout "trusted without a kernel check: Helper \
          (package helper" && has trusted.stdout "established for Fig.Trusting.fig", trusted),
      ("audit: --trust of the figure's own package is refused",
        ownPkg.exitCode == 2 && has ownPkg.stdout "the package of a figure", ownPkg),
      ("audit: the bound on heartbeats stops a classification",
        slowBeats.exitCode == 2 && has slowBeats.stdout "went past the bound of 50 heartbeats",
        slowBeats),
      ("audit: the bound on time stops a classification", slowWall.exitCode == 2 &&
        has slowWall.stdout "the classification of Fig.Slow.fig took more than 2 seconds",
        slowWall),
      ("audit: a run that the project's Lake started (LEAN_PATH names this PILean and the \
        project's folders) establishes nothing and is refused", byLake.exitCode == 2 &&
        has byLake.stdout "self-check: this run uses the project's own copy of PILean", byLake),
      ("audit: --identity prints the identity", identity.exitCode == 0 &&
        identity.stdout == auditIdentity ++ "\n", identity),
      ("audit: a module in two folders is refused", twice.exitCode == 2 &&
        has twice.stdout "is in two of the folders given", twice),
      ("audit: a folder with a module of PILean's root is refused", pileanRoot.exitCode == 2 &&
        has pileanRoot.stdout "PILean.Evil, whose root is the root of PILean's library",
        pileanRoot),
      ("audit: a folder with a module of a root of Lean is refused", leanRoot.exitCode == 2 &&
        has leanRoot.stdout "Lean.Evil, whose root is a root of Lean's own libraries", leanRoot),
      ("audit: a truncated .olean file is not read, and the import that needs it is refused",
        truncated.exitCode == 2 && has truncated.stdout "is cut or damaged" &&
          has truncated.stdout "refused: the modules cannot be imported", truncated)]
    for (n, ok, o) in checks do
      unless ok do IO.eprintln s!"{n}:\n{show_ o}"
    return checks.map fun (n, ok, _) => (n, ok)

/-- The audit with the project's own copy of PILean: PILean's own build. Without `--self-check` it
says that the run establishes nothing and refuses; with it, it checks, and the kernel refuses the
theorem of `PILeanTest.TrustSkipKernel` that the kernel never checked. -/
def selfCheckChecks : IO (Array (String × Bool)) := do
  let lib := (← IO.FS.realPath ".").toString ++ "/.lake/build/lib/lean"
  let args := #["--lib", lib, "--module", "PILeanTest.TrustSkipKernel"]
  let markers ← IO.FS.realPath "."
  let plain ← audit args "." markers
  let self ← audit (args.push "--self-check") "." markers
  let ok1 := plain.exitCode == 2 && has plain.stdout "self-check: this run uses the project's own \
    copy of PILean; it establishes nothing for a reader"
  let ok2 := self.exitCode == 1 && has self.stdout "self-check: this run uses the project's own" &&
    has self.stdout "while replaying declaration 'PILeanTest.TrustSkipKernel.fig_spec'"
  unless ok1 && ok2 do IO.eprintln (plain.stdout ++ plain.stderr ++ self.stdout ++ self.stderr)
  return #[("audit: a run with the project's own copy of PILean establishes nothing and is refused \
      without --self-check", ok1),
    ("audit: with --self-check, a linked theorem that the kernel never checked is refused", ok2)]

end PILeanTest.AuditChecks
