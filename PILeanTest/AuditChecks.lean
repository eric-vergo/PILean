/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.AuditSources
import Std.Internal.UV.TCP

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
  trusts a library, a figure whose value uses a `match`, a statement that takes the
  classification almost forever, and a theorem that rests on a fact of a trusted library whose
  proof uses an axiom. The audit runs from this repository's build, on the fixture's `.olean`
  folders, with the variable `TMPDIR` set to an empty folder and a TCP listener of the test on
  `127.0.0.1` named by `PILEAN_AUDIT_PROBE_PORT`. Every run is confined: the confined process says
  that the sandbox denied each of its probes, no probe leaves a file in that folder, and the
  listener gets no connection. The same process started without the sandbox refuses before it
  reads a file of the project, and its probe reaches the listener. Folders that the audit refuses
  before it imports anything are checked too.
* `selfCheckChecks`: a run with the project's own copy of PILean.
* `confinementChecks`: the sandbox profile, the escaping of the confined process's output, and the
  refusal of a confined process that crashes.
* `galleryChecks`: the command that `docs/TRUST.md` gives for auditing PILean's gallery, run as it
  is written.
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
code where to write its files set to `markers`, and the variables `env`. The variables of Lean,
Lake, elan and the dynamic loader that the test driver has (`toolVariablesSet`) are removed first,
as a reader runs the audit from a clean shell. -/
def audit (args : Array String) (cwd : System.FilePath) (markers : System.FilePath)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output := do
  let clean := (← toolVariablesSet).map (·, none)
  IO.Process.output {
    cmd := (← auditProgram).toString, args, cwd
    env := clean ++ #[("PILEAN_AUDIT_MARKER_DIR", some markers.toString)] ++ env }

/-- True if every line of `out` follows the audit's grammar (`auditLineTag?`), the last line is a
summary, the summary counts the lines above it (`AuditCounts.add`), and it gives `code`. -/
def grammarOk (out : String) (code : UInt32) : Bool := Id.run do
  let lines := (out.splitOn "\n").toArray
  let lines := if lines.back? == some "" then lines.pop else lines
  let some last := lines.back? | return false
  let mut counts : AuditCounts := {}
  for l in lines.pop do
    match auditLineTag? l with
    | some .summary | none => return false
    | some t => counts := counts.add t
  match auditSummary? last with
  | some (c, x) => return c == counts && x == code.toNat && counts.exitCode == code
  | none => return false

/-- The lines of `out` that start with `lead`. -/
def linesStarting (out lead : String) : List String :=
  (out.splitOn "\n").filter (·.startsWith lead)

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

/-- The module `Helper.Fact` of the fixture as the test builds it again after the figure's package:
the same fact, proved by an axiom of the helper's package. -/
def factWithAxiom : String :=
  "/-! # A fact proved by an axiom -/\n\n" ++
    "/-- An axiom of the figure's author. -/\naxiom Helper.extraAx : (1 : Nat) = 1\n\n" ++
    "/-- The fact, proved by the axiom. -/\ntheorem Helper.fact : (1 : Nat) = 1 := Helper.extraAx\n"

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
    -- the fact that a theorem of the figure's package rests on now uses an axiom of its library
    IO.FS.writeFile (tmp / "helper" / "Helper" / "Fact.lean") factWithAxiom
    let rebuilt ← IO.Process.output {
      cmd := lake, args := #["build", "Helper.Fact"], cwd := tmp / "helper" }
    unless rebuilt.exitCode == 0 do
      IO.eprintln (rebuilt.stdout ++ rebuilt.stderr)
      return #[("audit: the fixture's fact builds with an axiom", false)]
    -- the build ran the author's code; the audit must not
    for f in ← markers.readDir do IO.FS.removeFile f.path
    -- what the probes of the confinement aim at: an empty folder and a listener of this test
    let probeDir := tmp / "probe"
    IO.FS.createDirAll probeDir
    let listener ← Std.Internal.UV.TCP.Socket.new
    listener.bind (.v4 ⟨⟨#v[127, 0, 0, 1]⟩, 0⟩)
    listener.listen 16
    let port := match ← listener.getSockName with
      | .v4 a => a.port.toNat
      | .v6 a => a.port.toNat
    let probeEnv := #[("TMPDIR", some probeDir.toString),
      ("PILEAN_AUDIT_PROBE_PORT", some (toString port))]
    let libs := #["--lib", (tmp / "fig" / ".lake" / "build" / "lib" / "lean").toString,
      "--lib", (tmp / "helper" / ".lake" / "build" / "lib" / "lean").toString]
    let run := fun (args : Array String) => audit (libs ++ args) tmp markers probeEnv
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
    let slowWhole ← run #["--module", "Fig.Slow", "--wall", "3"]
    let trustAxiom ← run #["--module", "Fig.TrustAxiom", "--trust", "Helper=helper"]
    let unconfined ← run #["--module", "Fig.Honest", "--unconfined"]
    let identity ← audit #["--identity"] tmp markers
    -- as `lake exe pilean-audit` in the project starts it: LEAN_PATH names this PILean and the
    -- project's folders
    let byLake ← IO.Process.output {
      cmd := (← auditProgram).toString, args := libs ++ #["--module", "Fig.Honest"], cwd := tmp
      env := #[("LEAN_PATH", some s!"{repo}/.lake/build/lib/lean:{libs[1]!}:{libs[3]!}")] }
    -- folders that the audit refuses before it imports anything
    let lib := tmp / "fig" / ".lake" / "build" / "lib" / "lean"
    let helperLib := tmp / "helper" / ".lake" / "build" / "lib" / "lean"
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
    let truncated ← audit #["--lib", cut.toString, "--lib", helperLib.toString, "--module",
      "Fig.Honest"] tmp markers probeEnv
    -- names, folders, modules, packages, manifests and messages that carry lines of the output
    let inject ← run #["--module", "Fig.Inject", "--manifest",
      (tmp / "fig" / "out-inject" / "manifest.json").toString]
    let injectKernel ← run #["--module", "Fig.InjectKernel"]
    let lfPkg := tmp / "fig" / ".lake" / "packages" / "x\nok: \"Fig.Inject.ill\" linked" / ".lake" /
      "build" / "lib" / "lean"
    IO.FS.createDirAll lfPkg
    let injectFolder ← audit #["--project", (tmp / "fig").toString, "--lib", helperLib.toString,
      "--module", "Fig.Inject"] tmp markers probeEnv
    let odd := tmp / "odd"
    IO.FS.createDirAll odd
    IO.FS.writeBinFile (odd / "Odd\nok: \"Fig.Inject.ill\" linked.olean")
      (← IO.FS.readBinFile (lib / "Fig" / "Honest.olean"))
    IO.FS.writeFile (odd / "Bad ok: \"Fig.Inject.ill\" linked.olean") "not an olean file\n"
    let injectModule ← audit #["--lib", odd.toString] tmp markers probeEnv
    let crafted := tmp / "fig" / "out-honest" / "crafted.json"
    let honestManifest ← IO.FS.readFile (tmp / "fig" / "out-honest" / "manifest.json")
    IO.FS.writeFile crafted (honestManifest.replace "\"decl\":\"Fig.Honest.fig\""
      "\"decl\":\"Fig.Honest.fig\\nok: \\\"Fig.Honest.fig\\\" linked\"")
    let injectManifest ← run #["--module", "Fig.Honest", "--manifest", crafted.toString]
    let injectTrust ← run #["--module", "Fig.Trusting", "--trust",
      "Helper=helper\nok: \"Fig.Trusting.fig\" linked"]
    -- a manifest that leaves out a figure of the build
    let unlisted ← run #["--module", "Fig.Honest", "--module", "Fig.Match", "--manifest",
      (tmp / "fig" / "out-honest" / "manifest.json").toString]
    -- folders too broad to read, and the environment of a script
    let home := ((← IO.getEnv "HOME").getD "/var/root")
    let toolchainParent := ((System.FilePath.mk buildToolchainDir).parent.map (·.toString)).getD "/"
    let broad ← [("--lib", "/"), ("--lib", "/Users"), ("--lib", home), ("--project", home),
        ("--lib", "/System/Library"), ("--lib", "/private/tmp"), ("--lib", toolchainParent),
        ("--lib", s!"{repo}/.lake"), ("--lib", probeDir.toString)].mapM fun (f, d) => do
      return ((f, d), ← audit #[f, d, "--module", "Fig.Honest"] tmp markers probeEnv)
    let homeManifest ← audit (libs ++ #["--module", "Fig.Honest", "--manifest",
      s!"{home}/manifest.json"]) tmp markers probeEnv
    let envs ← [("DYLD_FALLBACK_LIBRARY_PATH", "/nonexistent"), ("LEAN_PATH", "/nonexistent"),
        ("LAKE_HOME", "/nonexistent"), ("ELAN_TOOLCHAIN", "x")].mapM fun (v, x) => do
      return (v, ← audit (libs ++ #["--module", "Fig.Honest"]) tmp markers
        (probeEnv.push (v, some x)))
    let envSelf ← audit (libs ++ #["--module", "Fig.Honest", "--self-check"]) tmp markers
      (probeEnv.push ("LEAN_PATH", some "/nonexistent"))
    let envSelfLoader ← audit (libs ++ #["--module", "Fig.Honest", "--self-check"]) tmp markers
      (probeEnv.push ("DYLD_FALLBACK_LIBRARY_PATH", some "/nonexistent"))
    -- after every confined run: no probe left a file, and the listener got no connection
    let leftInProbe := (← probeDir.readDir).map (·.fileName)
    let reached ← listener.tryAccept
    -- the confined process's own program, started without the sandbox, refuses
    let open_ ← run #["--confined", "--module", "Fig.Honest"]
    let reachedOpen ← listener.tryAccept
    let leftOpen := (← probeDir.readDir).map (·.fileName)
    let probesDenied := fun (o : IO.Process.Output) =>
      has o.stdout s!"confinement: checked inside the confined process: the sandbox denied writing \
        \"{probeDir}/pilean-audit-probe-" && has o.stdout "binding a socket to 127.0.0.1" &&
        has o.stdout s!"connecting to 127.0.0.1:{port}" &&
        has o.stdout "starting /usr/bin/touch" && has o.stdout "reading \"/private/etc/hosts\""
    let show_ := fun (o : IO.Process.Output) => s!"exit {o.exitCode}\n{o.stdout}{o.stderr}"
    let confinedRuns := #[honest, matcher, lie, dep, noTrust, trusted, slowBeats, slowWall,
      trustAxiom, inject, injectKernel, injectFolder, injectManifest, unlisted]
    let allRuns := confinedRuns ++ #[slowWhole, unconfined, ownPkg, twice, pileanRoot, leanRoot,
      truncated, injectModule, injectTrust, homeManifest, envSelf, envSelfLoader, open_] ++
      broad.toArray.map (·.2) ++ envs.toArray.map (·.2)
    let notIll := fun (o : IO.Process.Output) =>
      linesStarting o.stdout "ok: \"Fig.Inject.ill\" linked" == [] &&
        linesStarting o.stdout "  established: \"Fig.Inject.ill\"" == [] &&
        (linesStarting o.stdout "ok: \"Fig.Inject").all fun l =>
          l == "ok: \"Fig.Inject.ill\" illustration" || l.endsWith " linked"
    let checks := #[
      ("audit: the work runs in a confined process: the sandbox denied each probe of writing, \
        binding, connecting, starting a process and reading outside its folders, and no probe \
        left a file or reached the test's listener",
        confinedRuns.all (fun o => has o.stdout s!"confined: {confinedText}" && probesDenied o) &&
          leftInProbe.isEmpty && (reached matches .ok none),
        { honest with stdout := s!"{honest.stdout}\nleft in the probes' folder: {leftInProbe}\n\
          the listener: {if reached matches .ok none then "no connection" else "a connection"}" }),
      ("audit: every line of every run follows the output's grammar, and the last line is the \
        summary, which counts the lines above it and gives the exit code",
        allRuns.all fun o => grammarOk o.stdout o.exitCode,
        (allRuns.find? fun o => !grammarOk o.stdout o.exitCode).getD honest),
      ("audit: the confined process's program started without the sandbox refuses before it reads \
        a file of the project, and its probes do what the sandbox denies",
        open_.exitCode == 2 && has open_.stdout "refused: this process is not confined" &&
          has open_.stdout "pilean-audit-probe-" && has open_.stdout "succeeded; binding" &&
          has open_.stdout s!"connecting to 127.0.0.1:{port} succeeded" &&
          has open_.stdout "starting /usr/bin/touch succeeded" &&
          has open_.stdout "reading \"/private/etc/hosts\" succeeded" &&
          !has open_.stdout "loaded:" && (reachedOpen matches .ok (some _)) && leftOpen.isEmpty,
        open_),
      ("audit: the bound on the whole run (--wall) stops the confined process",
        slowWhole.exitCode == 2 && has slowWhole.stdout "the audit took more than 3 seconds \
          (--wall); its confined process was stopped", slowWhole),
      ("audit: --unconfined reads the files in its own process and says what a crafted file can do",
        unconfined.exitCode == 0 && has unconfined.stdout s!"unconfined: {unconfinedText}" &&
          has unconfined.stdout "  established: \"Fig.Honest.fig\"" &&
          !has unconfined.stdout "confinement:", unconfined),
      ("audit: an axiom that a theorem reaches through a library taken as given (--trust) is \
        reported, and the audit refuses the link",
        has trustAxiom.stdout "figure: \"Fig.TrustAxiom.fig\" illustration (PILean accepted no \
            linked theorem for it)" &&
          has trustAxiom.stdout "  refused link: \"Fig.TrustAxiom.fig_spec\": \
            \"Fig.TrustAxiom.fig_spec depends on the axiom Helper.extraAx" &&
          has trustAxiom.stdout "trusted: \"Helper\" without a kernel check" &&
          !has trustAxiom.stdout "  established:", trustAxiom),
      ("audit: an honest figure is established, its theorem printed raw, and what is not checked \
        is said", honest.exitCode == 0 && has honest.stdout "ok: \"Fig.Honest.fig\" linked" &&
          has honest.stdout "  statement: \"Fig.Honest.fig_spec\", as the audit prints it: \
            \"Eq.{1}" &&
          has honest.stdout "  not checked: the picture, the page, and the statement that a page \
            shows" && has honest.stdout s!"pilean-audit: identity \"{auditIdentity}\"" &&
          has honest.stdout "summary: figures=1 ok=1 established=1 not-established=0 \
            differences=0 not-registered=0 not-listed=0 refused-links=0 not-classified=0 \
            refusals=0 exit=0", honest),
      ("audit: a figure whose value uses a match is linked to the audit as to the build (the \
        matcher needs no pin)",
        matcher.exitCode == 0 && has matcher.stdout "ok: \"Fig.Match.fig\" linked", matcher),
      ("audit: a manifest that claims a standing the build does not give differs, and none of the \
        author's initializers, [init] declarations, builtin initializers or extensions runs",
        lie.exitCode == 1 && has lie.stdout "claims the standing \"linked\", the audit gives \
          illustration" && ran.isEmpty && has lie.stdout "not run: the initializers of 3 modules",
        lie),
      ("audit: a lemma of another package that the kernel never checked is refused by the kernel",
        dep.exitCode == 1 && has dep.stdout "while replaying declaration 'Helper.bogus'", dep),
      ("audit: a library that the author chose to trust needs the auditor's --trust",
        noTrust.exitCode == 1 && has noTrust.stdout "only when you name it with --trust \
          ROOT=PACKAGE" && has noTrust.stdout "record the package \"helper\". That package can be \
          the author's own code: check where its files come from" &&
          !has noTrust.stdout "--trust Helper=helper" &&
          !has noTrust.stdout "  established:", noTrust),
      ("audit: with --trust, the library is taken as given and named",
        trusted.exitCode == 0 && has trusted.stdout "trusted: \"Helper\" without a kernel check \
          (package \"helper\"" && has trusted.stdout "  established: \"Fig.Trusting.fig\"",
        trusted),
      ("audit: --trust of the figure's own package is refused",
        ownPkg.exitCode == 2 && has ownPkg.stdout "the package is the package of a figure", ownPkg),
      ("audit: the bound on heartbeats stops a classification",
        slowBeats.exitCode == 2 && has slowBeats.stdout "went past the bound of 50 heartbeats",
        slowBeats),
      ("audit: the bound on time stops a classification", slowWall.exitCode == 2 &&
        has slowWall.stdout "the classification of \"Fig.Slow.fig\" took more than 2 seconds",
        slowWall),
      ("audit: a run that the project's Lake started (LEAN_PATH names this PILean and the \
        project's folders) is refused, and the variable named", byLake.exitCode == 2 &&
        has byLake.stdout "refused: the environment sets " &&
        has byLake.stdout "\"LEAN_PATH\"" && !has byLake.stdout "loaded:", byLake),
      ("audit: --identity prints the identity", identity.exitCode == 0 &&
        identity.stdout == auditIdentity ++ "\n", identity),
      ("audit: a module in two folders is refused", twice.exitCode == 2 &&
        has twice.stdout "is in two of the folders given", twice),
      ("audit: a folder with a module of PILean's root is refused", pileanRoot.exitCode == 2 &&
        has pileanRoot.stdout "\"PILean.Evil\", whose root is the root of PILean's library",
        pileanRoot),
      ("audit: a folder with a module of a root of Lean is refused", leanRoot.exitCode == 2 &&
        has leanRoot.stdout "\"Lean.Evil\", whose root is a root of Lean's own libraries",
        leanRoot),
      ("audit: a truncated .olean file is not read, and the import that needs it is refused",
        truncated.exitCode == 2 && has truncated.stdout "is cut or damaged" &&
          has truncated.stdout "refused: the modules cannot be imported", truncated),
      ("audit: theorem names with line feeds, carriage returns, the separators U+2028, U+2029 and \
        U+0085, tabs, runs of spaces and the words of the output's lines give no line of their \
        own: the illustration is not shown as linked or established",
        inject.exitCode == 0 && notIll inject &&
          has inject.stdout "ok: \"Fig.Inject.ill\" illustration" &&
          has inject.stdout "\\nok: \\\"Fig.Inject.ill\\\" linked\\n \\u{20}established: " &&
          has inject.stdout "\\rok: \\\"Fig.Inject.ill\\\" linked\\u{2028}ok: " &&
          has inject.stdout "\\u{2029}ok: \\\"Fig.Inject.ill\\\" linked\\u{85}ok: " &&
          has inject.stdout "pad_spec\\t\\t\\t\\t\\t\\t\\t\\t\\t\\t \\u{20}\\u{20}" &&
          has inject.stdout "summary: figures=4 ok=4 established=3 not-established=0",
        inject),
      ("audit: a figure's and a theorem's names with lines, and the kernel's message that names \
        them, are quoted; bidirectional, invisible and control characters are escaped",
        injectKernel.exitCode == 1 && notIll injectKernel &&
          linesStarting injectKernel.stdout "ok: \"Fig.InjectKernel.x\"" == [] &&
          has injectKernel.stdout "not established: \"Fig.InjectKernel.\\u{ab}fig\\nok: \
            \\\"Fig.InjectKernel.x\\\" linked\\u{bb}\": the kernel refuses a declaration that its \
            standing rests on: \"" &&
          has injectKernel.stdout "theorems [\"Fig.InjectKernel.\\u{ab}fig_spec\\nok: \\\"\
            Fig.InjectKernel.y\\\" linked\\u{bb}\"]" &&
          has injectKernel.stdout "rests on: \"while replaying declaration 'Helper.bogus':\\n\
            (kernel) declaration type mismatch" &&
          has injectKernel.stdout "hide_spec\\u{202e}knil \\\"lli.tcejnI.giF\\\" :ko\\u{2066} \
            ok:\\u{a0}\\u{3000}\\u{200b}\\u{8}\\u{8}\\u{7f}\\u{1b}[2K\\u{1b}]0;title\\u{7}\
            \\u{feff}\\u{301}" &&
          has injectKernel.stdout "ok: \"Fig.InjectKernel.hide\" linked", injectKernel),
      ("audit: a package folder whose name has a line feed is quoted on its line",
        injectFolder.exitCode == 0 && notIll injectFolder &&
          has injectFolder.stdout "/.lake/packages/x\\nok: \\\"Fig.Inject.ill\\\" linked/.lake/\
            build/lib/lean\"", injectFolder),
      ("audit: module file names with a line feed and U+2028 are quoted where they are named",
        injectModule.exitCode != 0 && notIll injectModule &&
          has injectModule.stdout "/Bad\\u{2028}ok: \\\"Fig.Inject.ill\\\" linked.olean\" is not \
            an .olean file" &&
          has injectModule.stdout "\"\\u{ab}Odd\\nok: \\\"Fig.Inject.ill\\\" linked\\u{bb}\"",
        injectModule),
      ("audit: a manifest entry whose figure has a line feed in its name is quoted, and the \
        figure that it no longer lists is reported",
        injectManifest.exitCode == 1 &&
          linesStarting injectManifest.stdout "ok: \"Fig.Honest.fig\" linked" == [] &&
          has injectManifest.stdout "not registered: the manifest lists \"Fig.Honest.fig\\nok: \
            \\\"Fig.Honest.fig\\\" linked\"" &&
          has injectManifest.stdout "not listed: \"Fig.Honest.fig\" is a figure of the build that \
            the manifest does not list", injectManifest),
      ("audit: a package name with a line feed on the command line is quoted in the refusal",
        injectTrust.exitCode == 2 &&
          linesStarting injectTrust.stdout "ok:" == [] &&
          has injectTrust.stdout "=\"helper\\nok: \\\"Fig.Trusting.fig\\\" linked\"",
        injectTrust),
      ("audit: a figure of the build that the manifest does not list has a line, is counted, and \
        gives the exit code 1",
        unlisted.exitCode == 1 && has unlisted.stdout "ok: \"Fig.Honest.fig\" linked" &&
          has unlisted.stdout "not listed: \"Fig.Match.fig\" is a figure of the build that the \
            manifest does not list" && has unlisted.stdout " not-listed=1 ", unlisted),
      ("audit: a folder that is /, a folder of the system, a home folder or one that holds one, \
        one that holds the audit's Lean or its program, or the folder of temporary files is \
        refused before anything is read",
        broad.all (fun (_, o) => o.exitCode == 2 && !has o.stdout "confined:" &&
          has o.stdout "refused: --" && has o.stdout "The audit reads only the folders of a \
            project") &&
          broad.any (fun ((_, d), o) => d == "/" && has o.stdout "it is the folder /") &&
          broad.any (fun ((_, d), o) => d == home && has o.stdout "it is a home folder") &&
          broad.any (fun ((_, d), o) => d == "/Users" && has o.stdout "it holds the home folder") &&
          broad.any (fun ((_, d), o) => d == toolchainParent &&
            has o.stdout "it holds the Lean that the audit was built with") &&
          broad.any (fun ((_, d), o) => d == s!"{repo}/.lake" &&
            has o.stdout "it holds the audit's own program or its PILean"),
        (broad.find? fun (_, o) => o.exitCode != 2 || !has o.stdout "refused: --").map (·.2)
          |>.getD honest),
      ("audit: a manifest in a home folder is refused", homeManifest.exitCode == 2 &&
        has homeManifest.stdout "refused: the manifest's folder" &&
        has homeManifest.stdout "it is a home folder", homeManifest),
      ("audit: a variable of the dynamic loader, Lean, Lake or elan is refused and named; with \
        --self-check, which establishes nothing, they are allowed",
        envs.all (fun (v, o) => o.exitCode == 2 &&
          has o.stdout s!"refused: the environment sets \"{v}\"" && !has o.stdout "confined:") &&
          envSelf.exitCode == 0 && !has envSelf.stdout "the environment sets" &&
          envSelfLoader.exitCode == 0 && !has envSelfLoader.stdout "the environment sets",
        (envs.find? fun (_, o) => o.exitCode != 2).map (·.2) |>.getD envSelf)]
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

/-- Runs `cmd` with `args` as `runConfined` runs the confined process, with the environment `env`,
and gives its exit code and what it printed. -/
def relayed (cmd : String) (args : Array String) (env : Array (String × String) := #[]) :
    IO (UInt32 × String) := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let o : AuditOut := { stream := IO.FS.Stream.ofBuffer buf, counts := ← IO.mkRef {} }
  let code ← runConfined o cmd args 10 env
  return (code, String.fromUTF8! (← buf.get).data)

/-- The sandbox profile denies by default and allows no write, network, process or IPC operation;
a path is quoted so that it cannot end its string; a manifest's files are allowed one by one; the
first process prints only lines of the grammar from the confined process, and refuses a crash, a
line that does not follow the grammar, a missing summary and a summary that does not count the
lines; the confined process gets none of the first process's environment. -/
def confinementChecks : IO (Array (String × Bool)) := do
  let profile := confinementProfile "/a/b/pilean-audit" #["/lib/lean", "/p\"q"]
    #["/m/out/manifest.json", "/m/out/F/x.svg"]
  let allows := (profile.splitOn "\n").filter (·.startsWith "(allow")
  let kinds := allows.map fun l => ((l.drop 7).takeWhile (· != ' ')).toString
  let (crashed, crashedOut) ← relayed "/bin/sh" #["-c", "kill -SEGV $$"]
  let (silent, silentOut) ← relayed "/bin/sh" #["-c", "exit 1"]
  let (garbled, garbledOut) ← relayed "/bin/sh"
    #["-c", "printf 'figure: \"A.b\" linked, theorems none, trusted libraries none\\nok\\r: x\\n'"]
  let good := AuditLine.ok (.of "A.b") .linked
  let goodSummary := ((({} : AuditCounts).add .ok)).summary
  let (honest, honestOut) ← relayed "/bin/sh"
    #["-c", s!"printf '%s\\n%s\\n' '{good.render}' '{goodSummary}'"]
  let (miscounted, miscountedOut) ← relayed "/bin/sh"
    #["-c", s!"printf '%s\\n%s\\n%s\\n' '{good.render}' '{good.render}' '{goodSummary}'; exit 0"]
  let (envCode, envOut) ← relayed "/bin/sh" #["-c", "echo \"x$HOME$LEAN_PATH$TMPDIR\""]
    #[("TMPDIR", "/t")]
  return #[
    ("audit: the sandbox profile denies by default and allows only running the audit, reading and \
      the number of processors",
      (profile.startsWith "(version 1)\n(deny default)\n") &&
        kinds.all
          (["process-exec", "file-read*", "file-read-metadata", "sysctl-read"].contains ·) &&
        !has profile "file-write" && !has profile "network" && !has profile "process-fork" &&
        !has profile "mach" && !has profile "(allow default" &&
        has profile "(allow process-exec (literal \"/a/b/pilean-audit\"))" &&
        has profile "(subpath \"/p\\\"q\")" &&
        has profile "(allow sysctl-read (sysctl-name \"hw.ncpu\"))"),
    ("audit: a manifest and its files are allowed one by one, not their folder",
      has profile "(allow file-read* (literal \"/m/out/manifest.json\") \
        (literal \"/m/out/F/x.svg\"))" && !has profile "(subpath \"/m" &&
        has profile "(literal \"/m/out/F\")"),
    ("audit: the folders that hold an allowed path have their metadata readable, not their \
      contents",
      folderAncestors "/a/b/c" == #["/", "/a", "/a/b"] &&
        has profile
          "(allow file-read-metadata (literal \"/\") (literal \"/lib\") (literal \"/m\")" &&
        has profile "(literal \"/a\") (literal \"/a/b\"))"),
    ("audit: a confined process that crashes, or ends without a summary, gives a refusal (exit \
      code 2)",
      crashed == 2 && has crashedOut "refused: the confined process of the audit ended with the \
        exit code" && silent == 2 && has silentOut "refused: the confined process ended without \
        a summary" && grammarOk crashedOut crashed && grammarOk silentOut silent),
    ("audit: a line of the confined process that does not follow the grammar is not printed, and \
      gives a refusal that quotes it",
      garbled == 2 && !has garbledOut "\nok\r" &&
        has garbledOut "refused: the confined process printed a line that is not of the audit's \
          grammar: \"ok\\r: x\"" && grammarOk garbledOut garbled),
    ("audit: lines of the grammar with a summary that counts them pass, as a confined process that \
      a crafted file controls can print them; a summary that does not count them is refused",
      honest == 0 && grammarOk honestOut honest && has honestOut "ok: \"A.b\" linked" &&
        miscounted == 2 && has miscountedOut "does not count the lines that it printed" &&
        grammarOk miscountedOut miscounted),
    ("audit: the confined process gets only the variables that the first process passes",
      envCode == 2 && has envOut "grammar: \"x/t\"")]

/-- A text with every way of making a line, padding one or hiding text that the field must escape:
line feeds, carriage returns, U+2028, U+2029, U+0085, tabs, a run of spaces, quotes, backslashes,
an escape sequence, bidirectional and invisible characters, and the words of a line `ok`. -/
def hostile : String :=
  "a\nok: \"X\" linked\r\nok: \"X\" linked\u2028ok:\u2029ok:\u0085ok:\t\t        ok: \"X\" \
    linked \\\" \x1b[2K\u202Eknil\u2066\u200B\u00A0\u3000\u0301\uFEFF\x7F\x08"

/-- One value of each constructor of `Refusal`, with `u` in each of its texts. -/
def refusalSamples (u : Untrusted) : Array Refusal := #[
  .toolchainNotLean u u (.unreadable u), .toolchainNotLean u u (.notOlean u),
  .toolchainNotLean u u (.otherLean u u), .toolchainNotLean u u (.cut u),
  .pileanNotThose u, .pileanMissing u, .noSuchFolder .lib u, .noSuchFolder .project u,
  .broadFolder .lib u .root, .broadFolder .lib u .system, .broadFolder .lib u .home,
  .broadFolder .lib u (.holdsHome u), .broadFolder .lib u .holdsToolchain,
  .broadFolder .lib u .holdsAudit, .broadFolder .project u .holdsTemp, .toolchainRoot u u u, .pileanRoot u u u, .moduleTwice u u u,
  .ownCopy #[u, u] u, .noModule, .noFolder, .cannotImport u, .missingExtensions #[u],
  .trustBuiltin u u, .trustNoModule u u, .trustPackage u u u u, .trustFolders u u,
  .trustFigurePackage u u, .trustImports u u u u, .baseImport u, .classifyTime u 1,
  .classifyHeartbeats u 1 u, .kernelTime u 1, .manifestUnreadable u, .manifestNotAbsolute u,
  .manifestBroad u .home, .notConfined #[(.write u, none), (.read u, some u), (.bind, none),
    (.connect 1, none), (.spawn, some u)], .noSandbox, .controlInPath u, .environment #[u],
  .crashed 3, .wall 1, .garbled u, .summaryDiffers u, .noSummary]

/-- The index of the constructor of `r`. The match is exhaustive, so a new constructor does not
compile until it has an index, and `outputChecks` asks for a sample of every index. -/
def refusalIndex : Refusal → Nat
  | .toolchainNotLean .. => 0 | .pileanNotThose .. => 1 | .pileanMissing .. => 2
  | .noSuchFolder .. => 3 | .broadFolder .. => 4 | .toolchainRoot .. => 5 | .pileanRoot .. => 6
  | .moduleTwice .. => 7 | .ownCopy .. => 8 | .noModule => 9 | .noFolder => 10
  | .cannotImport .. => 11 | .missingExtensions .. => 12 | .trustBuiltin .. => 13
  | .trustNoModule .. => 14 | .trustPackage .. => 15 | .trustFolders .. => 16
  | .trustFigurePackage .. => 17 | .trustImports .. => 18 | .baseImport .. => 19
  | .classifyTime .. => 20 | .classifyHeartbeats .. => 21 | .kernelTime .. => 22
  | .manifestUnreadable .. => 23 | .manifestNotAbsolute .. => 24 | .manifestBroad .. => 25
  | .notConfined .. => 26 | .noSandbox => 27 | .controlInPath .. => 28 | .environment .. => 29
  | .crashed .. => 30 | .wall .. => 31 | .garbled .. => 32 | .summaryDiffers .. => 33
  | .noSummary => 34

/-- One value of each constructor of `AuditLine`, with `u` in each of its texts, and every
`Problem`, `Difference` and `Refusal`. -/
def lineSamples (u : Untrusted) : Array AuditLine :=
  let src := #[ClaimSource.manifest u, .record u]
  #[.header u 1, .lean u u, .pilean u, .confined, .unconfined,
    .confinement #[.write u, .bind, .connect 1, .spawn, .read u], .selfCheckOwn, .selfCheckGiven,
    .notUsed u, .folder u, .notRead (.unreadable u), .notRead (.tooLarge u 1),
    .notReadMore 1,
    .loaded 1 1 1 1, .notRun 2 #[u], .trusted u u u, .kernel 1 1, .notClassified u,
    .figure u .linked (some #[u, u]) (some #[u]), .figure u .refusedIllustration none none,
    .notEstablished u (.recordModule u u), .notEstablished u (.recordFile u u),
    .notEstablished u (.authorTrust u u u), .notEstablished u (.restsOn u),
    .notEstablished u (.kernelRefuses u), .notEstablished u (.axiom_ u u),
    .notEstablished u (.noDeclaration u), .refusedLink u u, .established u, .statement u u,
    .axioms u #[u, u], .axioms u #[], .trustedLibraries #[u], .notChecked,
    .notRegistered u u, .notListed u, .ok u .partialStatement, .checkerNote u u,
    .difference none (.manifestInvalid u), .difference (some u) (.recordMissing u),
    .difference (some u) (.recordUnreadable u u)] ++
    src.flatMap (fun s => #[.difference (some u) (.standing s (some u) .conditional),
      .difference (some u) (.standing s none .illustration),
      .difference (some u) (.theorems s (some #[u]) none),
      .difference (some u) (.trusted s none (some #[u, u])),
      .difference (some u) (.refused s true false)]) ++
    (refusalSamples u).map .refused

/-- The index of the constructor of `l`, as `refusalIndex` for `Refusal`. -/
def lineIndex : AuditLine → Nat
  | .header .. => 0 | .lean .. => 1 | .pilean .. => 2 | .confined => 3 | .unconfined => 4
  | .confinement .. => 5 | .selfCheckOwn => 6 | .selfCheckGiven => 7
  | .notUsed .. => 8 | .folder .. => 9 | .notRead .. => 10 | .notReadMore .. => 11
  | .loaded .. => 12 | .notRun .. => 13 | .trusted .. => 14 | .kernel .. => 15
  | .notClassified .. => 16 | .figure .. => 17 | .notEstablished .. => 18
  | .refusedLink .. => 19 | .established .. => 20 | .statement .. => 21 | .axioms .. => 22
  | .trustedLibraries .. => 23 | .notChecked => 24 | .difference .. => 25
  | .notRegistered .. => 26 | .notListed .. => 27 | .ok .. => 28 | .checkerNote .. => 29
  | .refused .. => 30

/-- True if every character of `s` is printable ASCII. -/
def printableAscii (s : String) : Bool := s.all fun c => 0x20 ≤ c.val && c.val ≤ 0x7E

/-- The quoted field (`Untrusted.quoted`) and the lines (`AuditLine.render`), on every character
and on hostile texts: a field is printable ASCII, is one field to a reader of the grammar, and
escapes what can make or pad a line; every line follows the grammar with its own tag; and no text
gives a line a tag of its own. -/
def outputChecks : IO (Array (String × Bool)) := do
  -- every character, alone and after a space
  let mut everyChar := true
  for v in [0:0x110000] do
    if 0xD800 ≤ v && v ≤ 0xDFFF then continue
    let c := Char.ofNat v
    for t in [c.toString, " " ++ c.toString ++ "\"", "\\" ++ c.toString] do
      let q := (Untrusted.of t).quoted
      let cs := q.toList.toArray
      unless printableAscii q && quotedFieldEnd? cs 0 == some cs.size do everyChar := false
  let samples := #["", "A.b", hostile, String.ofList (List.replicate 70000 'x'),
    String.ofList (List.replicate 100 ' ')]
  let lines := samples.flatMap fun s => lineSamples (.of s)
  let rendered := lines.map fun l => (l, l.render)
  let refusalsCovered := (List.range 35).all fun i =>
    (refusalSamples (.of "")).any (refusalIndex · == i)
  let linesCovered := (List.range 31).all fun i => (lineSamples (.of "")).any (lineIndex · == i)
  return #[
    ("audit output: every character in a quoted field is written as printable ASCII, and the field \
      reads as one field", everyChar),
    ("audit output: a field writes a line feed, a carriage return, a tab and a quote as escapes, \
      and a run of spaces with escapes after its first space",
      (Untrusted.of "a\nb\rc\td\"e\\f").quoted == "\"a\\nb\\rc\\td\\\"e\\\\f\"" &&
        (Untrusted.of "a   b").quoted == "\"a \\u{20}\\u{20}b\"" &&
        (Untrusted.of "\u2028\u2029\u0085\u202E\x1b").quoted ==
          "\"\\u{2028}\\u{2029}\\u{85}\\u{202e}\\u{1b}\""),
    ("audit output: a field longer than its bound is cut, and says how much is left out",
      (Untrusted.of (String.ofList (List.replicate (Untrusted.maxShown + 3) 'x'))).quoted.endsWith
        "x\" (and 3 more characters)"),
    ("audit output: the samples have every constructor of the lines and of the refusals",
      refusalsCovered && linesCovered),
    ("audit output: every line, with hostile texts in each field, follows the grammar with its own \
      tag, and has no control character",
      rendered.all fun (l, r) => auditLineTag? r == some l.tag &&
        r.all (fun (c : Char) => c.val ≥ 0x20) && r.startsWith l.tag.lead),
    ("audit output: no text makes a line that starts as another line: only a line ok starts with \
      `ok:`, and every line has one line feed, at its end, when printed",
      rendered.all fun (l, r) => (r.startsWith "ok:") == (l.tag == .ok) &&
        !r.any (fun (c : Char) => c == '\n' || c == '\r' || c.val == 0x2028 || c.val == 0x2029 ||
          c.val == 0x85)),
    ("audit output: the summary reads back as the counts and the exit code it was made from",
      let c : AuditCounts := { figures := 3, ok := 2, established := 1, differences := 1 }
      auditSummary? c.summary == some (c, 1) && auditLineTag? c.summary == some .summary &&
        auditSummary? (c.summary ++ " ") == none &&
        auditLineTag? "summary: figures=1" == none),
    ("json: the writer escapes line feeds, the separators U+2028 and U+2029, control and \
      bidirectional characters, and the reader reads the text back",
      let e := PILean.Trust.Json.escape hostile
      (match PILean.Trust.Json.parse ("\"" ++ e ++ "\"").toUTF8 with
        | .ok (PILean.Trust.Json.str t) => t == hostile
        | _ => false) && !e.any (fun c => PILean.Trust.Json.escapedAsHex c || c == '\n') &&
        has e "\\u2028" && has e "\\u202e" && has e "\\u001b"),
    ("standing words: the JSON object of the labels and texts reads as JSON",
      (PILean.Trust.Json.parse standingWordsJson.toUTF8) matches .ok (.obj _)),
    ("audit output: a line with an unknown tag, a bare quote, a bad escape, a control character or \
      a text outside a field with a backslash does not follow the grammar",
      [ "okay: \"x\"", "ok: \"x", "ok: \"\\q\"", "ok: \"a\" \x1b", "ok: a\\b", "ok \"x\"",
        "  ok: \"x\" linked", "established: \"x\"", "ok: \"\u00e9\""].all
        (auditLineTag? · == none))]

/-- The command for auditing PILean's gallery, as `docs/TRUST.md` writes it in its section "The
audit": the line that starts with `.lake/build/bin/pilean-audit --lib`. -/
def galleryCommand : IO (Option (Array String)) := do
  let doc ← IO.FS.readFile ("docs" / "TRUST.md")
  let some line := (doc.splitOn "\n").find? (·.startsWith ".lake/build/bin/pilean-audit --lib")
    | return none
  return some ((line.splitOn " ").filter (!·.isEmpty)).toArray

/-- The gallery's audit, run from the repository's root as `docs/TRUST.md` writes it: every figure
that `pilean-build` renders is classified again, and every standing with a theorem is
established. -/
def galleryChecks : IO (Array (String × Bool)) := do
  let some cmd ← galleryCommand | return #[("audit: docs/TRUST.md gives the gallery's command",
    false)]
  let o ← IO.Process.output { cmd := cmd[0]!, args := cmd.extract 1 cmd.size }
  let figures := linesStarting o.stdout "figure: \"PILeanTest."
  let established := linesStarting o.stdout "  established: "
  let ok := o.exitCode == 0 && has o.stdout "confinement: checked inside the confined process" &&
    figures.length == 47 && established.length == 36 && grammarOk o.stdout o.exitCode &&
    has o.stdout "summary: figures=47 ok=47 established=36 not-established=0 differences=0 \
      not-registered=0 not-listed=0 refused-links=0 not-classified=0 refusals=0 exit=0"
  unless ok do IO.eprintln s!"{cmd}: exit {o.exitCode}\n{o.stdout}{o.stderr}"
  return #[(s!"audit: the gallery's command of docs/TRUST.md classifies its 47 figures again and \
    establishes the 36 standings with a theorem ({" ".intercalate cmd.toList})", ok)]

end PILeanTest.AuditChecks
