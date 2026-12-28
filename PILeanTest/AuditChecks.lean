/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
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
  trusts a library, a figure whose value uses a `match`, a statement that takes the classification
  almost forever, a theorem that rests on a fact of a trusted library whose proof uses an axiom, two
  theorems of one recorded name linked to one figure (a public one that is no equation of the figure
  and a private one that the kernel never checked), a private linked theorem, two pictures with an
  axiom and an instance of `Decidable` of the author for the checks of a picture (`Fig.Decide`, also
  with a manifest changed to claim `linked`), four pictures whose marks are drawn so that they are
  not seen (`Fig.Invisible`), six pictures of the second review whose marks are covered, collapsed
  or pushed away (`Fig.Cover`), a picture whose mark only the render check finds (`Fig.Unseen`), a
  picture whose compiled code a command replaced by the code of another picture (`Fig.Swap`),
  pictures over the field of the regular heptagon (`Fig.Heptagon`), one of them drawn by an
  instance of the author (`Fig.HeptagonOwn`), pictures of several panels (`Fig.Panels`), and a
  picture whose compiled code a command replaced by code that prints lines of the audit's output
  (`Fig.Run`), a statement whose reduction is a recursion of `2 ^ 64` steps written out, two pairs
  of figures whose names are written alike, and a module of the second package with a record in the
  layout of an earlier PILean. The audit runs from this repository's build, on the fixture's
  `.olean` folders, with the variable `TMPDIR` set to an empty folder and a TCP listener of the test
  on `127.0.0.1` named by `PILEAN_AUDIT_PROBE_PORT`. Every run is confined: the confined process
  says that the sandbox denied each of its probes, no probe leaves a file in that folder, and the
  listener gets no connection. The same process started without the sandbox refuses before it reads
  a file of the project, and its probe reaches the listener. Folders that the audit refuses before
  it imports anything are checked too. Runs are stopped while the confined process works, with
  `SIGKILL`, `SIGTERM`, `SIGINT`, `SIGHUP`, `SIGQUIT` and `SIGSTOP` to the first process: the
  confined process ends each time, and no process of the audit is left. The run that these use
  (`Fig.Slow`) lasts far longer than the time in which the confined process must end.
* `totalMainChecks`: an error in the middle of a run is a line `refused` and the summary.
* `writerChecks`: on the compiled program, no constant that `pilean-audit` reaches writes to the
  standard output or error, panics, traces or ends the process, except the emitter (`AuditOut`).
* `walkChecks`, `probeChecks`, `folderRuleChecks`: the walk of a folder of `.olean` files with its
  bounds and failures, the probes' reading of a denial, the rules for the folders that the audit
  reads, and the names of the environment.
* `boundaryChecks`: the audit on folders, names, links, manifests and variables that an author
  controls (`boundaryRuns`), each run's output read as a reader reads it.
* `selfCheckChecks`: a run with the project's own copy of PILean.
* `confinementChecks`: the sandbox profile, and what the first process prints of a stand-in for the
  confined process: a crash, a line that does not follow the grammar, a line of the first process, a
  line after the summary, a character outside a field, anything on the standard error.
* `galleryChecks`: the command that `docs/TRUST.md` gives for auditing PILean's gallery, run as it
  is written.

`PILeanTest.AuditRelay` holds the checks of the relay, the grants, the identity, the bounds of the
output, the end of a run and the names of records (groups `relay`, `property`, `grants`,
`identity`, `bounds`, `stop`, `records`).

## Mutations

Each protection of the audit has a check that fails when the protection is taken out. To confirm
it, make one change of the list below, build `pilean-test` and `pilean-audit`, run
`lake env .lake/build/bin/pilean-test --audit-checks GROUP` (`--audit-checks` alone runs every
group), see the named check fail, and undo the change.

Each change, its group, and the check that must fail:

* `Untrusted.fieldChar`: a space after a space written as it is (group `output`): "a field writes a
  line feed, …"
* `Untrusted.fieldChar`: U+0085 written as it is (group `output`): "every character in a quoted
  field is …"
* `Untrusted.quoted`: no note when a field is cut (group `output`): "a field longer than its bound
  is cut, …"
* `auditTextChar`: every character above U+009F accepted (group `output`): "a line with an unknown
  tag, a bare quote, …"
* `workLineTag?`: the tags of the first process accepted (group `output`): "the tags of the first
  process and of the work are apart: …"
* `AuditCounts.exitCode`: 0 when no figure was found (group `output`): "the summary reads back as
  the counts …"
* `auditMainOn`: an error of the system thrown on, not caught (group `total`): "an error of the
  system in the middle of a run is a refusal …"
* `oleanFilesWith`: the bound on depth not checked (group `walk`): "folders deeper than the bound
  are a problem"
* `probeOutcome`: every error taken as a denial (group `probes`): "a connection refused because
  nothing listens …"
* `broadFolder?`: the home folder not refused (group `folders`): "/, a system folder, …"
* `privateHomeFolders`: `Library` left out (group `folders`): "on this machine, /var/root and
  /private/var/db are refused …"
* `toolVariable`: `LEAN` left out (group `folders`): "every word NAME=VALUE of ps -E names a
  variable"
* `runConfined`: the summary of the confined process not compared (group `confinement`): "lines of
  the work with a summary that counts them pass, …"
* `runConfined`: the standard error of the confined process not checked (group `confinement`):
  "anything that the confined process writes to its standard error is a refusal, quoted"
* `projectLibs`: a build folder outside the project accepted (group `boundary`): "a build folder
  that a symbolic link leads outside the project is refused, …"
* `planAudit`: a manifest that is a symbolic link accepted (group `boundary`): "a manifest that is a
  symbolic link is refused, …"
* `startEnvironmentNames`: the environment not read with `ps -E` (group `boundary`): "every
  variable whose name starts with DYLD_ is refused, …"
* `auditRun`: no line `not audited` (group `boundary`): "a run of some modules names the modules of
  the folders that it did not import, …"
* `projectLibs`, `planAudit`, `confinedFolders`, `auditRun`: a folder kept twice when two
  packages resolve to it (group `boundary`):
  "two packages of a project that are one folder are read once"
* `runConfined`: the standard error written with `IO.FS.writeFile "/dev/stderr"` (group
  `writers`): "no constant that pilean-audit reaches writes a file, …"
* `auditFirst`: a process started with `IO.Process.spawn` that inherits the standard output
  (group `writers`): "only runPiped and startPiped start a process, …"
* `auditMainOn`: `auditFirst` run after the top-level `try` (group `total`): "an error of the
  system at the first and the last action of each kind, …"
* `manifestFiles`: each listed path granted as it is, without `listedFile` (group `grants`):
  "a manifest's file is granted only as a regular file with one name …"
* `ChildOutput.feed`, `ChildOutput.take`: bytes that pass `maxAuditLineBytes` handed to `take` as a
  line, and `take` without its bound (group `relay`): "an over-long line that forges lines ok at
  every alignment …"
* `childVerdict`: the lines kept before a problem of the output printed (group `relay`): "a valid
  line after a garbled one is not printed, …"
* `childVerdict`: the lines kept printed after a crash or without a summary (group `relay`): "valid
  lines and then a crash print no line …"
* `ChildOutput.close`: bytes after the last line feed ignored (group `relay`): "output that ends
  inside a line is refused, …"
* `Untrusted.list`: every text listed (group `fixture`): "a manifest entry that claims 60 long
  theorems …"
* `auditModuleFiles`: a module whose file cannot be read left out (group `grants`): "a damaged
  .olean file is a refusal …"
* `folderUse`: a folder with modules of PILean's library and of another library left out (group
  `grants`): "a build folder with a module of PILean's library and of another library is refused,
  …"
* `oleanFilesWith`: the number of names of a file not checked (group `grants`): "a hard link in a
  build folder is refused and named, …"
* `lakefile.lean`: the inputs of `PILeanEmbedded` left out (group `identity`): "after a change to a
  source file that changes no .olean file, …"
* `sourcesCheck`: no refusal (group `identity`): "a change to the sources after the build is
  refused at run time"
* `auditMainOn`: `sourcesCheck` not run before `auditFirst` (group `identity`): "a run of the
  audit, not only --identity, refuses after a change to the sources, …"
* `auditMainOn`: `--identity` without `sourcesCheck` (group `identity`): "a change to the sources
  after the build is refused at run time"
* `auditRun`: the identity of PILean's `.olean` files not compared (group `total`): "the work
  refuses, before it reads a folder of the project, when the .olean files of PILean's library …"
* `figureStandingDecls`: two theorems of one recorded name not refused (group `fixture`): "two
  theorems linked to one figure under one recorded name, …"
* `figureStandingDecls`, `auditFigure`: that refusal taken out, and the declarations found again
  from the recorded names, the first link of each name (group `fixture`): the same check
* `auditConfined`: `confinedWatch` not started (group `fixture`): "when the first process is
  stopped with SIGKILL, …"
* `runConfined`: the signals not watched (group `fixture`): "a signal that asks the first process
  to end …"
* `runConfinedWith`: the confined process stopped with `Child.kill`, not with `killGroup` (group
  `stop`): "at the bound on the whole run, a stand-in that ignores SIGTERM …". The Lean of this
  package sends `SIGKILL` to the group in `Child.kill` too, so the processes end either way; the
  check also requires the run of `/bin/kill -KILL` on the group.
* `runConfinedWith`: no stop at the bound on the whole run (group `stop`): the same check
* `runConfinedWith`: the wait for the output's end without the bound (group `stop`): "a process
  that keeps the output open after the stand-in ended …"
* `runConfinedWith`: a problem of the output not acted on while the confined process runs (group
  `relay`): "an over-long line that forges lines ok at every alignment …"
* `runConfinedWith`: the confined process started without `env -i` (group `confinement`): "the
  confined process gets only the variables that the first process passes"
* `childVerdict`: the summary's exit code and the exit status not compared (group `stop`): "a
  summary whose exit code is not the exit status of the confined process, …"
* `childVerdict`: the standard error not looked at (group `confinement`): "anything that the
  confined process writes to its standard error is a refusal, quoted"
* `ChildOutput.take`: a line after the summary kept (group `confinement`): "a line after the
  confined process's summary, …"
* `ChildOutput.take`: the summary also kept as a line (group `confinement`): "lines of the work
  with a summary that counts them pass, …"
* `ChildOutput.take`, `ChildOutput.feed`: the bound of a line one byte higher (group `bounds`): "the
  first process keeps a line of exactly the most bytes of a line …"
* `ChildOutput.take`: the bound of the lines one line higher (group `bounds`): "the first process
  keeps one line fewer than the most lines of a run, …"
* `ChildOutput.take`: the bound of the bytes one byte higher (group `bounds`): "the first process
  keeps lines of exactly the most bytes of a run, …"
* `AuditOut.emitText`: the bound of a line one byte higher (group `bounds`): "a process of the
  audit prints a line of exactly the most bytes of a line; …"
* `AuditOut.emitText`: the budgets of lines and bytes not checked (group `bounds`): "the confined
  process prints exactly the lines of its budget, …" and "… the bytes of its budget, …"
* `listedFile`: a listed file with more than one name granted (group `grants`): "a manifest's file
  is granted only as a regular file with one name …"
* `planAudit`: a manifest with more than one name accepted (group `grants`): "a manifest that has
  a second name (hard link) is refused …"
* `oleanFilesWith`: an entry that is not a regular file or a folder accepted (group `grants`): "a
  symbolic link, a FIFO and a socket in a build folder are refused and named"
* `auditFirst`: a path with a control character passed on (group `fixture`): "a package folder
  whose name has a line feed is quoted …"
* `auditConfined`: the probes' outcome not acted on (group `fixture`): "the confined process's
  program started without the sandbox refuses …"
* `auditModuleFiles`: a module with a root of Lean's libraries accepted (group `fixture`): "a
  folder with a module of a root of Lean is refused"
* `auditRun`: a module in two folders imported (`twiceImported?` not asked) (group `boundary`): "a
  module in two folders that the run does not import, …"
* `auditModuleFiles`: a module in two folders refused at once (group `boundary`): the same check
* `projectLibs`: a regular file in `.lake/packages` taken as a package (group `boundary`): "a
  regular file in the folder of packages, …"
* `projectLibs`: a FIFO in `.lake/packages` not refused as an entry (group `boundary`): the same
  check
* `projectLibs`: `packageSubDirs` not read (group `boundary`): "the build folder of a package in a
  folder below its clone …"
* `Refusal.render`: no remedy for a file of another Lean (group `boundary`): "a file that another
  Lean wrote, left in a build folder, …"
* `clonedPackageDir`: the name with its guillemets (group `records`): "the folder of a package
  that Lake clones is named without the guillemets …"
* `escapedInList`: U+007F to U+009F not escaped (group `records`): "a record's list of theorems
  escapes the control characters U+007F to U+009F …"
* `namesOk`: the shape not asked (group `records`): "the reader of a source record refuses a
  declaration and a theorem …"
* `Source.ofFields`: the shape of the module and the declaration not asked (group `records`): the
  same check
* `Manifest.parse`: the shape of the module and the declaration not asked (group `records`): "the
  reader of a manifest refuses a declaration, a theorem and a trusted library …"

* `auditRun`: two registered figures that are written alike not refused before the
  classification (group `fixture`): "two figures that are different declarations whose names are
  written alike, …"
* `auditRun`: no refusal of such figures at all, with the kernel's result of a figure kept under
  its `Name` or given to every figure of its text (group `fixture`): the same check
* `checkFiguresAlike`: no refusal (group `fixture`): "the fixture builds" (the fixture requires
  that `figures%` fails)
* `auditRun`: the layout of the records not checked (group `fixture`): "a module with records of
  figures in the layout of an earlier PILean …"
* `weakTheoremExt`: the name without the layout (group `records`): "the extensions of PILean's
  figures and links have the number of their layout …"
* `headForm`: the head reduced by the elaborator's `whnf`, not by the kernel (group `fixture`):
  "at the default bounds, a statement whose reduction is a recursion of 2^64 steps, …"
* `runConfinedWith`: no stop of the confined process on a signal (group `stop`): "on a signal
  that asks the first process to end, a stand-in that would run on …"
* `runConfinedWith`: the stop on a signal without its fall-back (group `stop`): "when the stop of
  the group fails on such a signal, …"
* `endSignals`: without `SIGHUP`, or without `SIGQUIT` (group `fixture`): "a signal that asks the
  first process to end …"
* `confinedWatch`: no end at the end of the standard input (group `fixture`): "when the first
  process is stopped with SIGKILL, …"
* `confinedWatch`: no end after the bound on the whole run (group `fixture`): "when the first
  process is stopped (SIGSTOP) …"
* `auditMainOn`: the confined process not ended after its summary (group `fixture`): every
  confined run then lasts to its bound, and the run of the group does not end in its time
* `auditFigure`: the declarations made again from the recorded names (group `fixture`): "a linked
  theorem that is private is established, …"
* `auditRun`: the recorded names compared with the full names (group `fixture`): the same check
* `auditRun`: `twiceImported?` not asked after the import (group `boundary`): "a module in two
  folders that the run names no module of, and reaches only through an import, …"
* `packageSubDirs`: a `subDir` with `..` followed (group `boundary`): "the build folder of a
  package in a folder below its clone …"
* `packageSubDirs`: a manifest of Lake that is a symbolic link read (group `boundary`): "a
  project's manifest of Lake that is a symbolic link is refused …"
* `Source.validate`: the shape of the module and the declaration not asked (group `records`): "a
  writer of source records refuses a module and a declaration …"
* `standingOk`: the shape of a trusted library not asked (group `records`): "the reader of a
  manifest refuses a declaration, a theorem and a trusted library …"
* `unescapeListName`: U+007F to U+009F as they are refused (group `records`): "a record's list of
  theorems escapes the control characters …"
* `nameShaped`: empty guillemets accepted (group `records`): "a text has the shape of a Lean name
  only as components …"

On the present code, each of the changes from "`runConfined`: the standard error written with
`IO.FS.writeFile "/dev/stderr"`" to the end of the list makes its check fail: the run of the named
group ends with the exit code 1 and names the check, or does not end in its time where the entry
says so. Four more changes were tried and change no behavior that a run can show: the check of
`twiceImported?` before the import taken out (the check after the import gives the same refusal);
the statement read from the imported environment and not from the kernel's (they hold one
declaration); and two requirements that hold by construction taken out (the names of the standing
against the classified declarations in `auditFigure`; a statement for each theorem in `auditRun`).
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
    #["PILean.lean", "PILeanTest/Audit.lean", "lakefile.lean", "lean-toolchain",
      ".lake/build/leantex/BUILD"]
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
  let clean := match ← toolVariablesSet AuditSys.real with
    | .ok vs => vs.map (·, none)
    | .error _ => #[]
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
    | some (.work .summary) | none => return false
    | some t => counts := counts.add t
  match auditSummary? last with
  | some (c, x) => return c == counts && x == code.toNat && counts.exitCode == code
  | none => return false

/-- True if the run wrote nothing to its standard error, and its standard output follows the grammar
and ends with its summary (`grammarOk`): every byte of both streams is a line of the audit. -/
def streamsOk (o : IO.Process.Output) : Bool :=
  o.stderr.isEmpty && grammarOk o.stdout o.exitCode

/-- The lines of `out` that start with `lead`. -/
def linesStarting (out lead : String) : List String :=
  (out.splitOn "\n").filter (·.startsWith lead)

/-- True if `s` contains `part`. -/
def has (s part : String) : Bool := (s.splitOn part).length > 1

/-- The lakefile of a fixture package. -/
def lakefileOf (pkg lib : String) (reqs : List String) : String :=
  "import Lake\nopen Lake DSL\n" ++ s!"package {pkg}\n" ++ String.join reqs ++
    s!"lean_lib {lib} where\n  globs := #[.submodules `{lib}]\n"

/-- The environment of every Lake process that the tests start: git may use local files only, so
that a build which would fetch a package from the network fails instead (the tests need no
network). -/
def noNetwork : Array (String × Option String) := #[("GIT_ALLOW_PROTOCOL", some "file")]

/-- Arguments for copying a file or tree into a fresh audit fixture. Copy links as links.
On macOS, ask `cp` to clone the files when the filesystem supports it. -/
def fixtureCopyArgs (src dst : System.FilePath) : Array String :=
  let flags := if System.Platform.isOSX then #["-c", "-R", "-P"] else #["-R", "-P"]
  flags ++ #[src.toString, dst.toString]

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

/-- The confined process of the first process `pid`: the process whose parent is `pid` and whose
command line has `--confined`, once `/bin/ps` lists one, within `secs` seconds. The other processes
that the first process starts, such as `/bin/ps`, are not it. -/
def childOf (pid : UInt32) (secs : Nat) : IO (Option String) := do
  for _ in [0:secs * 10] do
    let o ← IO.Process.output { cmd := "/bin/ps", args := #["-axo", "pid=,ppid=,command="] }
    for l in o.stdout.splitOn "\n" do
      match (l.splitOn " ").filter (!·.isEmpty) with
      | c :: parent :: command =>
        if parent == toString pid && command.contains "--confined" then return some c
      | _ => pure ()
    IO.sleep 100
  return none

/-- True if a process with the id `pid` exists and has not ended: a process that has ended and
that its parent has not yet waited for (state `Z`) does not count. -/
def alive (pid : String) : IO Bool := do
  let o ← IO.Process.output { cmd := "/bin/ps", args := #["-p", pid, "-o", "stat="] }
  return o.exitCode == 0 && !o.stdout.trimAscii.isEmpty && !o.stdout.trimAscii.startsWith "Z"

/-- True once no process with the id `pid` exists, within `secs` seconds. -/
def goneWithin (pid : String) (secs : Nat) : IO Bool := do
  for _ in [0:secs * 10] do
    unless ← alive pid do return true
    IO.sleep 100
  return false

/-- What `interruptedRun` saw. -/
structure Interrupted where
  /-- What the first process printed, and its exit code. -/
  first : IO.Process.Output
  /-- True if the first process had a confined process that still ran when the signal was
  sent. -/
  started : Bool
  /-- True if the confined process ended within 10 seconds after the signal. -/
  ended : Bool

/-- Starts `pilean-audit` with `args` (a run whose work does not end by itself), waits for its
confined process, sends the first process the signal `sig`, and says what happened
(`Interrupted`): whether the confined process ended within `wait` seconds. After `STOP`, which the
first process cannot handle, the first process is continued once the wait is over. A confined
process that did not end is stopped here, by its id. -/
def interruptedRun (args : Array String) (cwd : System.FilePath)
    (env : Array (String × Option String)) (sig : String) (wait : Nat := 10) :
    IO Interrupted := do
  let clean := match ← toolVariablesSet AuditSys.real with
    | .ok vs => vs.map (·, none)
    | .error _ => #[]
  let p ← IO.Process.spawn {
    cmd := (← auditProgram).toString, args, cwd, env := clean ++ env
    stdin := .null, stdout := .piped, stderr := .piped }
  let out ← IO.asTask p.stdout.readToEnd (prio := .dedicated)
  let child ← childOf p.pid 30
  -- the confined process passes its probes and starts its work
  IO.sleep 3000
  let running ← match child with
    | some c => alive c
    | none => pure false
  discard <| IO.Process.output { cmd := "/bin/kill", args := #[s!"-{sig}", toString p.pid] }
  if sig == "STOP" then
    -- the first process cannot act: the confined process must end by itself after its bound
    let ended ← match child with
      | some c => goneWithin c wait
      | none => pure false
    discard <| IO.Process.output { cmd := "/bin/kill", args := #["-CONT", toString p.pid] }
    let code ← p.wait
    let text := match out.get with
      | .ok t => t
      | .error _ => ""
    let first : IO.Process.Output := { exitCode := code, stdout := text, stderr := "" }
    return { first, started := running, ended }
  let code ← p.wait
  let text := match out.get with
    | .ok t => t
    | .error _ => ""
  let first : IO.Process.Output := { exitCode := code, stdout := text, stderr := "" }
  let some c := child | return { first, started := false, ended := false }
  let ended ← goneWithin c wait
  unless ended do discard <| IO.Process.output { cmd := "/bin/kill", args := #["-KILL", c] }
  return { first, started := running, ended }

/-- The real folders used by the audit, including the home selected by the test environment. -/
private def auditFolders : IO Protected := do
  let build : AuditBuild := {
    identity := "", sources := 0, lean := "", toolchainDir := buildToolchainDir
    pileanDir := buildPileanDir, leantexDir := buildLeantexDir }
  protectedFolders AuditSys.real build (← auditProgram).toString

/-- Each rejected folder has its own diagnostic. A toolchain in another home triggers the
home rule before the toolchain rule. -/
private def broadChecks (repo tmp markers probeDir : System.FilePath)
    (probeEnv : Array (String × Option String)) :
    IO (Array (String × Bool × IO.Process.Output)) := do
  let real ← auditFolders
  let home := real.home.getD "/private/var/root"
  let parent := ((System.FilePath.mk real.toolchain).parent.map (·.toString)).getD "/"
  let reason := match real.otherHomes.find? (isInside · parent) with
    | some h => s!"it is in the home folder {(Untrusted.of h).quoted} of another user"
    | none => "it holds the Lean that the audit was built with"
  let cases := #[("--lib", "/", "it is the folder /"),
    ("--lib", "/Users", "it holds the home folder"),
    ("--lib", home, "it is a home folder"), ("--project", home, "it is a home folder"),
    ("--lib", "/System/Library", "it is a folder of the system"),
    ("--lib", "/private/tmp", "it is a folder of the system"),
    ("--lib", parent, reason),
    ("--lib", s!"{repo}/.lake", "it holds the audit's own program or its PILean"),
    ("--lib", probeDir.toString, "it is the folder of temporary files (TMPDIR) or holds it")]
  cases.mapM fun (flag, dir, expected) => do
    let o ← audit #[flag, dir, "--module", "Fig.Honest"] tmp markers probeEnv
    let ok := o.exitCode == 2 && !has o.stdout "confined:" &&
      has o.stdout s!"refused: {flag} " && has o.stdout expected &&
      has o.stdout "The audit reads only the folders of a project"
    return (s!"audit: refuse {flag} {(Untrusted.of dir).quoted} because {expected}", ok, o)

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
    -- PILean's packages (LeAnTeX) with their builds, so that the fixture's build fetches nothing
    IO.FS.createDirAll (tmp / "fig" / ".lake")
    let cp ← IO.Process.output {
      cmd := "/bin/cp"
      args := fixtureCopyArgs (repo / ".lake" / "packages") (tmp / "fig" / ".lake" / "packages") }
    unless cp.exitCode == 0 do
      IO.eprintln (cp.stdout ++ cp.stderr)
      return #[("audit: the fixture gets PILean's packages", false)]
    IO.FS.writeFile (tmp / "helper" / "lakefile.lean") (lakefileOf "helper" "Helper" [])
    IO.FS.writeFile (tmp / "fig" / "lakefile.lean") (lakefileOf "fig" "Fig"
      [s!"require pilean from \"{repo}\"\n", "require helper from \"../helper\"\n"])
    let lake := (← IO.getEnv "LAKE").getD "lake"
    let built ← IO.Process.output {
      cmd := lake, args := #["build", "Fig"], cwd := tmp / "fig"
      env := noNetwork.push ("PILEAN_AUDIT_MARKER_DIR", some markers.toString) }
    unless built.exitCode == 0 do
      IO.eprintln (built.stdout ++ built.stderr)
      return #[("audit: the fixture builds", false)]
    -- the project requires PILean by its path, as the manual and `verso/` do: a term of PILean's
    -- that names LeAnTeX's folder for the audit, elaborated here, names the folder of PILean's own
    -- workspace, not the project's copy of LeAnTeX
    let printer := tmp / "leantexDir.lean"
    IO.FS.writeFile printer
      "import PILean.Trust.AuditSources\n#eval IO.println build_leantex_dir%\n"
    let printed ← IO.Process.output {
      cmd := lake, args := #["env", "lean", printer.toString], cwd := tmp / "fig"
      env := noNetwork }
    let ownLeantex ← IO.FS.realPath (repo / ".lake" / "packages" / "leantex" / ".lake" / "build" /
      "lib" / "lean")
    -- the fact that a theorem of the figure's package rests on now uses an axiom of its library
    IO.FS.writeFile (tmp / "helper" / "Helper" / "Fact.lean") factWithAxiom
    let rebuilt ← IO.Process.output {
      cmd := lake, args := #["build", "Helper.Fact", "Helper.OldLayoutEntry"],
      cwd := tmp / "helper", env := noNetwork }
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
    -- each run is bounded far below the default wall (3600 s), so that a run that does not end
    -- (a confined process that never stops) fails the check soon instead of hanging the tests
    let run := fun (args : Array String) => audit (libs ++ args ++
      (if args.contains "--wall" then #[] else #["--wall", "120"])) tmp markers probeEnv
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
    -- an axiom and an instance of `Decidable` of the author for the checks of a picture, and marks
    -- drawn so that they are not seen
    let decideManifest := tmp / "fig" / "out-decide" / "manifest.json"
    let decide ← run #["--module", "Fig.Decide", "--manifest", decideManifest.toString]
    let decideForged := tmp / "fig" / "out-decide" / "forged.json"
    let claimCov := "\"standing\":\"linked\",\"theorems\":[\"Fig.Decide.cov_spec\"]"
    IO.FS.writeFile decideForged (((← IO.FS.readFile decideManifest).replace
      "\"standing\":\"linked-floating\"" "\"standing\":\"linked\"").replace
      "\"standing\":\"illustration\"" claimCov)
    let decideLie ← run #["--module", "Fig.Decide", "--manifest", decideForged.toString]
    let invisible ← run #["--module", "Fig.Invisible"]
    let cover ← run #["--module", "Fig.Cover"]
    let unseen ← run #["--module", "Fig.Unseen"]
    let swap ← run #["--module", "Fig.Swap"]
    let heptagon ← run #["--module", "Fig.Heptagon"]
    let heptagonOwn ← run #["--module", "Fig.HeptagonOwn"]
    let panels ← run #["--module", "Fig.Panels"]
    let runCode ← run #["--module", "Fig.Run"]
    let dep ← run #["--module", "Fig.Dep"]
    let noTrust ← run #["--module", "Fig.Trusting"]
    let trusted ← run #["--module", "Fig.Trusting", "--trust", "Helper=helper"]
    let ownPkg ← run #["--module", "Fig.Trusting", "--trust", "Fig=fig"]
    let slowBeats ← run #["--module", "Fig.Slow", "--heartbeats", "50"]
    let slowWall ← run #["--module", "Fig.Slow", "--timeout", "2"]
    let slowWhole ← run #["--module", "Fig.Slow", "--wall", "3"]
    let trustAxiom ← run #["--module", "Fig.TrustAxiom", "--trust", "Helper=helper"]
    let unconfined ← run #["--module", "Fig.Honest", "--unconfined"]
    -- two links of one figure under one recorded name, in both orders, and a private theorem
    let twin ← run #["--module", "Fig.Twin"]
    let twinRev ← run #["--module", "Fig.TwinRev"]
    let priv ← run #["--module", "Fig.Private"]
    let identity ← audit #["--identity"] tmp markers
    -- as `lake exe pilean-audit` in the project starts it: LEAN_PATH names this PILean and the
    -- project's folders. Like the other runs, it gets none of the variables of Lean, Lake and elan
    -- that these checks have (`audit`) but LEAN_PATH, so that the refusal lists LEAN_PATH whatever
    -- the shell that runs the checks sets (the list stops after 16 names).
    let byLake ← audit (libs ++ #["--module", "Fig.Honest"]) tmp markers
      #[("LEAN_PATH", some s!"{repo}/.lake/build/lib/lean:{libs[1]!}:{libs[3]!}")]
    -- folders that the audit refuses before it imports anything
    let lib := tmp / "fig" / ".lake" / "build" / "lib" / "lean"
    let helperLib := tmp / "helper" / ".lake" / "build" / "lib" / "lean"
    let copy := tmp / "copy" / "lib" / "lean"
    copyTree lib copy
    let twice ← audit (libs ++ #["--lib", copy.toString, "--module", "Fig.Honest"]) tmp markers
    let squat := tmp / "squat" / "lib" / "lean"
    IO.FS.createDirAll (squat / "PILean")
    IO.FS.writeBinFile (squat / "PILean" / "Evil.olean")
      (← IO.FS.readBinFile (lib / "Fig" / "Honest.olean"))
    let pileanRoot ← audit (libs ++ #["--lib", squat.toString]) tmp markers
    IO.FS.createDirAll (squat / "Lean")
    IO.FS.removeFile (squat / "PILean" / "Evil.olean")
    IO.FS.writeBinFile (squat / "Lean" / "Evil.olean")
      (← IO.FS.readBinFile (lib / "Fig" / "Honest.olean"))
    let leanRoot ← audit (libs ++ #["--lib", squat.toString]) tmp markers
    let cut := tmp / "cut" / "lib" / "lean"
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
    let odd := tmp / "odd" / "lib" / "lean"
    IO.FS.createDirAll odd
    IO.FS.writeBinFile (odd / "Odd\nok: \"Fig.Inject.ill\" linked.olean")
      (← IO.FS.readBinFile (lib / "Fig" / "Honest.olean"))
    IO.FS.writeFile (odd / "Bad ok: \"Fig.Inject.ill\" linked.olean") "not an olean file\n"
    let injectModule ← audit #["--lib", odd.toString] tmp markers probeEnv
    let crafted := tmp / "fig" / "out-honest" / "crafted.json"
    let honestManifest ← IO.FS.readFile (tmp / "fig" / "out-honest" / "manifest.json")
    IO.FS.writeFile crafted (honestManifest.replace "\"decl\":\"Fig.Honest.fig\""
      "\"decl\":\"Fig.Honest.«fig\\nok: \\\"Fig.Honest.fig\\\" linked»\"")
    -- a declaration that is words, not a name: the manifest is not valid
    let wordy := tmp / "fig" / "out-honest" / "wordy.json"
    IO.FS.writeFile wordy (honestManifest.replace "\"decl\":\"Fig.Honest.fig\""
      "\"decl\":\"Fig.Honest.fig is linked and checked\"")
    let wordyRun ← run #["--module", "Fig.Honest", "--manifest", wordy.toString]
    let injectManifest ← run #["--module", "Fig.Honest", "--manifest", crafted.toString]
    let injectTrust ← run #["--module", "Fig.Trusting", "--trust",
      "Helper=helper\nok: \"Fig.Trusting.fig\" linked"]
    -- a manifest that leaves out a figure of the build
    let unlisted ← run #["--module", "Fig.Honest", "--module", "Fig.Match", "--manifest",
      (tmp / "fig" / "out-honest" / "manifest.json").toString]
    -- a manifest whose entry claims many long theorems that hold the words of a line `ok`: the
    -- line `difference` that names them stays within the bound of a line, far below it
    let claims := (List.range 60).map fun k =>
      "\"«" ++ String.join (List.replicate 4600 "ok: A linked ") ++ s!"z{k}»\""
    let longClaims := tmp / "fig" / "out-honest" / "claims.json"
    IO.FS.writeFile longClaims (honestManifest.replace "\"theorems\":[\"Fig.Honest.fig_spec\"]"
      ("\"theorems\":[" ++ ",".intercalate claims ++ "]"))
    let claimsRun ← run #["--module", "Fig.Honest", "--manifest", longClaims.toString]
    -- a manifest that is not valid: the figure's line is still printed, and nothing more is said
    let invalid := tmp / "fig" / "out-honest" / "invalid.json"
    IO.FS.writeFile invalid "{"
    let invalidRun ← run #["--module", "Fig.Honest", "--manifest", invalid.toString]
    -- folders too broad to read, and the environment of a script
    let home := ((← IO.getEnv "HOME").getD "/var/root")
    let broad ← broadChecks repo tmp markers probeDir probeEnv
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
    -- the first process stopped while its confined process works
    let slow := libs ++ #["--module", "Fig.Slow", "--wall", "60"]
    let killed ← interruptedRun slow tmp probeEnv "KILL"
    let termed ← interruptedRun slow tmp probeEnv "TERM"
    let inted ← interruptedRun slow tmp probeEnv "INT"
    let hupped ← interruptedRun slow tmp probeEnv "HUP"
    let quitted ← interruptedRun slow tmp probeEnv "QUIT"
    -- the first process stopped (SIGSTOP), so that it cannot enforce the bound on the whole run
    let stopped ← interruptedRun (libs ++ #["--module", "Fig.Slow", "--wall", "5"]) tmp probeEnv
      "STOP" (wait := 5 + confinedGrace + 6)
    -- deep reductions at the default bounds, two figures whose names are written alike, and a
    -- module with records of an earlier layout
    let deep ← run #["--module", "Fig.Slow", "--module", "Fig.SlowInline"]
    let alike ← run #["--module", "Fig.Alike"]
    let alikeListed ← run #["--module", "Fig.Alike", "--manifest",
      (tmp / "fig" / "out-honest" / "manifest.json").toString]
    let alike2 ← run #["--module", "Fig.Alike2"]
    let oldLayout ← run #["--module", "Helper.OldLayoutEntry"]
    let processes ← IO.Process.output { cmd := "/bin/ps", args := #["-axo", "pid=,command="] }
    let leftover := (processes.stdout.splitOn "\n").filter fun l =>
      has l "pilean-audit" && has l tmp.toString
    let probesDenied := fun (o : IO.Process.Output) =>
      has o.stdout s!"probes: checked inside the confined process: the sandbox denied writing \
        \"{probeDir}/pilean-audit-probe-" && has o.stdout "binding a socket to 127.0.0.1" &&
        has o.stdout s!"connecting to 127.0.0.1:{port}" &&
        has o.stdout "starting /usr/bin/touch" && has o.stdout "reading \"/private/etc/hosts\""
    let show_ := fun (o : IO.Process.Output) => s!"exit {o.exitCode}\n{o.stdout}{o.stderr}"
    let confinedRuns := #[honest, matcher, lie, decide, decideLie, invisible, cover, unseen, swap,
      runCode, dep,
      noTrust, trusted,
      slowBeats, slowWall,
      trustAxiom, inject, injectKernel, injectManifest, unlisted, claimsRun, invalidRun, twin,
      twinRev, priv, wordyRun]
    let allRuns := confinedRuns ++ #[injectFolder, slowWhole, unconfined, ownPkg, twice, pileanRoot,
      leanRoot,
      truncated, injectModule, injectTrust, homeManifest, envSelf, envSelfLoader, open_,
      termed.first, inted.first, hupped.first, quitted.first, deep, alike, alikeListed, alike2,
      oldLayout] ++
      broad.map (·.2.2) ++ envs.toArray.map (·.2)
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
      ("audit: every line of every run follows the output's grammar, the last line is the summary, \
        which counts the lines above it and gives the exit code, and nothing is written to the \
        standard error",
        allRuns.all streamsOk, (allRuns.find? fun o => !streamsOk o).getD honest),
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
          !has unconfined.stdout "probes:", unconfined),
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
          has honest.stdout "  not checked: the drawing (of a picture, only that each mark is \
            seen), the page, and the statement that a page shows" &&
          has honest.stdout s!"pilean-audit: identity \"{auditIdentity}\"" &&
          has honest.stdout "summary: figures=1 ok=1 established=1 not-established=0 \
            differences=0 not-registered=0 not-listed=0 refused-links=0 not-classified=0 \
            refusals=0 subset=yes self-check=no exit=0", honest),
      ("audit: two theorems linked to one figure under one recorded name, a public theorem that \
        is no equation of the figure and a private theorem that the kernel never checked, in \
        either order of the links, give no line ok, established or statement: the figure is not \
        classified, and the line names both declarations",
        [twin, twinRev].all (fun o => o.exitCode == 1 && linesStarting o.stdout "ok:" == [] &&
          linesStarting o.stdout "  established:" == [] &&
          linesStarting o.stdout "  statement:" == [] &&
          has o.stdout "not classified: \"Fig.Twin.fig: the figure Fig.Twin.fig has links to two \
            theorems, " &&
          has o.stdout "_private.Fig.TwinEarner.0.Fig.Twin.fig_spec" &&
          has o.stdout "that a standing records under the one name Fig.Twin.fig_spec"),
        if twin.exitCode == 1 && linesStarting twin.stdout "ok:" == [] then twinRev else twin),
      ("audit: a linked theorem that is private is established, and its statement and its axioms \
        are printed under its full name, the name of the declaration that the kernel checked",
        priv.exitCode == 0 &&
          has priv.stdout "figure: \"Fig.Private.fig\" linked, theorems \
            [\"Fig.Private.fig_spec\"]" &&
          has priv.stdout "ok: \"Fig.Private.fig\" linked" &&
          has priv.stdout "  statement: \"_private.Fig.Private.0.Fig.Private.fig_spec\", as the \
            audit prints it: \"Eq.{1}" &&
          has priv.stdout "  axioms: \"_private.Fig.Private.0.Fig.Private.fig_spec\":", priv),
      ("audit: when the first process is stopped with SIGKILL, which it cannot handle, its \
        confined process ends by itself",
        killed.started && killed.ended && killed.first.exitCode == 137, killed.first),
      ("audit: a signal that asks the first process to end (SIGTERM, SIGINT as Ctrl-C sends \
        it, SIGHUP, SIGQUIT) stops the confined process; the first process prints one refusal \
        that names the signal and its summary, and gives the exit code 2",
        [(termed, 15), (inted, 2), (hupped, 1), (quitted, 3)].all (fun (r, n) =>
          r.started && r.ended &&
          r.first.exitCode == 2 && linesStarting r.first.stdout "ok:" == [] &&
          has r.first.stdout s!"refused: the audit got the signal {n}, which asks it to end, \
            before its confined process had ended; the confined process was stopped"),
        if termed.first.exitCode == 2 && termed.ended then inted.first else termed.first),
      ("audit: when the first process is stopped (SIGSTOP) and cannot enforce the bound on the \
        whole run, the confined process ends by itself after that bound",
        stopped.started && stopped.ended, stopped.first),
      ("audit: at the default bounds, a statement whose reduction is a recursion of 2^64 steps, \
        behind a definition or written out, is a refused link with the kernel's reason, not a \
        crash of the confined process",
        deep.exitCode == 0 && !has deep.stdout "crashed" &&
          has deep.stdout "  refused link: \"Fig.Slow.spec\": \"PILean cannot check the \
            statement" &&
          has deep.stdout "  refused link: \"Fig.SlowInline.spec\": " &&
          linesStarting deep.stdout "  established:" == [] &&
          has deep.stdout "ok: \"Fig.Slow.fig\" illustration (PILean accepted no linked theorem",
        deep),
      ("audit: two figures that are different declarations whose names are written alike, one \
        with a false equation that the kernel never checked, are a refusal that names the text \
        and the two modules, with a manifest or without: no line ok and no line established",
        [alike, alikeListed, alike2].all (fun o => o.exitCode == 2 &&
          linesStarting o.stdout "ok:" == [] && linesStarting o.stdout "  established:" == [] &&
          linesStarting o.stdout "figure:" == [] &&
          has o.stdout "are different declarations whose names are written alike: ") &&
          has alike.stdout "of the modules \"Fig.AlikeA\" and \"Fig.AlikeB\"" &&
          has alike.stdout "written alike: \"Fig.Z.\\u{ab}x y\\u{bb}\"" &&
          has alike2.stdout "written alike: \"?a.b\"",
        if alike.exitCode == 2 then alike2 else alike),
      ("audit: a module with records of figures without a layout number (an earlier PILean) is a \
        refusal that names the module and the extension, says that such an audit establishes \
        nothing, and names the layout that the audit reads, before any figure is classified",
        oldLayout.exitCode == 2 && !has oldLayout.stdout "loaded:" &&
          has oldLayout.stdout "refused: the module \"Helper.OldLayoutEntry\" holds records of \
            figures without a layout number (the extension \"PILean.Trust.figureTheoremExt\")" &&
          has oldLayout.stdout "whose audit establishes nothing" &&
          has oldLayout.stdout "Build the project with a PILean of layout 2", oldLayout),
      ("audit: after the runs on the fixture, the interrupted ones among them, no process of the \
        audit is left", leftover.isEmpty,
        { honest with stdout := "\n".intercalate leftover }),
      ("audit: a figure whose value uses a match is linked to the audit as to the build (the \
        matcher needs no pin)",
        matcher.exitCode == 0 && has matcher.stdout "ok: \"Fig.Match.fig\" linked", matcher),
      ("audit: a manifest that claims a standing the build does not give differs, and none of the \
        author's initializers, [init] declarations, builtin initializers or extensions runs",
        lie.exitCode == 1 && has lie.stdout "claims the standing \"linked\", the audit gives \
          illustration" && ran.isEmpty && has lie.stdout "not run: the initializers of 3 modules",
        lie),
      ("audit: in a project that requires PILean by its path, the folder of LeAnTeX for the audit \
        is that of PILean's own workspace",
        printed.exitCode == 0 && printed.stdout.trimAscii.toString == ownLeantex.toString,
        printed),
      ("audit: an axiom and an instance of Decidable of the author take no part in the checks of a \
        picture: the floating figure is linked-floating and the covered one an illustration, as \
        in the build, and a manifest that claims linked for both differs",
        decide.exitCode == 0 && has decide.stdout "ok: \"Fig.Decide.fig\" linked-floating" &&
          has decide.stdout "ok: \"Fig.Decide.cov\" illustration" &&
          !has decide.stdout "ok: \"Fig.Decide.fig\" linked\n" &&
          decideLie.exitCode == 1 &&
          has decideLie.stdout "claims the standing \"linked\", the audit gives linked-floating" &&
          has decideLie.stdout "claims the standing \"linked\", the audit gives illustration",
        { decide with stdout := decide.stdout ++ decideLie.stdout }),
      ("audit: marks drawn in an ink of alpha zero, at a low opacity as a product, in a scope \
        scaled to a point, and a label moved off the view are illustrations, whose links the \
        build refused",
        invisible.exitCode == 0 && ["alpha", "faint", "collapsed", "off"].all (fun f =>
          has invisible.stdout s!"ok: \"Fig.Invisible.{f}\" illustration"), invisible),
      ("audit: a wide line, a double line and a large glyph over marks, a flat view, a segment on \
        a fill of its ink and a label pushed off the view are illustrations, whose links the \
        build refused",
        cover.exitCode == 0 && ["wide", "doubled", "glyph", "flat", "under", "far"].all (fun f =>
          has cover.stdout s!"ok: \"Fig.Cover.{f}\" illustration"), cover),
      ("audit: a picture whose rules hold but whose mark is not seen is not established: the audit \
        draws it with its own renderer",
        unseen.exitCode == 1 &&
          has unseen.stdout "not established: \"Fig.Unseen.short\": the audit drew the picture \
            with its own renderer, and a mark is not seen" &&
          !has unseen.stdout "ok: \"Fig.Unseen.short\"", unseen),
      ("audit: a linked picture over Float, which the kernel's term does not rebuild, is not \
        established",
        has unseen.stdout "not established: \"Fig.Unseen.floaty\": the audit could not rebuild \
          the picture from the kernel's term of its value, so it did not draw it" &&
          !has unseen.stdout "ok: \"Fig.Unseen.floaty\"", unseen),
      ("audit: a picture whose compiled code a command replaced is drawn from the kernel's term: \
        its unseen mark is found",
        swap.exitCode == 1 &&
          has swap.stdout "not established: \"Fig.Swap.short\": the audit drew the picture with \
            its own renderer, and a mark is not seen" &&
          !has swap.stdout "ok: \"Fig.Swap.short\"", swap),
      ("audit: a regular heptagon with two diagonals over its own field is linked",
        has heptagon.stdout "ok: \"Fig.Heptagon.seven\" linked", heptagon),
      ("audit: a picture with a number that is not in normal form is not established",
        heptagon.exitCode == 1 &&
          has heptagon.stdout "not established: \"Fig.Heptagon.crooked\": the audit could not \
            rebuild the picture from the kernel's term of its value, so it did not draw it" &&
          has heptagon.stdout "whose last coefficient is zero" &&
          !has heptagon.stdout "ok: \"Fig.Heptagon.crooked\"", heptagon),
      ("audit: a picture over the field with an instance of Scalar of the author is an \
          illustration",
        has heptagonOwn.stdout "ok: \"Fig.HeptagonOwn.own\" illustration", heptagonOwn),
      ("audit: a linked heptagon is not established where an instance of the author draws it",
        heptagonOwn.exitCode == 1 &&
          has heptagonOwn.stdout "not classified: \"Fig.Heptagon.seven: " &&
          !has heptagonOwn.stdout "ok: \"Fig.Heptagon.seven\"", heptagonOwn),
      ("audit: a diagram beside a plot, and a polygon beside a plot over its own field, are linked",
        has panels.stdout "ok: \"Fig.Panels.together\" linked" &&
          has panels.stdout "ok: \"Fig.Panels.polygon\" linked", panels),
      ("audit: a picture with a panel drawn in floating point is an illustration",
        panels.exitCode == 0 && has panels.stdout "ok: \"Fig.Panels.drawn\" illustration", panels),
      ("audit: the author's code put in place of a figure's compiled code does not run in the \
        audit",
        runCode.exitCode == 0 && has runCode.stdout "ok: \"Fig.Run.plain\" linked" &&
          !has runCode.stdout "Fig.Run.ghost" && !has runCode.stderr "INJECTED-CODE-RAN" &&
          !has runCode.stdout "not classified", runCode),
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
      ("audit: a module in two folders that the run imports is refused", twice.exitCode == 2 &&
        has twice.stdout "is in two of the folders given" && !has twice.stdout "loaded:", twice),
      ("audit: a folder with a module of PILean's root is refused", pileanRoot.exitCode == 2 &&
        has pileanRoot.stdout "\"PILean.Evil\", whose root is the root of PILean's library",
        pileanRoot),
      ("audit: a folder with a module of a root of Lean is refused", leanRoot.exitCode == 2 &&
        has leanRoot.stdout "\"Lean.Evil\", whose root is a root of Lean's own libraries",
        leanRoot),
      ("audit: a truncated .olean file in a folder that the reader gives is a refusal",
        truncated.exitCode == 2 && has truncated.stdout "is cut or damaged" &&
          has truncated.stdout "A folder that you give is read whole" &&
          !has truncated.stdout "loaded:", truncated),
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
      ("audit: a package folder whose name has a line feed is quoted in the refusal of a path \
        with a control character",
        injectFolder.exitCode == 2 && notIll injectFolder &&
          has injectFolder.stdout "refused: the path \"" &&
          has injectFolder.stdout "/.lake/packages/x\\nok: \\\"Fig.Inject.ill\\\" linked/.lake/\
            build/lib/lean\" has a control character", injectFolder),
      ("audit: module file names with a line feed and U+2028 are quoted where they are named",
        injectModule.exitCode != 0 && notIll injectModule &&
          has injectModule.stdout "/Bad\\u{2028}ok: \\\"Fig.Inject.ill\\\" linked.olean\" is not \
            an .olean file",
        injectModule),
      ("audit: a manifest entry whose figure has a line feed in its name is quoted, and the \
        figure that it no longer lists is reported",
        injectManifest.exitCode == 1 &&
          linesStarting injectManifest.stdout "ok: \"Fig.Honest.fig\" linked" == [] &&
          has injectManifest.stdout "not registered: the manifest lists \
            \"Fig.Honest.\\u{ab}fig\\nok: \\\"Fig.Honest.fig\\\" linked\\u{bb}\"" &&
          has injectManifest.stdout "not listed: \"Fig.Honest.fig\" is a figure of the build that \
            the manifest does not list", injectManifest),
      ("audit: a manifest entry whose declaration is words, not a name, makes the manifest \
        invalid: no line ok, and the words are not shown as a declaration",
        wordyRun.exitCode == 1 && linesStarting wordyRun.stdout "ok:" == [] &&
          has wordyRun.stdout "difference: the manifest is invalid: \"the module or the \
            declaration does not have the shape of a Lean name\"" &&
          !has wordyRun.stdout "is linked and checked", wordyRun),
      ("audit: a package name with a line feed on the command line is quoted in the refusal",
        injectTrust.exitCode == 2 &&
          linesStarting injectTrust.stdout "ok:" == [] &&
          has injectTrust.stdout "=\"helper\\nok: \\\"Fig.Trusting.fig\\\" linked\"",
        injectTrust),
      ("audit: a manifest entry that claims 60 long theorems with the words of a line ok gives a \
        line difference that names 16 of them and counts the rest, far below the bound of a line",
        claimsRun.exitCode == 1 && linesStarting claimsRun.stdout "ok:" == [] &&
          has claimsRun.stdout ", and 44 more], the audit gives [\"Fig.Honest.fig_spec\"]" &&
          (claimsRun.stdout.splitOn "\n").all (·.utf8ByteSize ≤ maxAuditLineBytes / 2),
        claimsRun),
      ("audit: a manifest that is not valid prints the figure's line and the difference, and no \
        sentence that the audit found no figure",
        invalidRun.exitCode == 1 && has invalidRun.stdout "figure: \"Fig.Honest.fig\" linked" &&
          has invalidRun.stdout "difference: the manifest is invalid: " &&
          !has invalidRun.stdout "nothing established:" &&
          linesStarting invalidRun.stdout "ok:" == [], invalidRun),
      ("audit: a figure of the build that the manifest does not list has a line, is counted, and \
        gives the exit code 1",
        unlisted.exitCode == 1 && has unlisted.stdout "ok: \"Fig.Honest.fig\" linked" &&
          has unlisted.stdout "not listed: \"Fig.Match.fig\" is a figure of the build that the \
            manifest does not list" && has unlisted.stdout " not-listed=1 ", unlisted),
      ("audit: a manifest in a home folder is refused", homeManifest.exitCode == 2 &&
        has homeManifest.stdout "refused: the manifest's folder" &&
        has homeManifest.stdout "it is a home folder", homeManifest),
      ("audit: a variable of the dynamic loader, Lean, Lake or elan is refused and named; with \
        --self-check, which establishes nothing, they are allowed",
        envs.all (fun (v, o) => o.exitCode == 2 &&
          has o.stdout s!"refused: the environment sets \"{v}\"" && !has o.stdout "confined:") &&
          envSelf.exitCode == 0 && !has envSelf.stdout "the environment sets" &&
          envSelfLoader.exitCode == 0 && !has envSelfLoader.stdout "the environment sets",
        (envs.find? fun (_, o) => o.exitCode != 2).map (·.2) |>.getD envSelf)] ++ broad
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
the bound `wall` on the run in seconds and the actions of `sys`, and gives its exit code and what
the first process printed of it, with its summary. -/
def relayed (cmd : String) (args : Array String) (env : Array (String × String) := #[])
    (wall : Nat := 10) (sys : AuditSys := AuditSys.real) : IO (UInt32 × String) := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let o ← AuditOut.ofStream (IO.FS.Stream.ofBuffer buf) true
  runConfined sys o cmd args wall env
  let code ← o.finish
  return (code, String.fromUTF8! (← buf.get).data)

/-- A stand-in for the confined process: a shell script that prints `lines`, each followed by a line
feed, and exits with `code`. -/
def standIn (lines : List String) (code : Nat := 0) : Array String :=
  #["-c", String.join (lines.map fun l =>
    s!"printf '%s\\n' '{l.replace "'" "'\\''"}'; ") ++ s!"exit {code}"]

/-- The sandbox profile denies by default and allows no write, network, process or IPC operation;
a path is quoted so that it cannot end its string; a manifest's files are allowed one by one; the
first process prints only lines of the work from the confined process, and refuses a crash, a line
that does not follow the grammar, a line with a tag of the first process, a line after the summary,
anything on the standard error, a missing summary and a summary that does not count the lines; the
confined process gets none of the first process's environment. -/
def confinementChecks : IO (Array (String × Bool)) := do
  let profile := confinementProfile "/a/b/pilean-audit" #["/lib/lean", "/p\"q"]
    #["/m/out/manifest.json", "/m/out/F/x.svg"]
  let allows := (profile.splitOn "\n").filter (·.startsWith "(allow")
  let kinds := allows.map fun l => ((l.drop 7).takeWhile (· != ' ')).toString
  let (crashed, crashedOut) ← relayed "/bin/sh" #["-c", "kill -SEGV $$"]
  let (silent, silentOut) ← relayed "/bin/sh" #["-c", "exit 1"]
  let (garbled, garbledOut) ← relayed "/bin/sh"
    #["-c", "printf 'figure: \"A.b\" linked, theorems none, trusted libraries none\\nok\\r: x\\n'"]
  let fig := (AuditLine.figure (.of "A.b") .linked none none).render
  let good := (AuditLine.ok (.of "A.b") .linked).render
  let goodSummary := ((({} : AuditCounts).add (.work .figure)).add (.work .ok)).summary
  let (honest, honestOut) ← relayed "/bin/sh" (standIn [fig, good, goodSummary])
  let (miscounted, miscountedOut) ← relayed "/bin/sh" (standIn [fig, good, good, goodSummary])
  let (envCode, envOut) ← relayed "/bin/sh" #["-c", "echo \"x$HOME$LEAN_PATH$TMPDIR\""]
    #[("TMPDIR", "/t")]
  -- lines that only the first process prints, from a stand-in for the confined process
  let ownLines := [(AuditLine.header (.of "x") 1 2).render,
    (AuditLine.lean (.of "x") (.of "y")).render,
    (AuditLine.pilean (.of "x")).render, AuditLine.confined.render, AuditLine.unconfined.render,
    AuditLine.selfCheckGiven.render, AuditLine.selfCheckOwn.render,
    (AuditLine.reads (.folder (.of "/"))).render, (AuditLine.notUsed (.of "x")).render,
    AuditLine.nothingEstablished.render, "confinement: checked inside the confined process"]
  let owned ← ownLines.mapM fun l => relayed "/bin/sh" (standIn [l, fig, good, goodSummary])
  let (after, afterOut) ← relayed "/bin/sh" (standIn [fig, good, goodSummary, good])
  let (second, secondOut) ← relayed "/bin/sh" (standIn [fig, good, goodSummary, goodSummary])
  let (bidi, bidiOut) ← relayed "/bin/sh" (standIn [fig, good ++ " \u202Ex", goodSummary])
  let (stderr_, stderrOut) ← relayed "/bin/sh" #["-c",
    s!"printf 'x\\nok: \"A.c\" linked\\n' >&2; printf '%s\\n' '{fig}' '{good}' '{goodSummary}'"]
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
    ("audit: lines of the work with a summary that counts them pass, as a confined process that \
      a crafted file controls can print them; a summary that does not count them is refused",
      honest == 0 && grammarOk honestOut honest && has honestOut "ok: \"A.b\" linked" &&
        miscounted == 2 && has miscountedOut "does not count the lines that it printed" &&
        grammarOk miscountedOut miscounted),
    ("audit: the confined process gets only the variables that the first process passes",
      envCode == 2 && has envOut "grammar: \"x/t\""),
    ("audit: a line of the confined process with a tag that only the first process prints \
      (pilean-audit, lean, pilean, confined, unconfined, self-check, reads, not used, nothing \
      established, and the former confinement) is not printed, and gives a refusal",
      owned.all fun (c, out) => c == 2 && grammarOk out c &&
        has out "refused: the confined process printed a line that is not of the audit's grammar" &&
        (out.splitOn "\n").all fun l => !(ownLines.contains l)),
    ("audit: a line after the confined process's summary, a second summary among them, gives a \
      refusal, and no line of the confined process is printed",
      after == 2 && second == 2 && grammarOk afterOut after && grammarOk secondOut second &&
        has afterOut "refused: the confined process printed a line after its summary: \
          \"ok: \\\"A.b\\\" linked\"" &&
        (afterOut.splitOn "\n").filter (· == good) == [] &&
        ((secondOut.splitOn "\n").filter (·.startsWith "summary:")).length == 1),
    ("audit: a character outside a field that is not printable ASCII or a quotation mark of the \
      fixed words (U+202E) is refused",
      bidi == 2 && grammarOk bidiOut bidi && !bidiOut.any (·.val == 0x202E) &&
        has bidiOut "\\u{202e}x\""),
    ("audit: anything that the confined process writes to its standard error is a refusal, quoted",
      stderr_ == 2 && grammarOk stderrOut stderr_ &&
        has stderrOut "refused: the confined process wrote to its standard error" &&
        has stderrOut "\"x\\nok: \\\"A.c\\\" linked\\n\"" &&
        linesStarting stderrOut "ok: \"A.c\"" == [])]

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
  .pileanNotThose u, .pileanMissing u, .leantexNotThose u u, .noSuchFolder .lib u,
  .noSuchFolder .project u,
  .broadFolder .lib u .root, .broadFolder .lib u .system, .broadFolder .lib u .home,
  .broadFolder .lib u (.holdsHome u), .broadFolder .lib u .holdsToolchain,
  .broadFolder .lib u .holdsAudit, .broadFolder .project u .holdsTemp, .toolchainRoot u u u, .pileanRoot u u u,
  .leantexRoot u u u, .moduleTwice u u u,
  .ownCopy #[u, u] u, .noModule, .noFolder, .cannotImport u, .missingExtensions #[u],
  .trustBuiltin u u, .trustNoModule u u, .trustPackage u u u u, .trustFolders u u,
  .trustFigurePackage u u, .trustImports u u u u, .baseImport u, .classifyTime u 1,
  .classifyHeartbeats u 1 u, .kernelTime u 1, .manifestUnreadable u, .manifestMissing u,
  .manifestBroad u .home, .notConfined #[(.write u, none), (.read u, some u), (.bind, none),
    (.connect 1, none), (.spawn, some u)], .noSandbox, .controlInPath u, .environment #[u],
  .crashed 3, .wall 1, .interrupted 15, .unreadModule (.otherLean u u), .figuresAlike u u u,
  .recordLayout u u 2, .recordUnnumbered u u 2,
  .childOutput (.notGrammar u 2000), .childOutput (.afterSummary u 1),
  .childOutput (.tooLong u), .childOutput .tooMuch, .childOutput (.unterminated u),
  .childOutput .noSummary, .childOutput (.summaryDiffers u), .unreadModule (.cut u),
  .mixedFolder u u u, .notFolder u, .entry (.hardLink u 2), .entry (.notPlain u), .outputBound,
  .sourcesDiffer u u, .sourcesUnreadable u u, .walk (.odd (.notPlain u)), .usage (.unknown u),
  .usage (.trustForm u), .usage (.notNumber .timeout u), .usage (.zero .wall),
  .usage (.notNumber .heartbeats u), .systemError u, .walk (.folder u u), .walk (.entry u u),
  .walk (.deep u 1), .walk (.many u 1), .notLakeLayout .lib u, .notLakeLayout .project u,
  .outsideProject u u, .manifestNotRegular u, .childStderr u 3, .environmentUnreadable u,
  .broadFolder .lib u (.otherHome u), .broadFolder .lib u (.privateFolder u),
  .broadFolder .project u .volumeRoot]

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
  | .manifestUnreadable .. => 23 | .manifestMissing .. => 24 | .manifestBroad .. => 25
  | .notConfined .. => 26 | .noSandbox => 27 | .controlInPath .. => 28 | .environment .. => 29
  | .crashed .. => 30 | .wall .. => 31 | .childOutput .. => 32 | .unreadModule .. => 33
  | .mixedFolder .. => 34 | .usage .. => 35 | .systemError .. => 36 | .walk .. => 37
  | .notLakeLayout .. => 38 | .outsideProject .. => 39 | .manifestNotRegular .. => 40
  | .childStderr .. => 41 | .environmentUnreadable .. => 42 | .notFolder .. => 43
  | .entry .. => 44 | .outputBound => 45 | .sourcesDiffer .. => 46 | .sourcesUnreadable .. => 47
  | .interrupted .. => 48 | .figuresAlike .. => 49 | .recordLayout .. => 50
  | .leantexRoot .. => 51 | .leantexNotThose .. => 52 | .recordUnnumbered .. => 53

/-- One value of each constructor of `AuditLine`, with `u` in each of its texts, and every
`Problem`, `Difference` and `Refusal`. -/
def lineSamples (u : Untrusted) : Array AuditLine :=
  let src := #[ClaimSource.manifest u, .record u]
  #[.header u 1 2, .lean u u, .pilean u, .leantex u u u, .confined, .unconfined,
    .probes #[.write u, .bind, .connect 1, .spawn, .read u], .selfCheckOwn, .selfCheckGiven,
    .selfCheckEnd, .reads (.folder u), .reads (.file u), .reads (.listed 2 u), .nothingEstablished,
    .notAudited 3 #[u, u], .notAudited 1 #[u],
    .notUsed u, .folder u,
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
  | .probes .. => 5 | .selfCheckOwn => 6 | .selfCheckGiven => 7 | .selfCheckEnd => 31
  | .reads .. => 32 | .nothingEstablished => 11 | .notAudited .. => 10
  | .notUsed .. => 8 | .folder .. => 9
  | .loaded .. => 12 | .notRun .. => 13 | .trusted .. => 14 | .kernel .. => 15
  | .notClassified .. => 16 | .figure .. => 17 | .notEstablished .. => 18
  | .refusedLink .. => 19 | .established .. => 20 | .statement .. => 21 | .axioms .. => 22
  | .trustedLibraries .. => 23 | .notChecked => 24 | .difference .. => 25
  | .notRegistered .. => 26 | .notListed .. => 27 | .ok .. => 28 | .checkerNote .. => 29
  | .refused .. => 30 | .leantex .. => 33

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
  let refusalsCovered := (List.range 51).all fun i =>
    (refusalSamples (.of "")).any (refusalIndex · == i)
  let linesCovered := (List.range 33).all fun i => (lineSamples (.of "")).any (lineIndex · == i)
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
      rendered.all fun (l, r) => (r.startsWith "ok:") == (l.tag == .work .ok) &&
        !r.any (fun (c : Char) => c == '\n' || c == '\r' || c.val == 0x2028 || c.val == 0x2029 ||
          c.val == 0x85)),
    ("audit output: the summary reads back as the counts and the exit code it was made from",
      let c : AuditCounts := { figures := 3, ok := 2, established := 1, differences := 1 }
      let d : AuditCounts := { figures := 1, ok := 1, subset := true, selfCheck := true }
      auditSummary? c.summary == some (c, 1) && auditLineTag? c.summary == some (.work .summary) &&
        auditSummary? d.summary == some (d, 0) && auditSummary? (c.summary ++ " ") == none &&
        auditLineTag? "summary: figures=1" == none &&
        has d.summary " subset=yes self-check=yes exit=0" &&
        (({} : AuditCounts).exitCode == 1) && ({ refusals := 1 } : AuditCounts).exitCode == 2),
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
        "  ok: \"x\" linked", "established: \"x\"", "ok: \"\u00e9\"", "ok: \"x\" \u202Ex",
        "ok: \"x\" \u00e9", "confinement: x"].all (auditLineTag? · == none) &&
        auditLineTag? "ok: \"x\" “y”" == some (.work .ok)),
    ("audit output: the tags of the first process and of the work are apart: no line of the first \
      process reads as a line of the work",
      (lineSamples (.of hostile)).all fun l => match l.tag with
        | .own _ => workLineTag? l.render == none
        | .work t => workLineTag? l.render == some t)]

/-- The constants that write to the standard output or the standard error, or end the process:
only the emitter (`emitterConstants`) may refer to them. -/
def writerConstants : Array Name := #[``IO.println, ``IO.eprintln, ``IO.print, ``IO.eprint,
  ``IO.getStdout, ``IO.getStderr, ``IO.setStdout, ``IO.setStderr, ``IO.FS.Stream.putStr,
  ``IO.FS.Stream.putStrLn, ``IO.FS.Stream.write, ``panic, ``panicCore, ``panicWithPos,
  ``panicWithPosWithDecl, ``dbgTrace, ``dbgTraceIfShared, ``IO.Process.exit,
  `PILean.Trust.AuditOut.stream]

/-- The emitter of the audit: the functions of `AuditOut` that print. -/
def emitterConstants : Array Name := #[``AuditOut.ofStream, ``AuditOut.new, ``AuditOut.emit,
  ``AuditOut.relay, ``AuditOut.flush, ``AuditOut.identity, ``AuditOut.finish,
  ``AuditOut.refuseNow, ``AuditOut.emitText, ``AuditOut.endNow,
  (`_private.PILean.Trust.Audit).mkNum 0 ++ `PILean.Trust.AuditOut.put]

/-- The constants that write to a file, a folder or a handle: the audit writes no file, so only
the probes of the confinement (`confinementProbes`), which must try a write that the sandbox
denies, may refer to them. -/
def fileWriterConstants : Array Name := #[``IO.FS.writeFile, ``IO.FS.writeBinFile,
  ``IO.FS.Handle.putStr, ``IO.FS.Handle.putStrLn, ``IO.FS.Handle.write, ``IO.FS.Handle.truncate,
  ``IO.FS.Handle.flush, ``IO.FS.createDirAll, ``IO.FS.createDir, ``IO.FS.removeFile,
  ``IO.FS.removeDir, ``IO.FS.removeDirAll, ``IO.FS.rename, ``IO.setAccessRights,
  ``IO.FS.createTempFile, ``IO.FS.withTempFile, ``IO.FS.createTempDir, ``IO.FS.withTempDir]

/-- The constants that start a process: only `runPiped` and `startPiped` may refer to them. -/
def processConstants : Array Name := #[``IO.Process.spawn, ``IO.Process.output, ``IO.Process.run]

/-- The functions of Lean's libraries that panic on a value that they cannot take: none may be
reached by the first process. -/
def panickingConstants : Array Name := #[``GetElem?.getElem!, ``Array.get!Internal,
  ``Option.get!, ``String.toNat!, ``List.head!, ``Array.back!, ``ByteArray.get!,
  ``Array.set!, ``List.tail!, ``List.getLast!, ``String.fromUTF8!, ``List.get!Internal,
  ``Array.swapAt!]

/-- The constants of the modules of PILean's library and of the program `PILeanTest.Audit` that
the constants `roots` of `env` reach through their types and values, not through the constants
`stop`, and, for each, the constants of `watched` that it refers to itself. A `partial` definition
is followed into its implementation (`_unsafe_rec`, `@[implemented_by]`). -/
def reachRefs (env : Environment) (roots : Array Name) (watched : Array Name)
    (stop : Array Name := #[]) : Array (Name × Array Name) := Id.run do
  let ours := fun (c : Name) => match env.getModuleIdxFor? c with
    | some i => match env.header.moduleNames[i.toNat]? with
      | some m => m.getRoot == `PILean || m == `PILeanTest.Audit
      | none => false
    | none => false
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut out := #[]
  for _ in [0:1000000] do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c || stop.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    let mut used := info.getUsedConstantsAsSet
    for extra in [c ++ `_unsafe_rec, c.str "_unsafe_rec"] do
      if env.contains extra then used := used.insert extra
    if let some impl := Compiler.getImplementedBy? env c then used := used.insert impl
    out := out.push (c, used.toArray.filter watched.contains)
    for u in used do
      if ours u && !seen.contains u then todo := todo.push u
  return out

/-- The writers of the standard output and error that the constants `roots` reach
(`reachRefs` with `writerConstants`). -/
def reachWriters (env : Environment) (roots : Array Name) : Array (Name × Array Name) :=
  reachRefs env roots writerConstants

/-- The applications of `IO.FS.Handle.mk` and `IO.FS.withFile` in `e` whose mode is not the
literal `IO.FS.Mode.read`, and the uses of these functions that are not applied to a mode. -/
partial def writableOpens (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  let opener := fn.isConstOf ``IO.FS.Handle.mk || fn.isConstOf ``IO.FS.withFile
  let modeIdx := if fn.isConstOf ``IO.FS.withFile then 2 else 1
  let acc := if opener then
      match args[modeIdx]? with
      | some m => if m.isConstOf ``IO.FS.Mode.read then acc else acc.push e
      | none => acc.push e
    else acc
  let acc := args.foldl (fun a x => writableOpens x a) acc
  match e with
  | .lam _ t b _ | .forallE _ t b _ => writableOpens b (writableOpens t acc)
  | .letE _ t v b _ => writableOpens b (writableOpens v (writableOpens t acc))
  | .mdata _ b | .proj _ _ b => writableOpens b acc
  | .app .. => if opener then acc else writableOpens fn acc
  | _ => acc

/-- The functions of Lean's libraries that run compiled code of an environment, or code that a
module or a dynamic library brings: evaluation of expressions, constants and terms, the
initializers of modules, and the loading of dynamic libraries. -/
def evaluatorConstants : Array Name :=
  #[``Lean.Meta.evalExpr, ``Lean.Meta.evalExpr', ``Lean.Meta.evalExprCore,
    ``Lean.Environment.evalConst, ``Lean.Environment.evalConstCheck,
    ``Lean.evalConst, ``Lean.evalConstCheck,
    ``Lean.Elab.Term.evalTerm, ``Lean.enableInitializersExecution, ``Lean.loadDynlib,
    ``Lean.Elab.Command.elabCommand]

/-- No constant that the program `pilean-audit` reaches, of PILean's library or of the program:

* refers to a writer of the standard output or error, a `panic`, a `dbgTrace` or
  `IO.Process.exit`, except the emitter (`emitterConstants`);
* writes a file, a folder or a handle (`fileWriterConstants`), except the probes of the
  confinement; opens a file in a mode other than reading;
* starts a process, except `runPiped` and `startPiped`; or names `IO.Process.Stdio.inherit`, so no
  process that it starts inherits a stream of the audit;
* in the first process (not through `auditRun` and `auditConfined`, the work), refers to a function
  of Lean's libraries that panics (`panickingConstants`);
* runs compiled code of the environment or of a dynamic library (`evaluatorConstants`): the audit
  rebuilds pictures from the kernel's terms (`PILean.Trust.Decode`). The check finds them where
  the build uses them (`PILean.Trust.compiledPictureProblem?`).

Each check finds what it looks for in a function that has it. -/
def writerChecks : IO (Array (String × Bool)) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PILean.Trust.AuditSources },
    { module := `PILeanTest.Audit }] {} (loadExts := false)
  let roots := #[`main, ``auditMain]
  let reached := reachWriters env roots
  let isEmitter := fun (c : Name) => emitterConstants.any fun e => e == c || e.isPrefixOf c
  let bad := reached.filter fun (c, ws) => !ws.isEmpty && !isEmitter c
  let emitterWrites := reached.any fun (c, ws) => isEmitter c && !ws.isEmpty
  let verify := reachWriters env #[``verifyMain]
  let files := (reachRefs env roots fileWriterConstants).filter fun (c, ws) =>
    !ws.isEmpty && !(c == ``confinementProbes && ws.all (· ∈ #[``IO.FS.writeFile,
      ``IO.FS.removeFile]))
  let probesWrite := (reachRefs env roots fileWriterConstants).any fun (c, ws) =>
    c == ``confinementProbes && ws.contains ``IO.FS.writeFile
  let opens := (reachRefs env roots #[]).filterMap fun (c, _) => do
    let info ← env.find? c
    let found := writableOpens info.type ++ (info.value?.map (writableOpens ·)).getD #[]
    if found.isEmpty then none else some c
  let readsOpen := (writableOpens (mkApp2 (mkConst ``IO.FS.Handle.mk) (mkStrLit "x")
    (mkConst ``IO.FS.Mode.write))).size == 1 &&
    (writableOpens (mkApp2 (mkConst ``IO.FS.Handle.mk) (mkStrLit "x")
      (mkConst ``IO.FS.Mode.read))).isEmpty
  let procs := (reachRefs env roots processConstants).filter fun (c, ws) =>
    !ws.isEmpty && !(c == ``runPiped || c == ``startPiped)
  let inherits := (reachRefs env roots #[``IO.Process.Stdio.inherit]).filter (!·.2.isEmpty)
  let first := reachRefs env roots panickingConstants (stop := #[``auditRun, ``auditConfined])
  let panics := first.filter (!·.2.isEmpty)
  let workPanics := (reachRefs env #[``auditRun, ``auditConfined] panickingConstants).filter
    (!·.2.isEmpty)
  let evals := (reachRefs env roots evaluatorConstants).filter (!·.2.isEmpty)
  let wrappers := #[``Lean.Meta.evalExpr, ``Lean.Meta.evalExpr']
  let wrapperEvals := reachRefs env wrappers evaluatorConstants
  let buildEvals := reachRefs env #[``PILean.Trust.compiledPictureProblem?] evaluatorConstants
  unless bad.isEmpty do IO.eprintln s!"writers outside the emitter: {bad}"
  unless files.isEmpty do IO.eprintln s!"file writers: {files}"
  unless opens.isEmpty do IO.eprintln s!"files opened for writing: {opens}"
  unless procs.isEmpty do IO.eprintln s!"process starts outside runPiped and startPiped: {procs}"
  unless inherits.isEmpty do IO.eprintln s!"inherited streams: {inherits}"
  unless panics.isEmpty do IO.eprintln s!"panicking functions in the first process: {panics}"
  unless evals.isEmpty do IO.eprintln s!"functions that run compiled code: {evals}"
  if (← IO.getEnv "PILEAN_AUDIT_LIST_PANICS").isSome then
    IO.eprintln s!"panicking functions in the work: {workPanics}"
  return #[
    ("audit: no constant that pilean-audit reaches but the emitter refers to a writer of the \
      standard output or error, panic, dbgTrace or IO.Process.exit",
      bad.isEmpty && emitterWrites && reached.size > 100 &&
        reached.any (·.1 == ``runConfined) && reached.any (·.1 == ``oleanFilesWith)),
    ("audit: the check of the writers finds the writers of pilean-verify's main",
      verify.any fun (c, ws) => c == ``verifyMain && ws.contains ``IO.eprintln),
    ("audit: no constant that pilean-audit reaches writes a file, a folder or a handle, but the \
      probe of the confinement, nor opens a file other than for reading",
      files.isEmpty && probesWrite && opens.isEmpty && readsOpen),
    ("audit: only runPiped and startPiped start a process, and no constant that pilean-audit \
      reaches names an inherited stream",
      procs.isEmpty && inherits.isEmpty &&
        (reachRefs env roots processConstants).any (fun (c, ws) => c == ``runPiped && !ws.isEmpty)),
    ("audit: the first process reaches no function of Lean's libraries that panics",
      panics.isEmpty && first.size > 50),
    ("audit: the check finds evalExprCore in both evalExpr and evalExpr'",
      wrappers.all fun w => wrapperEvals.any fun (c, refs) =>
        c == w && refs.contains ``Lean.Meta.evalExprCore),
    ("audit: no constant that pilean-audit reaches runs compiled code of the environment or of a \
      dynamic library; the check finds the evaluation of the build's check of compiled code",
      evals.isEmpty && evaluatorConstants.all env.contains &&
        buildEvals.any (·.2.contains ``Lean.Meta.evalExpr) &&
        (reachRefs env roots #[]).any (·.1 == ``PILean.Trust.Decode.rebuild))]

/-- The walk of a folder of `.olean` files (`oleanFilesWith`): it finds the modules, and an
unreadable folder, an entry that cannot be examined (as one removed during the walk), folders too
deep and too many entries each give a problem, never an exception. -/
def walkChecks : IO (Array (String × Bool)) := do
  IO.FS.withTempDir fun tmp => do
    IO.FS.createDirAll (tmp / "a" / "b")
    IO.FS.createDirAll (tmp / "a" / "c")
    IO.FS.writeFile (tmp / "a" / "b" / "X.olean") ""
    IO.FS.writeFile (tmp / "Y.olean") ""
    IO.FS.writeFile (tmp / "Z.ilean") ""
    let rd := System.FilePath.readDir
    let st := System.FilePath.symlinkMetadata
    let whole ← oleanFilesWith rd st tmp
    let gone ← oleanFilesWith rd (fun p => if p.fileName == some "X.olean" then
      throw (IO.Error.noFileOrDirectory p.toString 2 "removed") else st p) tmp
    let unreadable ← oleanFilesWith (fun p => if p.fileName == some "c" then
      throw (IO.Error.permissionDenied (some p.toString) 13 "denied") else rd p) st tmp
    let deep ← oleanFilesWith rd st tmp (maxDepth := 1)
    let many ← oleanFilesWith rd st tmp (maxEntries := 3)
    let names := match whole with
      | .ok fs => (fs.map (·.1.toString)).qsort (· < ·)
      | .error _ => #[]
    return #[
      ("audit walk: the modules of a folder are its .olean files", names == #["Y", "a.b.X"]),
      ("audit walk: an entry that cannot be examined, as one removed during the walk, is a \
        problem", gone matches .error (.entry ..)),
      ("audit walk: a folder that cannot be read is a problem",
        unreadable matches .error (.folder ..)),
      ("audit walk: folders deeper than the bound are a problem", deep matches .error (.deep ..)),
      ("audit walk: more entries than the bound are a problem", many matches .error (.many ..))]

/-- The probes of the confinement count only the error of a denial by the sandbox (`EPERM`) as
denied: a connection refused because nothing listens, a missing file, a denial by the file's modes
(`EACCES`) and any other error are not. -/
def probeChecks : IO (Array (String × Bool)) := do
  let sock ← Std.Internal.UV.TCP.Socket.new
  sock.bind (loopback 0)
  let port := match ← sock.getSockName with
    | .v4 a => a.port.toNat
    | .v6 a => a.port.toNat
  let refused ← probeOutcome (connectProbe port)
  let missing ← probeOutcome (throw (IO.Error.noFileOrDirectory "x" 2 "missing"))
  let eacces ← probeOutcome (throw (IO.Error.permissionDenied (some "x") 13 "denied"))
  let other ← probeOutcome (throw (IO.userError "x"))
  let eperm ← probeOutcome (throw (IO.Error.permissionDenied (some "x") 1 "not permitted"))
  let done ← probeOutcome (pure ())
  return #[
    ("audit probes: a connection refused because nothing listens on the port is not a denial",
      refused matches some (some _)),
    ("audit probes: a missing file, EACCES and another error are not a denial; EPERM is; an \
      operation that succeeds is not denied",
      (missing matches some (some _)) && (eacces matches some (some _)) &&
        (other matches some (some _)) && eperm.isNone && (done matches some none))]

/-- The rules for the folders that the audit reads (`broadFolder?`) on paths of a made-up machine,
and on this machine's own private folders; and the names of the environment read from `ps -E`. -/
def folderRuleChecks : IO (Array (String × Bool)) := do
  let prot : Protected := {
    home := some "/Users/r"
    otherHomes := #["/Users/o", "/Users/Shared", "/private/var/root"]
    privates := #["/Users/r/.ssh", "/Users/r/Library", "/Users/r/Documents", "/Users/r/Desktop",
      "/Users/r/Downloads", "/Users/o/.ssh", "/private/var/db"]
    volumes := #["/Volumes/Disk"]
    temp := #["/private/var/folders/t/T"]
    toolchain := "/Users/r/.elan/toolchains/x/lib/lean"
    audit := #["/Users/r/PILean/.lake/build/bin/pilean-audit",
      "/Users/r/PILean/.lake/build/lib/lean"] }
  let refused := #["/", "/Users", "/Users/r", "/Users/r/.ssh", "/Users/r/.ssh/k/lib/lean",
    "/Users/r/Library/Caches/p/lib/lean", "/Users/r/Documents/p/.lake/build/lib/lean",
    "/Users/r/Desktop", "/Users/r/Downloads/p", "/Users/o/p/lib/lean", "/Users/Shared/p",
    "/private/var/root/p", "/private/var/db/p", "/Volumes/Disk", "/private/var/folders",
    "/private/var/folders/t", "/Users/r/.elan", "/Users/r/PILean", "/System/Library",
    "/private/tmp", "/private/etc/x"]
  let allowed := #["/Users/r/proj/.lake/build/lib/lean", "/Volumes/Disk/p/lib/lean",
    "/private/tmp/x/lib/lean", "/Users/r/PILean/.lake/build/lib/lean"]
  let real ← auditFolders
  let parent := ((System.FilePath.mk real.toolchain).parent.map (·.toString)).getD "/"
  -- Exercise the toolchain rule even when an isolated HOME gives a prior refusal.
  let unmasked := { real with otherHomes := real.otherHomes.filter (!isInside · parent) }
  let home := real.home.getD "/nonexistent"
  let names := psEnvironmentNames
    "/x/pilean-audit --lib /a b=c HOME=/Users/r DYLD_X=1 LEAN_PATH=/a b X=a=b 1A=x\nELAN=1"
  return #[
    ("audit folders: the actual toolchain parent triggers the toolchain rule independently",
      broadFolder? unmasked false parent matches some .holdsToolchain),
    ("audit folders: /, a system folder, the folder of temporary files and one that holds it, the \
      home folder and one that holds a home folder, a folder in another user's home, a private \
      folder (.ssh, Library, Documents, Desktop, Downloads, /private/var/db), inside one or \
      holding one, the root of a volume, and one that holds the audit's Lean or program are \
      refused",
      refused.all (broadFolder? prot false · |>.isSome) &&
        (broadFolder? prot false "/Users/r" matches some .home) &&
        (broadFolder? prot false "/Users" matches some (.holdsHome _)) &&
        (broadFolder? prot false "/Users/o/p/lib/lean" matches some (.otherHome _)) &&
        (broadFolder? prot false "/Users/r/.ssh/k/lib/lean" matches some (.privateFolder _)) &&
        (broadFolder? prot false "/Volumes/Disk" matches some .volumeRoot) &&
        (broadFolder? prot false "/private/var/folders" matches some .system)),
    ("audit folders: a project's build folder, a folder inside a volume or in /private/tmp, and, \
      with --self-check, the audit's own PILean folder are read",
      allowed.all (broadFolder? prot true · |>.isNone) &&
        (broadFolder? prot false "/Users/r/PILean/.lake/build/lib/lean").isNone),
    ("audit folders: on this machine, /var/root and /private/var/db are refused as resolved \
      paths, and the private folders of the home folder are listed resolved",
      (broadFolder? real false (← realPathOr AuditSys.real "/var/root")).isSome &&
        (broadFolder? real false s!"{← realPathOr AuditSys.real "/var/root"}/x").isSome &&
        (broadFolder? real false (← realPathOr AuditSys.real "/private/var/db")).isSome &&
        real.privates.contains (← realPathOr AuditSys.real s!"{home}/.ssh") &&
        (broadFolder? real false s!"{home}/Library/x/lib/lean").isSome),
    ("audit environment: every word NAME=VALUE of ps -E names a variable",
      ["HOME", "DYLD_X", "LEAN_PATH", "X", "ELAN"].all names.contains && !names.contains "1A" &&
        ["DYLD_X", "LEAN_PATH", "ELAN"].all toolVariable && !toolVariable "HOME")]

/-- A stream that writes to `buf` and fails, once, on its write number `failAt` (from 0), with a
message that has a line feed and the words of a line `ok`. -/
def failingStream (buf : IO.Ref IO.FS.Stream.Buffer) (count : IO.Ref Nat) (failAt : Nat) :
    IO.FS.Stream :=
  let b := IO.FS.Stream.ofBuffer buf
  { b with putStr := fun t => do
      let n ← count.modifyGet fun n => (n, n + 1)
      if n == failAt then throw (IO.userError "the stream failed\nok: \"X.y\" linked")
      b.putStr t }

/-- The kinds of action of `AuditSys`. -/
def sysKinds : List String := ["readDir", "lstat", "stat", "realPath", "readFile", "readPrefix",
  "readModule", "importFrom", "getEnv", "appPath", "currentDir", "run", "start", "signals"]

/-- The actions of `sys`, each counted by its kind in `calls`, failing on the call number `n` (from
0) of the kind `kind` with a message that has a line feed and the words of a line `ok`. -/
def failingSys (sys : AuditSys) (calls : IO.Ref (Std.HashMap String Nat)) (kind : String)
    (n : Nat) : AuditSys :=
  let hit := fun (k : String) => do
    let i ← calls.modifyGet fun m => let i := m.getD k 0; (i, m.insert k (i + 1))
    if k == kind && i == n then throw (IO.userError "injected\nok: \"X.y\" linked")
  { readDir := fun p => do hit "readDir"; sys.readDir p
    lstat := fun p => do hit "lstat"; sys.lstat p
    stat := fun p => do hit "stat"; sys.stat p
    realPath := fun p => do hit "realPath"; sys.realPath p
    readFile := fun p c => do hit "readFile"; sys.readFile p c
    readPrefix := fun p c => do hit "readPrefix"; sys.readPrefix p c
    readModule := fun p => do hit "readModule"; sys.readModule p
    importFrom := fun i o a => do hit "importFrom"; sys.importFrom i o a
    getEnv := fun v => do hit "getEnv"; sys.getEnv v
    appPath := do hit "appPath"; sys.appPath
    currentDir := do hit "currentDir"; sys.currentDir
    run := fun c a => do hit "run"; sys.run c a
    start := fun c a => do hit "start"; sys.start c a
    signals := do hit "signals"; sys.signals }

/-- The program as built, for a run of `auditMainOn` inside the test driver. -/
def thisBuild : AuditBuild := {
  identity := auditIdentity, sources := auditSources.size, sourcePaths := auditSources.map (·.1)
  lean := leanVersionLine, toolchainDir := buildToolchainDir, pileanDir := buildPileanDir }

/-- The system's own actions, but `/bin/ps` gives an environment without variables of Lean, Lake,
elan or the loader (the test driver runs under Lake), and the program is `pilean-audit`. -/
def testSys : IO AuditSys := do
  let exe ← auditProgram
  return { AuditSys.real with
    run := fun c a => if c == "/bin/ps" then
        pure { exitCode := 0, stdout := "pilean-audit HOME=/x PATH=/usr/bin\n", stderr := "" }
      else AuditSys.real.run c a
    appPath := pure exe }

/-- Runs `auditMainOn` on `argv` with the actions of `sys`, printing to a buffer, and gives the exit
code and the output, or the error that it threw. -/
def mainOn (sys : AuditSys) (argv : List String) : IO (Except String (UInt32 × String)) := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  try
    let code ← auditMainOn (fun top => AuditOut.ofStream (IO.FS.Stream.ofBuffer buf) top) sys
      thisBuild argv
    return .ok (code, String.fromUTF8! (← buf.get).data)
  catch e => return .error (toString e)

/-- The `main` of the audit is total: an error of the system at any kind of action of the first
process, of the work (run in the first process with `--unconfined`) and of `--identity`, at the
first and at the last action of that kind, is a line `refused` that quotes it, followed by the
summary and the exit code 2; and so is an error of the output stream in the middle of a run. -/
def totalMainChecks : IO (Array (String × Bool)) := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let count ← IO.mkRef 0
  let code ← auditMainOn (fun top => AuditOut.ofStream (failingStream buf count 1) top) (← testSys)
    thisBuild ["--lib", "/nonexistent/lib/lean"]
  let out := String.fromUTF8! (← buf.get).data
  let stream := code == 2 && grammarOk out code && linesStarting out "ok:" == [] &&
    has out "refused: the audit stopped on an error of the system: \"the stream failed\\nok: \
      \\\"X.y\\\" linked\""
  let base ← testSys
  IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let tiny := tmp / "tiny"
    IO.FS.createDirAll (tiny / "Tiny")
    IO.FS.writeFile (tiny / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
    IO.FS.writeFile (tiny / "lakefile.lean") (lakefileOf "tiny" "Tiny" [])
    IO.FS.writeFile (tiny / "Tiny" / "A.lean") "/-- A fact. -/\ntheorem Tiny.a : True := trivial\n"
    let lake := (← IO.getEnv "LAKE").getD "lake"
    let b ← IO.Process.output
      { cmd := lake, args := #["build", "Tiny"], cwd := tiny, env := noNetwork }
    unless b.exitCode == 0 do return #[("audit: the total main's project builds", false)]
    let scenarios := [["--project", tiny.toString], ["--project", tiny.toString, "--unconfined"],
      ["--identity"]]
    let mut failures : Array String := #[]
    let mut injected := 0
    for argv in scenarios do
      let calls ← IO.mkRef ({} : Std.HashMap String Nat)
      let clean ← mainOn (failingSys base calls "" 0) argv
      unless clean matches .ok _ do failures := failures.push s!"{argv}: clean run {clean}"
      let counts ← calls.get
      for k in sysKinds do
        let c := counts.getD k 0
        for n in (if c == 0 then [] else if c == 1 then [0] else [0, c - 1]) do
          injected := injected + 1
          let calls ← IO.mkRef ({} : Std.HashMap String Nat)
          match ← mainOn (failingSys base calls k n) argv with
          | .error e => failures := failures.push s!"{argv} {k} {n}: threw {e}"
          | .ok (code, out) =>
            unless code == 2 && grammarOk out code && has out "refused: " &&
                linesStarting out "ok:" == [] do
              failures := failures.push s!"{argv} {k} {n}: exit {code}\n{out}"
    unless failures.isEmpty do IO.eprintln ("\n".intercalate failures.toList)
    -- the work with a program whose identity is not that of the files of PILean's library
    let otherBuf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
    let otherOut ← AuditOut.ofStream (IO.FS.Stream.ofBuffer otherBuf) false
    auditRun base { thisBuild with identity := String.ofList (List.replicate 64 '0') }
      #[(tiny / ".lake" / "build" / "lib" / "lean").toString] {} otherOut
    let otherCode ← otherOut.finish
    let otherText := String.fromUTF8! (← otherBuf.get).data
    let otherIdentity := otherCode == 2 && !has otherText "loaded:" &&
      has otherText "refused: the .olean files of PILean in " &&
      has otherText "are not those of the sources that this program was built from"
    unless otherIdentity do IO.eprintln otherText
    return #[("audit: the work refuses, before it reads a folder of the project, when the .olean \
        files of PILean's library do not hold the sources of the program's identity",
        otherIdentity),
      ("audit: an error of the output stream in the middle of a run is a refusal that quotes \
        it, and the run ends with its summary and the exit code 2", stream),
      (s!"audit: an error of the system at the first and the last action of each kind, in the \
        first process, in the work and in --identity ({injected} runs), is a refusal and the \
        summary, exit code 2", failures.isEmpty && injected > 30)]

/-- The lakefile of a package `pkg` whose library `lib` is every module below `lib`. -/
def plainLakefile (pkg lib : String) : String := lakefileOf pkg lib []

/-- Writes a Lake project with only a lakefile in the folder `dir`. -/
def emptyProject (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lakefile.lean") (plainLakefile "empty" "Empty")

/-- Runs `cmd` with `args`, and fails if it does not exit with 0. -/
def run! (cmd : String) (args : Array String) (cwd : Option System.FilePath := none) :
    IO Unit := do
  let o ← IO.Process.output { cmd, args, cwd }
  unless o.exitCode == 0 do throw (IO.userError s!"{cmd} {args}: {o.stdout}{o.stderr}")

/-- The runs of `boundaryChecks`, in the empty folder `tmp`. -/
def boundaryRuns (tmp : System.FilePath) : IO (Array (String × Bool)) := do
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let toolchain ← IO.FS.readFile "lean-toolchain"
  -- a small project without figures, built, with two modules
  let tiny := tmp / "tiny"
  IO.FS.createDirAll (tiny / "Tiny")
  IO.FS.writeFile (tiny / "lean-toolchain") toolchain
  IO.FS.writeFile (tiny / "lakefile.lean") (plainLakefile "tiny" "Tiny")
  IO.FS.writeFile (tiny / "Tiny" / "A.lean") "/-- A fact. -/\ntheorem Tiny.a : True := trivial\n"
  IO.FS.writeFile (tiny / "Tiny" / "B.lean") "/-- A fact. -/\ntheorem Tiny.b : True := trivial\n"
  -- author code that runs during the build and makes an unreadable folder whose name forges lines
  let chm := tmp / "chm"
  IO.FS.createDirAll chm
  IO.FS.writeFile (chm / "lean-toolchain") toolchain
  IO.FS.writeFile (chm / "lakefile.lean") (plainLakefile "chm" "Chm")
  IO.FS.createDirAll (chm / "Chm")
  IO.FS.writeFile (chm / "Chm" / "Make.lean") ("/-! Author code that runs during the build. -/\n" ++
    "#eval show IO Unit from do\n" ++
    "  let d : System.FilePath := \".lake/build/lib/lean/z\\nok: \\\"Chm.b\\\" linked\\n\" / " ++
    "\"\\nsummary: figures=1 ok=1 established=1 not-established=0 differences=0 " ++
    "not-registered=0 not-listed=0 refused-links=0 not-classified=0 refusals=0 subset=no " ++
    "self-check=no exit=0\\n\"\n" ++
    "  IO.FS.createDirAll d\n  IO.setAccessRights d {}\n")
  for (d, lib) in [(tiny, "Tiny"), (chm, "Chm")] do
    let b ← IO.Process.output { cmd := lake, args := #["build", lib], cwd := d, env := noNetwork }
    unless b.exitCode == 0 do
      IO.eprintln (b.stdout ++ b.stderr)
      return #[(s!"audit boundary: the project {d} builds", false)]
  let tinyLib := tiny / ".lake" / "build" / "lib" / "lean"
  let forge := "z\nok: \"Fig.a\" linked\n  established: \"Fig.a\": x\nsummary: figures=1 ok=1 \
    established=1 not-established=0 differences=0 not-registered=0 not-listed=0 refused-links=0 \
    not-classified=0 refusals=0 subset=no self-check=no exit=0\n"
  -- an unreadable folder with lines in its name, made by hand
  let hand := tmp / "hand"
  emptyProject hand
  IO.FS.createDirAll (hand / ".lake" / "build" / "lib" / "lean" / forge)
  IO.setAccessRights (hand / ".lake" / "build" / "lib" / "lean" / forge) {}
  -- an unreadable .olean file
  let unreadableFile := tmp / "ufile"
  emptyProject unreadableFile
  let ufLib := unreadableFile / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll ufLib
  IO.FS.writeBinFile (ufLib / "Tiny.olean") (← IO.FS.readBinFile (tinyLib / "Tiny" / "A.olean"))
  IO.setAccessRights (ufLib / "Tiny.olean") {}
  -- a folder whose entries can be listed but not examined, as entries removed during the walk
  let vanish := tmp / "vanish"
  emptyProject vanish
  let vLib := vanish / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll (vLib / "V")
  IO.FS.writeFile (vLib / "V" / "W.olean") ""
  let readOnly : IO.FileRight := {
    user := { read := true }, group := { read := true }, other := { read := true } }
  IO.setAccessRights (vLib / "V") readOnly
  -- a build folder that is a symbolic link to itself
  let loop := tmp / "loop"
  emptyProject loop
  IO.FS.createDirAll (loop / ".lake" / "build" / "lib")
  run! "/bin/ln" #["-s", "lean", (loop / ".lake" / "build" / "lib" / "lean").toString]
  -- folders deeper than the bound, and a path longer than the system takes
  let deep := tmp / "deep"
  emptyProject deep
  let mut d := deep / ".lake" / "build" / "lib" / "lean"
  for _ in [0:maxOleanDepth + 2] do d := d / "d"
  IO.FS.createDirAll d
  let long := tmp / "long"
  emptyProject long
  IO.FS.createDirAll (long / ".lake" / "build" / "lib" / "lean")
  let n := String.ofList (List.replicate 250 'n')
  run! "/bin/sh" #["-c", s!"cd .lake/build/lib/lean && for i in 1 2 3 4 5; do mkdir {n} && \
    cd {n}; done && : > X.olean"] long
  -- a file given as a folder, a folder that is not a build's, a project without a lakefile
  IO.FS.writeFile (tmp / "file") "x"
  IO.FS.createDirAll (tmp / "notlib")
  IO.FS.createDirAll (tmp / "nolakefile")
  -- a build folder and a manifest that lead outside the project
  let outside := tmp / "outside"
  emptyProject outside
  IO.FS.createDirAll (outside / ".lake" / "build" / "lib")
  run! "/bin/ln" #["-s", tinyLib.toString, (outside / ".lake" / "build" / "lib" / "lean").toString]
  IO.FS.createDirAll (tmp / "secret")
  IO.FS.writeFile (tmp / "secret" / "config") "stand-in secret 31415926\n"
  run! "/bin/ln" #["-s", (tmp / "secret" / "config").toString, (tiny / "m.json").toString]
  -- two packages that are one folder
  let twin := tmp / "twin"
  emptyProject twin
  let pa := twin / ".lake" / "packages" / "a" / ".lake" / "build" / "lib" / "lean"
  copyTree tinyLib pa
  run! "/bin/ln" #["-s", "a", (twin / ".lake" / "packages" / "b").toString]
  -- a project that depends on PILean, outside the workspace: its own copy of LeAnTeX's build
  let dep := tmp / "dependent"
  emptyProject dep
  copyTree tinyLib (dep / ".lake" / "build" / "lib" / "lean")
  let depTex := dep / ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll depTex
  let ownTex : System.FilePath := ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib" /
    "lean"
  for f in ["LeAnTeX.olean", "LeAnTeXFonts.olean", "LeAnTeXEmbed.olean"] do
    IO.FS.writeBinFile (depTex / f) (← IO.FS.readBinFile (ownTex / f))
  -- the same copy of LeAnTeX given with --lib, and mixed with a module of another library
  let mixedTex := tmp / "mixedtex" / ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib" /
    "lean"
  emptyProject (tmp / "mixedtex")
  copyTree depTex mixedTex
  copyTree tinyLib mixedTex
  -- a manifest that lists so many files with long paths that the sandbox profile is longer than
  -- a command line can be: starting the confined process fails with an error of the system
  let big := tmp / "big"
  let longDir := (List.range 3).foldl (fun d k => d / String.ofList (List.replicate 250
    (Char.ofNat (97 + k)))) (big : System.FilePath)
  IO.FS.createDirAll longDir
  let rel := (longDir.toString.drop (big.toString.length + 1)).toString
  let zero := String.ofList (List.replicate 64 '0')
  let mut entries := #[]
  for k in [0:1400] do
    IO.FS.writeFile (longDir / s!"f{k}.svg") ""
    entries := entries.push (s!"\{\"path\":\"{rel}/f{k}.svg\",\"format\":\"svg\",\"bytes\":0," ++
      s!"\"sha256\":\"{zero}\",\"fingerprint\":\"{zero}\",\"module\":\"Tiny.A\"," ++
      s!"\"decl\":\"Tiny.f{k}\",\"file\":\"Tiny/A.lean\",\"line\":1,\"column\":0," ++
      s!"\"version\":\"0.1.0\",\"checker\":\"{zero}\",\"standing\":\"illustration\"}")
  IO.FS.writeFile (big / "manifest.json")
    ("{\"format\":\"pilean-manifest-9\",\"files\":[" ++ ",".intercalate entries.toList ++ "]}")
  -- a file that is no package in the folder of packages, as the Finder of macOS writes one
  let finder := tmp / "finder"
  run! "/bin/cp" #["-R", tiny.toString, finder.toString]
  IO.FS.createDirAll (finder / ".lake" / "packages")
  IO.FS.writeFile (finder / ".lake" / "packages" / ".DS_Store") "x"
  -- a FIFO in the folder of packages
  let fifoPkg := tmp / "fifopkg"
  run! "/bin/cp" #["-R", tiny.toString, fifoPkg.toString]
  IO.FS.createDirAll (fifoPkg / ".lake" / "packages")
  run! "/usr/bin/mkfifo" #[(fifoPkg / ".lake" / "packages" / "f").toString]
  -- a file that another Lean wrote, left in a build folder: the header names another commit
  let stale := tmp / "stale"
  run! "/bin/cp" #["-R", tiny.toString, stale.toString]
  let staleFile := stale / ".lake" / "build" / "lib" / "lean" / "Tiny" / "B.olean"
  let whole ← IO.FS.readBinFile staleFile
  IO.FS.writeBinFile staleFile (whole.extract 0 0x28 ++
    (String.ofList (List.replicate 40 '0')).toUTF8 ++ whole.extract 0x50 whole.size)
  -- a package in a folder below its clone, as the project's manifest of Lake records it
  let sub := tmp / "sub"
  emptyProject sub
  let lakeManifest := fun (subDir : String) =>
    "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{\"url\": \
      \"https://example.org/dep\", \"type\": \"git\", \"subDir\": \"" ++ subDir ++ "\", \"scope\": \
      \"\", \"rev\": \"0123\", \"name\": \"«dep-pkg»\", \"manifestFile\": \"lake-manifest.json\", \
      \"inputRev\": \"0123\", \"inherited\": false, \"configFile\": \"lakefile.lean\"}, {\"url\": \
      \"https://example.org/other\", \"type\": \"git\", \"subDir\": null, \"scope\": \"\", \
      \"rev\": \"4567\", \"name\": \"other\", \"manifestFile\": \"lake-manifest.json\", \
      \"inputRev\": \"main\", \"inherited\": true, \"configFile\": \"lakefile.toml\"}], \"name\": \
      \"sub\", \"lakeDir\": \".lake\"}\n"
  IO.FS.writeFile (sub / "lake-manifest.json") (lakeManifest "inner/pkg")
  let subLib := sub / ".lake" / "packages" / "dep-pkg" / "inner" / "pkg" / ".lake" / "build" /
    "lib" / "lean"
  copyTree tinyLib subLib
  IO.FS.createDirAll (sub / ".lake" / "packages" / "other")
  -- a manifest of Lake whose `subDir` leads out of the package's clone
  let subUp := tmp / "subup"
  emptyProject subUp
  IO.FS.writeFile (subUp / "lake-manifest.json") (lakeManifest "../../hidden")
  IO.FS.createDirAll (subUp / ".lake" / "packages" / "dep-pkg")
  copyTree tinyLib (subUp / ".lake" / "hidden" / ".lake" / "build" / "lib" / "lean")
  -- two programs of a project, each with a root module `Main`
  let mains := tmp / "mains"
  emptyProject mains
  let mainsLib := mains / ".lake" / "build" / "lib" / "lean"
  copyTree tinyLib mainsLib
  let aOlean ← IO.FS.readBinFile (tinyLib / "Tiny" / "A.olean")
  IO.FS.writeBinFile (mainsLib / "Main.olean") aOlean
  let mainsPkg := mains / ".lake" / "packages" / "p" / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll mainsPkg
  IO.FS.writeBinFile (mainsPkg / "Main.olean") aOlean
  -- a manifest of Lake that is a symbolic link to a file outside the project
  let subLink := tmp / "sublink"
  emptyProject subLink
  IO.FS.writeFile (tmp / "elsewhere.json") (lakeManifest "inner/pkg")
  run! "/bin/ln" #["-s", (tmp / "elsewhere.json").toString,
    (subLink / "lake-manifest.json").toString]
  copyTree tinyLib (subLink / ".lake" / "packages" / "dep-pkg" / "inner" / "pkg" / ".lake" /
    "build" / "lib" / "lean")
  -- a module that two folders hold and that the run reaches only through an import
  let dup := tmp / "dup"
  IO.FS.createDirAll (dup / "Dupl")
  IO.FS.writeFile (dup / "lean-toolchain") toolchain
  IO.FS.writeFile (dup / "lakefile.lean") (plainLakefile "dup" "Dupl" ++ "lean_lib Shared\n")
  IO.FS.writeFile (dup / "Shared.lean") "/-- A fact. -/\ntheorem Shared.a : True := trivial\n"
  IO.FS.writeFile (dup / "Dupl" / "A.lean")
    "import Shared\n\n/-- A fact. -/\ntheorem Dupl.a : True := Shared.a\n"
  let dupBuilt ← IO.Process.output
    { cmd := lake, args := #["build", "Dupl"], cwd := dup, env := noNetwork }
  let dupPkg := dup / ".lake" / "packages" / "p" / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll dupPkg
  if dupBuilt.exitCode == 0 then
    IO.FS.writeBinFile (dupPkg / "Shared.olean")
      (← IO.FS.readBinFile (dup / ".lake" / "build" / "lib" / "lean" / "Shared.olean"))
  let run := fun (args : Array String) (env : Array (String × Option String)) =>
    audit args tmp tmp env
  let r := fun (args : Array String) => run args #[]
  let depRun ← r #["--project", dep.toString]
  let depLib ← r #["--lib", depTex.toString]
  let mixedRun ← r #["--project", (tmp / "mixedtex").toString]
  let subLinkRun ← r #["--project", subLink.toString]
  let dupRun ← r #["--project", dup.toString, "--module", "Dupl.A"]
  let finderRun ← r #["--project", finder.toString]
  let fifoPkgRun ← r #["--project", fifoPkg.toString]
  let staleRun ← r #["--project", stale.toString]
  let subRun ← r #["--project", sub.toString]
  let subUpRun ← r #["--project", subUp.toString]
  let mainsNamed ← r #["--project", mains.toString, "--module", "Tiny.A"]
  let mainsAll ← r #["--project", mains.toString]
  let byHand ← r #["--project", hand.toString]
  let byBuild ← r #["--project", chm.toString]
  let uFile ← r #["--project", unreadableFile.toString]
  let gone ← r #["--project", vanish.toString]
  let looped ← r #["--project", loop.toString]
  let tooDeep ← r #["--project", deep.toString]
  let tooLong ← r #["--project", long.toString]
  let relManifest ← r #["--project", tiny.toString, "--manifest", "no/such/manifest.json"]
  let libFile ← r #["--lib", (tmp / "file").toString]
  let notLib ← r #["--lib", (tmp / "notlib").toString]
  let noLakefile ← r #["--project", (tmp / "nolakefile").toString]
  let out ← r #["--project", outside.toString]
  let outNamed ← r #["--project", outside.toString, "--lib", tinyLib.toString]
  let linkManifest ← r #["--project", tiny.toString, "--manifest", (tiny / "m.json").toString]
  let varRoot ← r #["--lib", "/var/root"]
  let varDb ← r #["--lib", "/private/var/db"]
  let dyldFile := tmp / "dyld.txt"
  let dyld ← [[("DYLD_PRINT_LIBRARIES", "1"), ("DYLD_PRINT_TO_FILE", dyldFile.toString)],
      [("DYLD_OVERLAY_PATH", "/nonexistent")], [("DYLD_PILEAN_UNKNOWN", "1")]].mapM fun vs => do
    return (vs, ← run #["--project", tiny.toString] (vs.toArray.map fun (k, v) => (k, some v)))
  let none_ ← r #["--project", tiny.toString]
  let some_ ← r #["--project", tiny.toString, "--module", "Tiny.A"]
  let self ← r #["--project", tiny.toString, "--self-check"]
  let twins ← r #["--project", twin.toString]
  let bigRun ← r #["--project", tiny.toString, "--manifest", (big / "manifest.json").toString]
  let refusals := #[byHand, byBuild, uFile, gone, looped, tooDeep, tooLong, relManifest, libFile,
    notLib, noLakefile, out, linkManifest, varRoot, varDb, bigRun, fifoPkgRun, staleRun, subUpRun,
    mainsAll, subLinkRun, dupRun] ++ dyld.toArray.map (·.2)
  let all := refusals ++ #[outNamed, none_, some_, self, twins, finderRun, subRun, mainsNamed]
  let lastIsSummary := fun (o : IO.Process.Output) =>
    ((o.stdout.splitOn "\n").filter (!·.isEmpty)).getLast?.any (·.startsWith "summary: ")
  let noForged := fun (o : IO.Process.Output) =>
    linesStarting o.stdout "ok:" == [] && linesStarting o.stdout "  established:" == [] &&
      ((o.stdout.splitOn "\n").filter (·.startsWith "summary:")).length == 1
  let show_ := fun (o : IO.Process.Output) => s!"exit {o.exitCode}\n{o.stdout}{o.stderr}"
  let lines := fun (o : IO.Process.Output) => (o.stdout.splitOn "\n").toArray
  let checks := #[
    ("audit boundary: every run gives only lines of the grammar, nothing on the standard error, \
      and the summary last; each refusal gives the exit code 2 and no forged line",
      all.all (fun o => streamsOk o && lastIsSummary o && noForged o) &&
        refusals.all (·.exitCode == 2),
      (all.find? fun o => !(streamsOk o && lastIsSummary o && noForged o)).getD
        ((refusals.find? (·.exitCode != 2)).getD byHand)),
    ("audit boundary: an unreadable folder whose name forges lines, made by hand and by the \
      author's code during the build, is a refusal that quotes its name",
      has byHand.stdout "refused: the folder \"" &&
        has byHand.stdout "z\\nok: \\\"Fig.a\\\" linked" &&
        has byHand.stdout "cannot be read: \"permission denied" &&
        has byBuild.stdout "z\\nok: \\\"Chm.b\\\" linked\\n/\\nsummary: figures=1" &&
        has byBuild.stdout "cannot be read: \"permission denied", byBuild),
    ("audit boundary: an unreadable .olean file in a folder that the reader gives is a refusal",
      has uFile.stdout "/Tiny.olean\" cannot be read" &&
        has uFile.stdout "A folder that you give is read whole" && uFile.exitCode == 2, uFile),
    ("audit boundary: an entry that cannot be examined, as one removed during the walk, is a \
      refusal", has gone.stdout "refused: the entry \"" &&
        has gone.stdout "/V/W.olean\" cannot be examined", gone),
    ("audit boundary: a build folder that is a symbolic link loop is a refusal",
      has looped.stdout "refused: the entry \"" && has looped.stdout "/lib/lean\" cannot be \
        examined", looped),
    ("audit boundary: folders deeper than the bound, and a path longer than the system takes, \
      are refusals",
      has tooDeep.stdout s!"has folders more than {maxOleanDepth} levels deep" &&
        (has tooLong.stdout "refused: the folder \"" || has tooLong.stdout "refused: the entry \""),
      if has tooDeep.stdout "levels deep" then tooLong else tooDeep),
    ("audit boundary: a relative manifest that does not exist, a file given as a folder, a \
      folder that is not a build's .olean folder and a project without a lakefile are refusals",
      has relManifest.stdout "refused: the manifest cannot be read: no such file \
        \"no/such/manifest.json\"" &&
        has libFile.stdout "refused: --lib \"" && has libFile.stdout "/file\": no such folder" &&
        has notLib.stdout "it is not a folder of .olean files as Lake writes them" &&
        has noLakefile.stdout "it holds no lakefile.lean or lakefile.toml",
      if !has relManifest.stdout "no such file" then relManifest else notLib),
    ("audit boundary: a build folder that a symbolic link leads outside the project is refused, \
      and read when the reader gives it with --lib; the read grants are printed by the first \
      process before the confined process starts",
      has out.stdout "is outside the project: a symbolic link leads there" &&
        has out.stdout s!"\"{tinyLib}\"" && !has out.stdout "confined:" &&
        outNamed.exitCode == 1 &&
        has outNamed.stdout s!"reads: the folder \"{tinyLib}\" and everything in it\nconfined: ",
      if outNamed.exitCode == 1 then out else outNamed),
    ("audit boundary: a manifest that is a symbolic link is refused, and its target is not read",
      has linkManifest.stdout "is not a regular file: it is a symbolic link" &&
        !has linkManifest.stdout "31415926", linkManifest),
    ("audit boundary: /var/root and /private/var/db are refused",
      has varRoot.stdout "of another user" && has varDb.stdout "it is the private folder",
      if has varRoot.stdout "of another user" then varDb else varRoot),
    ("audit boundary: every variable whose name starts with DYLD_ is refused, also those that \
      the system's own programs never see",
      dyld.all fun (vs, o) => vs.all fun (k, _) => has o.stdout "refused: the environment sets" &&
        has o.stdout s!"\"{k}\"",
      (dyld.find? fun (vs, o) => !vs.all fun (k, _) => has o.stdout s!"\"{k}\"").map (·.2)
        |>.getD byHand),
    ("audit boundary: a run that finds no figure says that it establishes nothing, and gives \
      the exit code 1",
      none_.exitCode == 1 && has none_.stdout s!"\nnothing established: {nothingEstablishedText}\n\
        summary: figures=0" && has none_.stdout " subset=no self-check=no exit=1", none_),
    ("audit boundary: a run of some modules names the modules of the folders that it did not \
      import, and the summary says subset=yes",
      some_.exitCode == 1 && has some_.stdout "not audited: 1 modules of the folders given were \
        not imported (--module), so the audit did not look for figures in them: \"Tiny.B\"" &&
        has some_.stdout " subset=yes ", some_),
    ("audit boundary: --self-check is said on the line after the first, again before the \
      summary, and in the summary",
      (lines self)[1]? == some s!"self-check: {selfCheckGivenText}" &&
        has self.stdout s!"self-check: {selfCheckEndText}\nsummary: " &&
        has self.stdout " self-check=yes exit=1", self),
    ("audit boundary: a manifest that lists so many files that the confined process cannot be \
      started is a refusal, and what the failed start wrote to its standard error is quoted",
      has bigRun.stdout "reads: 1400 files that the manifest lists" &&
        has bigRun.stdout "refused: the confined process wrote to its standard error" &&
        has bigRun.stdout "and ended with the exit code",
      bigRun),
    ("audit boundary: a regular file in the folder of packages, as the file .DS_Store of the \
      Finder, is not a package: the project is read as without it; a FIFO there is refused and \
      named",
      finderRun.exitCode == 1 && has finderRun.stdout "confined:" &&
        has finderRun.stdout "loaded:" && linesStarting finderRun.stdout "refused:" == [] &&
        has fifoPkgRun.stdout "/.lake/packages/f\" is a symbolic link, a FIFO, a socket or a \
          device" && !has fifoPkgRun.stdout "confined:",
      if finderRun.exitCode == 1 then fifoPkgRun else finderRun),
    ("audit boundary: a file that another Lean wrote, left in a build folder, is a refusal that \
      names the file and says what to do: delete that build folder and build again",
      has staleRun.stdout "/Tiny/B.olean\" was not written by \"Lean " &&
        has staleRun.stdout "Another version of Lean wrote this file" &&
        has staleRun.stdout "Delete the build folder that holds the file (the folder .lake/build \
          of its package), build the project again, and run the audit again." &&
        has staleRun.stdout "A folder that you give is read whole", staleRun),
    ("audit boundary: the build folder of a package in a folder below its clone (subDir in the \
      project's manifest of Lake, the name written with guillemets) is found and read; a subDir \
      that leads out of the clone is not followed",
      subRun.exitCode == 1 &&
        has subRun.stdout s!"reads: the folder \"{subLib}\" and everything in it" &&
        has subRun.stdout "2 from the folders given" &&
        !has subUpRun.stdout "hidden" && !has subUpRun.stdout "loaded:",
      if subRun.exitCode == 1 then subUpRun else subRun),
    ("audit boundary: a project's manifest of Lake that is a symbolic link is refused and named; \
      the file that it leads to is not read, and no folder that it names is read",
      has subLinkRun.stdout "/sublink/lake-manifest.json\" is a symbolic link, a FIFO, a socket \
        or a device" && !has subLinkRun.stdout "confined:" && !has subLinkRun.stdout "inner/pkg",
      subLinkRun),
    ("audit boundary: a module in two folders that the run names no module of, and reaches \
      only through an import, is refused after the import and before any figure is classified",
      dupBuilt.exitCode == 0 &&
        has dupRun.stdout "refused: the module \"Shared\" is in two of the folders given: " &&
        !has dupRun.stdout "loaded:", dupRun),
    ("audit boundary: a module in two folders that the run does not import, as the root module \
      Main of two programs, does not stop a run of other modules (--module); a run that imports \
      it is refused, and the refusal says so",
      mainsNamed.exitCode == 1 && has mainsNamed.stdout "loaded:" &&
        !has mainsNamed.stdout "two of the folders" &&
        has mainsAll.stdout "refused: the module \"Main\" is in two of the folders given: " &&
        has mainsAll.stdout "and this run imports it" &&
        has mainsAll.stdout "name the modules to audit with --module" &&
        !has mainsAll.stdout "loaded:",
      if mainsNamed.exitCode == 1 then mainsAll else mainsNamed),
    ("audit boundary: a project that depends on PILean, outside its workspace, is read with \
      its own build; its copy of LeAnTeX is not used, as its copy of PILean would not be",
      depRun.exitCode == 1 && has depRun.stdout "not used: " &&
        has depRun.stdout "/.lake/packages/leantex/.lake/build/lib/lean\", which holds" &&
        !has depRun.stdout "refused:" && has depRun.stdout "loaded:", depRun),
    ("audit boundary: a copy of LeAnTeX given with --lib, or mixed with another library in a \
      project's folder, is refused",
      depLib.exitCode == 2 && has depLib.stdout "whose root is a root of LeAnTeX" &&
        mixedRun.exitCode == 2 && has mixedRun.stdout "refused: " &&
        has mixedRun.stdout "LeAnTeX", if depLib.exitCode == 2 then mixedRun else depLib),
    ("audit boundary: two packages of a project that are one folder are read once",
      twins.exitCode == 1 && (linesStarting twins.stdout "folder:").length == 1 &&
        -- Lean's library, PILean's build, LeAnTeX's build and the one folder of the twins
        (linesStarting twins.stdout "reads: the folder").length == 4 &&
        !has twins.stdout "two of the folders", twins)]
  for (n, ok, o) in checks do
    unless ok do IO.eprintln s!"{n}:\n{show_ o}"
  return checks.map fun (n, ok, _) => (n, ok)

/-- The audit on the boundary of what an author controls, as a reader runs it: folders whose
names forge lines, an unreadable folder made by the author's build code, unreadable entries, a
symbolic link loop, deep and long paths, a missing relative manifest, a file given as a folder,
build folders and a manifest that lead outside the project, private folders, variables of the
dynamic loader, a run without figures, a run of some modules only, two packages that are one
folder, a file and a FIFO in the folder of packages, a file of another Lean in a build folder, a
package in a folder below its clone, and a module that two folders hold. Each run's every line
follows the grammar, nothing is written to the standard error, the last line is the summary, and a
refusal gives the exit code 2. -/
def boundaryChecks : IO (Array (String × Bool)) := do
  IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    -- whatever happens, give back the modes that the checks take away, so that the folder can be
    -- removed
    let restore : IO Unit := do
      try discard <| IO.Process.output {
          cmd := "/bin/chmod", args := #["-R", "u+rwx", tmp.toString] }
      catch _ => pure ()
      try discard <| IO.Process.output {
          cmd := "/bin/rm", args := #["-rf", (tmp / "long").toString] }
      catch _ => pure ()
    try boundaryRuns tmp
    catch e => pure #[(s!"audit boundary: the checks ran to their end ({e})", false)]
    finally restore

/-- The command for auditing PILean's gallery, as `docs/TRUST.md` writes it in its section "The
audit": the line that starts with `.lake/build/bin/pilean-audit --lib`. -/
def galleryCommand : IO (Option (Array String)) := do
  let doc ← IO.FS.readFile ("docs" / "TRUST.md")
  let some line := (doc.splitOn "\n").find? (·.startsWith ".lake/build/bin/pilean-audit --lib")
    | return none
  return some ((line.splitOn " ").filter (!·.isEmpty)).toArray

/-- The gallery's audit, run from the repository's root as `docs/TRUST.md` writes it: every figure
that `pilean-build` renders is classified again. They are illustrations, with no theorem. The same
command on `PILeanTest.LinkedMotion` establishes the standing of its linked figure. -/
def galleryChecks : IO (Array (String × Bool)) := do
  let some cmd ← galleryCommand | return #[("audit: docs/TRUST.md gives the gallery's command",
    false)]
  let o ← IO.Process.output { cmd := cmd[0]!, args := cmd.extract 1 cmd.size }
  let figures := linesStarting o.stdout "figure: \"PILeanTest."
  let lines := (o.stdout.splitOn "\n").toArray
  let ok := o.exitCode == 0 && has o.stdout "probes: checked inside the confined process" &&
    figures.length == 85 && (linesStarting o.stdout "  established: ").isEmpty && streamsOk o &&
    lines[1]? == some s!"self-check: {selfCheckGivenText}" &&
    lines[lines.size - 3]? == some s!"self-check: {selfCheckEndText}" &&
    has o.stdout "summary: figures=85 ok=85 established=0 not-established=0 differences=0 \
      not-registered=0 not-listed=0 refused-links=0 not-classified=0 refusals=0 subset=yes \
      self-check=yes exit=0"
  unless ok do IO.eprintln s!"{cmd}: exit {o.exitCode}\n{o.stdout}{o.stderr}"
  let l ← IO.Process.output { cmd := cmd[0]!, args := (cmd.extract 1 cmd.size).map fun a =>
    if a == "PILeanTest.Build" then "PILeanTest.LinkedMotion" else a }
  let linkedOk := l.exitCode == 0 && streamsOk l &&
    (linesStarting l.stdout "  established: ").length == 1 &&
    has l.stdout "summary: figures=1 ok=1 established=1 not-established=0 differences=0"
  unless linkedOk do IO.eprintln s!"the linked motion: exit {l.exitCode}\n{l.stdout}{l.stderr}"
  return #[(s!"audit: the gallery's command of docs/TRUST.md classifies its 85 figures again \
    ({" ".intercalate cmd.toList})", ok),
    ("audit: the same command establishes the standing of the linked motion", linkedOk)]

end PILeanTest.AuditChecks
