/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILean.Trust.Verify
import PILean.Trust.AuditReplay
import PILean.Trust.AuditOutput
import Std.Internal.UV.TCP

/-!
# `pilean-audit`: the standings of a build, established again from its `.olean` files

```
pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE]
  [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--wall SECONDS]
  [--self-check] [--unconfined]
pilean-audit --identity
```

A third party runs the audit from a PILean that they got and built themselves, on the `.olean`
files of a project. The figure's author controls the project and its build, so the audit runs none
of the project's code and trusts none of its files to be what they claim:

* **Loading.** The modules of Lean's own libraries are read only from the library folder of the Lean
  that the audit was built with, and the modules of PILean's library only from the audit's own
  build (`AuditBuild`, fixed when the audit was compiled). A folder of the project that holds a
  module with the root of one of these is refused. Every other module is read from exactly one of
  the folders given; two folders with the same module are refused (`auditModuleFiles`).
* **No code of the project runs.** The modules are imported without their initializers. Only the
  environment extensions of `auditExtensions` get their state from the imported entries, by the
  functions of Lean and of PILean that this program holds (`finalizeAuditExtensions`): an extension
  of the project, a macro, an elaborator, a delaborator, a parser or a compiler pass of the
  project is not loaded. Messages are printed raw (`pp.raw`), and no term of the project is
  evaluated.
* **Classification.** Every registered figure is classified again (`figureStandingDecls`) on what
  the extensions name: only names are taken from them. The classification gives the declarations
  of the standing's theorems by full name, and those are the declarations that go to the kernel.
* **Kernel.** Everything that a figure's standing rests on is sent to the kernel again, from a base
  that holds only Lean's own libraries, PILean's library and the roots that the auditor names with
  `--trust` (`AuditReplay`). The axioms of each theorem are collected again from the checked
  constants.
* **Comparison.** The standing, its theorems and the trusted libraries of each figure are compared
  with the manifest and the source record of each of its files.

It does not draw any figure and does not read any page: it checks the value of a picture (its
floating parts and the features that can hide a mark, by the kernel), not the drawing, nor the
statements and labels that a page shows. It prints each theorem's statement raw, as the audit
prints it, for a reader to compare with the page.

**Confinement.** The `.olean` files are read into memory as Lean reads them, and Lean does not
check that such a file is well formed: a crafted file can make the process that reads it crash, or
take control of it. So the program that the reader starts reads no file of the project. It starts
itself again as a second process under the macOS sandbox (`/usr/bin/sandbox-exec`, with the profile
`confinementProfile`), and that process does all the work above. The profile denies everything
except reading Lean's library folder, the audit's PILean folder and the folders on the command
line: no file can be written, no network connection made and no process started. Before it reads a
file of the project, the second process tries to write a file, to connect to `127.0.0.1`, to start
a process and to read a file outside those folders (`confinementProbes`), and it refuses to go on
unless the sandbox refuses all of them. The first process reads the command line and the
environment, walks the names and metadata of every folder that it grants and refuses an entry that
is not a regular file or a folder and a file with more than one name (`oleanFilesWith`,
`planAudit`), starts the second process, reads its whole output, and prints its lines only when
every line follows the grammar and the run ended well (`childVerdict`); otherwise it prints one
refusal and none of them. A crafted file that takes control of the second process can still make it
print any result, a false "ok" included, or crash it. On a system without that sandbox the audit
refuses to run unless `--unconfined` is given, and then it says on every run that a crafted file
can take control of the process.

## Main definitions

* `AuditBuild`, `AuditArgs`, `parseAuditArgs`
* `auditModuleFiles`, `auditExtensions`, `finalizeAuditExtensions`
* `auditFigures`, `auditDifferences`
* `confinementProfile`, `confinementProbes`, `runConfined`
* `auditMain`: the command line
-/

open Lean Meta

namespace PILean.Trust

/-! ### The program and its command line -/

/-- What the program that runs the audit was built with, fixed when it was compiled. -/
structure AuditBuild where
  /-- The identity of the audit's sources and Lean (`auditIdentity`). -/
  identity : String
  /-- The number of source files that the identity covers. -/
  sources : Nat
  /-- The paths of those files, from the root of PILean's checkout. -/
  sourcePaths : Array String := #[]
  /-- The version of Lean that the program runs (`leanVersionLine`). -/
  lean : String
  /-- The library folder of the Lean that the program was built with (`buildToolchainDir`). -/
  toolchainDir : String
  /-- The folder of the `.olean` files of PILean's library that the program was built with
  (`buildPileanDir`). -/
  pileanDir : String
  /-- The folder of the `.olean` files of LeAnTeX, which PILean's library imports, that the
  program was built with (`buildLeantexDir`); empty for none. -/
  leantexDir : String := ""

/-- What the command line asks for. -/
structure AuditArgs where
  /-- The folders of `.olean` files given with `--lib`. -/
  libs : Array String := #[]
  /-- The project folders given with `--project`. -/
  projects : Array String := #[]
  /-- The modules to import, given with `--module`. Without one, every module of the folders. -/
  modules : Array Name := #[]
  /-- The manifest to compare with. -/
  manifest? : Option String := none
  /-- The roots that the auditor takes as given, each with the Lake package of its modules. -/
  trust : Array (Name × String) := #[]
  /-- The bound on each classification and each kernel check, in seconds. -/
  timeout : Nat := 600
  /-- The bound on the heartbeats of each classification, in thousands. -/
  heartbeats : Nat := 4000000
  /-- The bound on the whole run, in seconds, that the first process enforces on the confined
  one. -/
  wall : Nat := 3600
  /-- True if the run checks the project with the project's own copy of PILean. -/
  selfCheck : Bool := false
  /-- True if the run only prints the identity. -/
  identity : Bool := false
  /-- True if the auditor asks to read the files in this process, without confinement. -/
  unconfined : Bool := false
  /-- True in the confined process that the first process starts (`--confined`). -/
  confined : Bool := false

/-! ### The system -/

/-- Every action on the system that the audit takes, except the probes of the confinement
(`confinementProbes`), which must use the system's own functions, and the clock. The program uses
`AuditSys.real`; a test makes each kind of action fail in turn and requires a refusal each time
(`PILeanTest.AuditChecks.totalMainChecks`). -/
structure AuditSys where
  /-- The entries of a folder. -/
  readDir : System.FilePath → IO (Array IO.FS.DirEntry)
  /-- The metadata of an entry, without following a symbolic link. -/
  lstat : System.FilePath → IO IO.FS.Metadata
  /-- The metadata of an entry, following symbolic links. -/
  stat : System.FilePath → IO IO.FS.Metadata
  /-- A path with every symbolic link resolved. -/
  realPath : System.FilePath → IO System.FilePath
  /-- The bytes of a regular file, at most that many (`readRegular`). -/
  readFile : System.FilePath → Nat → IO (Except String ByteArray)
  /-- The first bytes of a file, at most that many. -/
  readPrefix : System.FilePath → Nat → IO ByteArray
  /-- The data of an `.olean` file. -/
  readModule : System.FilePath → IO (ModuleData × CompactedRegion)
  /-- The import of modules from exactly the files given, without loading extensions. -/
  importFrom : Array Import → Options → NameMap ImportArtifacts → IO Environment
  /-- A variable of the environment. -/
  getEnv : String → IO (Option String)
  /-- The path of this program. -/
  appPath : IO System.FilePath
  /-- The current folder. -/
  currentDir : IO System.FilePath
  /-- Runs a program to its end (`runPiped`). -/
  run : String → Array String → IO IO.Process.Output
  /-- Starts a program (`startPiped`). -/
  start : String → Array String → IO (IO.Process.Child ⟨.piped, .piped, .piped⟩)
  /-- Starts to watch for the signals that ask this process to end, and gives the action that
  answers the number of one that has arrived, if one has, and the action that ends the watch
  (`watchSignals`). -/
  signals : IO (IO (Option Nat) × IO Unit)

/-- Runs the program `cmd` with `args` to its end, with nothing on its standard input, and gives its
exit code and what it wrote to its standard output and error, which are pipes. With `startPiped`,
this is the only function of the audit that starts a process; neither lets the process inherit a
stream of the audit (a test checks that no constant of the audit names `IO.Process.Stdio.inherit`,
`PILeanTest.AuditChecks.writerChecks`). -/
def runPiped (cmd : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, stdin := .null, stdout := .piped, stderr := .piped }

/-- Starts the program `cmd` with `args`, with its standard input, output and error to pipes
(`runPiped`), in a session and process group of its own, so that the group can be stopped as a
whole. This process writes nothing to the pipe of the standard input and keeps it open for as long
as it holds the result. So the pipe ends when this process ends, however it ends, and the program
can tell (`confinedWatch`). -/
def startPiped (cmd : String) (args : Array String) :
    IO (IO.Process.Child ⟨.piped, .piped, .piped⟩) :=
  IO.Process.spawn {
    cmd, args, stdin := .piped, stdout := .piped, stderr := .piped, setsid := true }

/-- The signals that ask a process to end and that it can handle: `SIGHUP` (1), `SIGINT` (2, Ctrl-C
from a terminal), `SIGQUIT` (3) and `SIGTERM` (15). -/
def endSignals : Array Nat := #[1, 2, 3, 15]

/-- Starts to watch for the signals of `endSignals`, and gives the action that answers the number of
one that has arrived, if one has, and the action that ends the watch. During the watch such a signal
does not end this process: the code that watches must end the run (`runConfined`). After the watch,
a signal ends the process again, as the system does it. -/
def watchSignals : IO (IO (Option Nat) × IO Unit) := do
  let watched ← endSignals.mapM fun n => do
    let s ← Std.Internal.UV.Signal.mk n.toInt32 false
    return (n, s, ← s.next)
  let arrived : IO (Option Nat) := do
    for (n, _, p) in watched do
      if ← IO.hasFinished p.result? then return some n
    return none
  return (arrived, watched.forM fun (_, s, _) => s.stop)

/-- The system's own actions. -/
def AuditSys.real : AuditSys where
  readDir := System.FilePath.readDir
  lstat := System.FilePath.symlinkMetadata
  stat := System.FilePath.metadata
  realPath := IO.FS.realPath
  readFile := fun p cap => readRegular p cap
  readPrefix := fun p n => IO.FS.withFile p .read (·.read n.toUSize)
  readModule := readModuleData
  importFrom := fun imports opts arts => importModules (arts := arts) (loadExts := false) imports opts
  getEnv := fun v => IO.getEnv v
  appPath := IO.appPath
  currentDir := IO.currentDir
  run := runPiped
  start := startPiped
  signals := watchSignals

/-- True if the entry `p` exists (`AuditSys.lstat`); an error other than "no such file" is thrown. -/
def AuditSys.exists (sys : AuditSys) (p : System.FilePath) : IO Bool := do
  match ← (sys.lstat p).toBaseIO with
  | .ok _ => return true
  | .error (.noFileOrDirectory ..) => return false
  | .error e => throw e

/-- True if `p` is a folder, following symbolic links (`AuditSys.stat`); false if it does not exist
or is something else; an error other than "no such file" is thrown. -/
def AuditSys.isDir (sys : AuditSys) (p : System.FilePath) : IO Bool := do
  match ← (sys.stat p).toBaseIO with
  | .ok md => return md.type == .dir
  | .error (.noFileOrDirectory ..) => return false
  | .error e => throw e

/-- The module name that `m` writes: its components are the parts between the dots, taken as
they are, as the audit names a module by the path of its file (`oleanFilesBelow`). -/
def moduleNameOf (m : String) : Name :=
  (m.splitOn ".").foldl (fun n c => n.str c) .anonymous

/-- The number that the value `n` of the flag `f` gives, above 0. -/
def parseCount (f : NumberFlag) (n : String) : Except ArgProblem Nat :=
  match n.toNat? with
  | some k => if k == 0 then .error (.zero f) else .ok k
  | none => .error (.notNumber f (.of n))

/-- The command line read, or what is wrong with it. -/
def parseAuditArgs : List String → AuditArgs → Except ArgProblem AuditArgs
  | [], a => .ok a
  | "--lib" :: d :: rest, a => parseAuditArgs rest { a with libs := a.libs.push d }
  | "--project" :: d :: rest, a => parseAuditArgs rest { a with projects := a.projects.push d }
  | "--module" :: m :: rest, a =>
    parseAuditArgs rest { a with modules := a.modules.push (moduleNameOf m) }
  | "--manifest" :: f :: rest, a => parseAuditArgs rest { a with manifest? := some f }
  | "--trust" :: t :: rest, a =>
    match t.splitOn "=" with
    | [r, p] =>
      if r.isEmpty || p.isEmpty then .error (.trustForm (.of t))
      else parseAuditArgs rest { a with trust := a.trust.push (r.toName, p) }
    | _ => .error (.trustForm (.of t))
  | "--timeout" :: n :: rest, a => do
    parseAuditArgs rest { a with timeout := ← parseCount .timeout n }
  | "--heartbeats" :: n :: rest, a => do
    parseAuditArgs rest { a with heartbeats := ← parseCount .heartbeats n }
  | "--wall" :: n :: rest, a => do
    parseAuditArgs rest { a with wall := ← parseCount .wall n }
  | "--self-check" :: rest, a => parseAuditArgs rest { a with selfCheck := true }
  | "--identity" :: rest, a => parseAuditArgs rest { a with identity := true }
  | "--unconfined" :: rest, a => parseAuditArgs rest { a with unconfined := true }
  | "--confined" :: rest, a => parseAuditArgs rest { a with confined := true }
  | x :: _, _ => .error (.unknown (.of x))

/-- The arguments of the confined process for the command line `a`, the `.olean` folders `libs`
and the manifest `manifest?` that the first process resolved: `--confined`, each folder with
`--lib`, and the same modules, roots and bounds, the bound on the whole run among them
(`confinedWatch`). -/
def confinedArgv (a : AuditArgs) (libs : Array String) (manifest? : Option String) :
    Array String :=
  #["--confined"] ++ libs.flatMap (#["--lib", ·]) ++
    a.modules.flatMap (#["--module", ·.toString (escape := false)]) ++
    (manifest?.map (#["--manifest", ·])).getD #[] ++
    a.trust.flatMap (fun (r, p) => #["--trust", s!"{r}={p}"]) ++
    #["--timeout", toString a.timeout, "--heartbeats", toString a.heartbeats,
      "--wall", toString a.wall]

/-! ### The files the modules are read from -/

/-- The most levels of folders below a folder of `.olean` files that the audit reads. -/
def maxOleanDepth : Nat := 64

/-- The most entries (files and folders, every level counted) below a folder of `.olean` files that
the audit reads: far above the entries of Mathlib's build folder (about 60000). -/
def maxOleanEntries : Nat := 1000000

/-- The modules whose `.olean` files are below the folder `dir`, each with its file: one name for
each regular file `A/B/C.olean` (`A.B.C`), or the reason that the folder cannot be read completely.
Symbolic links and entries that are neither files nor folders are neither followed nor read. A
folder that cannot be read, an entry whose metadata cannot be read (for example one that was
removed while the audit read its folder), folders more than `maxDepth` levels deep and more than
`maxEntries` entries give a `WalkProblem`, never an exception. The folder is read with `readDir`
and each entry's metadata with `lstat`, which the tests replace. With `strict`, as for the folders of a
project, an entry that is neither a regular file nor a folder and a regular file with more than one
name (hard link) are a problem too (`WalkProblem.odd`). -/
def oleanFilesWith (readDir : System.FilePath → IO (Array IO.FS.DirEntry))
    (lstat : System.FilePath → IO IO.FS.Metadata) (dir : System.FilePath)
    (maxDepth : Nat := maxOleanDepth) (maxEntries : Nat := maxOleanEntries)
    (strict : Bool := false) :
    BaseIO (Except WalkProblem (Array (Name × System.FilePath))) := do
  let top := Untrusted.of dir.toString
  let mut out := #[]
  let mut todo : Array (System.FilePath × Name × Nat) := #[(dir, .anonymous, 0)]
  let mut seen := 0
  -- every folder but `dir` was counted as an entry before it was queued
  for _ in [0:maxEntries + 2] do
    let some (d, pre, depth) := todo.back? | break
    todo := todo.pop
    let es ← match ← (readDir d).toBaseIO with
      | .ok es => pure es
      | .error e => return .error (.folder (.of d.toString) (.of (toString e)))
    for e in es do
      seen := seen + 1
      if seen > maxEntries then return .error (.many top maxEntries)
      let md ← match ← (lstat e.path).toBaseIO with
        | .ok md => pure md
        | .error err => return .error (.entry (.of e.path.toString) (.of (toString err)))
      if md.type == .dir then
        if depth + 1 > maxDepth then return .error (.deep top maxDepth)
        todo := todo.push (e.path, pre.str e.fileName, depth + 1)
      else if strict && md.type != .file then
        return .error (.odd (.notPlain (.of e.path.toString)))
      else if strict && md.numLinks > 1 then
        return .error (.odd (.hardLink (.of e.path.toString) md.numLinks.toNat))
      else if md.type == .file && e.fileName.endsWith ".olean" then
        out := out.push (pre.str (e.fileName.dropEnd 6).toString, e.path)
  unless todo.isEmpty do return .error (.many top maxEntries)
  return .ok out

/-- The modules whose `.olean` files are below the folder `dir` (`oleanFilesWith`, with the actions
of `sys`). -/
def oleanFilesBelow (sys : AuditSys) (dir : System.FilePath) (strict : Bool := false) :
    BaseIO (Except WalkProblem (Array (Name × System.FilePath))) :=
  oleanFilesWith sys.readDir sys.lstat dir (strict := strict)

/-- The parts of a module's data that Lean reads for an import: the `.olean` file, with the
`.olean.server` and `.olean.private` files of a module of the module system, and the `.ir.sig` and
`.ir` files when they exist. -/
def moduleArtifacts (sys : AuditSys) (olean : System.FilePath) : IO ImportArtifacts := do
  let server := olean.addExtension "server"
  let priv := olean.addExtension "private"
  let parts ← if (← sys.exists server) && (← sys.exists priv) then pure #[olean, server, priv]
    else pure #[olean]
  let irSig := olean.withExtension "ir.sig"
  let ir := olean.withExtension "ir"
  let irParts ← if (← sys.exists irSig) then
      if (← sys.exists ir) then pure #[irSig, ir] else pure #[irSig]
    else pure #[]
  return .ofArrays #[parts, irParts]

/-- The bound on the size of each file of a module that the audit reads, 1 GiB: far above the
largest `.olean` file of Lean's libraries and of Mathlib (about 13 MiB), so that a larger file,
such as a sparse file of many GiB, is refused before Lean reads it into memory. -/
def maxModuleFileBytes : Nat := 1024 * 1024 * 1024

/-- The reason that the `.olean` file `f` is not one that the Lean of this program wrote, as far as
its first bytes tell, if there is one. Its header must start with `olean`, name the commit of this
Lean (`Lean.githash`), and, with `checkRoot`, give the address of its root object inside the file.
The parts `.olean.server` and `.olean.private` of a module of the module system refer to the main
part, so their root is not checked. Lean reads the rest of the file without checks, so this finds a
file of another Lean or a cut file, not a crafted one. -/
def oleanHeaderProblem? (sys : AuditSys) (f : System.FilePath) (checkRoot : Bool := true) :
    IO (Option HeaderProblem) := do
  let file := Untrusted.of f.toString
  let size ← try pure (← sys.stat f).byteSize catch _ => return some (.unreadable file)
  if size.toNat > maxModuleFileBytes then return some (.tooLarge file maxModuleFileBytes)
  let b ← try sys.readPrefix f 96 catch _ => return some (.unreadable file)
  let hash := Lean.githash.toUTF8
  if b.size < 96 || String.fromUTF8? (b.extract 0 5) != some "olean" then
    return some (.notOlean file)
  unless hash.size == 40 && b.extract 0x28 0x50 == hash do
    return some (.otherLean file (.of s!"Lean {Lean.versionString} (commit {Lean.githash})"))
  let word := fun (i : Nat) =>
    (List.range 8).foldl (fun acc k => acc + (b[i + k]?.getD 0).toNat * 256 ^ k) 0
  let base := word 0x50
  let root := word 0x58
  unless !checkRoot || (base ≤ root && root + 8 ≤ base + size.toNat && root ≥ base + 0x60) do
    return some (.cut file)
  return none

/-- Where the audit reads each module from, and from which kind of folder. -/
structure ModuleFiles where
  /-- The artifacts of each module. -/
  arts : NameMap ImportArtifacts := {}
  /-- The folder of each module (resolved). -/
  dirs : Std.HashMap Name String := {}
  /-- The module roots of Lean's own libraries: the names of the files and folders of the
  toolchain's library folder. -/
  toolchainRoots : Array Name := #[]
  /-- The modules of the folders given (not of the toolchain or of PILean's library). -/
  fromFolders : Array Name := #[]
  /-- The modules that two of the folders given hold, each with the two folders. The artifacts of
  such a module are those of the first folder; a run that imports one is refused
  (`twiceImported?`). -/
  twice : Array (Name × String × String) := #[]
  deriving Inhabited

/-- The module roots of the library folder `dir` of a toolchain: the name of each file `R.olean`
and of each folder `R` in it. -/
def toolchainRootsIn (sys : AuditSys) (dir : System.FilePath) : IO (Array Name) := do
  let mut out := #[]
  for e in ← sys.readDir dir do
    let isDir ← sys.isDir e.path
    let r := if e.fileName.endsWith ".olean" then some (e.fileName.dropEnd 6).toString
      else if isDir then some e.fileName else none
    if let some r := r then
      unless r.isEmpty || r.contains '.' || out.contains r.toName do out := out.push r.toName
  return out

/-- The roots of the modules of LeAnTeX's package, whose library PILean's library imports: its
libraries, its font program and its tests, which its build folder holds. -/
def leantexRoots : List Name := [`LeAnTeX, `LeAnTeXFonts, `LeAnTeXEmbed, `LeAnTeXTest]

/-- Where every module is read from (`ModuleFiles`), or the reason for a refusal:

* the modules of the toolchain's library folder `toolchain`, by their roots
* the modules of PILean's library (`libraryRoots`) from the audit's own folder `pilean`
* the modules of LeAnTeX (`leantexRoots`), which PILean's library imports, from the folder
  `leantex` of the audit's own build
* the modules of each folder of `libs`. A module whose root is a toolchain root, a root of
  PILean's library or a root of LeAnTeX, is refused, unless the folder is the audit's own folder
  (a self-check). A module
  in two of the folders is recorded (`ModuleFiles.twice`): a run that imports it is refused
  (`twiceImported?`), and a run that does not import it goes on, as when two programs of a project
  each have a root module `Main`. A file of a module that cannot be read, or whose header is not
  of this Lean (`oleanHeaderProblem?`), is refused, in whichever folder it is. The folders of `libs`
  are walked strictly (`oleanFilesWith`). -/
def auditModuleFiles (sys : AuditSys) (toolchain pilean : String) (libs : Array String)
    (leantex : String := "") : IO (Except Refusal ModuleFiles) := do
  let walk := fun (d : String) (strict : Bool) => do
    match ← oleanFilesBelow sys d strict with
    | .ok fs => pure (Except.ok fs)
    | .error w => pure (.error (Refusal.walk w))
  let mut out : ModuleFiles := { toolchainRoots := ← toolchainRootsIn sys toolchain }
  let tfs ← match ← walk toolchain false with
    | .ok fs => pure fs
    | .error e => return .error e
  for (m, f) in tfs do
    if out.toolchainRoots.contains m.getRoot then
      let a ← moduleArtifacts sys f
      out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m toolchain }
  let pfs ← match ← walk pilean false with
    | .ok fs => pure fs
    | .error e => return .error e
  for (m, f) in pfs do
    if libraryRoots.contains m.getRoot then
      let a ← moduleArtifacts sys f
      out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m pilean }
  unless leantex.isEmpty do
    let lfs ← match ← walk leantex false with
      | .ok fs => pure fs
      | .error e => return .error e
    for (m, f) in lfs do
      if leantexRoots.contains m.getRoot then
        let a ← moduleArtifacts sys f
        out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m leantex }
  for lib in libs do
    let fs ← match ← walk lib true with
      | .ok fs => pure fs
      | .error e => return .error e
    for (m, f) in fs do
      if out.toolchainRoots.contains m.getRoot then
        return .error (.toolchainRoot (.of lib) (.ofName m) (.of toolchain))
      if libraryRoots.contains m.getRoot then
        if lib == pilean then continue
        return .error (.pileanRoot (.of lib) (.ofName m) (.of pilean))
      if !leantex.isEmpty && leantexRoots.contains m.getRoot then
        if lib == leantex then continue
        return .error (.leantexRoot (.of lib) (.ofName m) (.of leantex))
      let a ← moduleArtifacts sys f
      for part in a.toArrays.flatten do
        let main := part.extension == some "olean"
        if main || part.toString.endsWith ".olean.server" ||
            part.toString.endsWith ".olean.private" then
          if let some why ← oleanHeaderProblem? sys part (checkRoot := main) then
            return .error (.unreadModule why)
        else
          let size ← try pure (some (← sys.stat part).byteSize.toNat) catch _ => pure none
          let some size := size | return .error (.unreadModule (.unreadable (.of part.toString)))
          if size > maxModuleFileBytes then
            return .error (.unreadModule (.tooLarge (.of part.toString) maxModuleFileBytes))
      if let some d := out.dirs[m]? then
        out := { out with twice := out.twice.push (m, d, lib) }
        continue
      out := { out with
        arts := out.arts.insert m a, dirs := out.dirs.insert m lib
        fromFolders := out.fromFolders.push m }
  return .ok out

/-- The refusal when one of the modules `imported` is in two of the folders given
(`ModuleFiles.twice`), if one is: the audit cannot tell which of the two files the project means.
The audit asks it of the modules that it is about to import, and again of every module that the
import loaded. -/
def twiceImported? (files : ModuleFiles) (imported : Array Name) : Option Refusal :=
  let set : Std.HashSet Name := imported.foldl (·.insert ·) {}
  (files.twice.find? (set.contains ·.1)).map fun (m, a, b) =>
    .moduleTwice (.ofName m) (.of a) (.of b)

/-- True if the absolute path `p` is the folder `dir` or inside it. -/
def isInside (dir p : String) : Bool :=
  dir == "/" || p == dir || p.startsWith (dir ++ "/")

/-- The most packages in a project's `.lake/packages` that the audit looks at. -/
def maxPackages : Nat := 4096

/-- The largest `lake-manifest.json` that the first process reads. -/
def maxLakeManifestBytes : Nat := 4 * 1024 * 1024

/-- The packages of the Lake project in the folder `root` that are in a folder below their clone
(`require … from git … / "sub/dir"`), each as the name of its clone in `.lake/packages` and the
components of the folder below it: what the project's `lake-manifest.json` records as `name` and
`subDir`. The file is the author's. It is read as data with PILean's bounded JSON reader, of at most
`maxLakeManifestBytes` bytes, and only these two texts of each package are taken from it. A `subDir`
with a component `.` or `..` is left out. Empty when there is no such file or it is not such a
manifest. A `lake-manifest.json` that is not a regular file (a symbolic link, a folder, a FIFO) is a
refusal: the first process follows no link of the project to a file that it reads. -/
def packageSubDirs (sys : AuditSys) (root : System.FilePath) :
    IO (Except Refusal (Array (String × List String))) := do
  let f := root / "lake-manifest.json"
  match ← (sys.lstat f).toBaseIO with
  | .ok md => unless md.type == .file do return .error (.entry (.notPlain (.of f.toString)))
  | .error (.noFileOrDirectory ..) => return .ok #[]
  | .error e => throw e
  let .ok bytes ← sys.readFile f maxLakeManifestBytes | return .ok #[]
  let .ok j := Json.parse bytes | return .ok #[]
  let some (.arr pkgs) := j.get? "packages" | return .ok #[]
  let mut out := #[]
  for p in pkgs do
    let some (.str name) := p.get? "name" | continue
    let some (.str sub) := p.get? "subDir" | continue
    let parts := relComponents sub
    if parts.isEmpty || parts.any (fun c => c == "." || c == "..") then continue
    out := out.push (plainPackageName name, parts)
  return .ok out

/-- The build folders of the Lake project in the folder `dir` (resolved): its own build's
(`.lake/build/lib/lean`) and that of each package in `.lake/packages`, when they exist, each
resolved and each once. The build folder of a package is in the package's folder in
`.lake/packages`, or, for a package in a folder below its clone, in that folder
(`packageSubDirs`). An entry of `.lake/packages` that is a regular file, such as the file
`.DS_Store` that the Finder of macOS writes, is not a package and is left out. The first process
reads only these names and the project's `lake-manifest.json` here. A refusal: a
`lake-manifest.json` that is not a regular file, an entry of
`.lake/packages` that is a FIFO, a socket or a device, a build folder that resolves outside `dir`
and is not one of `named` (the folders of `--lib`), a build folder that exists but is not a folder,
a path that cannot be examined or resolved, or more than `maxPackages` packages. -/
def projectLibs (sys : AuditSys) (dir : String) (named : Array String) :
    IO (Except Refusal (Array String)) := do
  let root := System.FilePath.mk dir
  let build := fun (p : System.FilePath) => p / ".lake" / "build" / "lib" / "lean"
  let mut cands := #[build root]
  let pkgs := root / ".lake" / "packages"
  if ← sys.isDir pkgs then
    let es ← match ← (sys.readDir pkgs).toBaseIO with
      | .ok es => pure es
      | .error e => return .error (.walk (.folder (.of pkgs.toString) (.of (toString e))))
    if es.size > maxPackages then return .error (.walk (.many (.of pkgs.toString) maxPackages))
    let subs ← match ← packageSubDirs sys root with
      | .ok subs => pure subs
      | .error r => return .error r
    for e in es.qsort (·.fileName < ·.fileName) do
      let md ← match ← (sys.lstat e.path).toBaseIO with
        | .ok md => pure md
        | .error err => return .error (.walk (.entry (.of e.path.toString) (.of (toString err))))
      if md.type == .file then continue
      unless md.type == .dir || md.type == .symlink do
        return .error (.entry (.notPlain (.of e.path.toString)))
      cands := cands.push (build e.path)
      for (name, parts) in subs do
        if name == e.fileName then
          cands := cands.push (build (parts.foldl (fun p (c : String) => p / c) e.path))
  let mut use := #[]
  for c in cands do
    match ← (sys.lstat c).toBaseIO with
    | .error (.noFileOrDirectory ..) => continue
    | .error e => return .error (.walk (.entry (.of c.toString) (.of (toString e))))
    | .ok _ => pure ()
    let real ← match ← (sys.realPath c).toBaseIO with
      | .ok r => pure r.toString
      | .error e => return .error (.walk (.entry (.of c.toString) (.of (toString e))))
    unless ← sys.isDir real do return .error (.notFolder (.of c.toString))
    unless isInside dir real || named.contains real do
      return .error (.outsideProject (.of real) (.of dir))
    unless use.contains real do use := use.push real
  return .ok use

/-- What the first process does with a folder of `.olean` files that it is about to give the
confined process, from the modules that its walk found. The modules of PILean's library
(`libraryRoots`) and of LeAnTeX, which PILean's library imports (`leantexRoots`), are the audit's
own: it reads them from its own build (`pilean`, `leantex`).

* a folder without such a module is read;
* the audit's own PILean or LeAnTeX folder (`own`, a self-check) is read, without its modules of
  PILean's library or of LeAnTeX, which the audit reads from its own build anyway;
* a build folder of a project (`project`) whose modules are all of PILean's library, or all of
  LeAnTeX, is the project's copy of PILean or of LeAnTeX: it is left out (`none`), and the line
  `not used` names it;
* any other folder with such a module is refused: a project's folder that holds such modules and
  modules of another library (`Refusal.mixedFolder`), and a folder of `--lib` (`Refusal.pileanRoot`,
  `Refusal.leantexRoot`). -/
def folderUse (dir pilean : String) (mods : Array Name) (project own : Bool)
    (leantex : String := "") : Except Refusal Bool :=
  let ours := fun (m : Name) =>
    libraryRoots.contains m.getRoot || (!leantex.isEmpty && leantexRoots.contains m.getRoot)
  match mods.find? ours with
  | none => .ok true
  | some p =>
    if own then .ok true
    else if !project then
      if libraryRoots.contains p.getRoot then
        .error (.pileanRoot (.of dir) (.ofName p) (.of pilean))
      else .error (.leantexRoot (.of dir) (.ofName p) (.of leantex))
    else match mods.find? (!ours ·) with
      | none => .ok false
      | some o => .error (.mixedFolder (.of dir) (.ofName p) (.ofName o))

/-- The folder of the PILean package whose build folder is `pileanDir` (`P/.lake/build/lib/lean`),
and the folder of the workspace that holds it as a dependency (`W/.lake/packages/N`), if one
does. -/
def pileanHome (pileanDir : String) : String × Option String :=
  let p := (System.FilePath.mk pileanDir).parent.bind (·.parent) |>.bind (·.parent)
    |>.bind (·.parent) |>.map (·.toString) |>.getD pileanDir
  match p.splitOn "/.lake/packages/" with
  | w :: _ :: _ => (p, some w)
  | _ => (p, none)

/-- True if the folder `lib` belongs to the PILean package of the audit (`home`) or to the
workspace that holds it: then the audit runs with the project's own copy of PILean. -/
def isOwnProjectFolder (home : String × Option String) (lib : String) : Bool :=
  lib == home.1 || lib.startsWith (home.1 ++ "/") ||
    home.2.any fun w => lib == w || lib.startsWith (w ++ "/")

/-- The most bytes of one `.olean` file of LeAnTeX that `leantexFilesProblem?` reads. -/
def maxLeantexOlean : Nat := 1024 * 1024 * 1024

/-- The first `.olean` file of the build's record of LeAnTeX (`b`, by default
`PILean.Trust.leantexBuild`) that the folder `leantex` does not hold with the record's SHA-256, if
there is one: the `.olean` files of LeAnTeX that the audit reads must be those that its PILean was
compiled against. A file of the roots of LeAnTeX's libraries (`LeAnTeX`, `LeAnTeXFonts`) in the
folder that the record does not list is named too: a module that the record does not know could
take the place of one that is not imported. A record without files names the record itself, and a
folder that cannot be read completely names the folder. -/
def leantexFilesProblem? (sys : AuditSys) (leantex : String) (b : LeantexBuild := leantexBuild) :
    IO (Option String) := do
  if b.oleans.isEmpty then return some "the build's record of LeAnTeX"
  for (p, h) in b.oleans do
    match ← (sys.readFile (System.FilePath.mk leantex / p) maxLeantexOlean).toBaseIO with
    | .ok (.ok bytes) => unless Sha256.hex (Sha256.hash bytes) == h do return some p
    | _ => return some p
  let found ← match ← oleanFilesBelow sys (System.FilePath.mk leantex) with
    | .ok fs => pure fs
    | .error _ => return some leantex
  let listed := b.oleans.map (·.1)
  for (m, _) in found do
    if leantexLibraryRoots.contains m.getRoot then
      let rel := "/".intercalate (m.components.map (·.toString)) ++ ".olean"
      unless listed.contains rel do return some rel
  return none

/-- The identity of the sources `srcs` with the Lean version `lean`: the lowercase hexadecimal
SHA-256 of the header `PILean audit 1` and a line feed, the line `lean` and a line feed, then for
each source, in the order of their paths, its path and a line feed, the length of its text in bytes
and a line feed, and the text. -/
def auditIdentityOf (lean : String) (srcs : Array (String × String)) : String :=
  Sha256.hex (Sha256.hashString ((srcs.qsort (·.1 < ·.1)).foldl
    (init := s!"PILean audit 1\n{lean}\n")
    fun acc (path, text) => acc ++ path ++ "\n" ++ toString text.utf8ByteSize ++ "\n" ++ text))

/-- The pairs of string literals `(a, b)` of an expression: every application of `Prod.mk` to two
string literals in it. -/
partial def stringPairs (e : Expr) (acc : Array (String × String) := #[]) :
    Array (String × String) :=
  match e with
  | .app f a =>
    match e.getAppFn, e.getAppArgs with
    | .const ``Prod.mk _, #[_, _, .lit (.strVal x), .lit (.strVal y)] => acc.push (x, y)
    | _, _ => stringPairs a (stringPairs f acc)
  | .lam _ t b _ | .forallE _ t b _ => stringPairs b (stringPairs t acc)
  | .letE _ t v b _ => stringPairs b (stringPairs v (stringPairs t acc))
  | .mdata _ b | .proj _ _ b => stringPairs b acc
  | _ => acc

/-- The identity of the sources that the `.olean` file of `PILean.Trust.AuditSources` in the folder
`pilean` holds (`auditIdentityOf`), if the file can be read. The audit compares it with its own: the
files of PILean's library that it reads must be those it was built from. -/
def pileanFilesIdentity (sys : AuditSys) (pilean : String) (lean : String) :
    IO (Option String) := do
  let f := System.FilePath.mk pilean / "PILean" / "Trust" / "AuditSources.olean"
  unless ← sys.exists f do return none
  let (d, _) ← try sys.readModule f catch _ => return none
  for (n, c) in d.constNames.zip d.constants do
    if n == `PILean.Trust.auditSources then
      let some v := c.value? | return none
      return some (auditIdentityOf lean (stringPairs v))
  return none

/-! ### The environment extensions that the audit loads -/

/-- The persistent environment extensions whose state the audit builds from the imported entries,
by name. Each is of Lean's own libraries or of PILean's library, and its function for the imported
entries only stores them (reviewed for Lean 4.36.0): tags, maps and parametric attributes of
declarations, the classes, instances, reducibility, matchers, structures and projections that the
classification reads, the `@[implemented_by]`, `@[extern]` and `@[csimp]` data that the check of the
code reads, and PILean's figures and links. Every other extension keeps its initial state: those
whose import evaluates declarations (macros, elaborators, delaborators, parsers, attributes,
compiler passes, linters, widgets, simprocs), and `exportedAxiomsExt`, whose recorded axioms of a
module the audit does not take as given. -/
def auditExtensions : List String :=
  ["Lean.protectedExt", "_private.Lean.Namespace.0.Lean.namespacesExt", "Lean.aliasExtension",
    "Lean.auxRecExt", "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt", "Lean.noConfusionExt",
    "Lean.declRangeExt", "Lean.noncomputableExt", "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
    "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt", "Lean.classExtension",
    "reducibilityCore", "reducibilityExtra", "recExt", "Lean.Compiler.inlineAttrs",
    "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt", "Lean.projectionFnInfoExt",
    "Lean.auxParentProjInfoExt", "_private.Lean.Structure.0.Lean.structureExt",
    "Lean.regularInitAttr", "Lean.builtinInitAttr", "Lean.externAttr", "Lean.exportAttr",
    "Lean.matchPatternAttr", "Lean.Meta.Match.Extension.extension", "Lean.Meta.matcherLikeExt",
    "Lean.Meta.instanceExtension", "Lean.Compiler.implementedByAttr", "Lean.Compiler.CSimp.ext",
    "Lean.Meta.recursorAttribute", "Lean.Elab.Structural.eqnInfoExt", "Lean.Elab.WF.eqnInfoExt",
    "Lean.Elab.PartialFixpoint.eqnInfoExt", "Lean.Meta.funIndInfoExt",
    "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
    "Lean.Elab.ComputedFields.computedFieldAttr"] ++
    layoutExtensions.toList.map fun b => (layoutName b).toString

/-- The environment `env`, imported without loading extensions, with the state of each extension
of `auditExtensions` built from its imported entries by the extension's own function. The names
of the extensions of `auditExtensions` that this program does not register are returned too. -/
def finalizeAuditExtensions (env : Environment) (opts : Options) :
    IO (Environment × Array String) := do
  let mut env := env
  let exts ← persistentEnvExtensionsRef.get
  for ext in exts do
    unless auditExtensions.contains ext.name.toString do continue
    let s := ext.toEnvExtension.getState (asyncMode := .sync) env
    let st ← ext.addImportedFn s.importedEntries { env, opts }
    env := ext.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env
      { s with state := st }
  let missing := auditExtensions.toArray.filter fun n => !exts.any (·.name.toString == n)
  return (env, missing)

/-- The modules of `env` that have declarations with `@[init]` (the `initialize` declarations),
among the modules `mods`. The audit runs none of them. -/
def initModules (env : Environment) (mods : Array Name) : Array Name := Id.run do
  let mods : Std.HashSet Name := mods.foldl (·.insert ·) {}
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if mods.contains m && !(regularInitAttr.ext.getModuleEntries env i).isEmpty then
      out := out.push m
  return out

/-! ### The classification -/

/-- What the audit gives a figure: the standing's word, its theorems, the trusted libraries as the
records name them (`trustedRootTexts`), the roots that its links trust, the constants that the
standing rests on, and the checker. -/
structure AuditedFigure where
  /-- The figure's module. -/
  module : String
  /-- The figure's declaration. -/
  decl : String
  /-- The figure's declaration, as a name. -/
  declName : Name
  /-- The figure's module, as a name. -/
  moduleName : Name
  /-- The standing's word. -/
  standing : String
  /-- The standing, as the output names it. -/
  kind : AuditStanding
  /-- The theorems of the standing, none for an illustration. -/
  theorems : Option (Array String)
  /-- The declarations of those theorems, by full name, as the classification gives them
  (`figureStandingDecls`). -/
  theoremDecls : Array Name := #[]
  /-- The trusted libraries, none when there are none. -/
  trusted : Option (Array String)
  /-- The roots that the links of the standing's theorems trust. -/
  trustedRoots : Array Name := #[]
  /-- True for an illustration whose linked theorems the check refused. -/
  refused : Bool
  /-- The checker's identity. -/
  checker : String
  /-- Why the check refused each link that it refused: the theorem and the message. -/
  refusals : Array (Name × String) := #[]
  /-- The constants that the standing rests on besides the figure and its theorems: the instance
  that draws the figure, and the instances that showed a type to have an element. -/
  extraRoots : Array Name := #[]
  /-- What is wrong with the figure's record, if something is. -/
  recordProblem : Option Problem := none
  /-- For a picture of the standing `linked` or `linked-floating`: its marks that are not seen
  when the audit draws it (`pictureUnseen`). -/
  unseen : Array String := #[]
deriving Inhabited

/-- The standing `s`, as the output names it. -/
def auditStandingOf : Standing → AuditStanding
  | .linked _ => .linked
  | .linkedFloating _ => .linkedFloating
  | .partialStatement _ => .partialStatement
  | .conditional _ => .conditional
  | .illustration _ refused => if refused then .refusedIllustration else .illustration

/-- The field of the values of a picture that the audit draws, whatever field the picture has: the
check of the drawing (`PILean.Picture.visibility`) is the same code for every field, which takes
its numbers through the instances of `Scalar` and `Approx` that it is given. -/
opaque AnyField : Type

/-- The marks of the picture `fig` that are not seen when the audit draws it with its own renderer
(`PILean.Picture.visibility`), or `none` when `fig` is not a picture drawn by PILean's instance of
`ToOutputs`. The picture's value is evaluated by the compiled code of its definitions, which the
check of the code (`figureCodeProblem?`) ties to the values that the kernel checked; the instances
of `Scalar` and `Approx` are those of the accepted instance of `ToOutputs`
(`PILean.Trust.instToOutputsPicture`). -/
unsafe def pictureUnseenImpl (fig : Name) : MetaM (Option (Array String)) := do
  let .ok inst ← rendererInstance ``ToOutputs fig | return none
  unless inst.isAppOfArity ``instToOutputsPicture 3 do return none
  let args := inst.getAppArgs
  let k := args[0]!
  let info ← getConstInfo fig
  let figE := Lean.mkConst fig (info.levelParams.map fun _ => Level.zero)
  let pic ← Meta.evalExpr (Picture AnyField) (mkApp (mkConst ``PILean.Picture) k) figE
  let sv ← Meta.evalExpr (Picture.Scalar AnyField) (mkApp (mkConst ``PILean.Picture.Scalar) k)
    args[1]!
  let av ← Meta.evalExpr (Picture.Approx AnyField) (mkApp (mkConst ``PILean.Picture.Approx) k)
    args[2]!
  return some (@Picture.visibility AnyField sv av pic).toArray

@[implemented_by pictureUnseenImpl, inherit_doc pictureUnseenImpl]
opaque pictureUnseen (fig : Name) : MetaM (Option (Array String))

/-- The figure `r` classified again (`figureStandingDecls`). A figure whose table `figures%` would
refuse (another instance draws it, its picture is not drawn from its value, or two of its linked
theorems have one recorded name) gives an error. The declarations of the standing's theorems
(`AuditedFigure.theoremDecls`) are the ones that the classification gives, by full name: the
declarations that got the class are the ones that the kernel checks again and whose statements are
printed. The name at each place of the standing must be `theoremName` of the declaration at that
place, or the figure gives an error. -/
def auditFigure (r : FigureRecord) : MetaM (Except String AuditedFigure) := do
  try
    elementInstanceConstants.set {}
    let env ← getEnv
    let recordProblem : Option Problem :=
      if declModule env r.decl != r.module then
        some (.recordModule (.ofName r.module) (.ofName (declModule env r.decl)))
      else if r.file != moduleFile r.module then
        some (.recordFile (.of r.file) (.of (moduleFile r.module)))
      else none
    if let some m ← figureCodeProblem? r.decl then
      return .error s!"{r.decl}: {← m.toString}"
    let (s, roots, decls) ← figureStandingDecls r
    unless decls.map theoremName == s.theorems do
      return .error s!"{r.decl}: the theorems of its standing, {s.theorems}, are not the names of \
        the declarations that were classified, {decls}"
    let texts ← trustedRootTexts roots
    let env ← getEnv
    let mut refusals := #[]
    for l in strongLinks env r.decl ++ weakLinks env r.decl do
      if let .error m ← linkClass r.decl l.thm { named := l.trusts } then
        refusals := refusals.push (l.thm, ← m.toString)
    let renderer ← match ← rendererInstance ``ToOutputs r.decl with
      | .ok inst => pure inst.getUsedConstants
      | .error _ => pure #[]
    let elements := (← elementInstanceConstants.get).toArray
    let unseen ← if s matches .linked _ | .linkedFloating _ then
        pure ((← pictureUnseen r.decl).getD #[])
      else pure #[]
    return .ok {
      module := r.module.toString, decl := r.decl.toString, declName := r.decl,
      moduleName := r.module,
      standing := s.word, kind := auditStandingOf s, theorems := s.fields.2, theoremDecls := decls,
      trusted := if texts.isEmpty then none else some texts, trustedRoots := roots,
      refused := s matches .illustration _ true, checker := checkerId, refusals,
      extraRoots := renderer ++ elements, recordProblem, unseen }
  catch e =>
    if e.isMaxHeartbeat then throw e
    return .error s!"{r.decl}: {← e.toMessageData.toString}"

/-- A trusted library as the records name it (`trustedRootText`), without the source that a build
in a workspace adds: the audit compares the root and the package only. -/
def trustedRootKey (t : String) : String :=
  match t.splitOn ", source " with
  | k :: _ :: _ => k ++ ")"
  | _ => t

/-- Texts of the input, as the output shows them. -/
def untrustedAll (ts : Array String) : Array Untrusted := ts.map .of

/-- The differences between what the audit gives a figure (`a`) and what a manifest entry or a
source record (`src`) says (`standing`, `theorems`, `trusted`, `refused`). The checker that a build
records is the build's: it is not compared. -/
def auditDifferences (a : AuditedFigure) (src : ClaimSource) (standing : Option String)
    (theorems trusted : Option (Array String)) (refused : Bool) : Array Difference :=
  (if standing != some a.standing then #[.standing src (standing.map .of) a.kind] else #[]) ++
  (if theorems != a.theorems then
    #[.theorems src (theorems.map untrustedAll) (a.theorems.map untrustedAll)] else #[]) ++
  (if trusted.map (·.map trustedRootKey) != a.trusted.map (·.map trustedRootKey) then
    #[.trusted src (trusted.map untrustedAll) (a.trusted.map untrustedAll)] else #[]) ++
  (if refused != a.refused then #[.refused src refused a.refused] else #[])

/-! ### Running with bounds -/

/-- The result of `act`, run on a thread of its own, or none when it takes more than `secs`
seconds. -/
def withinSeconds {α : Type} (secs : Nat) (act : IO α) : IO (Option (Except IO.Error α)) := do
  let t ← IO.asTask act (prio := .dedicated)
  let deadline := (← IO.monoMsNow) + secs * 1000
  while !(← IO.hasFinished t) do
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep 20
  return some t.get

/-! ### The output -/

/-- The emitter: where the lines of a run go, and the counts of their tags. The functions of
`AuditOut` are the only code of the audit that writes to the standard output or ends the process;
nothing of the audit writes to the standard error. So every line is an `AuditLine`, or a line of the
confined process that follows the grammar with a tag of the work (`AuditOut.relay`), and the run
ends with the summary (`AuditOut.finish`). Every line passes through `AuditOut.emitText`, which
holds it to the bounds of the output (`maxAuditLineBytes`, `maxAuditLines`, `maxAuditBytes`): a line
that would pass one is replaced by the refusal `Refusal.outputBound`, and the run ends there. A test
checks on the compiled program that no other code writes (`PILeanTest.AuditChecks.writerChecks`). -/
structure AuditOut where
  /-- The stream that the lines are printed to. -/
  private stream : IO.FS.Stream
  /-- The counts of the lines printed. -/
  counts : IO.Ref AuditCounts
  /-- The number of lines and of bytes printed. -/
  size : IO.Ref (Nat × Nat)
  /-- True once the run ends on a bound of the output: the last lines are printed without the
  bounds. -/
  stopping : IO.Ref Bool
  /-- True in the first process, which prints its own last lines before the summary
  (`AuditOut.finish`); false in the confined process. -/
  top : Bool

/-- The output to the stream `s`, with nothing counted yet. -/
def AuditOut.ofStream (s : IO.FS.Stream) (top : Bool) : BaseIO AuditOut := do
  let counts ← IO.mkRef {}
  let size ← IO.mkRef (0, 0)
  let stopping ← IO.mkRef false
  return { stream := s, counts, size, stopping, top }

/-- The output to the standard output, with nothing counted yet. -/
def AuditOut.new (top : Bool) : BaseIO AuditOut := do
  AuditOut.ofStream (← IO.getStdout) top

/-- The most lines and bytes that the output `o` prints before its last lines. The confined process
keeps room for its last lines below the bounds of the output; the first process, which prints the
lines of the confined process and its own, has room for both. -/
def AuditOut.budget (o : AuditOut) : Nat × Nat :=
  if o.top then (maxAuditLines + 100000, maxAuditBytes + 64 * 1024 * 1024)
  else (maxAuditLines - 16, maxAuditBytes - 1024 * 1024)

/-- Prints the text as one line, without a check of the bounds, and counts its tag. -/
private def AuditOut.put (o : AuditOut) (text : String) (t : AuditTag) : IO Unit := do
  o.stream.putStrLn text
  o.size.modify fun (n, b) => (n + 1, b + text.utf8ByteSize + 1)
  o.counts.modify (·.add t)

/-- Prints the last lines and the summary of the lines printed, and gives their exit code. In the
first process, the last lines are the line `nothing established` when the run printed no line
`figure` and no refusal, and the line `self-check` again when the run is a self-check. -/
def AuditOut.finish (o : AuditOut) : IO UInt32 := do
  if o.top then
    let c ← o.counts.get
    if c.refusals == 0 && c.figures == 0 then
      o.put AuditLine.nothingEstablished.render AuditLine.nothingEstablished.tag
    if c.selfCheck then o.put AuditLine.selfCheckEnd.render AuditLine.selfCheckEnd.tag
  let c ← o.counts.get
  o.stream.putStrLn c.summary
  o.stream.flush
  return c.exitCode

/-- Prints the text, a line with the tag `t`, when it is at most `maxAuditLineBytes` bytes and the output
stays within its budget (`AuditOut.budget`). Otherwise it prints the refusal `Refusal.outputBound`,
the last lines and the summary, and ends the process with the exit code 2. Every line of the audit
but the summary and its last lines is printed here. -/
def AuditOut.emitText (o : AuditOut) (text : String) (t : AuditTag) : IO Unit := do
  let (lines, bytes) ← o.size.get
  let (maxLines, maxBytes) := o.budget
  let n := text.utf8ByteSize
  if (← o.stopping.get) || (n ≤ maxAuditLineBytes && lines + 1 ≤ maxLines && bytes + n + 1 ≤ maxBytes)
  then o.put text t
  else
    o.stopping.set true
    let r := AuditLine.refused .outputBound
    o.put r.render r.tag
    let code ← o.finish
    IO.Process.exit code.toUInt8

/-- Prints the line and counts it (`AuditOut.emitText`). -/
def AuditOut.emit (o : AuditOut) (l : AuditLine) : IO Unit :=
  o.emitText l.render l.tag

/-- Prints a line that the first process has read from the confined one, which follows the
grammar with the tag of the work `t` (`workLineTag?`), and counts it (`AuditOut.emitText`). A line
with a tag of the first process (`OwnTag`) cannot be passed here. -/
def AuditOut.relay (o : AuditOut) (line : String) (t : WorkTag) : IO Unit :=
  o.emitText line (.work t)

/-- Writes out what is printed. -/
def AuditOut.flush (o : AuditOut) : IO Unit :=
  o.stream.flush

/-- Prints the identity `id` alone, for `--identity`. -/
def AuditOut.identity (o : AuditOut) (id : String) : IO Unit := do
  o.stream.putStrLn id
  o.stream.flush

/-- Prints the refusal, the last lines and the summary, and ends the process with the exit code 2,
without waiting for the work that went past its bound. -/
def AuditOut.refuseNow (o : AuditOut) (r : Refusal) : IO Unit := do
  o.emit (.refused r)
  let code ← o.finish
  IO.Process.exit code.toUInt8

/-- Ends the process at once with the exit code `code` and prints nothing. The confined process ends
so in two cases. When the first process, the only reader of its lines, has ended, or the bound on
the whole run has passed and the first process did not stop it, the code is 2 (`confinedWatch`).
After its summary, the code is the summary's: the thread that waits on the standard input for the
end of the first process must not hold the end of the run (`auditMainOn`). -/
def AuditOut.endNow (_ : AuditOut) (code : UInt32) : IO Unit :=
  IO.Process.exit code.toUInt8

/-! ### The environment and the folders -/

/-- True if `n` is the name of a variable of the dynamic loader (`DYLD_…`), of Lean (`LEAN`,
`LEAN_…`), of Lake (`LAKE`, `LAKE_…`) or of elan (`ELAN`, `ELAN_…`). Lake and elan set such
variables for the programs that they start. -/
def toolVariable (n : String) : Bool :=
  n.startsWith "DYLD_" || ["LEAN", "LAKE", "ELAN"].any fun p => n == p || n.startsWith (p ++ "_")

/-- True if `c` can be part of the name of a variable of the environment. -/
def envNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The names in the text `t` of `ps -E`: the command line followed by the variables of the
environment, each written `NAME=VALUE` and separated by spaces. Every word that starts with a name
and `=` counts, so a value or an argument with such a word in it adds a name too: the list holds
every variable of the environment, and perhaps more. -/
def psEnvironmentNames (t : String) : Array String :=
  ((t.split (fun c => c == ' ' || c == '\n' || c == '\t')).toArray.filterMap fun w =>
    let w := w.toString
    match w.splitOn "=" with
    | n :: _ :: _ =>
      if !n.isEmpty && n.all envNameChar && !(n.front.isDigit) then some n else none
    | _ => none)

/-- The names of the variables of the environment that this process was started with, all of
them: on macOS from `/bin/ps -E` on this process, which shows the environment that the kernel
gave it (the system's own programs, such as `/usr/bin/env`, never see the variables `DYLD_…`, so
they cannot list them); on Linux from `/proc/self/environ`. The names of `ps -E` can hold more than
the variables (`psEnvironmentNames`). The reason when they cannot be read. -/
def startEnvironmentNames (sys : AuditSys) : IO (Except String (Array String)) := do
  if System.Platform.isOSX then
    let r ← sys.run "/bin/ps" #["-E", "-ww", "-o", "command=", "-p", toString (← IO.Process.getPID)]
    unless r.exitCode == 0 do return .error s!"/bin/ps exited with the code {r.exitCode}"
    return .ok (psEnvironmentNames r.stdout)
  else
    let b ← match ← sys.readFile "/proc/self/environ" (16 * 1024 * 1024) with
      | .ok b => pure b
      | .error e => return .error e
    let some t := String.fromUTF8? b | return .error "/proc/self/environ is not UTF-8"
    return .ok ((t.splitOn "\x00").toArray.filterMap fun kv =>
      match kv.splitOn "=" with
      | n :: _ :: _ => some n
      | _ => none)

/-- The variables of the environment that this process was started with that `toolVariable`
names (`startEnvironmentNames`), or the reason when the environment cannot be read. -/
def toolVariablesSet (sys : AuditSys) : IO (Except String (Array String)) := do
  match ← startEnvironmentNames sys with
  | .error e => return .error e
  | .ok ns => return .ok (ns.foldl (fun out n => if toolVariable n && !out.contains n then
      out.push n else out) #[])

/-- The path `p` resolved (`AuditSys.realPath`), or as given when it does not exist; another error
is thrown. -/
def realPathOr (sys : AuditSys) (p : String) : IO String := do
  match ← (sys.realPath p).toBaseIO with
  | .ok r => return r.toString
  | .error (.noFileOrDirectory ..) => return p
  | .error e => throw e

/-- The folders that the audit refuses to read as a whole, with everything inside them: the
system's own, as written and resolved. -/
def sealedFolders : Array String := #["/System", "/bin", "/sbin", "/usr/bin", "/usr/sbin",
  "/usr/lib", "/usr/libexec", "/usr/share", "/etc", "/private/etc", "/dev", "/cores"]

/-- The folders that the audit refuses to read as a whole, but not the folders inside them, as
written and resolved. -/
def systemFolders : Array String := #["/Library", "/Applications", "/Volumes", "/Network", "/usr",
  "/usr/local", "/opt", "/opt/homebrew", "/private", "/var", "/private/var", "/tmp",
  "/private/tmp", "/var/folders", "/private/var/folders"]

/-- The private folders inside each home folder: what the audit never reads, nor a folder inside
them, nor one that holds them. -/
def privateHomeFolders : Array String := #[".ssh", ".gnupg", ".aws", ".config", ".kube", ".docker",
  ".password-store", ".Trash", "Library", "Documents", "Desktop", "Downloads", "Pictures", "Movies",
  "Music"]

/-- The private folders of the system that the audit never reads, nor a folder inside them, nor one
that holds them. -/
def privateSystemFolders : Array String := #["/private/var/db", "/var/db"]

/-- What a folder of the command line must not be, hold, or be inside. Every path is resolved,
and the paths of `sealedFolders` and `systemFolders` are listed in both forms. -/
structure Protected where
  /-- The home folder of the user who runs the audit (the variable `HOME`), if it is set. -/
  home : Option String
  /-- The other home folders: each folder in `/Users` but `home`, and `/var/root`. -/
  otherHomes : Array String
  /-- The private folders (`privateHomeFolders` in each home folder, `privateSystemFolders`). -/
  privates : Array String
  /-- The roots of the volumes in `/Volumes`. -/
  volumes : Array String
  /-- The folder of temporary files (the variable `TMPDIR`). -/
  temp : Array String
  /-- The library folder of the audit's Lean. -/
  toolchain : String
  /-- The audit's program and its PILean folder. -/
  audit : Array String

/-- The entries of the folder `d`, or none when it does not exist; another error is thrown. -/
def entriesOf (sys : AuditSys) (d : System.FilePath) : IO (Array IO.FS.DirEntry) := do
  match ← (sys.readDir d).toBaseIO with
  | .ok es => pure es
  | .error (.noFileOrDirectory ..) => pure #[]
  | .error e => throw e

/-- The folders that `Protected` names, resolved, for the program built as `build` at `exe`. -/
def protectedFolders (sys : AuditSys) (build : AuditBuild) (exe : String) : IO Protected := do
  let home ← (← sys.getEnv "HOME").mapM (realPathOr sys)
  let varRoot ← realPathOr sys "/var/root"
  let mut all := #[varRoot]
  for e in ← entriesOf sys "/Users" do
    if ← sys.isDir e.path then
      let r ← realPathOr sys e.path.toString
      unless all.contains r do all := all.push r
  if let some h := home then unless all.contains h do all := all.push h
  let otherHomes := match home with
    | some h => all.filter (· != h)
    | none => #[varRoot]
  let mut privates := #[]
  for p in privateSystemFolders do privates := privates.push (← realPathOr sys p)
  for h in all do
    for n in privateHomeFolders do privates := privates.push (← realPathOr sys s!"{h}/{n}")
  let mut volumes := #[]
  for e in ← entriesOf sys "/Volumes" do
    volumes := volumes.push e.path.toString
    volumes := volumes.push (← realPathOr sys e.path.toString)
  let temp ← match ← sys.getEnv "TMPDIR" with
    | some t => pure #[← realPathOr sys t]
    | none => pure #[]
  let prot : Protected := {
    home := home
    otherHomes := otherHomes
    privates := privates
    volumes := volumes
    temp := temp
    toolchain := build.toolchainDir
    audit := #[exe, build.pileanDir] ++ (if build.leantexDir.isEmpty then #[] else
      #[build.leantexDir]) }
  return prot

/-- Why the folder `p` (resolved) is not one that the audit reads as a whole, if it is not. It must
not be `/`, a folder of the system (`sealedFolders`, `systemFolders`), or the folder of temporary
files or one that holds it; not the home folder, nor one that holds a home folder; not inside the
home folder of another user; not a private folder (`privateHomeFolders` of every home folder,
`privateSystemFolders`), inside one, or one that holds one; not the root of a volume in
`/Volumes`; not one that holds the audit's Lean; and, unless `selfCheck`, not one that holds the
audit's program or its PILean folder. -/
def broadFolder? (prot : Protected) (selfCheck : Bool) (p : String) : Option BroadFolder :=
  if p == "/" then some .root
  else if systemFolders.contains p || sealedFolders.any (isInside · p) then some .system
  else if prot.temp.any (isInside p ·) then some .holdsTemp
  else if prot.home == some p then some .home
  else match (prot.home.toArray ++ prot.otherHomes).find? (fun h => p != h && isInside p h) with
  | some h => some (.holdsHome (.of h))
  | none => match prot.otherHomes.find? (isInside · p) with
  | some h => some (.otherHome (.of h))
  | none => match prot.privates.find? (fun q => isInside q p || isInside p q) with
  | some q => some (.privateFolder (.of q))
  | none =>
    if prot.volumes.contains p then some .volumeRoot
    else if isInside p prot.toolchain then some .holdsToolchain
    else if !selfCheck && prot.audit.any fun d => p != d && isInside p d then some .holdsAudit
    else none

/-! ### Confinement -/

/-- The program that runs a command under a sandbox profile on macOS. -/
def sandboxExec : System.FilePath := "/usr/bin/sandbox-exec"

/-- The text `s` as a string of the sandbox profile language: in double quotes, with each backslash
and double quote escaped. -/
def sbplString (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- The folders that hold the absolute path `p`, from `/` down to its parent. -/
def folderAncestors (p : String) : Array String := Id.run do
  let cs := (p.splitOn "/").filter (!·.isEmpty)
  let mut out := #["/"]
  let mut acc := ""
  for c in cs.dropLast do
    acc := acc ++ "/" ++ c
    out := out.push acc
  return out


/-- The folders that the confined process reads for the command line `a` (its paths resolved):
Lean's library folder, PILean's folder and LeAnTeX's folder of the program built as `build`, and
each folder of `--lib` and `--project`. -/
def confinedFolders (build : AuditBuild) (libs : Array String) : Array String :=
  libs.foldl (fun out l => if out.contains l then out else out.push l)
    (#[build.toolchainDir, build.pileanDir] ++
      if build.leantexDir.isEmpty then #[] else #[build.leantexDir])

/-- Where the relative path `rel` of a manifest is below the folder `root`, for the confined process
to read it: `.ok (some p)` if every component but the last is a folder and the last a regular file
with one name; `.ok none` if the path is empty, has a component `.` or `..`, a component does not
exist, or one is a regular file or a folder where the other is needed (the confined process finds no
file there and says so); a refusal if a component is a symbolic link, a FIFO, a socket or a device,
or the file has more than one name (hard link). Only names and metadata are read
(`AuditSys.lstat`). -/
def listedFile (sys : AuditSys) (root : System.FilePath) (rel : String) :
    IO (Except Refusal (Option System.FilePath)) := do
  let parts := relComponents rel
  if parts.isEmpty || parts.any (fun c => c == "." || c == "..") then return .ok none
  let mut cur := root
  let mut i := 0
  for c in parts do
    i := i + 1
    cur := cur / c
    let md ← match ← (sys.lstat cur).toBaseIO with
      | .ok md => pure md
      | .error (.noFileOrDirectory ..) => return .ok none
      | .error e => throw e
    let last := i == parts.length
    if md.type == .dir && !last then continue
    if md.type == .file && last then
      if md.numLinks > 1 then
        return .error (.entry (.hardLink (.of cur.toString) md.numLinks.toNat))
      return .ok (some cur)
    if md.type == .file || md.type == .dir then return .ok none
    return .error (.entry (.notPlain (.of cur.toString)))
  return .ok none

/-- The files that the confined process reads for the manifest `mf` (resolved): the manifest, and
each file that it lists that is a regular file with one name below the manifest's folder
(`listedFile`, which follows no symbolic link, so no listed file is outside that folder), or the
refusal of `listedFile`. The manifest is read here, as a JSON file, with PILean's reader
(`Manifest.parse`); no `.olean` file is read. -/
def manifestFiles (sys : AuditSys) (mf : String) : IO (Except Refusal (Array String)) := do
  let mut out := #[mf]
  let mut seen : Std.HashSet String := {}
  let some root := (System.FilePath.mk mf).parent | return .ok out
  let .ok bytes ← sys.readFile mf (64 * 1024 * 1024) | return .ok out
  let .ok entries := Manifest.parse bytes | return .ok out
  for m in entries do
    match ← listedFile sys root m.path with
    | .error r => return .error r
    | .ok none => pure ()
    | .ok (some p) =>
      unless p.toString == mf || seen.contains p.toString do
        out := out.push p.toString
        seen := seen.insert p.toString
  return .ok out

/-- The sandbox profile under which the confined process runs the program `exe` (an absolute path
without symbolic links), reads the folders `reads` and the files `files`. Everything is denied
except:

* running `exe` itself, which `sandbox-exec` does once the profile is in force;
* reading `exe`, the folder `/`, `/dev/urandom` and the number of processors (`hw.ncpu`), which
  Lean's runtime needs to start;
* reading the folders `reads` and everything in them, and the files `files`;
* reading the metadata, not the contents, of the folders that hold `exe`, `reads` and `files`,
  which resolving a path needs.

So the process writes no file, makes no network connection and starts no process (the sandbox
denies `fork`); its output goes only to the pipes that it was started with. -/
def confinementProfile (exe : String) (reads : Array String) (files : Array String := #[]) :
    String :=
  let lit := fun (s : String) => s!"(literal {sbplString s})"
  let sub := fun (s : String) => s!"(subpath {sbplString s})"
  let metas := (reads ++ files).push exe |>.foldl (init := #[]) fun acc r =>
    acc ++ (folderAncestors r).filter (!acc.contains ·)
  "(version 1)\n(deny default)\n" ++
    s!"(allow process-exec {lit exe})\n" ++
    s!"(allow file-read* {lit exe} {lit "/"} {lit "/dev/urandom"})\n" ++
    "(allow sysctl-read (sysctl-name \"hw.ncpu\"))\n" ++
    (if reads.isEmpty then "" else
      s!"(allow file-read* {" ".intercalate (reads.map sub).toList})\n") ++
    (if files.isEmpty then "" else
      s!"(allow file-read* {" ".intercalate (files.map lit).toList})\n") ++
    s!"(allow file-read-metadata {" ".intercalate (metas.map lit).toList})\n"

/-- True if `e` is the error that the sandbox gives for an operation that it denies: `EPERM`,
"operation not permitted". -/
def deniedBySandbox (e : IO.Error) : Bool :=
  e matches .permissionDenied _ 1 _

/-- The result of one probe of the confinement: none when the sandbox denied the operation,
otherwise what happened: `none` when it succeeded, or the error. -/
def probeOutcome (act : IO Unit) : IO (Option (Option String)) := do
  try
    act
    return some none
  catch e =>
    if deniedBySandbox e then return none
    return some (some (toString e))

/-- The address `127.0.0.1:p`. -/
def loopback (p : Nat) : Std.Net.SocketAddress :=
  .v4 ⟨⟨#v[127, 0, 0, 1]⟩, p.toUInt16⟩

/-- Connects a TCP socket to `127.0.0.1` on the port `port`, and fails with the error of the
connection, if it fails. A connection that neither succeeds nor fails within 10 seconds counts as
made. So the probe that runs it (`probeOutcome`) gives none only when the sandbox denies the
connection (`EPERM`): a port where nothing listens gives the error "connection refused", which is
not a denial. -/
def connectProbe (port : Nat) : IO Unit := do
  let p ← (← Std.Internal.UV.TCP.Socket.new).connect (loopback port)
  match ← withinSeconds 10 (IO.wait p.result?) with
  | some (.ok (some (.error e))) => throw e
  | some (.error e) => throw e
  | _ => pure ()

/-- The operations that the confined process tries before it reads a file of the project, each with
the result of `probeOutcome`. Each must be denied by the sandbox:

* writing the file `pilean-audit-probe-PID` in the folder of the variable `TMPDIR` (or `/tmp`); a
  file that was written is removed;
* binding a TCP socket to `127.0.0.1`, and connecting to `127.0.0.1` on the port of the variable
  `PILEAN_AUDIT_PROBE_PORT` (or 9) (`connectProbe`);
* starting `/usr/bin/touch` on the file `pilean-audit-probe-PID-started` in the same folder;
* reading the first of `/private/etc/hosts` and `/usr/bin/true` that is outside the folders
  `reads`. -/
def confinementProbes (sys : AuditSys) (reads : Array String) :
    IO (Array (Probe × Option (Option String))) := do
  let pid ← IO.Process.getPID
  let tmp : System.FilePath := (← IO.getEnv "TMPDIR").getD "/tmp"
  let file := tmp / s!"pilean-audit-probe-{pid}"
  let started := tmp / s!"pilean-audit-probe-{pid}-started"
  let port := ((← IO.getEnv "PILEAN_AUDIT_PROBE_PORT").bind (·.toNat?)).getD 9
  let target := (#["/private/etc/hosts", "/usr/bin/true"].find? fun p =>
    !reads.any (isInside · p)).getD "/private/etc/hosts"
  let pWrite := Probe.write (.of file.toString)
  let pRead := Probe.read (.of target)
  let write ← probeOutcome do
    IO.FS.writeFile file "pilean-audit probe\n"
    try IO.FS.removeFile file catch _ => pure ()
  let bind ← probeOutcome do
    (← Std.Internal.UV.TCP.Socket.new).bind (loopback 0)
  let connect ← probeOutcome (connectProbe port)
  let spawn ← probeOutcome do
    let _ ← sys.run "/usr/bin/touch" #[started.toString]
    try IO.FS.removeFile started catch _ => pure ()
  let read ← probeOutcome do
    let _ ← IO.FS.readBinFile target
  return #[(pWrite, write), (.bind, bind), (.connect port, connect), (.spawn, spawn),
    (pRead, read)]

/-! ### The output of the confined process

The first process prints lines of the confined process only after the confined process has ended
and all of its output has been judged, and only when nothing is wrong with the run. These
properties hold by construction, each in one place:

* *Framing before judgement* (`ChildOutput.feed`): a line is exactly the bytes from the start of the
  output, or from after a line feed, up to the next line feed. Only complete lines are judged
  (`ChildOutput.take`). Bytes that wait for their line feed are never judged as a line: past
  `maxAuditLineBytes` they are one problem at once (`ChildProblem.tooLong`), and at the end of the
  output they are one problem (`ChildProblem.unterminated`).
* *Nothing after the first problem* (`ChildOutput.take`, `readChildOutput`): the first line that is
  not a line of the work, comes after the summary, or passes a bound sets `problem?`; no line is
  kept after it, the reading stops, and the first process stops the confined one (`runConfined`).
* *Bounded* (`ChildOutput.take`): at most `maxAuditLines` lines and `maxAuditBytes` bytes are kept,
  each line at most `maxAuditLineBytes` bytes.
* *All or nothing* (`childVerdict`, `runConfined`): when the run has a problem, a wall-clock bound
  passed, the confined process wrote to its standard error, crashed, or printed no summary or one
  that does not count its lines, the first process prints one refusal and none of the lines; it
  quotes at most `childShownBytes` bytes of the line at fault. Otherwise it prints the lines kept,
  each as it was read. `runConfined` prints in one place, after the verdict. -/

/-- The bytes `b` as text for a message: valid UTF-8 as it is, or each byte that is not printable
ASCII written as `\x..`. The text is shown through `Untrusted.quoted`. -/
def bytesText (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => b.foldl (init := "") fun out x =>
    if 0x20 ≤ x && x < 0x7F then out.push (Char.ofNat x.toNat)
    else out ++ "\\x" ++ String.ofList (Nat.toDigits 16 x.toNat)

/-- The first `childShownBytes` bytes of `b`, as text for a refusal. -/
def startOf (b : ByteArray) : Untrusted := .of (bytesText (b.extract 0 childShownBytes))

/-- What the first process has read of the confined process's standard output: the complete lines
judged so far, the bytes that wait for their line feed, and the first problem. -/
structure ChildOutput where
  /-- The bytes after the last line feed, at most `maxAuditLineBytes`. -/
  pending : ByteArray := .empty
  /-- The lines kept, each a complete line of the work but the summary, with its tag. -/
  lines : Array (String × WorkTag) := #[]
  /-- The summary line, once it has been read. -/
  summary? : Option String := none
  /-- The bytes of the lines read, line feeds included. -/
  bytes : Nat := 0
  /-- The counts of the lines kept (`AuditCounts.add`). -/
  counts : AuditCounts := {}
  /-- The first problem; no line is kept after it. -/
  problem? : Option ChildProblem := none
  deriving Inhabited

/-- The output with the complete line `line` (its bytes, without the line feed) judged: kept when
it is a line of the work (`workLineTag?`) before the summary and within the bounds, kept as the
summary when it is one, and otherwise the first problem. Nothing is kept after a problem. -/
def ChildOutput.take (c : ChildOutput) (line : ByteArray) : ChildOutput :=
  if c.problem?.isSome then c
  else if line.size > maxAuditLineBytes then { c with problem? := some (.tooLong (startOf line)) }
  else if c.lines.size + 2 > maxAuditLines || c.bytes + line.size + 1 > maxAuditBytes then
    { c with problem? := some .tooMuch }
  else if c.summary?.isSome then { c with problem? := some (.afterSummary (startOf line) line.size) }
  else
    let bytes := c.bytes + line.size + 1
    let bad := { c with problem? := some (.notGrammar (startOf line) line.size) }
    match String.fromUTF8? line with
    | none => bad
    | some text => match workLineTag? text with
      | some .summary => { c with summary? := some text, bytes }
      | some t => { c with lines := c.lines.push (text, t), bytes, counts := c.counts.add (.work t) }
      | none => bad

/-- The output with the bytes `chunk` read: each line that a line feed completes is judged
(`ChildOutput.take`), and the bytes after the last line feed wait in `pending`. When they pass
`maxAuditLineBytes`, the line is too long at once, without waiting for its line feed. -/
def ChildOutput.feed (c : ChildOutput) (chunk : ByteArray) : ChildOutput := Id.run do
  let mut c := c
  let mut start := 0
  for h : i in [0:chunk.size] do
    if c.problem?.isSome then return c
    if chunk[i] == 10 then
      c := { c.take (c.pending ++ chunk.extract start i) with pending := .empty }
      start := i + 1
  if c.problem?.isSome then return c
  let rest := c.pending ++ chunk.extract start chunk.size
  if rest.size > maxAuditLineBytes then return { c with problem? := some (.tooLong (startOf rest)) }
  return { c with pending := rest }

/-- The output at its end: bytes after the last line feed are a line without its end, a problem. -/
def ChildOutput.close (c : ChildOutput) : ChildOutput :=
  if c.problem?.isNone && !c.pending.isEmpty then
    { c with problem? := some (.unterminated (startOf c.pending)) }
  else c

/-- The output of the bytes `b` read in one piece (`ChildOutput.feed`, `ChildOutput.close`). -/
def ChildOutput.ofBytes (b : ByteArray) : ChildOutput := (ChildOutput.feed {} b).close

/-- Reads the confined process's standard output `h` until it ends or the output has a problem, and
gives what was read (`ChildOutput`). It stops reading at the first problem. -/
partial def readChildOutput (h : IO.FS.Handle) (c : ChildOutput := {}) : IO ChildOutput := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return c.close
  let c := c.feed chunk
  if c.problem?.isSome then return c
  readChildOutput h c

/-- What the first process prints of a run of the confined process that ended with the exit code
`code`, after it wrote `out` (`ChildOutput`) and `err` to its standard output and error: the lines
kept, or the one refusal. The refusal is the first of: a problem of the output, anything on the
standard error, an exit code above 2 (a crash), no summary, and a summary that does not count the
lines kept (`AuditCounts.add`) or does not give the exit code. -/
def childVerdict (out : ChildOutput) (err : ByteArray) (code : UInt32) :
    Except Refusal (Array (String × WorkTag)) :=
  if let some p := out.problem? then .error (.childOutput p)
  else if !err.isEmpty then .error (.childStderr (.of (bytesText err)) code.toNat)
  else if code > 2 then .error (.crashed code.toNat)
  else match out.summary? with
    | none => .error (.childOutput .noSummary)
    | some sm => match auditSummary? sm with
      | some (k, x) =>
        if k == out.counts && x == code.toNat && out.counts.exitCode == code then .ok out.lines
        else .error (.childOutput (.summaryDiffers (.of sm)))
      | none => .error (.childOutput (.summaryDiffers (.of sm)))

/-- The most bytes of the confined process's standard error that the first process keeps. -/
def maxErrorBytes : Nat := 4096

/-- Reads the confined process's standard error `h` until it ends, and keeps its first
`maxErrorBytes` bytes in `kept` as they come. Nothing of it is printed: the first process refuses
when there is any (`Refusal.childStderr`). -/
partial def collectErrors (h : IO.FS.Handle) (kept : IO.Ref ByteArray) : IO Unit := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return
  kept.modify fun k => k ++ chunk.extract 0 (maxErrorBytes - k.size)
  collectErrors h kept

/-- True when the task `t` has finished by the time `deadline` (of `IO.monoMsNow`). -/
def finishedBy {α : Type} (t : Task α) (deadline : Nat) : IO Bool := do
  while !(← IO.hasFinished t) do
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 20
  return true

/-- Stops the process group `pid` with `SIGKILL` (`/bin/kill -KILL -- -pid`): the confined process
is the leader of a group of its own (`startPiped`), so every process that it started ends with it.
True if `kill` reported no failure. -/
def killGroup (sys : AuditSys) (pid : UInt32) : IO Bool := do
  return (← sys.run "/bin/kill" #["-KILL", "--", s!"-{pid}"]).exitCode == 0

/-- Runs `cmd` with `args` and the environment `env`, nothing else of this process's environment
(through `/usr/bin/env -i`, which starts `cmd` with exactly the variables `env`), as the confined
process. Its standard output is read into a `ChildOutput` and its standard error kept; the process
is stopped with `SIGKILL`, with its process group (`killGroup`), at the first problem of its output,
after `wall` seconds, or when a signal asks this process to end (`signal`, the first action of
`AuditSys.signals`: this process does not end on such a signal while the confined one runs; it
stops the confined process and its group and refuses with `Refusal.interrupted`). Then, and only
then, the first process prints what `childVerdict` gives: the lines of the confined process, each
as it was read, or one refusal (`Refusal.wall` when it was stopped at the bound, or when its
standard output stays open past the bound after it ended). No wait has no bound: a process that
another one keeps the pipes of open cannot hold the first process. The pipe of the confined
process's standard input stays open, with nothing written, until this function returns or this
process ends. -/
def runConfinedWith (sys : AuditSys) (o : AuditOut) (signal : IO (Option Nat)) (cmd : String)
    (args : Array String) (wall : Nat) (env : Array (String × String) := #[]) : IO Unit := do
  let child ← sys.start "/usr/bin/env"
    (#["-i"] ++ env.map (fun (k, v) => s!"{k}={v}") ++ #[cmd] ++ args)
  let tOut ← IO.asTask (readChildOutput child.stdout) (prio := .dedicated)
  let errs ← IO.mkRef ByteArray.empty
  let tErr ← IO.asTask (collectErrors child.stderr errs) (prio := .dedicated)
  let deadline := (← IO.monoMsNow) + wall * 1000
  let stop : IO UInt32 := do
    unless ← killGroup sys child.pid do child.kill
    child.wait
  let verdictOf := fun (code : UInt32) => do
    unless ← finishedBy tOut deadline do return .error (.wall wall)
    let out ← IO.ofExcept (← IO.wait tOut)
    discard (finishedBy tErr (min deadline ((← IO.monoMsNow) + 2000)))
    return childVerdict out (← errs.get) code
  let mut verdict : Option (Except Refusal (Array (String × WorkTag))) := none
  while verdict.isNone do
    if let some n ← signal then
      -- a failure to stop the group must not hide the refusal: the confined process also ends
      -- when this process ends (`confinedWatch`)
      try discard stop catch _ => (try child.kill catch _ => pure ())
      verdict := some (.error (.interrupted n))
    else if let some code ← child.tryWait then verdict := some (← verdictOf code)
    else if (← IO.monoMsNow) ≥ deadline then
      discard stop
      verdict := some (.error (.wall wall))
    else if ← IO.hasFinished tOut then
      let bad := match ← IO.wait tOut with
        | .ok out => out.problem?.isSome
        | .error _ => true
      if bad then verdict := some (← verdictOf (← stop)) else IO.sleep 50
    else IO.sleep 50
  -- the one place where the first process prints lines of the confined process
  match verdict with
  | some (.ok lines) => for (l, t) in lines do o.relay l t
  | some (.error r) => o.emit (.refused r)
  | none => o.emit (.refused (.childOutput .noSummary))
  o.flush

/-- Runs the confined process (`runConfinedWith`) while it watches for the signals that ask this
process to end (`AuditSys.signals`); the watch ends with the run, however it ends. -/
def runConfined (sys : AuditSys) (o : AuditOut) (cmd : String) (args : Array String) (wall : Nat)
    (env : Array (String × String) := #[]) : IO Unit := do
  let (signal, release) ← sys.signals
  try runConfinedWith sys o signal cmd args wall env
  finally release

/-- What the first process gives the audit to read, from the command line: the folders of `.olean`
files (`AuditPlan.libs`), the manifest and its files, and the folders that it leaves out. -/
structure AuditPlan where
  /-- The folders of `.olean` files, resolved, each once: those of `--lib`, then the build folders
  of each project (`projectLibs`), each walked (`oleanFilesWith`, strictly) and kept
  (`folderUse`). -/
  libs : Array String := #[]
  /-- The build folders of the projects that hold only modules of PILean's library, or only
  modules of LeAnTeX, left out (`folderUse`). -/
  notUsed : Array String := #[]
  /-- The folders that belong to the PILean package of the audit or to its workspace
  (`isOwnProjectFolder`). -/
  own : Array String := #[]
  /-- The manifest, resolved. -/
  manifest? : Option String := none
  /-- The manifest and the files that it lists (`manifestFiles`). -/
  files : Array String := #[]
  deriving Inhabited

/-- What the first process gives the audit to read for the command line `args` of the program
built as `build`, with the folders `prot` that it protects, or the refusal:

* each folder of `--lib` must exist, is resolved, must not be one that `broadFolder?` names, and
  must end in `lib/lean`, as the `.olean` folder of a Lake build;
* each folder of `--project` must exist, is resolved, must not be one that `broadFolder?` names,
  and must hold `lakefile.lean` or `lakefile.toml`; its build folders (`projectLibs`) must lie
  inside it or be given with `--lib`, and must not be ones that `broadFolder?` names;
* every folder above is walked, names and metadata only (`oleanFilesWith`, strictly): an entry that
  is not a regular file or a folder, a file with more than one name, an error, and the bounds of the
  walk are refusals; then `folderUse` keeps it, leaves it out or refuses it;
* the manifest's folder, resolved, must not be one that `broadFolder?` names; the manifest must be
  a regular file with one name, not a symbolic link; and its files are those of `manifestFiles`. -/
def planAudit (sys : AuditSys) (build : AuditBuild) (args : AuditArgs) (prot : Protected) :
    IO (Except Refusal AuditPlan) := do
  let broad := broadFolder? prot args.selfCheck
  let mut libs : Array String := #[]
  for d in args.libs do
    unless ← sys.isDir d do return .error (.noSuchFolder .lib (.of d))
    let r := (← sys.realPath d).toString
    if let some why := broad r then return .error (.broadFolder .lib (.of r) why)
    unless r.endsWith "/lib/lean" do return .error (.notLakeLayout .lib (.of r))
    unless libs.contains r do libs := libs.push r
  let named := libs
  let mut cands : Array (String × Bool) := libs.map (·, false)
  let mut projects : Array String := #[]
  for d in args.projects do
    unless ← sys.isDir d do return .error (.noSuchFolder .project (.of d))
    let r := (← sys.realPath d).toString
    if let some why := broad r then return .error (.broadFolder .project (.of r) why)
    unless (← sys.exists (System.FilePath.mk r / "lakefile.lean")) ||
        (← sys.exists (System.FilePath.mk r / "lakefile.toml")) do
      return .error (.notLakeLayout .project (.of r))
    projects := projects.push r
    let use ← match ← projectLibs sys r named with
      | .ok us => pure us
      | .error e => return .error e
    for l in use do
      if let some why := broad l then return .error (.broadFolder .project (.of l) why)
      unless cands.any (·.1 == l) do cands := cands.push (l, true)
  -- every folder that the confined process may read is walked here, before it is granted
  let mut kept : Array String := #[]
  let mut notUsed : Array String := #[]
  for (l, project) in cands do
    let mods ← match ← oleanFilesBelow sys l (strict := true) with
      | .ok fs => pure (fs.map (·.1))
      | .error w => return .error (.walk w)
    match folderUse l build.pileanDir mods project
        (l == build.pileanDir || (!build.leantexDir.isEmpty && l == build.leantexDir))
        build.leantexDir with
    | .error r => return .error r
    | .ok true => kept := kept.push l
    | .ok false => notUsed := notUsed.push l
  let home := pileanHome build.pileanDir
  let own := kept.filter (isOwnProjectFolder home) ++
    projects.filter fun p => isOwnProjectFolder home p || home.1.startsWith (p ++ "/")
  let mut plan : AuditPlan := { libs := kept, notUsed, own }
  if let some m := args.manifest? then
    let given := System.FilePath.mk m
    let cwd ← sys.currentDir
    let abs := if given.isAbsolute then given else cwd / given
    let dir ← realPathOr sys ((abs.parent.map (·.toString)).getD "/")
    if let some why := broad dir then return .error (.manifestBroad (.of dir) why)
    let md ← match ← (sys.lstat abs).toBaseIO with
      | .ok md => pure md
      | .error (.noFileOrDirectory ..) => return .error (.manifestMissing (.of m))
      | .error e => throw e
    unless md.type == .file do return .error (.manifestNotRegular (.of m))
    if md.numLinks > 1 then return .error (.entry (.hardLink (.of m) md.numLinks.toNat))
    let real := (← sys.realPath abs).toString
    let files ← match ← manifestFiles sys real with
      | .ok fs => pure fs
      | .error r => return .error r
    plan := { plan with manifest? := some real, files }
  return .ok plan

/-! ### The command line -/

/-- The audit itself, as the confined process (or an unconfined run) does it, on the `.olean`
folders `libs` (resolved), for the command line `args` of the program built as `build`. It prints
its lines to `o`; the exit code is that of the lines (`AuditCounts.exitCode`). -/
def auditRun (sys : AuditSys) (build : AuditBuild) (libs0 : Array String) (args : AuditArgs)
    (o : AuditOut) : IO Unit := do
  let emit := o.emit
  let refuse := fun (r : Refusal) => o.emit (.refused r)
  -- the toolchain and PILean that this program was built with
  let initOlean := System.FilePath.mk build.toolchainDir / "Init.olean"
  if let some why ← oleanHeaderProblem? sys initOlean then
    return ← refuse (.toolchainNotLean (.of build.toolchainDir) (.of build.lean) why)
  match ← pileanFilesIdentity sys build.pileanDir build.lean with
  | some id =>
    unless id == build.identity do return ← refuse (.pileanNotThose (.of build.pileanDir))
  | none => return ← refuse (.pileanMissing (.of build.pileanDir))
  unless build.leantexDir.isEmpty do
    if let some f ← leantexFilesProblem? sys build.leantexDir then
      return ← refuse (.leantexNotThose (.of build.leantexDir) (.of f))
  -- the folders of the project
  let mut libs : Array String := #[]
  for d in libs0 do
    unless ← sys.isDir d do return ← refuse (.noSuchFolder .lib (.of d))
    let r := (← sys.realPath d).toString
    unless libs.contains r do libs := libs.push r
  for l in libs do emit (.folder (.of l))
  let files ← match ← auditModuleFiles sys build.toolchainDir build.pileanDir libs
      build.leantexDir with
    | .ok f => pure f
    | .error e => return ← refuse e
  let mods := if args.modules.isEmpty then files.fromFolders else args.modules
  if mods.isEmpty then return ← refuse .noModule
  if let some r := twiceImported? files mods then return ← refuse r
  -- the import: nothing is found outside the files above, and nothing runs
  searchPathRef.set []
  let opts : Options := (maxHeartbeats.set {} args.heartbeats).setBool `pp.raw true
  let imports := mods.map ({ module := · })
  let env0 ← try sys.importFrom imports opts files.arts
    catch e => return ← refuse (.cannotImport (.of (toString e)))
  if let some r := twiceImported? files env0.header.moduleNames then return ← refuse r
  -- the records of the figures in the project's modules must have the layout that this audit reads
  for h : i in [0:env0.header.moduleNames.size] do
    let some d := env0.header.moduleData[i]? | continue
    if let some ext := otherLayout? (d.entries.map (·.1)) then
      if layoutExtensions.contains ext then
        return ← refuse (.recordUnnumbered (.ofName env0.header.moduleNames[i]) (.ofName ext)
          recordLayout)
      return ← refuse (.recordLayout (.ofName env0.header.moduleNames[i]) (.ofName ext)
        recordLayout)
  let (env, missing) ← finalizeAuditExtensions env0 opts
  unless missing.isEmpty do return ← refuse (.missingExtensions (untrustedAll missing))
  -- the trust boundary of the classification reads where each module came from
  libDirCache.set (files.dirs.fold (init := {}) fun m k v => m.insert k (some v))
  toolchainLibCache.set (some build.toolchainDir)
  workspaceCache.set (some #[])
  let n := env.header.moduleNames
  let inToolchain := n.filter (files.dirs[·]? == some build.toolchainDir)
  let inPilean := n.filter fun m =>
    files.dirs[m]? == some build.pileanDir && libraryRoots.contains m.getRoot
  emit (.loaded n.size inToolchain.size inPilean.size (n.size - inToolchain.size - inPilean.size))
  let importedSet : Std.HashSet Name := n.foldl (·.insert ·) {}
  let left := files.fromFolders.filter (!importedSet.contains ·)
  unless left.isEmpty do
    emit (.notAudited left.size ((left.extract 0 notAuditedShown).map .ofName))
  let inits := initModules env files.fromFolders
  unless inits.isEmpty do emit (.notRun inits.size ((inits.extract 0 8).map .ofName))
  -- the roots that the auditor takes as given
  let figs := sortedFigures env
  if let some (a, b) := figuresAlike? figs then
    return ← refuse (.figuresAlike (.ofName a.decl) (.ofName a.module) (.ofName b.module))
  let figPkgs := figs.filterMap fun r => modulePackage? env (declModule env r.decl)
  let mut trustedMods : Array Name := #[]
  for (r, p) in args.trust do
    let ur := Untrusted.ofName r
    let up := Untrusted.of p
    if toolchainRoots.contains r || files.toolchainRoots.contains r || libraryRoots.contains r then
      return ← refuse (.trustBuiltin ur up)
    let rm := n.filter (·.getRoot == r)
    let some first := rm[0]? | return ← refuse (.trustNoModule ur up)
    for m in rm do
      let mp := modulePackage? env m
      unless mp.map plainPackageName == some (plainPackageName p) do
        return ← refuse (.trustPackage ur up (.ofName m) (.of (mp.getD "none")))
      unless files.dirs[m]? == files.dirs[first]? do return ← refuse (.trustFolders ur up)
    if figPkgs.any (plainPackageName · == plainPackageName p) then
      return ← refuse (.trustFigurePackage ur up)
    trustedMods := trustedMods ++ rm
    emit (.trusted ur up (.of (files.dirs[first]?.getD "")))
  let baseMods := inToolchain ++ inPilean ++ trustedMods
  let baseSet : Std.HashSet Name := baseMods.foldl (·.insert ·) {}
  let trustedSet : Std.HashSet Name := trustedMods.foldl (·.insert ·) {}
  for h : i in [0:n.size] do
    let m := n[i]
    unless trustedSet.contains m do continue
    let some d := env.header.moduleData[i]? | continue
    for imp in d.imports do
      unless baseSet.contains imp.module do
        let pkg := (modulePackage? env imp.module).getD "none"
        return ← refuse (.trustImports (.ofName m) (.ofName imp.module)
          (.ofName imp.module.getRoot) (.of pkg))
  let baseImports := baseMods.map ({ module := · })
  let base ← try sys.importFrom baseImports {} files.arts
    catch e => return ← refuse (.baseImport (.of (toString e)))
  -- classification
  let ctx : Core.Context := {
    fileName := "<pilean-audit>", fileMap := default, options := opts,
    maxHeartbeats := args.heartbeats * 1000 }
  let mut audited : Array AuditedFigure := #[]
  for r in figs do
    let run : IO (Except String AuditedFigure) := do
      let (a, _) ← ((auditFigure r).run' {} {}).toIO ctx { env }
      return a
    match ← withinSeconds args.timeout run with
    | none => return ← o.refuseNow (.classifyTime (.ofName r.decl) args.timeout)
    | some (.error e) =>
      if (toString e).startsWith "(deterministic) timeout" || (toString e).contains "maxHeartbeats"
      then return ← o.refuseNow (.classifyHeartbeats (.ofName r.decl) args.heartbeats
        (.of (toString e)))
      emit (.notClassified (.of (toString e)))
    | some (.ok (.error e)) => emit (.notClassified (.of e))
    | some (.ok (.ok a)) => audited := audited.push a
  -- the kernel, from the base, for every figure with a theorem
  let mut kenv := base.toKernelEnv
  let mut checked := 0
  -- every table of this function has the declaration's `Name` as its key, never a printed name
  let mut confirmed : Std.HashSet Name := {}
  let mut problems : Std.HashMap Name (Array Problem) := {}
  let mut statements : Std.HashMap Name (Array (Name × String × Array Name)) := {}
  for a in audited do
    let mut lines : Array Problem := #[]
    if let some p := a.recordProblem then lines := lines.push p
    for u in a.unseen do lines := lines.push (.notSeen (.of u))
    for t in a.trustedRoots do
      unless args.trust.any (·.1 == t) do
        let first := n.find? (·.getRoot == t)
        let pkg := (first.bind (modulePackage? env)).getD "none"
        let dir := (first.bind (files.dirs[·]?)).getD "no folder"
        lines := lines.push (.authorTrust (.ofName t) (.of dir) (.of pkg))
    let ts := a.theorems.getD #[]
    for t in ts do
      unless a.theoremDecls.any (theoremName · == t) do lines := lines.push (.noDeclaration (.of t))
    if a.theoremDecls.isEmpty then
      problems := problems.insert a.declName lines
      continue
    let roots := #[a.declName] ++ a.theoremDecls ++ a.extraRoots
    match auditClosure env kenv roots with
    | .error e => lines := lines.push (.restsOn (.of e))
    | .ok consts =>
      let k := kenv
      match ← withinSeconds args.timeout (k.replay consts) with
      | none => return ← o.refuseNow (.kernelTime (.of a.decl) args.timeout)
      | some (.error e) =>
        checked := checked + 1
        lines := lines.push (.kernelRefuses (.of (toString ((toString e).take 600))))
      | some (.ok k') =>
        checked := checked + 1
        kenv := k'
        for t in a.theoremDecls do
          for ax in kernelAxioms kenv t do
            unless allowedAxioms.contains ax do
              lines := lines.push (.axiom_ (.ofName t) (.ofName ax))
        -- the statement of each theorem, as the kernel's environment holds it after the check
        let mut stated := #[]
        for t in a.theoremDecls do
          match kenv.find? t with
          | some info => stated := stated.push (t, toString info.type, kernelAxioms kenv t)
          | none => lines := lines.push (.noDeclaration (.ofName t))
        if lines.isEmpty then
          confirmed := confirmed.insert a.declName
          statements := statements.insert a.declName stated
    problems := problems.insert a.declName lines
  emit (.kernel checked base.header.moduleNames.size)
  -- the lines of each figure
  let figureLines := fun (a : AuditedFigure) => do
    emit (.figure (.of a.decl) a.kind (a.theorems.map untrustedAll) (a.trusted.map untrustedAll))
    for p in problems.getD a.declName #[] do emit (.notEstablished (.of a.decl) p)
    for (t, w) in a.refusals do emit (.refusedLink (.ofName t) (.of w))
  let report := fun (a : AuditedFigure) => do
    emit (.established (.of a.decl))
    for (t, statement, axioms) in statements.getD a.declName #[] do
      emit (.statement (.ofName t) (.of statement))
      emit (.axioms (.ofName t) (axioms.map .ofName))
    if let some ts := a.trusted then emit (.trustedLibraries (untrustedAll ts))
    emit .notChecked
  -- a figure with a theorem is established only with a statement of each theorem to print
  let established := fun (a : AuditedFigure) =>
    confirmed.contains a.declName &&
      (statements.getD a.declName #[]).map (·.1) == a.theoremDecls
  let clean := fun (a : AuditedFigure) =>
    (problems.getD a.declName #[]).isEmpty && (a.theoremDecls.isEmpty || established a)
  -- a manifest names a figure by two texts. `figuresAlike?` above refused two figures of one
  -- text, so each text names one figure; a second figure under a key is a refusal, not a loss
  let textKey := fun (a : AuditedFigure) => a.module ++ "\n" ++ a.decl
  let mut found : Std.HashMap String AuditedFigure := {}
  for a in audited do
    if let some b := found[textKey a]? then
      return ← refuse (.figuresAlike (.of a.decl) (.ofName b.moduleName) (.ofName a.moduleName))
    found := found.insert (textKey a) a
  let sorted := audited.qsort (fun x y => textKey x < textKey y)
  let some mf := args.manifest? | do
    for a in sorted do
      figureLines a
      if clean a then
        emit (.ok (.of a.decl) a.kind)
        if established a then report a
  let bytes ← match ← sys.readFile mf (64 * 1024 * 1024) with
    | .ok b => pure b
    | .error e => return ← refuse (.manifestUnreadable (.of e))
  let entries ← match Manifest.parse bytes with
    | .ok es => pure es
    | .error e =>
      for a in sorted do figureLines a
      return ← emit (.difference none (.manifestInvalid (.of e)))
  let root := (System.FilePath.mk mf).parent.getD "."
  let registered : Std.HashSet String :=
    figs.foldl (fun s r => s.insert (r.module.toString ++ "\n" ++ r.decl.toString)) {}
  let mut seen : Std.HashSet Name := {}
  for m in entries do
    let key := m.module ++ "\n" ++ m.decl
    let some a := found[key]? |
      if registered.contains key then emit (.difference (some (.of m.decl)) (.unclassified (.of m.path)))
      else emit (.notRegistered (.of m.decl) (.of m.path))
    let first := !seen.contains a.declName
    if first then figureLines a
    let path := Untrusted.of m.path
    let mut diffs := auditDifferences a (.manifest path) m.standing m.theorems m.trusted m.refused
    match ← listedFile sys root m.path with
    | .ok (some p) =>
      match ← sys.readFile p (256 * 1024 * 1024) with
      | .ok b =>
        match Source.read? b with
        | .ok s =>
          diffs := diffs ++ auditDifferences a (.record path) s.standing s.theorems s.trusted
            s.refused
        | .error e => diffs := diffs.push (.recordUnreadable path (.of e))
      | .error e => diffs := diffs.push (.recordUnreadable path (.of e))
    | .ok none => diffs := diffs.push (.recordMissing path)
    | .error r => diffs := diffs.push (.recordUnreadable path (.of (AuditLine.refused r).render))
    for d in diffs do emit (.difference (some (.of a.decl)) d)
    if first then
      seen := seen.insert a.declName
      if diffs.isEmpty && clean a then
        emit (.ok (.of a.decl) a.kind)
        if established a then report a
        if let some c := m.checker then
          if c != a.checker then emit (.checkerNote (.of c) (.of a.checker))
  -- the figures of the build that the manifest does not list
  for a in sorted do
    unless seen.contains a.declName do
      figureLines a
      emit (.notListed (.of a.decl))

/-- The first process's part of a run, after the header lines, for the command line `args` of the
program built as `build`: it refuses a variable of the environment that `toolVariable` names
(unless `--self-check` is given: Lake sets such variables for the programs that it starts), resolves
and walks what the audit reads (`planAudit`), says which folders it leaves out, and either runs the
audit in this process (`--unconfined`) or prints what the confined process may read (the lines
`reads`) and starts it (`runConfined`, `confinementProfile`) with an empty environment but `TMPDIR`
and `PILEAN_AUDIT_PROBE_PORT`. On a system without `/usr/bin/sandbox-exec` it refuses unless
`--unconfined` is given. -/
def auditFirst (sys : AuditSys) (build : AuditBuild) (args : AuditArgs) (o : AuditOut) :
    IO Unit := do
  let refuse := fun (r : Refusal) => o.emit (.refused r)
  unless args.selfCheck do
    match ← toolVariablesSet sys with
    | .error e => return ← refuse (.environmentUnreadable (.of e))
    | .ok vars => unless vars.isEmpty do return ← refuse (.environment (untrustedAll vars))
  if args.libs.isEmpty && args.projects.isEmpty then return ← refuse .noFolder
  unless args.unconfined || (System.Platform.isOSX && (← sys.exists sandboxExec)) do
    return ← refuse .noSandbox
  let exe := (← sys.realPath (← sys.appPath)).toString
  let prot ← protectedFolders sys build exe
  let plan ← match ← planAudit sys build args prot with
    | .ok p => pure p
    | .error e => return ← refuse e
  for d in plan.notUsed do o.emit (.notUsed (.of d))
  unless plan.own.isEmpty do
    o.emit .selfCheckOwn
    unless args.selfCheck do return ← refuse (.ownCopy (untrustedAll plan.own)
      (.of (pileanHome build.pileanDir).1))
  if args.unconfined then
    o.emit .unconfined
    return ← auditRun sys build plan.libs { args with manifest? := plan.manifest? } o
  let reads := confinedFolders build plan.libs
  if let some p := (#[exe] ++ reads ++ plan.files).find? (·.any unsafeChar) then
    return ← refuse (.controlInPath (.of p))
  for d in reads do o.emit (.reads (.folder (.of d)))
  if let some m := plan.manifest? then
    o.emit (.reads (.file (.of m)))
    let dir := ((System.FilePath.mk m).parent.map (·.toString)).getD "/"
    o.emit (.reads (.listed (plan.files.size - 1) (.of dir)))
  o.emit .confined
  o.flush
  let env ← #["TMPDIR", "PILEAN_AUDIT_PROBE_PORT"].filterMapM fun v => do
    return (← sys.getEnv v).map (v, ·)
  runConfined sys o sandboxExec.toString
    (#["-p", confinementProfile exe reads plan.files, exe] ++
      confinedArgv args plan.libs plan.manifest?) args.wall env

/-- The seconds after the bound on the whole run at which the confined process ends by itself
(`confinedWatch`). -/
def confinedGrace : Nat := 5

/-- Makes the confined process end when the first process is gone, on two threads of their own:

* one reads the standard input, the pipe that the first process keeps open and writes nothing to
  (`startPiped`). The pipe ends when the first process ends, however it ends, a `SIGKILL` included;
  then the confined process ends at once (`AuditOut.endNow`);
* one waits `wall` seconds, the bound on the whole run that the first process passes on, and
  `confinedGrace` more, and ends the confined process then. The first process stops it at the bound,
  so this only acts when the first process did not.

Neither prints. -/
def confinedWatch (o : AuditOut) (wall : Nat) : IO Unit := do
  let stdin ← IO.getStdin
  let rec untilEnd : Nat → IO Unit
    | 0 => pure ()
    | n + 1 => do
      let b ← try stdin.read 4096 catch _ => pure ByteArray.empty
      if b.isEmpty then pure () else untilEnd n
  discard <| IO.asTask (prio := .dedicated) do
    untilEnd 1000000
    o.endNow 2
  discard <| IO.asTask (prio := .dedicated) do
    -- `IO.sleep` takes at most `2 ^ 32 - 1` milliseconds at a time
    for _ in [0:wall + confinedGrace] do IO.sleep 1000
    o.endNow 2

/-- The confined process's part of a run: it tries the operations of `confinementProbes`, refuses
unless the sandbox denies each one, starts to watch for the end of the first process
(`confinedWatch`), and then runs `auditRun` on the folders of `--lib`. -/
def auditConfined (sys : AuditSys) (build : AuditBuild) (args : AuditArgs) (o : AuditOut) :
    IO Unit := do
  let probes ← confinementProbes sys (confinedFolders build args.libs)
  let open_ := probes.filterMap fun (p, r) => r.map fun e => (p, e.map .of)
  unless open_.isEmpty do return ← o.emit (.refused (.notConfined open_))
  o.emit (.probes (probes.map (·.1)))
  confinedWatch o args.wall
  auditRun sys build args.libs args o

/-- The refusal when the source files of the program built as `build`, as they are now in the
checkout that holds its PILean folder (`pileanHome`), cannot be read or do not have the identity
that the program was built from (`auditIdentityOf`), if there is one. -/
def sourcesCheck (sys : AuditSys) (build : AuditBuild) : IO (Option Refusal) := do
  let root := (pileanHome build.pileanDir).1
  let mut srcs := #[]
  for p in build.sourcePaths do
    match ← sys.readFile (System.FilePath.mk root / p) (64 * 1024 * 1024) with
    | .ok b => match String.fromUTF8? b with
      | some t => srcs := srcs.push (p, t)
      | none => return some (.sourcesUnreadable (.of root) (.of s!"{p} is not UTF-8"))
    | .error e => return some (.sourcesUnreadable (.of root) (.of e))
  let id := auditIdentityOf build.lean srcs
  if id == build.identity then return none
  return some (.sourcesDiffer (.of root) (.of id))

/-- The `main` of `pilean-audit`, for the program built as `build`, printing to the output that
`out` makes (the first process's when its argument is true), with the actions of `sys`. It is total:
it prints only through its emitter (`AuditOut`), and every error of the system, anywhere in the run,
becomes a line `refused` (`Refusal.systemError`) with the error's text quoted, followed by the
summary; nothing reaches the standard error. The first process, and `--identity`, first check that
the source files next to the program's build have the program's identity (`sourcesCheck`). With
`--identity` it then prints the identity alone. Otherwise the first process prints the audit's
identity, the line `self-check` when `--self-check` is given, its Lean and where its PILean comes
from, then a refusal of the command line (`parseAuditArgs`) or the rest of its part (`auditFirst`);
the confined process (`--confined`) does `auditConfined`. Every run that this function ends, ends
with the summary line (`AuditCounts.summary`; the confined process then ends at once,
`AuditOut.endNow`). A run that Lean's runtime ends does not: a crash of the confined process, which
the first process turns into a refusal and its own summary, and, with `--unconfined`, a crash of the
only process, whose output then ends without a summary and whose exit code is the runtime's. The
exit code is the summary's (`AuditCounts.exitCode`): 0 when every
figure's standing is established and nothing differs, 1 when no figure was found, something differs
or a standing is not established, and 2 on a refusal. -/
def auditMainOn (out : Bool → BaseIO AuditOut) (sys : AuditSys) (build : AuditBuild)
    (argv : List String) : IO UInt32 := do
  let parsed := parseAuditArgs argv {}
  let top := match parsed with
    | .ok a => !a.confined
    | .error _ => true
  let o ← out top
  try
    match parsed with
    | .ok a =>
      if a.identity then
        match ← sourcesCheck sys build with
        | none => o.identity build.identity; return 0
        | some r => o.emit (.refused r)
      else if a.confined then auditConfined sys build a o
      else
        o.emit (.header (.of build.identity) build.sources recordLayout)
        if a.selfCheck then o.emit .selfCheckGiven
        o.emit (.lean (.of build.lean) (.of build.toolchainDir))
        o.emit (.pilean (.of build.pileanDir))
        unless build.leantexDir.isEmpty do
          o.emit (.leantex (.of leantexBuild.revision) (.of leantexIdentity)
            (.of build.leantexDir))
        match ← sourcesCheck sys build with
        | some r => o.emit (.refused r)
        | none => auditFirst sys build a o
    | .error p =>
      o.emit (.header (.of build.identity) build.sources recordLayout)
      o.emit (.lean (.of build.lean) (.of build.toolchainDir))
      o.emit (.pilean (.of build.pileanDir))
      unless build.leantexDir.isEmpty do
        o.emit (.leantex (.of leantexBuild.revision) (.of leantexIdentity) (.of build.leantexDir))
      o.emit (.refused (.usage p))
  catch e =>
    try o.emit (.refused (.systemError (.of (toString e)))) catch _ => pure ()
  let code ← try o.finish catch _ => pure 2
  -- the confined process ends here: its threads that watch for the first process still wait
  unless top do try o.endNow code catch _ => pure ()
  return code

/-- The `main` of `pilean-audit` (`auditMainOn`), printing to the standard output, with the
system's own actions. -/
def auditMain (build : AuditBuild) (argv : List String) : IO UInt32 :=
  auditMainOn AuditOut.new AuditSys.real build argv

end PILean.Trust
