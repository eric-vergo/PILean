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
* **Classification.** Every registered figure is classified again (`figureStandingTrust`) on what
  the extensions name: only names are taken from them.
* **Kernel.** Everything that a figure's standing rests on is sent to the kernel again, from a base
  that holds only Lean's own libraries, PILean's library and the roots that the auditor names with
  `--trust` (`AuditReplay`). The axioms of each theorem are collected again from the checked
  constants.
* **Comparison.** The standing, its theorems and the trusted libraries of each figure are compared
  with the manifest and the source record of each of its files.

It does not draw any figure and does not read any page: it does not check the pictures, nor the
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
unless the sandbox refuses all of them. The first process only reads the command line, starts the
second, prints its output with every control character escaped, passes on its exit code, and stops
it at the bound `--wall`. A crafted file that takes control of the second process can still make it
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
  /-- The version of Lean that the program runs (`leanVersionLine`). -/
  lean : String
  /-- The library folder of the Lean that the program was built with (`buildToolchainDir`). -/
  toolchainDir : String
  /-- The folder of the `.olean` files of PILean's library that the program was built with
  (`buildPileanDir`). -/
  pileanDir : String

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
`--lib`, and the same modules, roots and bounds. -/
def confinedArgv (a : AuditArgs) (libs : Array String) (manifest? : Option String) :
    Array String :=
  #["--confined"] ++ libs.flatMap (#["--lib", ·]) ++
    a.modules.flatMap (#["--module", ·.toString (escape := false)]) ++
    (manifest?.map (#["--manifest", ·])).getD #[] ++
    a.trust.flatMap (fun (r, p) => #["--trust", s!"{r}={p}"]) ++
    #["--timeout", toString a.timeout, "--heartbeats", toString a.heartbeats]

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
and each entry's metadata with `lstat`, which the tests replace. -/
def oleanFilesWith (readDir : System.FilePath → IO (Array IO.FS.DirEntry))
    (lstat : System.FilePath → IO IO.FS.Metadata) (dir : System.FilePath)
    (maxDepth : Nat := maxOleanDepth) (maxEntries : Nat := maxOleanEntries) :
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
      else if md.type == .file && e.fileName.endsWith ".olean" then
        out := out.push (pre.str (e.fileName.dropEnd 6).toString, e.path)
  unless todo.isEmpty do return .error (.many top maxEntries)
  return .ok out

/-- The modules whose `.olean` files are below the folder `dir` (`oleanFilesWith`, with the file
system's own `readDir` and `symlinkMetadata`). -/
def oleanFilesBelow (dir : System.FilePath) :
    BaseIO (Except WalkProblem (Array (Name × System.FilePath))) :=
  oleanFilesWith System.FilePath.readDir System.FilePath.symlinkMetadata dir

/-- The parts of a module's data that Lean reads for an import: the `.olean` file, with the
`.olean.server` and `.olean.private` files of a module of the module system, and the `.ir.sig` and
`.ir` files when they exist. -/
def moduleArtifacts (olean : System.FilePath) : IO ImportArtifacts := do
  let server := olean.addExtension "server"
  let priv := olean.addExtension "private"
  let parts ← if (← server.pathExists) && (← priv.pathExists) then pure #[olean, server, priv]
    else pure #[olean]
  let irSig := olean.withExtension "ir.sig"
  let ir := olean.withExtension "ir"
  let irParts ← if (← irSig.pathExists) then
      if (← ir.pathExists) then pure #[irSig, ir] else pure #[irSig]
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
def oleanHeaderProblem? (f : System.FilePath) (checkRoot : Bool := true) :
    IO (Option HeaderProblem) := do
  let file := Untrusted.of f.toString
  let size ← try pure (← f.metadata).byteSize catch _ => return some (.unreadable file)
  if size.toNat > maxModuleFileBytes then return some (.tooLarge file maxModuleFileBytes)
  let b ← try IO.FS.withFile f .read (·.read 96) catch _ => return some (.unreadable file)
  let hash := Lean.githash.toUTF8
  if b.size < 96 || String.fromUTF8? (b.extract 0 5) != some "olean" then
    return some (.notOlean file)
  unless hash.size == 40 && b.extract 0x28 0x50 == hash do
    return some (.otherLean file (.of s!"Lean {Lean.versionString} (commit {Lean.githash})"))
  let word := fun (i : Nat) => (List.range 8).foldl (fun acc k => acc + b[i + k]!.toNat * 256 ^ k) 0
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
  /-- Why each file of the folders given that the audit does not read was left out: a file whose
  header is not one of this Lean's. An import that needs its module fails. -/
  unread : Array HeaderProblem := #[]
  deriving Inhabited

/-- The module roots of the library folder `dir` of a toolchain: the name of each file `R.olean`
and of each folder `R` in it. -/
def toolchainRootsIn (dir : System.FilePath) : IO (Array Name) := do
  let mut out := #[]
  for e in ← dir.readDir do
    let isDir ← e.path.isDir
    let r := if e.fileName.endsWith ".olean" then some (e.fileName.dropEnd 6).toString
      else if isDir then some e.fileName else none
    if let some r := r then
      unless r.isEmpty || r.contains '.' || out.contains r.toName do out := out.push r.toName
  return out

/-- Where every module is read from (`ModuleFiles`), or the reason for a refusal:

* the modules of the toolchain's library folder `toolchain`, by their roots
* the modules of PILean's library (`libraryRoots`) from the audit's own folder `pilean`
* the modules of each folder of `libs`. A module whose root is a toolchain root, or a root of
  PILean's library, is refused, unless the folder is the audit's own folder (a self-check). A module
  in two of the folders is refused. A file whose header is not of this Lean
  (`oleanHeaderProblem?`) is left out and named in `ModuleFiles.unread`. -/
def auditModuleFiles (toolchain pilean : String) (libs : Array String) :
    IO (Except Refusal ModuleFiles) := do
  let walk := fun (d : String) => do
    match ← oleanFilesBelow d with
    | .ok fs => pure (Except.ok fs)
    | .error w => pure (.error (Refusal.walk w))
  let mut out : ModuleFiles := { toolchainRoots := ← toolchainRootsIn toolchain }
  let tfs ← match ← walk toolchain with
    | .ok fs => pure fs
    | .error e => return .error e
  for (m, f) in tfs do
    if out.toolchainRoots.contains m.getRoot then
      let a ← moduleArtifacts f
      out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m toolchain }
  let pfs ← match ← walk pilean with
    | .ok fs => pure fs
    | .error e => return .error e
  for (m, f) in pfs do
    if libraryRoots.contains m.getRoot then
      let a ← moduleArtifacts f
      out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m pilean }
  for lib in libs do
    let fs ← match ← walk lib with
      | .ok fs => pure fs
      | .error e => return .error e
    for (m, f) in fs do
      if out.toolchainRoots.contains m.getRoot then
        return .error (.toolchainRoot (.of lib) (.ofName m) (.of toolchain))
      if libraryRoots.contains m.getRoot then
        if lib == pilean then continue
        return .error (.pileanRoot (.of lib) (.ofName m) (.of pilean))
      if let some d := out.dirs[m]? then
        return .error (.moduleTwice (.ofName m) (.of d) (.of lib))
      let a ← moduleArtifacts f
      let mut bad := none
      for part in a.toArrays.flatten do
        let main := part.extension == some "olean"
        if main || part.toString.endsWith ".olean.server" ||
            part.toString.endsWith ".olean.private" then
          if let some why ← oleanHeaderProblem? part (checkRoot := main) then bad := some why
        else
          let size ← try pure (← part.metadata).byteSize.toNat catch _ => pure 0
          if size > maxModuleFileBytes then
            bad := some (.tooLarge (.of part.toString) maxModuleFileBytes)
      if let some why := bad then
        out := { out with unread := out.unread.push why }
        continue
      out := { out with
        arts := out.arts.insert m a, dirs := out.dirs.insert m lib
        fromFolders := out.fromFolders.push m }
  return .ok out

/-- True if the absolute path `p` is the folder `dir` or inside it. -/
def isInside (dir p : String) : Bool :=
  dir == "/" || p == dir || p.startsWith (dir ++ "/")

/-- The most packages in a project's `.lake/packages` that the audit looks at. -/
def maxPackages : Nat := 4096

/-- True if the folder `dir` holds a module of PILean's library (`libraryRoots`): a file `R.olean`
or a folder `R` for a root `R`. Such a folder is the project's copy of PILean. Only the names are
looked at; the folder is not read further. -/
def holdsPileanRoot (dir : String) : IO Bool :=
  libraryRoots.anyM fun r => do
    let n := r.toString (escape := false)
    let here := fun (p : System.FilePath) => do
      match ← p.symlinkMetadata.toBaseIO with
      | .ok _ => pure true
      | .error _ => pure false
    let d := System.FilePath.mk dir
    return (← here (d / n)) || (← here (d / s!"{n}.olean"))

/-- The folders of `.olean` files of the Lake project in the folder `dir` (resolved): its own
build's (`.lake/build/lib/lean`) and that of each package in `.lake/packages`, when they exist, each
resolved. A folder that holds a module of PILean's library is the project's copy of PILean: it is
left out, and named in the second array. The first process reads only these names, not the folders'
files. A refusal: a build folder that resolves outside `dir` and is not one of `named` (the folders
of `--lib`), a path that cannot be examined or resolved, or more than `maxPackages` packages. -/
def projectLibs (dir : String) (named : Array String) :
    IO (Except Refusal (Array String × Array String)) := do
  let root := System.FilePath.mk dir
  let mut cands := #[root / ".lake" / "build" / "lib" / "lean"]
  let pkgs := root / ".lake" / "packages"
  if ← pkgs.isDir then
    let es ← match ← pkgs.readDir.toBaseIO with
      | .ok es => pure es
      | .error e => return .error (.walk (.folder (.of pkgs.toString) (.of (toString e))))
    if es.size > maxPackages then return .error (.walk (.many (.of pkgs.toString) maxPackages))
    for e in es.qsort (·.fileName < ·.fileName) do
      cands := cands.push (e.path / ".lake" / "build" / "lib" / "lean")
  let mut use := #[]
  let mut skip := #[]
  for c in cands do
    match ← c.symlinkMetadata.toBaseIO with
    | .error (.noFileOrDirectory ..) => continue
    | .error e => return .error (.walk (.entry (.of c.toString) (.of (toString e))))
    | .ok _ => pure ()
    let real ← match ← (IO.FS.realPath c).toBaseIO with
      | .ok r => pure r.toString
      | .error e => return .error (.walk (.entry (.of c.toString) (.of (toString e))))
    unless ← System.FilePath.isDir real do continue
    unless isInside dir real || named.contains real do
      return .error (.outsideProject (.of real) (.of dir))
    if ← holdsPileanRoot real then
      unless skip.contains real do skip := skip.push real
    else unless use.contains real do use := use.push real
  return .ok (use, skip)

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
def pileanFilesIdentity (pilean : String) (lean : String) : IO (Option String) := do
  let f := System.FilePath.mk pilean / "PILean" / "Trust" / "AuditSources.olean"
  unless ← f.pathExists do return none
  let (d, _) ← try readModuleData f catch _ => return none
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
    "Lean.Elab.ComputedFields.computedFieldAttr", "PILean.Trust.figureExt",
    "PILean.Trust.figureTheoremExt", "PILean.Trust.weakTheoremExt"]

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
  /-- The standing's word. -/
  standing : String
  /-- The standing, as the output names it. -/
  kind : AuditStanding
  /-- The theorems of the standing, none for an illustration. -/
  theorems : Option (Array String)
  /-- The declarations of those theorems. -/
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
deriving Inhabited

/-- The standing `s`, as the output names it. -/
def auditStandingOf : Standing → AuditStanding
  | .linked _ => .linked
  | .partialStatement _ => .partialStatement
  | .conditional _ => .conditional
  | .illustration _ refused => if refused then .refusedIllustration else .illustration

/-- The figure `r` classified again (`figureStandingTrust`). A figure whose table `figures%` would
refuse (another instance draws it, or its picture is not drawn from its value) gives an error. -/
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
    let (s, roots) ← figureStandingTrust r
    let texts ← trustedRootTexts roots
    let env ← getEnv
    let mut refusals := #[]
    for l in strongLinks env r.decl ++ weakLinks env r.decl do
      if let .error m ← linkClass r.decl l.thm { named := l.trusts } then
        refusals := refusals.push (l.thm, ← m.toString)
    let decls := s.theorems.filterMap (linkedTheoremNamed? env r.decl ·)
    let renderer ← match ← rendererInstance ``ToOutputs r.decl with
      | .ok inst => pure inst.getUsedConstants
      | .error _ => pure #[]
    let elements := (← elementInstanceConstants.get).toArray
    return .ok {
      module := r.module.toString, decl := r.decl.toString, declName := r.decl,
      standing := s.word, kind := auditStandingOf s, theorems := s.fields.2, theoremDecls := decls,
      trusted := if texts.isEmpty then none else some texts, trustedRoots := roots.map (·.toName),
      refused := s matches .illustration _ true, checker := checkerId, refusals,
      extraRoots := renderer ++ elements, recordProblem }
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
ends with the summary (`AuditOut.finish`). A test checks this on the compiled program
(`PILeanTest.AuditChecks.writerChecks`). -/
structure AuditOut where
  /-- The stream that the lines are printed to. -/
  private stream : IO.FS.Stream
  /-- The counts of the lines printed. -/
  counts : IO.Ref AuditCounts
  /-- True in the first process, which prints its own last lines before the summary
  (`AuditOut.finish`); false in the confined process. -/
  top : Bool

/-- The output to the stream `s`, with nothing counted yet. -/
def AuditOut.ofStream (s : IO.FS.Stream) (top : Bool) : BaseIO AuditOut :=
  return { stream := s, counts := ← IO.mkRef {}, top }

/-- The output to the standard output, with nothing counted yet. -/
def AuditOut.new (top : Bool) : BaseIO AuditOut := do
  AuditOut.ofStream (← IO.getStdout) top

/-- Prints the line and counts it. -/
def AuditOut.emit (o : AuditOut) (l : AuditLine) : IO Unit := do
  o.stream.putStrLn l.render
  o.counts.modify (·.add l.tag)

/-- Prints a line that the first process has read from the confined one, which follows the
grammar with the tag of the work `t` (`workLineTag?`), and counts it. A line with a tag of the
first process (`OwnTag`) cannot be passed here. -/
def AuditOut.relay (o : AuditOut) (line : String) (t : WorkTag) : IO Unit := do
  o.stream.putStrLn line
  o.counts.modify (·.add (.work t))

/-- Writes out what is printed. -/
def AuditOut.flush (o : AuditOut) : IO Unit :=
  o.stream.flush

/-- Prints the identity `id` alone, for `--identity`. -/
def AuditOut.identity (o : AuditOut) (id : String) : IO Unit := do
  o.stream.putStrLn id
  o.stream.flush

/-- Prints the last lines and the summary of the lines printed, and gives their exit code. In the
first process, the last lines are the line `nothing established` when the run found no figure and
refused nothing, and the line `self-check` again when the run is a self-check. -/
def AuditOut.finish (o : AuditOut) : IO UInt32 := do
  if o.top then
    let c ← o.counts.get
    if c.refusals == 0 && c.figures == 0 then o.emit .nothingEstablished
    if c.selfCheck then o.emit .selfCheckEnd
  let c ← o.counts.get
  o.stream.putStrLn c.summary
  o.stream.flush
  return c.exitCode

/-- Prints the refusal, the last lines and the summary, and ends the process with the exit code 2,
without waiting for the work that went past its bound. -/
def AuditOut.refuseNow (o : AuditOut) (r : Refusal) : IO Unit := do
  o.emit (.refused r)
  let code ← o.finish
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
def startEnvironmentNames : IO (Except String (Array String)) := do
  if System.Platform.isOSX then
    let r ← IO.Process.output {
      cmd := "/bin/ps"
      args := #["-E", "-ww", "-o", "command=", "-p", toString (← IO.Process.getPID)]
      stdin := .null }
    unless r.exitCode == 0 do return .error s!"/bin/ps exited with the code {r.exitCode}"
    return .ok (psEnvironmentNames r.stdout)
  else
    let b ← IO.FS.readBinFile "/proc/self/environ"
    let some t := String.fromUTF8? b | return .error "/proc/self/environ is not UTF-8"
    return .ok ((t.splitOn "\x00").toArray.filterMap fun kv =>
      match kv.splitOn "=" with
      | n :: _ :: _ => some n
      | _ => none)

/-- The variables of the environment that this process was started with that `toolVariable`
names (`startEnvironmentNames`), or the reason when the environment cannot be read. -/
def toolVariablesSet : IO (Except String (Array String)) := do
  match ← startEnvironmentNames with
  | .error e => return .error e
  | .ok ns => return .ok (ns.foldl (fun out n => if toolVariable n && !out.contains n then
      out.push n else out) #[])

/-- The path `p` resolved (`IO.FS.realPath`), or as given when it cannot be. -/
def realPathOr (p : String) : IO String := do
  try pure (← IO.FS.realPath p).toString catch _ => pure p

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

/-- The entries of the folder `d`, or none when it cannot be read. -/
def entriesOf (d : System.FilePath) : IO (Array IO.FS.DirEntry) := do
  match ← d.readDir.toBaseIO with
  | .ok es => pure es
  | .error _ => pure #[]

/-- The folders that `Protected` names, resolved, for the program built as `build` at `exe`. -/
def protectedFolders (build : AuditBuild) (exe : String) : IO Protected := do
  let home ← (← IO.getEnv "HOME").mapM realPathOr
  let varRoot ← realPathOr "/var/root"
  let mut all := #[varRoot]
  for e in ← entriesOf "/Users" do
    if ← e.path.isDir then
      let r ← realPathOr e.path.toString
      unless all.contains r do all := all.push r
  if let some h := home then unless all.contains h do all := all.push h
  let otherHomes := match home with
    | some h => all.filter (· != h)
    | none => #[varRoot]
  let mut privates := #[]
  for p in privateSystemFolders do privates := privates.push (← realPathOr p)
  for h in all do
    for n in privateHomeFolders do privates := privates.push (← realPathOr s!"{h}/{n}")
  let mut volumes := #[]
  for e in ← entriesOf "/Volumes" do
    volumes := volumes.push e.path.toString
    volumes := volumes.push (← realPathOr e.path.toString)
  let temp ← match ← IO.getEnv "TMPDIR" with
    | some t => pure #[← realPathOr t]
    | none => pure #[]
  let prot : Protected := {
    home := home
    otherHomes := otherHomes
    privates := privates
    volumes := volumes
    temp := temp
    toolchain := build.toolchainDir
    audit := #[exe, build.pileanDir] }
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
Lean's library folder and PILean's folder of the program built as `build`, and each folder of
`--lib` and `--project`. -/
def confinedFolders (build : AuditBuild) (libs : Array String) : Array String :=
  libs.foldl (fun out l => if out.contains l then out else out.push l)
    #[build.toolchainDir, build.pileanDir]

/-- The files that the confined process reads for the manifest `mf` (resolved): the manifest, and
each file that it lists that is a regular file below the manifest's folder (`locateInside`, which
follows no symbolic link, so no listed file is outside that folder). The manifest is read here, as a
JSON file, with PILean's reader (`Manifest.parse`); no `.olean` file is read. -/
def manifestFiles (mf : String) : IO (Array String) := do
  let mut out := #[mf]
  let mut seen : Std.HashSet String := {}
  let some root := (System.FilePath.mk mf).parent | return out
  let .ok bytes ← readRegular mf (64 * 1024 * 1024) | return out
  let .ok entries := Manifest.parse bytes | return out
  for m in entries do
    if let .ok (some p) ← locateInside root m.path then
      unless p.toString == mf || seen.contains p.toString do
        out := out.push p.toString
        seen := seen.insert p.toString
  return out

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
def confinementProbes (reads : Array String) :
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
    let c ← IO.Process.spawn {
      cmd := "/usr/bin/touch", args := #[started.toString]
      stdin := .null, stdout := .null, stderr := .null }
    let _ ← c.wait
    try IO.FS.removeFile started catch _ => pure ()
  let read ← probeOutcome do
    let _ ← IO.FS.readBinFile target
  return #[(pWrite, write), (.bind, bind), (.connect port, connect), (.spawn, spawn),
    (pRead, read)]

/-- What the first process has read from the confined process's standard output. -/
structure Relayed where
  /-- The counts of the lines printed. -/
  counts : AuditCounts := {}
  /-- The confined process's summary line, if it printed one. -/
  summary? : Option String := none
  /-- The first line that does not follow the grammar with a tag of the work, or a line after the
  summary, if there is one. -/
  garbled? : Option String := none
  deriving Inhabited

/-- The bytes `b` as text for a message: valid UTF-8 as it is, or each byte that is not printable
ASCII written as `\x..`. The text is shown through `Untrusted.quoted`. -/
def bytesText (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => b.foldl (init := "") fun out x =>
    if 0x20 ≤ x && x < 0x7F then out.push (Char.ofNat x.toNat)
    else out ++ "\\x" ++ String.ofList (Nat.toDigits 16 x.toNat)

/-- Reads the handle `h` until it ends, and hands each line to `line`. A line longer than 16 MiB
is handed on in parts. -/
partial def forLines (h : IO.FS.Handle) (line : ByteArray → IO Unit) : IO Unit := do
  let rec go (pending : ByteArray) : IO Unit := do
    let chunk ← h.read 65536
    if chunk.isEmpty then
      unless pending.isEmpty do line pending
      return
    let buf := pending ++ chunk
    let mut start := 0
    for i in [pending.size:buf.size] do
      if buf[i]! == 10 then
        line (buf.extract start i)
        start := i + 1
    let rest := buf.extract start buf.size
    if rest.size > 16 * 1024 * 1024 then
      line rest
      go .empty
    else go rest
  go .empty

/-- Reads the confined process's standard output `h`: each line that follows the grammar with a tag
of the work (`workLineTag?`) is printed and counted (`AuditOut.relay`), except the summary, which is
kept. The first line that does not follow it (a line with a tag of the first process among them),
or the first line after the summary (a second summary among them), is kept and not printed. -/
def relayChecked (o : AuditOut) (h : IO.FS.Handle) : IO Relayed := do
  let st ← IO.mkRef ({} : Relayed)
  forLines h fun b => do
    let r ← st.get
    let text := bytesText b
    if r.summary?.isSome then
      if r.garbled?.isNone then st.set { r with garbled? := some text }
    else match String.fromUTF8? b |>.bind workLineTag? with
      | some .summary => st.set { r with summary? := some text }
      | some t =>
        o.relay text t
        st.set { r with counts := r.counts.add (.work t) }
      | none => if r.garbled?.isNone then st.set { r with garbled? := some text }
  o.flush
  st.get

/-- The most bytes of the confined process's standard error that the first process keeps. -/
def maxErrorBytes : Nat := 4096

/-- Reads the confined process's standard error `h` until it ends, and gives its first
`maxErrorBytes` bytes. Nothing of it is printed: the first process refuses when there is any
(`Refusal.childStderr`). -/
partial def collectErrors (h : IO.FS.Handle) (kept : ByteArray := .empty) : IO ByteArray := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return kept
  let room := maxErrorBytes - kept.size
  collectErrors h (kept ++ chunk.extract 0 room)

/-- Runs `cmd` with `args` and the environment `env`, nothing else of this process's environment
(through `/usr/bin/env -i`, which starts `cmd` with exactly the variables `env`), as the confined
process, and prints its output as `relayChecked` does. It prints a refusal when the process ends
with an exit code other than 0, 1 and 2 (a crash), when it runs longer than `wall` seconds (it is
killed with `SIGKILL`), when a line of its output does not follow the grammar with a tag of the
work or comes after its summary, when it writes anything to its standard error, or when its summary
is missing, does not count the lines that it printed, or does not give its exit code. -/
def runConfined (o : AuditOut) (cmd : String) (args : Array String) (wall : Nat)
    (env : Array (String × String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := "/usr/bin/env", args := #["-i"] ++ env.map (fun (k, v) => s!"{k}={v}") ++ #[cmd] ++ args
    stdin := .null, stdout := .piped, stderr := .piped }
  let tOut ← IO.asTask (relayChecked o child.stdout) (prio := .dedicated)
  let tErr ← IO.asTask (collectErrors child.stderr) (prio := .dedicated)
  let deadline := (← IO.monoMsNow) + wall * 1000
  repeat
    if let some code ← child.tryWait then
      let r ← match ← IO.wait tOut with
        | .ok r => pure r
        | .error _ => pure { garbled? := some "" }
      let err ← match ← IO.wait tErr with
        | .ok b => pure b
        | .error e => pure (toString e).toUTF8
      unless err.isEmpty do o.emit (.refused (.childStderr (.of (bytesText err))))
      if code > 2 then
        o.emit (.refused (.crashed code.toNat))
      else if let some g := r.garbled? then
        o.emit (.refused (.garbled (.of g)))
      else if !err.isEmpty then
        pure ()
      else match r.summary? with
        | none => o.emit (.refused .noSummary)
        | some sm =>
          let ok := match auditSummary? sm with
            | some (c, x) => c == r.counts && x == code.toNat && r.counts.exitCode == code
            | none => false
          unless ok do o.emit (.refused (.summaryDiffers (.of sm)))
      return
    if (← IO.monoMsNow) ≥ deadline then
      let k ← IO.Process.output {
        cmd := "/bin/kill", args := #["-KILL", toString child.pid], stdin := .null }
      if k.exitCode != 0 then child.kill
      let _ ← child.wait
      let _ ← IO.wait tOut
      let _ ← IO.wait tErr
      o.emit (.refused (.wall wall))
      return
    IO.sleep 50

/-- What the first process gives the audit to read, from the command line: the folders of `.olean`
files (`AuditPlan.libs`), the manifest and its files, and what it found about the project's copy of
PILean. -/
structure AuditPlan where
  /-- The folders of `.olean` files, resolved, each once: those of `--lib`, then the build folders
  of each project (`projectLibs`). -/
  libs : Array String := #[]
  /-- The build folders of the projects that hold the project's copy of PILean, left out. -/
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
* the manifest's folder, resolved, must not be one that `broadFolder?` names, and the manifest must
  be a regular file, not a symbolic link. -/
def planAudit (build : AuditBuild) (args : AuditArgs) (prot : Protected) :
    IO (Except Refusal AuditPlan) := do
  let broad := broadFolder? prot args.selfCheck
  let mut libs : Array String := #[]
  for d in args.libs do
    unless ← System.FilePath.isDir d do return .error (.noSuchFolder .lib (.of d))
    let r := (← IO.FS.realPath d).toString
    if let some why := broad r then return .error (.broadFolder .lib (.of r) why)
    unless r.endsWith "/lib/lean" do return .error (.notLakeLayout .lib (.of r))
    unless libs.contains r do libs := libs.push r
  let named := libs
  let mut notUsed : Array String := #[]
  let mut projects : Array String := #[]
  for d in args.projects do
    unless ← System.FilePath.isDir d do return .error (.noSuchFolder .project (.of d))
    let r := (← IO.FS.realPath d).toString
    if let some why := broad r then return .error (.broadFolder .project (.of r) why)
    unless (← (System.FilePath.mk r / "lakefile.lean").pathExists) ||
        (← (System.FilePath.mk r / "lakefile.toml").pathExists) do
      return .error (.notLakeLayout .project (.of r))
    projects := projects.push r
    let (use, skip) ← match ← projectLibs r named with
      | .ok us => pure us
      | .error e => return .error e
    for l in use ++ skip do
      if let some why := broad l then return .error (.broadFolder .project (.of l) why)
    for l in skip do unless notUsed.contains l do notUsed := notUsed.push l
    for l in use do unless libs.contains l do libs := libs.push l
  let home := pileanHome build.pileanDir
  let own := libs.filter (isOwnProjectFolder home) ++
    projects.filter fun p => isOwnProjectFolder home p || home.1.startsWith (p ++ "/")
  let mut plan : AuditPlan := { libs := libs, notUsed := notUsed, own := own }
  if let some m := args.manifest? then
    let given := System.FilePath.mk m
    let cwd ← IO.currentDir
    let abs := if given.isAbsolute then given else cwd / given
    let dir ← realPathOr ((abs.parent.map (·.toString)).getD "/")
    if let some why := broad dir then return .error (.manifestBroad (.of dir) why)
    let md ← match ← abs.symlinkMetadata.toBaseIO with
      | .ok md => pure md
      | .error _ => return .error (.manifestMissing (.of m))
    unless md.type == .file do return .error (.manifestNotRegular (.of m))
    let real := (← IO.FS.realPath abs).toString
    plan := { plan with manifest? := some real, files := ← manifestFiles real }
  return .ok plan

/-! ### The command line -/

/-- The audit itself, as the confined process (or an unconfined run) does it, on the `.olean`
folders `libs` (resolved), for the command line `args` of the program built as `build`. It prints
its lines to `o`; the exit code is that of the lines (`AuditCounts.exitCode`). -/
def auditRun (build : AuditBuild) (libs0 : Array String) (args : AuditArgs) (o : AuditOut) :
    IO Unit := do
  let emit := o.emit
  let refuse := fun (r : Refusal) => o.emit (.refused r)
  -- the toolchain and PILean that this program was built with
  let initOlean := System.FilePath.mk build.toolchainDir / "Init.olean"
  if let some why ← oleanHeaderProblem? initOlean then
    return ← refuse (.toolchainNotLean (.of build.toolchainDir) (.of build.lean) why)
  match ← pileanFilesIdentity build.pileanDir build.lean with
  | some id =>
    unless id == build.identity do return ← refuse (.pileanNotThose (.of build.pileanDir))
  | none => return ← refuse (.pileanMissing (.of build.pileanDir))
  -- the folders of the project
  let mut libs : Array String := #[]
  for d in libs0 do
    unless ← System.FilePath.isDir d do return ← refuse (.noSuchFolder .lib (.of d))
    let r := (← IO.FS.realPath d).toString
    unless libs.contains r do libs := libs.push r
  for l in libs do emit (.folder (.of l))
  let files ← match ← auditModuleFiles build.toolchainDir build.pileanDir libs with
    | .ok f => pure f
    | .error e => return ← refuse e
  for why in files.unread.toList.take 5 do emit (.notRead why)
  if files.unread.size > 5 then emit (.notReadMore (files.unread.size - 5))
  let mods := if args.modules.isEmpty then files.fromFolders else args.modules
  if mods.isEmpty then return ← refuse .noModule
  -- the import: nothing is found outside the files above, and nothing runs
  searchPathRef.set []
  let opts : Options := (maxHeartbeats.set {} args.heartbeats).setBool `pp.raw true
  let imports := mods.map ({ module := · })
  let env0 ← try importModules (arts := files.arts) (loadExts := false) imports opts
    catch e => return ← refuse (.cannotImport (.of (toString e)))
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
  let base ← try importModules (arts := files.arts) (loadExts := false) baseImports {}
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
  let mut confirmed : Std.HashSet String := {}
  let mut problems : Std.HashMap String (Array Problem) := {}
  for a in audited do
    let mut lines : Array Problem := #[]
    if let some p := a.recordProblem then lines := lines.push p
    for t in a.trustedRoots do
      unless args.trust.any (·.1 == t) do
        let first := n.find? (·.getRoot == t)
        let pkg := (first.bind (modulePackage? env)).getD "none"
        let dir := (first.bind (files.dirs[·]?)).getD "no folder"
        lines := lines.push (.authorTrust (.ofName t) (.of dir) (.of pkg))
    let ts := a.theorems.getD #[]
    for t in ts do
      unless a.theoremDecls.any (·.toString == t) do lines := lines.push (.noDeclaration (.of t))
    if a.theoremDecls.isEmpty then
      problems := problems.insert a.decl lines
      continue
    let roots := #[a.declName] ++ a.theoremDecls ++ a.extraRoots
    match auditClosure env kenv roots with
    | .error e => lines := lines.push (.restsOn (.of e))
    | .ok consts =>
      let k := kenv
      match ← withinSeconds args.timeout (k.replay consts) with
      | none => return ← o.refuseNow (.kernelTime (.of a.decl) args.timeout)
      | some (.error e) => lines := lines.push (.kernelRefuses (.of (toString ((toString e).take 600))))
      | some (.ok k') =>
        kenv := k'
        for t in a.theoremDecls do
          for ax in kernelAxioms kenv t do
            unless allowedAxioms.contains ax do
              lines := lines.push (.axiom_ (.ofName t) (.ofName ax))
        if lines.isEmpty then confirmed := confirmed.insert a.decl
    problems := problems.insert a.decl lines
  let checked := audited.foldl (fun n a => if a.theoremDecls.isEmpty then n else n + 1) 0
  emit (.kernel checked base.header.moduleNames.size)
  -- the lines of each figure
  let figureLines := fun (a : AuditedFigure) => do
    emit (.figure (.of a.decl) a.kind (a.theorems.map untrustedAll) (a.trusted.map untrustedAll))
    for p in problems.getD a.decl #[] do emit (.notEstablished (.of a.decl) p)
    for (t, w) in a.refusals do emit (.refusedLink (.ofName t) (.of w))
  let report := fun (a : AuditedFigure) => do
    emit (.established (.of a.decl))
    for t in a.theoremDecls do
      if let some info := env.find? t then
        emit (.statement (.ofName t) (.of (toString info.type)))
        emit (.axioms (.ofName t) ((kernelAxioms kenv t).map .ofName))
    if let some ts := a.trusted then emit (.trustedLibraries (untrustedAll ts))
    emit .notChecked
  let clean := fun (a : AuditedFigure) =>
    (problems.getD a.decl #[]).isEmpty && (a.theoremDecls.isEmpty || confirmed.contains a.decl)
  let mut found : Std.HashMap String AuditedFigure := {}
  for a in audited do found := found.insert (a.module ++ "\n" ++ a.decl) a
  let sorted := found.toArray.qsort (fun x y => x.1 < y.1)
  let some mf := args.manifest? | do
    for (_, a) in sorted do
      figureLines a
      if clean a then
        emit (.ok (.of a.decl) a.kind)
        if confirmed.contains a.decl then report a
  let bytes ← match ← readRegular mf (64 * 1024 * 1024) with
    | .ok b => pure b
    | .error e => return ← refuse (.manifestUnreadable (.of e))
  let entries ← match Manifest.parse bytes with
    | .ok es => pure es
    | .error e => return ← emit (.difference none (.manifestInvalid (.of e)))
  let root := (System.FilePath.mk mf).parent.getD "."
  let mut seen : Std.HashSet String := {}
  for m in entries do
    let key := m.module ++ "\n" ++ m.decl
    let some a := found[key]? | emit (.notRegistered (.of m.decl) (.of m.path))
    let first := !seen.contains key
    if first then figureLines a
    let path := Untrusted.of m.path
    let mut diffs := auditDifferences a (.manifest path) m.standing m.theorems m.trusted m.refused
    match ← locateInside root m.path with
    | .ok (some p) =>
      match ← readRegular p (256 * 1024 * 1024) with
      | .ok b =>
        match Source.read? b with
        | .ok s =>
          diffs := diffs ++ auditDifferences a (.record path) s.standing s.theorems s.trusted
            s.refused
        | .error e => diffs := diffs.push (.recordUnreadable path (.of e))
      | .error e => diffs := diffs.push (.recordUnreadable path (.of e))
    | _ => diffs := diffs.push (.recordMissing path)
    for d in diffs do emit (.difference (some (.of a.decl)) d)
    if first then
      seen := seen.insert key
      if diffs.isEmpty && clean a then
        emit (.ok (.of a.decl) a.kind)
        if confirmed.contains a.decl then report a
        if let some c := m.checker then
          if c != a.checker then emit (.checkerNote (.of c) (.of a.checker))
  -- the figures of the build that the manifest does not list
  for (key, a) in sorted do
    unless seen.contains key do
      figureLines a
      emit (.notListed (.of a.decl))

/-- The first process's part of a run, after the header lines, for the command line `args` of the
program built as `build`: it refuses a variable of the environment that `toolVariable` names
(unless `--self-check` is given: Lake sets such variables for the programs that it starts), resolves
what the audit reads (`planAudit`), says which folders hold the project's copy of PILean, and either
runs the audit in this process (`--unconfined`) or prints what the confined process may read
(the lines `reads`) and starts it (`runConfined`, `confinementProfile`) with an empty environment
but `TMPDIR` and `PILEAN_AUDIT_PROBE_PORT`. On a system without `/usr/bin/sandbox-exec` it refuses
unless `--unconfined` is given. -/
def auditFirst (build : AuditBuild) (args : AuditArgs) (o : AuditOut) : IO Unit := do
  let refuse := fun (r : Refusal) => o.emit (.refused r)
  unless args.selfCheck do
    match ← toolVariablesSet with
    | .error e => return ← refuse (.environmentUnreadable (.of e))
    | .ok vars => unless vars.isEmpty do return ← refuse (.environment (untrustedAll vars))
  if args.libs.isEmpty && args.projects.isEmpty then return ← refuse .noFolder
  unless args.unconfined || (System.Platform.isOSX && (← sandboxExec.pathExists)) do
    return ← refuse .noSandbox
  let exe := (← IO.FS.realPath (← IO.appPath)).toString
  let prot ← protectedFolders build exe
  let plan ← match ← planAudit build args prot with
    | .ok p => pure p
    | .error e => return ← refuse e
  for d in plan.notUsed do o.emit (.notUsed (.of d))
  unless plan.own.isEmpty do
    o.emit .selfCheckOwn
    unless args.selfCheck do return ← refuse (.ownCopy (untrustedAll plan.own)
      (.of (pileanHome build.pileanDir).1))
  if args.unconfined then
    o.emit .unconfined
    return ← auditRun build plan.libs { args with manifest? := plan.manifest? } o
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
    return (← IO.getEnv v).map (v, ·)
  runConfined o sandboxExec.toString
    (#["-p", confinementProfile exe reads plan.files, exe] ++
      confinedArgv args plan.libs plan.manifest?) args.wall env

/-- The confined process's part of a run: it tries the operations of `confinementProbes`, refuses
unless the sandbox denies each one, and then runs `auditRun` on the folders of `--lib`. -/
def auditConfined (build : AuditBuild) (args : AuditArgs) (o : AuditOut) : IO Unit := do
  let probes ← confinementProbes (confinedFolders build args.libs)
  let open_ := probes.filterMap fun (p, r) => r.map fun e => (p, e.map .of)
  unless open_.isEmpty do return ← o.emit (.refused (.notConfined open_))
  o.emit (.probes (probes.map (·.1)))
  auditRun build args.libs args o

/-- The `main` of `pilean-audit`, for the program built as `build`, printing to the output that
`out` makes (the first process's when its argument is true). It is total: it prints only
through its emitter (`AuditOut`), and every error of the system, anywhere in the run, becomes a line
`refused` (`Refusal.systemError`) with the error's text quoted, followed by the summary; nothing
reaches the standard error. With `--identity` it prints the identity alone. Otherwise the first
process prints the audit's identity, the line `self-check` when `--self-check` is given, its Lean
and where its PILean comes from, then a refusal of the command line (`parseAuditArgs`) or the rest
of its part (`auditFirst`); the confined process (`--confined`) does `auditConfined`. Every run ends
with the summary line (`AuditCounts.summary`), and the exit code is the summary's
(`AuditCounts.exitCode`): 0 when every figure's standing is established and nothing differs, 1 when
no figure was found, something differs or a standing is not established, and 2 on a refusal. -/
def auditMainOn (out : Bool → BaseIO AuditOut) (build : AuditBuild) (argv : List String) :
    IO UInt32 := do
  let parsed := parseAuditArgs argv {}
  let top := match parsed with
    | .ok a => !a.confined
    | .error _ => true
  let o ← out top
  if let .ok a := parsed then
    if a.identity then
      try o.identity build.identity; return 0 catch _ => return 2
  try
    match parsed with
    | .ok a =>
      if a.confined then auditConfined build a o
      else
        o.emit (.header (.of build.identity) build.sources)
        if a.selfCheck then o.emit .selfCheckGiven
        o.emit (.lean (.of build.lean) (.of build.toolchainDir))
        o.emit (.pilean (.of build.pileanDir))
        auditFirst build a o
    | .error p =>
      o.emit (.header (.of build.identity) build.sources)
      o.emit (.lean (.of build.lean) (.of build.toolchainDir))
      o.emit (.pilean (.of build.pileanDir))
      o.emit (.refused (.usage p))
  catch e =>
    try o.emit (.refused (.systemError (.of (toString e)))) catch _ => pure ()
  try o.finish catch _ => return 2

/-- The `main` of `pilean-audit` (`auditMainOn`), printing to the standard output. -/
def auditMain (build : AuditBuild) (argv : List String) : IO UInt32 :=
  auditMainOn AuditOut.new build argv

end PILean.Trust
