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

/-- The usage line. -/
def auditUsage : String :=
  "usage: pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE] \
    [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--wall SECONDS] \
    [--self-check] [--unconfined]\n       pilean-audit --identity"

/-- The module name that `m` writes: its components are the parts between the dots, taken as
they are, as the audit names a module by the path of its file (`oleanFilesBelow`). -/
def moduleNameOf (m : String) : Name :=
  (m.splitOn ".").foldl (fun n c => n.str c) .anonymous

/-- The command line read, or the reason that it is wrong. -/
def parseAuditArgs : List String → AuditArgs → Except String AuditArgs
  | [], a => .ok a
  | "--lib" :: d :: rest, a => parseAuditArgs rest { a with libs := a.libs.push d }
  | "--project" :: d :: rest, a => parseAuditArgs rest { a with projects := a.projects.push d }
  | "--module" :: m :: rest, a =>
    parseAuditArgs rest { a with modules := a.modules.push (moduleNameOf m) }
  | "--manifest" :: f :: rest, a => parseAuditArgs rest { a with manifest? := some f }
  | "--trust" :: t :: rest, a =>
    match t.splitOn "=" with
    | [r, p] =>
      if r.isEmpty || p.isEmpty then .error s!"--trust {(Untrusted.of t).quoted}: write ROOT=PACKAGE"
      else parseAuditArgs rest { a with trust := a.trust.push (r.toName, p) }
    | _ => .error s!"--trust {(Untrusted.of t).quoted}: write ROOT=PACKAGE"
  | "--timeout" :: n :: rest, a => match n.toNat? with
    | some k => if k == 0 then .error "--timeout: give a number of seconds above 0"
      else parseAuditArgs rest { a with timeout := k }
    | none => .error s!"--timeout {(Untrusted.of n).quoted}: not a number"
  | "--heartbeats" :: n :: rest, a => match n.toNat? with
    | some k => if k == 0 then .error "--heartbeats: give a number above 0"
      else parseAuditArgs rest { a with heartbeats := k }
    | none => .error s!"--heartbeats {(Untrusted.of n).quoted}: not a number"
  | "--wall" :: n :: rest, a => match n.toNat? with
    | some k => if k == 0 then .error "--wall: give a number of seconds above 0"
      else parseAuditArgs rest { a with wall := k }
    | none => .error s!"--wall {(Untrusted.of n).quoted}: not a number"
  | "--self-check" :: rest, a => parseAuditArgs rest { a with selfCheck := true }
  | "--identity" :: rest, a => parseAuditArgs rest { a with identity := true }
  | "--unconfined" :: rest, a => parseAuditArgs rest { a with unconfined := true }
  | "--confined" :: rest, a => parseAuditArgs rest { a with confined := true }
  | x :: _, _ => .error s!"unknown argument {(Untrusted.of x).quoted}"

/-- The arguments of the confined process for the command line `a`: the same folders, modules,
manifest, roots and bounds, after `--confined`. -/
def confinedArgv (a : AuditArgs) : Array String :=
  #["--confined"] ++ a.libs.flatMap (#["--lib", ·]) ++ a.projects.flatMap (#["--project", ·]) ++
    a.modules.flatMap (#["--module", ·.toString (escape := false)]) ++
    (a.manifest?.map (#["--manifest", ·])).getD #[] ++
    a.trust.flatMap (fun (r, p) => #["--trust", s!"{r}={p}"]) ++
    #["--timeout", toString a.timeout, "--heartbeats", toString a.heartbeats] ++
    (if a.selfCheck then #["--self-check"] else #[])

/-! ### The files the modules are read from -/

/-- The modules whose `.olean` files are below the folder `dir`, each with its file: one name for
each file `A/B/C.olean` (`A.B.C`). Symbolic links are not followed. -/
partial def oleanFilesBelow (dir : System.FilePath) (pre : Name := .anonymous) :
    IO (Array (Name × System.FilePath)) := do
  let mut out := #[]
  for e in ← dir.readDir do
    let md ← e.path.symlinkMetadata
    if md.type == .dir then
      out := out ++ (← oleanFilesBelow e.path (pre.str e.fileName))
    else if md.type == .file && e.fileName.endsWith ".olean" then
      out := out.push (pre.str (e.fileName.dropEnd 6).toString, e.path)
  return out

/-- The modules whose `.olean` files are below the folder `dir`. -/
def oleanModulesBelow (dir : System.FilePath) : IO (Array Name) :=
  return (← oleanFilesBelow dir).map (·.1)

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
  let mut out : ModuleFiles := { toolchainRoots := ← toolchainRootsIn toolchain }
  for (m, f) in ← oleanFilesBelow toolchain do
    if out.toolchainRoots.contains m.getRoot then
      let a ← moduleArtifacts f
      out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m toolchain }
  for (m, f) in ← oleanFilesBelow pilean do
    if libraryRoots.contains m.getRoot then
      let a ← moduleArtifacts f
      out := { out with arts := out.arts.insert m a, dirs := out.dirs.insert m pilean }
  for lib in libs do
    for (m, f) in ← oleanFilesBelow lib do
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

/-- The folders of `.olean` files of the project in the folder `dir`: its own build's
(`.lake/build/lib/lean`) and that of each package in `.lake/packages`, when they exist. A folder
that holds a module of PILean's library is the project's copy of PILean: it is left out, and named
in the second array. -/
def projectLibs (dir : System.FilePath) : IO (Array String × Array String) := do
  let mut cands := #[dir / ".lake" / "build" / "lib" / "lean"]
  let pkgs := dir / ".lake" / "packages"
  if ← pkgs.isDir then
    let es := (← pkgs.readDir).qsort (·.fileName < ·.fileName)
    for e in es do cands := cands.push (e.path / ".lake" / "build" / "lib" / "lean")
  let mut use := #[]
  let mut skip := #[]
  for c in cands do
    unless ← c.isDir do continue
    let real := (← IO.FS.realPath c).toString
    if (← oleanModulesBelow real).any (libraryRoots.contains ·.getRoot) then
      skip := skip.push real
    else use := use.push real
  return (use, skip)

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

/-- Where the lines of a run go, and the counts of their tags. The audit prints a line only through
`AuditOut.emit`, so every line is an `AuditLine`. -/
structure AuditOut where
  /-- The stream that the lines are printed to. -/
  stream : IO.FS.Stream
  /-- The counts of the lines printed. -/
  counts : IO.Ref AuditCounts

/-- The output to the standard output, with nothing counted yet. -/
def AuditOut.new : IO AuditOut :=
  return { stream := ← IO.getStdout, counts := ← IO.mkRef {} }

/-- Prints the line and counts it. -/
def AuditOut.emit (o : AuditOut) (l : AuditLine) : IO Unit := do
  o.stream.putStrLn l.render
  o.counts.modify (·.add l.tag)

/-- Prints a line that the first process has read from the confined one, which follows the
grammar with the tag `t`, and counts it. -/
def AuditOut.relay (o : AuditOut) (line : String) (t : AuditTag) : IO Unit := do
  o.stream.putStrLn line
  o.counts.modify (·.add t)

/-- Prints the summary of the lines printed and gives their exit code. -/
def AuditOut.finish (o : AuditOut) : IO UInt32 := do
  let c ← o.counts.get
  o.stream.putStrLn c.summary
  o.stream.flush
  return c.exitCode

/-- Prints the refusal and the summary, and ends the process with the exit code 2, without waiting
for the work that went past its bound. -/
def AuditOut.refuseNow (o : AuditOut) (r : Refusal) : IO Unit := do
  o.emit (.refused r)
  let code ← o.finish
  IO.Process.exit code.toUInt8

/-! ### The environment and the folders -/

/-- The variables of the dynamic loader that change what a program loads. The system removes them
from the environment of its own programs, so `toolVariablesSet` looks for them by name. -/
def loaderVariables : Array String := #["DYLD_INSERT_LIBRARIES", "DYLD_LIBRARY_PATH",
  "DYLD_FRAMEWORK_PATH", "DYLD_FALLBACK_LIBRARY_PATH", "DYLD_FALLBACK_FRAMEWORK_PATH",
  "DYLD_VERSIONED_LIBRARY_PATH", "DYLD_VERSIONED_FRAMEWORK_PATH", "DYLD_ROOT_PATH",
  "DYLD_IMAGE_SUFFIX", "DYLD_SHARED_REGION", "DYLD_SHARED_CACHE_DIR", "DYLD_FORCE_FLAT_NAMESPACE",
  "DYLD_BIND_AT_LAUNCH", "DYLD_INTERPOSE"]

/-- True if `n` is the name of a variable of the dynamic loader (`DYLD_…`), of Lean (`LEAN`,
`LEAN_…`), of Lake (`LAKE`, `LAKE_…`) or of elan (`ELAN`, `ELAN_…`). Lake and elan set such
variables for the programs that they start. -/
def toolVariable (n : String) : Bool :=
  n.startsWith "DYLD_" || ["LEAN", "LAKE", "ELAN"].any fun p => n == p || n.startsWith (p ++ "_")

/-- The variables of this process's environment that `toolVariable` names: those of
`loaderVariables` that are set, and the others that `/usr/bin/env -0` prints. -/
def toolVariablesSet : IO (Array String) := do
  let mut out := #[]
  for n in loaderVariables do
    if (← IO.getEnv n).isSome then out := out.push n
  let r ← try pure (some (← IO.Process.output { cmd := "/usr/bin/env", args := #["-0"] }))
    catch _ => pure none
  if let some r := r then
    for kv in r.stdout.splitOn "\x00" do
      let n := (kv.splitOn "=").headD ""
      if toolVariable n && !out.contains n then out := out.push n
  return out

/-- The path `p` resolved (`IO.FS.realPath`), or as given when it cannot be. -/
def realPathOr (p : String) : IO String := do
  try pure (← IO.FS.realPath p).toString catch _ => pure p

/-- The folders that the audit refuses to read as a whole, with everything inside them: the
system's own. -/
def sealedFolders : Array String := #["/System", "/bin", "/sbin", "/usr/bin", "/usr/sbin",
  "/usr/lib", "/usr/libexec", "/usr/share", "/etc", "/private/etc", "/dev", "/cores"]

/-- The folders that the audit refuses to read as a whole, but not the folders inside them. -/
def systemFolders : Array String := #["/Library", "/Applications", "/Volumes", "/Network", "/usr",
  "/usr/local", "/opt", "/opt/homebrew", "/private", "/var", "/private/var", "/tmp",
  "/private/tmp", "/var/folders", "/private/var/folders"]

/-- What a folder of the command line must not be, nor hold. -/
structure Protected where
  /-- The home folders: the variable `HOME`, each folder in `/Users`, and `/var/root`. -/
  homes : Array String
  /-- The folder of temporary files (the variable `TMPDIR`). -/
  temp : Array String
  /-- The library folder of the audit's Lean. -/
  toolchain : String
  /-- The audit's program and its PILean folder. -/
  audit : Array String

/-- The folders that `Protected` names, resolved, for the program built as `build` at `exe`. -/
def protectedFolders (build : AuditBuild) (exe : String) : IO Protected := do
  let mut homes := #["/var/root"]
  if let some h ← IO.getEnv "HOME" then homes := homes.push (← realPathOr h)
  let users ← try pure (← System.FilePath.readDir "/Users") catch _ => pure #[]
  for e in users do
    if ← e.path.isDir then
      let r ← realPathOr e.path.toString
      unless homes.contains r do homes := homes.push r
  let temp ← match ← IO.getEnv "TMPDIR" with
    | some t => pure #[← realPathOr t]
    | none => pure #[]
  return { homes, temp, toolchain := build.toolchainDir, audit := #[exe, build.pileanDir] }

/-- Why the folder `p` (resolved) is too broad to read as a whole, if it is: it is `/`, a folder of
the system (`sealedFolders`, `systemFolders`) or the folder of temporary files or one that holds
it, a home folder or one that holds one, one that holds the audit's Lean, or, unless `selfCheck`,
one that holds the audit's program or its PILean folder. -/
def broadFolder? (prot : Protected) (selfCheck : Bool) (p : String) : Option BroadFolder :=
  if p == "/" then some .root
  else if systemFolders.contains p || sealedFolders.any (isInside · p) ||
    prot.temp.any (isInside p ·) then
    if systemFolders.contains p || sealedFolders.any (isInside · p) then some .system
    else some .holdsTemp
  else if prot.homes.contains p then some .home
  else match prot.homes.find? (isInside p ·) with
    | some h => some (.holdsHome (.of h))
    | none =>
      if isInside p prot.toolchain then some .holdsToolchain
      else if !selfCheck && prot.audit.any fun d => p != d && isInside p d then some .holdsAudit
      else none
where
  /-- True if the absolute path `q` is the folder `dir` or inside it. -/
  isInside (dir q : String) : Bool := dir == "/" || q == dir || q.startsWith (dir ++ "/")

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

/-- True if the absolute path `p` is the folder `dir` or inside it. -/
def isInside (dir p : String) : Bool :=
  dir == "/" || p == dir || p.startsWith (dir ++ "/")

/-- The folders that the confined process reads for the command line `a` (its paths resolved):
Lean's library folder and PILean's folder of the program built as `build`, and each folder of
`--lib` and `--project`. -/
def confinedFolders (build : AuditBuild) (a : AuditArgs) : Array String :=
  #[build.toolchainDir, build.pileanDir] ++ a.libs ++ a.projects

/-- The files that the confined process reads for the manifest `mf` (resolved): the manifest, and
each file that it lists that is a regular file below the manifest's folder (`locateInside`). The
manifest is read here, as a JSON file, with PILean's reader (`Manifest.parse`); no `.olean` file is
read. -/
def manifestFiles (mf : String) : IO (Array String) := do
  let mut out := #[mf]
  let some root := (System.FilePath.mk mf).parent | return out
  let .ok bytes ← readRegular mf (64 * 1024 * 1024) | return out
  let .ok entries := Manifest.parse bytes | return out
  for m in entries do
    if let .ok (some p) ← locateInside root m.path then
      unless out.contains p.toString do out := out.push p.toString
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

/-- The operations that the confined process tries before it reads a file of the project, each with
the result of `probeOutcome`. Each must be denied by the sandbox:

* writing the file `pilean-audit-probe-PID` in the folder of the variable `TMPDIR` (or `/tmp`); a
  file that was written is removed;
* binding a TCP socket to `127.0.0.1`, and connecting to `127.0.0.1` on the port of the variable
  `PILEAN_AUDIT_PROBE_PORT` (or 9);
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
  let loopback := fun (p : Nat) =>
    Std.Net.SocketAddress.v4 ⟨⟨#v[127, 0, 0, 1]⟩, p.toUInt16⟩
  let target := (#["/private/etc/hosts", "/usr/bin/true"].find? fun p =>
    !reads.any (isInside · p)).getD "/private/etc/hosts"
  let pWrite := Probe.write (.of file.toString)
  let pRead := Probe.read (.of target)
  let write ← probeOutcome do
    IO.FS.writeFile file "pilean-audit probe\n"
    try IO.FS.removeFile file catch _ => pure ()
  let bind ← probeOutcome do
    (← Std.Internal.UV.TCP.Socket.new).bind (loopback 0)
  let connect ← probeOutcome do
    let p ← (← Std.Internal.UV.TCP.Socket.new).connect (loopback port)
    match ← withinSeconds 10 (IO.wait p.result?) with
    | some (.ok (some (.error e))) => throw e
    | _ => pure ()
  let spawn ← probeOutcome do
    let c ← IO.Process.spawn { cmd := "/usr/bin/touch", args := #[started.toString] }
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
  /-- The first line that does not follow the grammar, or a second summary, if there is one. -/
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

/-- Reads the confined process's standard output `h`: each line that follows the grammar
(`auditLineTag?`) is printed and counted (`AuditOut.relay`), except the summary, which is kept; the
first line that does not follow it, or a second summary, is kept and not printed. -/
def relayChecked (o : AuditOut) (h : IO.FS.Handle) : IO Relayed := do
  let st ← IO.mkRef ({} : Relayed)
  forLines h fun b => do
    let r ← st.get
    let text := bytesText b
    match String.fromUTF8? b |>.bind auditLineTag? with
    | some .summary =>
      if r.summary?.isNone then st.set { r with summary? := some text }
      else if r.garbled?.isNone then st.set { r with garbled? := some text }
    | some t =>
      o.relay text t
      st.set { r with counts := r.counts.add t }
    | none => if r.garbled?.isNone then st.set { r with garbled? := some text }
  o.stream.flush
  st.get

/-- Prints each line of the confined process's standard error `h` to this process's standard error,
as a quoted field (`Untrusted.quoted`). -/
def relayErrors (h : IO.FS.Handle) : IO Unit := do
  let se ← IO.getStderr
  forLines h fun b =>
    se.putStrLn s!"pilean-audit: the confined process wrote {(Untrusted.of (bytesText b)).quoted}"
  se.flush

/-- Runs `cmd` with `args` and the environment `env`, nothing else of this process's environment
(through `/usr/bin/env -i`, which starts `cmd` with exactly the variables `env`), as the confined
process, prints its output as `relayChecked` does, and gives the exit code. The
result is a refusal (exit code 2) when the process ends with an exit code other than 0, 1 and 2 (a
crash), when it runs longer than `wall` seconds (it is killed with `SIGKILL`), when a line of its
output does not follow the grammar, or when its summary is missing or does not count the lines that
it printed, or does not give its exit code. Every run ends with the summary of the lines printed
(`AuditOut.finish`). -/
def runConfined (o : AuditOut) (cmd : String) (args : Array String) (wall : Nat)
    (env : Array (String × String) := #[]) : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := "/usr/bin/env", args := #["-i"] ++ env.map (fun (k, v) => s!"{k}={v}") ++ #[cmd] ++ args
    stdin := .null, stdout := .piped, stderr := .piped }
  let tOut ← IO.asTask (relayChecked o child.stdout) (prio := .dedicated)
  let tErr ← IO.asTask (relayErrors child.stderr) (prio := .dedicated)
  let deadline := (← IO.monoMsNow) + wall * 1000
  repeat
    if let some code ← child.tryWait then
      let r ← match ← IO.wait tOut with
        | .ok r => pure r
        | .error _ => pure { garbled? := some "" }
      let _ ← IO.wait tErr
      if code > 2 then
        o.emit (.refused (.crashed code.toNat))
      else if let some g := r.garbled? then
        o.emit (.refused (.garbled (.of g)))
      else match r.summary? with
        | none => o.emit (.refused .noSummary)
        | some sm =>
          let ok := match auditSummary? sm with
            | some (c, x) => c == r.counts && x == code.toNat && r.counts.exitCode == code
            | none => false
          unless ok do o.emit (.refused (.summaryDiffers (.of sm)))
      return ← o.finish
    if (← IO.monoMsNow) ≥ deadline then
      let k ← IO.Process.output { cmd := "/bin/kill", args := #["-KILL", toString child.pid] }
      if k.exitCode != 0 then child.kill
      let _ ← child.wait
      let _ ← IO.wait tOut
      let _ ← IO.wait tErr
      o.emit (.refused (.wall wall))
      return ← o.finish
    IO.sleep 50
  return 2

/-- The paths of the command line `a` resolved (`IO.FS.realPath`) where they exist: the folders of
`--lib` and `--project` and the manifest. A path that does not exist is kept as given; the audit
refuses it later. -/
def resolveAuditPaths (a : AuditArgs) : IO AuditArgs := do
  return { a with
    libs := ← a.libs.mapM realPathOr, projects := ← a.projects.mapM realPathOr,
    manifest? := ← a.manifest?.mapM realPathOr }

/-! ### The command line -/

/-- The audit itself, as the confined process (or an unconfined run) does it, for the command line
`args` of the program built as `build`. It prints its lines to `o`; the exit code is that of the
lines (`AuditCounts.exitCode`). -/
def auditRun (build : AuditBuild) (args : AuditArgs) (o : AuditOut) : IO Unit := do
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
  for d in args.libs do
    unless ← System.FilePath.isDir d do return ← refuse (.noSuchFolder .lib (.of d))
    libs := libs.push (← IO.FS.realPath d).toString
  for d in args.projects do
    unless ← System.FilePath.isDir d do return ← refuse (.noSuchFolder .project (.of d))
    let (use, skip) ← projectLibs (← IO.FS.realPath d)
    for s in skip do emit (.notUsed (.of s))
    libs := libs ++ use.filter (!libs.contains ·)
  let home := pileanHome build.pileanDir
  let own := libs.filter (isOwnProjectFolder home) ++
    args.projects.filter fun p => isOwnProjectFolder home p || home.1.startsWith (p ++ "/")
  unless own.isEmpty do
    emit .selfCheckOwn
    unless args.selfCheck do return ← refuse (.ownCopy (untrustedAll own) (.of home.1))
  if args.selfCheck && own.isEmpty then emit .selfCheckGiven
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

/-- The `main` of `pilean-audit`, for the program built as `build`. The output starts with the
audit's identity, its Lean and where its PILean comes from, then says how the run is confined. The
first process refuses a variable of the environment that `toolVariable` names (unless
`--self-check` is given: Lake sets such variables for the programs that it starts), and a folder of the command line that `broadFolder?`
finds too broad. It starts the confined one (`runConfined`, `confinementProfile`) with an empty
environment but `TMPDIR` and `PILEAN_AUDIT_PROBE_PORT`; the confined process tries the operations
of `confinementProbes` and refuses unless the sandbox denies each one, then runs `auditRun`. On a
system without `/usr/bin/sandbox-exec` the audit refuses unless `--unconfined` is given. Every run
ends with the summary line (`AuditCounts.summary`), and the exit code is the summary's
(`AuditCounts.exitCode`): 0 when every figure's standing is established and nothing differs, 1
when something differs or a standing is not established, and 2 on a refusal. A wrong command line
gives the exit code 2 and a message on the standard error. -/
def auditMain (build : AuditBuild) (argv : List String) : IO UInt32 := do
  let args ← match parseAuditArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"pilean-audit: {e}\n{auditUsage}"
      return 2
  if args.identity then
    IO.println build.identity
    return 0
  let o ← AuditOut.new
  if args.confined then
    let probes ← confinementProbes (confinedFolders build args)
    let open_ := probes.filterMap fun (p, r) => r.map fun e => (p, e.map .of)
    unless open_.isEmpty do
      o.emit (.refused (.notConfined open_))
      return ← o.finish
    o.emit (.confinement (probes.map (·.1)))
    auditRun build args o
    return ← o.finish
  o.emit (.header (.of build.identity) build.sources)
  o.emit (.lean (.of build.lean) (.of build.toolchainDir))
  o.emit (.pilean (.of build.pileanDir))
  let vars ← if args.selfCheck then pure #[] else toolVariablesSet
  unless vars.isEmpty do
    o.emit (.refused (.environment (untrustedAll vars)))
    return ← o.finish
  if args.libs.isEmpty && args.projects.isEmpty then
    o.emit (.refused .noFolder)
    return ← o.finish
  if args.unconfined then
    o.emit .unconfined
    auditRun build args o
    return ← o.finish
  unless System.Platform.isOSX && (← sandboxExec.pathExists) do
    o.emit (.refused .noSandbox)
    return ← o.finish
  let args ← resolveAuditPaths args
  let refuse := fun (r : Refusal) => do
    o.emit (.refused r)
    o.finish
  let exe := (← IO.FS.realPath (← IO.appPath)).toString
  let prot ← protectedFolders build exe
  for d in args.libs do
    unless ← System.FilePath.isDir d do return ← refuse (.noSuchFolder .lib (.of d))
    if let some why := broadFolder? prot args.selfCheck d then
      return ← refuse (.broadFolder .lib (.of d) why)
  let mut projectReads : Array String := #[]
  for d in args.projects do
    unless ← System.FilePath.isDir d do return ← refuse (.noSuchFolder .project (.of d))
    if let some why := broadFolder? prot args.selfCheck d then
      return ← refuse (.broadFolder .project (.of d) why)
    let (use, skip) ← projectLibs d
    for l in use ++ skip do
      if let some why := broadFolder? prot args.selfCheck l then
        return ← refuse (.broadFolder .project (.of l) why)
      unless isInside d l || projectReads.contains l do projectReads := projectReads.push l
  let mut files := #[]
  if let some m := args.manifest? then
    unless (System.FilePath.mk m).isAbsolute do return ← refuse (.manifestNotAbsolute (.of m))
    let dir := ((System.FilePath.mk m).parent.map (·.toString)).getD "/"
    if let some why := broadFolder? prot args.selfCheck dir then
      return ← refuse (.manifestBroad (.of dir) why)
    files ← manifestFiles m
  let reads := confinedFolders build args ++ projectReads
  if let some p := (#[exe] ++ reads ++ files).find? (·.any unsafeChar) then
    return ← refuse (.controlInPath (.of p))
  o.emit .confined
  o.stream.flush
  let env ← #["TMPDIR", "PILEAN_AUDIT_PROBE_PORT"].filterMapM fun v => do
    return (← IO.getEnv v).map (v, ·)
  runConfined o sandboxExec.toString
    (#["-p", confinementProfile exe reads files, exe] ++ confinedArgv args) args.wall env

end PILean.Trust
