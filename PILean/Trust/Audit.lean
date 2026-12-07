/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILean.Trust.Verify
import PILean.Trust.AuditReplay

/-!
# `pilean-audit`: the standings of a build, established again from its `.olean` files

```
pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE]
  [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--self-check]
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

The `.olean` files are read into memory as Lean reads them, and Lean does not check that such a
file is well formed. A crafted file can make the audit fail or behave in a way that this design
does not control: run the audit in a sandbox too.

## Main definitions

* `AuditBuild`, `AuditArgs`, `parseAuditArgs`
* `auditModuleFiles`, `auditExtensions`, `finalizeAuditExtensions`
* `auditFigures`, `auditDifferences`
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
  /-- True if the run checks the project with the project's own copy of PILean. -/
  selfCheck : Bool := false
  /-- True if the run only prints the identity. -/
  identity : Bool := false

/-- The usage line. -/
def auditUsage : String :=
  "usage: pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE] \
    [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--self-check]\n       \
    pilean-audit --identity"

/-- The command line read, or the reason that it is wrong. -/
def parseAuditArgs : List String → AuditArgs → Except String AuditArgs
  | [], a => .ok a
  | "--lib" :: d :: rest, a => parseAuditArgs rest { a with libs := a.libs.push d }
  | "--project" :: d :: rest, a => parseAuditArgs rest { a with projects := a.projects.push d }
  | "--module" :: m :: rest, a => parseAuditArgs rest { a with modules := a.modules.push m.toName }
  | "--manifest" :: f :: rest, a => parseAuditArgs rest { a with manifest? := some f }
  | "--trust" :: t :: rest, a =>
    match t.splitOn "=" with
    | [r, p] =>
      if r.isEmpty || p.isEmpty then .error s!"--trust {t}: write ROOT=PACKAGE"
      else parseAuditArgs rest { a with trust := a.trust.push (r.toName, p) }
    | _ => .error s!"--trust {t}: write ROOT=PACKAGE"
  | "--timeout" :: n :: rest, a => match n.toNat? with
    | some k => if k == 0 then .error "--timeout: give a number of seconds above 0"
      else parseAuditArgs rest { a with timeout := k }
    | none => .error s!"--timeout {n}: not a number"
  | "--heartbeats" :: n :: rest, a => match n.toNat? with
    | some k => if k == 0 then .error "--heartbeats: give a number above 0"
      else parseAuditArgs rest { a with heartbeats := k }
    | none => .error s!"--heartbeats {n}: not a number"
  | "--self-check" :: rest, a => parseAuditArgs rest { a with selfCheck := true }
  | "--identity" :: rest, a => parseAuditArgs rest { a with identity := true }
  | x :: _, _ => .error s!"unknown argument {x}"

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

/-- The folders that the variable `LEAN_PATH` names, each resolved when it exists. Lake sets the
variable for the programs that `lake exe` and `lake env` start, with the build folder of every
package of the workspace. -/
def leanPathFolders : IO (Array String) := do
  let some v ← IO.getEnv "LEAN_PATH" | return #[]
  let mut out := #[]
  for d in v.splitOn System.SearchPath.separator.toString do
    if d.isEmpty then continue
    out := out.push (← try pure (← IO.FS.realPath d).toString catch _ => pure d)
  return out

/-- The reason that the `.olean` file `f` is not one that the Lean of this program wrote, as far as
its first bytes tell, if there is one. Its header must start with `olean`, name the commit of this
Lean (`Lean.githash`), and, with `checkRoot`, give the address of its root object inside the file.
The parts `.olean.server` and `.olean.private` of a module of the module system refer to the main
part, so their root is not checked. Lean reads the rest
of the file without checks, so this finds a file of another Lean or a cut file, not a crafted
one. -/
def oleanHeaderProblem? (f : System.FilePath) (checkRoot : Bool := true) :
    IO (Option String) := do
  let size ← try pure (← f.metadata).byteSize catch _ => return some s!"{f} cannot be read"
  let b ← try IO.FS.withFile f .read (·.read 96) catch _ => return some s!"{f} cannot be read"
  let hash := Lean.githash.toUTF8
  if b.size < 96 || String.fromUTF8? (b.extract 0 5) != some "olean" then
    return some s!"{f} is not an .olean file"
  unless hash.size == 40 && b.extract 0x28 0x50 == hash do
    return some s!"{f} was not written by {leanCommitText}"
  let word := fun (i : Nat) => (List.range 8).foldl (fun acc k => acc + b[i + k]!.toNat * 256 ^ k) 0
  let base := word 0x50
  let root := word 0x58
  unless !checkRoot || (base ≤ root && root + 8 ≤ base + size.toNat && root ≥ base + 0x60) do
    return some s!"{f} is cut or damaged: its root object is not inside the file"
  return none
where
  /-- The commit of this Lean, as the message names it. -/
  leanCommitText : String := s!"Lean {Lean.versionString} (commit {Lean.githash})"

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
  unread : Array String := #[]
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
    IO (Except String ModuleFiles) := do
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
        return .error s!"the folder {lib} holds the module {m}, whose root is a root of Lean's own \
          libraries. The audit reads those only from {toolchain}"
      if libraryRoots.contains m.getRoot then
        if lib == pilean then continue
        return .error s!"the folder {lib} holds the module {m}, whose root is the root of PILean's \
          library. The audit reads PILean's library only from its own build, {pilean}. Do not give \
          the folder of the project's copy of PILean"
      if let some d := out.dirs[m]? then
        return .error s!"the module {m} is in two of the folders given: {d} and {lib}"
      let a ← moduleArtifacts f
      let mut bad := none
      for part in a.toArrays.flatten do
        let main := part.extension == some "olean"
        if main || part.toString.endsWith ".olean.server" ||
            part.toString.endsWith ".olean.private" then
          if let some why ← oleanHeaderProblem? part (checkRoot := main) then bad := some why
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
  /-- Why the check refused each link that it refused, by theorem. -/
  refusals : Array String := #[]
  /-- The constants that the standing rests on besides the figure and its theorems: the instance
  that draws the figure, and the instances that showed a type to have an element. -/
  extraRoots : Array Name := #[]
  /-- What is wrong with the figure's record, if something is. -/
  recordProblem : Option String := none
deriving Inhabited

/-- The figure `r` classified again (`figureStandingTrust`). A figure whose table `figures%` would
refuse (another instance draws it, or its picture is not drawn from its value) gives an error. -/
def auditFigure (r : FigureRecord) : MetaM (Except String AuditedFigure) := do
  try
    elementInstanceConstants.set {}
    let env ← getEnv
    let recordProblem :=
      if declModule env r.decl != r.module then
        some s!"the record names the module {r.module}, but {r.decl} is declared in \
          {declModule env r.decl}"
      else if r.file != moduleFile r.module then
        some s!"the record names the file {r.file}, but the module {r.module} is \
          {moduleFile r.module}"
      else none
    if let some m ← figureCodeProblem? r.decl then
      return .error s!"{r.decl}: {← m.toString}"
    let (s, roots) ← figureStandingTrust r
    let texts ← trustedRootTexts roots
    let env ← getEnv
    let mut refusals := #[]
    for l in strongLinks env r.decl ++ weakLinks env r.decl do
      if let .error m ← linkClass r.decl l.thm { named := l.trusts } then
        refusals := refusals.push s!"{l.thm}: {← m.toString}"
    let decls := s.theorems.filterMap (linkedTheoremNamed? env r.decl ·)
    let renderer ← match ← rendererInstance ``ToOutputs r.decl with
      | .ok inst => pure inst.getUsedConstants
      | .error _ => pure #[]
    let elements := (← elementInstanceConstants.get).toArray
    return .ok {
      module := r.module.toString, decl := r.decl.toString, declName := r.decl,
      standing := s.word, theorems := s.fields.2, theoremDecls := decls,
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

/-- The differences between what the audit gives a figure (`a`) and what a manifest entry or a
source record says (`standing`, `theorems`, `trusted`, `refused`), each as a line. The place `what`
names the entry or the file. The checker that a build records is the build's: it is not compared. -/
def auditDifferences (a : AuditedFigure) (what : String) (standing : Option String)
    (theorems trusted : Option (Array String)) (refused : Bool) : Array String :=
  let show_ := fun {α : Type} [Repr α] (x : α) => toString (repr x)
  (if standing != some a.standing then
    #[s!"{what}: standing {show_ standing}, the audit gives {a.standing}"] else #[]) ++
  (if theorems != a.theorems then
    #[s!"{what}: theorems {show_ theorems}, the audit gives {show_ a.theorems}"] else #[]) ++
  (if trusted.map (·.map trustedRootKey) != a.trusted.map (·.map trustedRootKey) then
    #[s!"{what}: trusted libraries {show_ trusted}, the audit gives {show_ a.trusted}"]
    else #[]) ++
  (if refused != a.refused then
    #[s!"{what}: refused {refused}, the audit gives {a.refused}"] else #[])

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

/-- Prints a refusal and gives the exit code 2. -/
def refuse (msg : String) : IO UInt32 := do
  IO.println s!"refused: {escapeControl msg}"
  return 2

/-- Prints a refusal and ends the process with the exit code 2, without waiting for the work that
went past its bound. -/
def refuseNow (msg : String) : IO UInt32 := do
  IO.println s!"refused: {escapeControl msg}"
  (← IO.getStdout).flush
  IO.Process.exit 2

/-! ### The command line -/

/-- The `main` of `pilean-audit`, for the program built as `build`. The output starts with the
audit's identity, its Lean and where its PILean comes from. The exit code is 0 when every figure's
standing is established and nothing differs, 1 when something differs or a standing is not
established, and 2 on a refusal: a wrong command line, files that cannot be read as the audit
requires, a run with the project's own copy of PILean without `--self-check`, or a bound that a
classification or a kernel check went past. -/
def auditMain (build : AuditBuild) (argv : List String) : IO UInt32 := do
  let args ← match parseAuditArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"pilean-audit: {e}\n{auditUsage}"
      return 2
  if args.identity then
    IO.println build.identity
    return 0
  IO.println s!"pilean-audit, identity {build.identity} ({build.sources} source files and the \
    version of Lean)"
  IO.println s!"{build.lean}, library {build.toolchainDir}"
  IO.println s!"PILean: the library built in {build.pileanDir}"
  if args.libs.isEmpty && args.projects.isEmpty then
    IO.eprintln s!"pilean-audit: give the project's folder (--project) or its .olean folders \
      (--lib)\n{auditUsage}"
    return 2
  -- the toolchain and PILean that this program was built with
  let initOlean := System.FilePath.mk build.toolchainDir / "Init.olean"
  if let some why ← oleanHeaderProblem? initOlean then
    return ← refuse s!"the library folder {build.toolchainDir} that this program was built with \
      does not hold the .olean files of {build.lean} ({why}). Build pilean-audit again"
  match ← pileanFilesIdentity build.pileanDir build.lean with
  | some id =>
    unless id == build.identity do
      return ← refuse s!"the .olean files of PILean in {build.pileanDir} are not those of the \
        sources that this program was built from. Build pilean-audit again"
  | none =>
    return ← refuse s!"the folder {build.pileanDir} does not hold the .olean files of PILean \
      that this program was built with. Build pilean-audit again"
  -- the folders of the project
  let mut libs : Array String := #[]
  for d in args.libs do
    unless ← System.FilePath.isDir d do return ← refuse s!"--lib {d}: no such folder"
    libs := libs.push (← IO.FS.realPath d).toString
  for d in args.projects do
    unless ← System.FilePath.isDir d do return ← refuse s!"--project {d}: no such folder"
    let (use, skip) ← projectLibs (← IO.FS.realPath d)
    for s in skip do
      IO.println s!"not used: {s}, which holds modules of PILean's library (the project's copy \
        of PILean)"
    libs := libs ++ use.filter (!libs.contains ·)
  let home := pileanHome build.pileanDir
  -- started by the Lake of a workspace that holds both this PILean and the project's folders
  let leanPath ← leanPathFolders
  let byLake := leanPath.contains build.pileanDir
  if byLake then
    IO.println s!"note: LEAN_PATH names the folder of this program's PILean: Lake started it"
  let own := libs.filter (fun l => isOwnProjectFolder home l || (byLake && leanPath.contains l)) ++
    args.projects.filter fun p => isOwnProjectFolder home p || home.1.startsWith (p ++ "/")
  unless own.isEmpty do
    IO.println "self-check: this run uses the project's own copy of PILean; it establishes \
      nothing for a reader"
    unless args.selfCheck do
      IO.println s!"(the folders {own} belong to the package or workspace of {home.1}.) A reader \
        runs pilean-audit from a PILean that they got themselves. The project's own checks pass \
        --self-check"
      return 2
  if args.selfCheck && own.isEmpty then
    IO.println "self-check: given with --self-check; it establishes nothing for a reader"
  for l in libs do IO.println s!"folder: {l}"
  let files ← match ← auditModuleFiles build.toolchainDir build.pileanDir libs with
    | .ok f => pure f
    | .error e => return ← refuse e
  for why in files.unread.toList.take 5 do IO.println s!"not read: {why}"
  if files.unread.size > 5 then
    IO.println s!"not read: {files.unread.size - 5} more files whose header is not of this Lean"
  let mods := if args.modules.isEmpty then files.fromFolders else args.modules
  if mods.isEmpty then
    return ← refuse "no module to import: the folders given hold no .olean file"
  -- the import: nothing is found outside the files above, and nothing runs
  searchPathRef.set []
  let opts : Options := (maxHeartbeats.set {} args.heartbeats).setBool `pp.raw true
  let imports := mods.map ({ module := · })
  let env0 ← try importModules (arts := files.arts) (loadExts := false) imports opts
    catch e => return ← refuse s!"the modules cannot be imported: {e}"
  let (env, missing) ← finalizeAuditExtensions env0 opts
  unless missing.isEmpty do
    return ← refuse s!"this program does not register the extensions {missing}"
  -- the trust boundary of the classification reads where each module came from
  libDirCache.set (files.dirs.fold (init := {}) fun m k v => m.insert k (some v))
  toolchainLibCache.set (some build.toolchainDir)
  workspaceCache.set (some #[])
  let n := env.header.moduleNames
  let inToolchain := n.filter (files.dirs[·]? == some build.toolchainDir)
  let inPilean := n.filter fun m =>
    files.dirs[m]? == some build.pileanDir && libraryRoots.contains m.getRoot
  IO.println s!"loaded: {n.size} modules: {inToolchain.size} of Lean from its library folder, \
    {inPilean.size} of PILean from its build, {n.size - inToolchain.size - inPilean.size} from \
    the folders given"
  let inits := initModules env files.fromFolders
  unless inits.isEmpty do
    IO.println s!"not run: the initializers of {inits.size} modules ({inits.toList.take 8}\
      {if inits.size > 8 then ", …" else ""})"
  -- the roots that the auditor takes as given
  let figs := sortedFigures env
  let figPkgs := figs.filterMap fun r => modulePackage? env (declModule env r.decl)
  let mut trustedMods : Array Name := #[]
  for (r, p) in args.trust do
    if toolchainRoots.contains r || files.toolchainRoots.contains r || libraryRoots.contains r then
      return ← refuse s!"--trust {r}={p}: {r} is a root of Lean's own libraries or of PILean's \
        library, which the audit takes as given already"
    let rm := n.filter (·.getRoot == r)
    let some first := rm[0]? | return ← refuse s!"--trust {r}={p}: no module of {r} is loaded"
    for m in rm do
      let mp := modulePackage? env m
      unless mp.map plainPackageName == some (plainPackageName p) do
        return ← refuse s!"--trust {r}={p}: the module {m} records the Lake package \
          {mp.getD "none"}, not {p}"
      unless files.dirs[m]? == files.dirs[first]? do
        return ← refuse s!"--trust {r}={p}: the modules of {r} come from more than one folder"
    if figPkgs.any (plainPackageName · == plainPackageName p) then
      return ← refuse s!"--trust {r}={p}: {p} is the package of a figure. The audit does not \
        take the author's own code as given"
    trustedMods := trustedMods ++ rm
    let from_ := files.dirs[first]?.getD ""
    IO.println s!"trusted without a kernel check: {r} (package {p}, from {from_})"
  let baseMods := inToolchain ++ inPilean ++ trustedMods
  let baseSet : Std.HashSet Name := baseMods.foldl (·.insert ·) {}
  let trustedSet : Std.HashSet Name := trustedMods.foldl (·.insert ·) {}
  for h : i in [0:n.size] do
    let m := n[i]
    unless trustedSet.contains m do continue
    let some d := env.header.moduleData[i]? | continue
    for imp in d.imports do
      unless baseSet.contains imp.module do
        let pkg := (modulePackage? env imp.module).getD "PACKAGE"
        return ← refuse s!"--trust: the trusted module {m} imports {imp.module}, which is not of \
          Lean, of PILean or of a trusted root. Leave out the --trust that needs it, or add \
          --trust {imp.module.getRoot}={pkg}"
  let baseImports := baseMods.map ({ module := · })
  let base ← try importModules (arts := files.arts) (loadExts := false) baseImports {}
    catch e => return ← refuse s!"the base of the kernel check cannot be imported: {e}"
  -- classification
  let ctx : Core.Context := {
    fileName := "<pilean-audit>", fileMap := default, options := opts,
    maxHeartbeats := args.heartbeats * 1000 }
  let mut audited : Array AuditedFigure := #[]
  let mut bad := false
  let mut failed := false
  for r in figs do
    let run : IO (Except String AuditedFigure) := do
      let (a, _) ← ((auditFigure r).run' {} {}).toIO ctx { env }
      return a
    match ← withinSeconds args.timeout run with
    | none =>
      return ← refuseNow s!"the classification of {r.decl} took more than {args.timeout} seconds"
    | some (.error e) =>
      if (toString e).startsWith "(deterministic) timeout" || (toString e).contains "maxHeartbeats"
      then return ← refuseNow s!"the classification of {r.decl} went past the bound of \
        {args.heartbeats} heartbeats: {e}"
      IO.println s!"cannot classify: {escapeControl (toString e)}"
      bad := true
    | some (.ok (.error e)) =>
      IO.println s!"cannot classify: {escapeControl e}"
      bad := true
    | some (.ok (.ok a)) => audited := audited.push a
  -- the kernel, from the base, for every figure with a theorem
  let mut kenv := base.toKernelEnv
  let mut confirmed : Std.HashSet String := {}
  let mut problems : Std.HashMap String (Array String) := {}
  for a in audited do
    let mut lines := #[]
    if let some p := a.recordProblem then lines := lines.push p
    for t in a.trustedRoots do
      unless args.trust.any (·.1 == t) do
        let pkg := ((n.find? (·.getRoot == t)).bind (modulePackage? env)).getD "PACKAGE"
        lines := lines.push s!"the author chose to trust {t} for the theorems of {a.decl}. The \
          audit takes {t} as given only when the auditor asks: --trust {t}={pkg}"
    if a.theoremDecls.isEmpty then
      problems := problems.insert a.decl lines
      continue
    let roots := #[a.declName] ++ a.theoremDecls ++ a.extraRoots
    match auditClosure env kenv roots with
    | .error e => lines := lines.push s!"the standing of {a.decl} rests on {e}"
    | .ok consts =>
      let k := kenv
      match ← withinSeconds args.timeout (k.replay consts) with
      | none =>
        return ← refuseNow s!"the kernel check of what {a.decl} rests on took more than \
          {args.timeout} seconds"
      | some (.error e) =>
        let msg := (toString e).take 600
        lines := lines.push s!"the kernel refuses a declaration that the standing of {a.decl} \
          rests on: {msg}"
      | some (.ok k') =>
        kenv := k'
        for t in a.theoremDecls do
          let axs := kernelAxioms kenv t
          for ax in axs do
            unless allowedAxioms.contains ax do
              lines := lines.push s!"{t} depends on the axiom {ax}, as the audit collects them \
                from the checked declarations"
        if lines.isEmpty then confirmed := confirmed.insert a.decl
    problems := problems.insert a.decl lines
  let checked := audited.foldl (fun n a => if a.theoremDecls.isEmpty then n else n + 1) 0
  IO.println s!"kernel: what {checked} standings rest on was checked again from the base \
    ({base.header.moduleNames.size} modules of Lean, PILean and the trusted roots)"
  -- the report of each figure
  let report := fun (a : AuditedFigure) => do
    IO.println s!"  established for {escapeControl a.decl}: the classification and the kernel \
      check of each theorem and its proof"
    for t in a.theoremDecls do
      if let some info := env.find? t then
        IO.println s!"  {t}, as the audit prints it: {escapeControl (toString info.type)}"
        let axs := kernelAxioms kenv t
        IO.println s!"  axioms of {t}: {if axs.isEmpty then "none" else
          ", ".intercalate (axs.toList.map toString)}"
    if let some ts := a.trusted then
      IO.println s!"  trusted libraries: {", ".intercalate ts.toList}"
    IO.println "  not checked: the picture, the page, and the statement that a page shows"
  let mut found : Std.HashMap String AuditedFigure := {}
  for a in audited do found := found.insert (a.module ++ "\n" ++ a.decl) a
  let some mf := args.manifest? | do
    for (_, a) in found.toArray.qsort (fun x y => x.1 < y.1) do
      let ps := problems.getD a.decl #[]
      for p in ps do IO.println (escapeControl p)
      unless ps.isEmpty do failed := true
      IO.println s!"{a.decl}: {a.standing} {repr a.theorems} trusted {repr a.trusted}"
      for w in a.refusals do IO.println s!"  the audit refuses the link of {escapeControl w}"
      if confirmed.contains a.decl then report a
    return if bad || failed then 1 else 0
  let bytes ← match ← readRegular mf (64 * 1024 * 1024) with
    | .ok b => pure b
    | .error e => return ← refuse s!"the manifest cannot be read: {e}"
  let entries ← match Manifest.parse bytes with
    | .ok es => pure es
    | .error e =>
      IO.println s!"the manifest is invalid: {escapeControl e}"
      return 1
  let root := (System.FilePath.mk mf).parent.getD "."
  let mut seen : Std.HashSet String := {}
  for m in entries do
    let key := m.module ++ "\n" ++ m.decl
    let some a := found[key]? | do
      IO.println s!"not registered in the build: {escapeControl m.decl} ({escapeControl m.path})"
      bad := true
    let mut lines := auditDifferences a s!"manifest {m.path}" m.standing m.theorems m.trusted
      m.refused
    match ← locateInside root m.path with
    | .ok (some p) =>
      match ← readRegular p (256 * 1024 * 1024) with
      | .ok b =>
        match Source.read? b with
        | .ok s =>
          lines := lines ++
            auditDifferences a s!"record {m.path}" s.standing s.theorems s.trusted s.refused
        | .error e => lines := lines.push s!"record {m.path}: {e}"
      | .error e => lines := lines.push s!"record {m.path}: {e}"
    | _ => lines := lines.push s!"record {m.path}: the file is missing"
    unless seen.contains key do lines := problems.getD a.decl #[] ++ lines
    for l in lines do IO.println (escapeControl l)
    unless lines.isEmpty do
      bad := true
      unless seen.contains key do
        for w in a.refusals do IO.println s!"  the audit refuses the link of {escapeControl w}"
    unless seen.contains key do
      seen := seen.insert key
      if lines.isEmpty then
        if a.theoremDecls.isEmpty || confirmed.contains a.decl then
          IO.println s!"ok: {escapeControl a.decl} [{a.standing}]"
          if confirmed.contains a.decl then report a
          if m.checker.any (· != a.checker) then
            IO.println s!"  note: the build's PILean checker {m.checker.getD ""} is not this \
              audit's {a.checker}; the audit classified the figure with its own"
        else
          bad := true
  return if bad || failed then 1 else 0

end PILean.Trust
