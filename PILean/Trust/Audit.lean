/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILean.Trust.Verify

/-!
# `pilean-audit`: the standings of a build, classified again from its `.olean` files

```
pilean-audit [--manifest FILE] MODULE... | --lib DIR
```

The tool imports the modules of a build from their `.olean` files, as Lean loads them for the build
(the search path of the process, which `lake exe` sets). It finds every registered figure and every
link in the environment extensions of `PILean.Trust.Attr`, and classifies every link again
(`figureStandingTrust`, with `linkClass`, the structural rules and the rule of the files' origin).
It takes only names from the extensions: the figures, their theorems and the roots that each link
names. It does not read a recorded class. Then it compares the standing, its theorems, the trusted
libraries and the checker (`checkerId`) of each figure with the manifest's entries and with the
source record of each file that the manifest lists, in the manifest's folder.

It runs outside the elaboration of the figure's author: the author's meta code does not run when
`.olean` files are only loaded. Thus a macro that replaces `figures%`, a table made by hand, or a
standing set with `withStandingUnchecked` gives a manifest that the tool reports as different. The
limits:

* an author who writes the `.olean` files themselves, or the entries of the extensions, can forge
  what the tool reads: a link entry that names another theorem changes only which theorem is
  classified, since every class is computed again, but a forged figure entry or a forged
  environment is outside what the tool can see
* code that changes the environment by `unsafe` casts while the figure's module is elaborated can
  change what the `.olean` file holds. A declaration that the kernel did not check (under
  `debug.skipKernelTC`) is found: the tool sends the build's own declarations to the kernel again
  (`kernelReplayProblem?`). The trusted libraries are not checked again.
* the tool is built from the PILean that the project names; a changed copy of PILean gives a
  changed tool. The checker's identity (`checkerId`) does not cover this module, so it does not
  tell such a tool apart.
* only the modules of the packages of the figures and their theorems go to the kernel again
  (`authorModules`); a lemma of another package that the kernel never checked is not found.
* initializers of other packages run during the import (`initModules` names them).
* the tool draws no figure again and does not read the pages: it does not check the pictures, nor
  the statements and labels that a page shows.

## Main definitions

* `auditFigures`: the standings of the environment's figures, classified again
* `auditMain`: the command line
-/

open Lean Meta

namespace PILean.Trust

/-- What the build gives a figure, classified again: the standing's word, its theorems, the
trusted libraries as the records name them (`trustedRootTexts`) and the checker. -/
structure AuditedFigure where
  /-- The figure's module. -/
  module : String
  /-- The figure's declaration. -/
  decl : String
  /-- The standing's word. -/
  standing : String
  /-- The theorems of the standing, none for an illustration. -/
  theorems : Option (Array String)
  /-- The trusted libraries, none when there are none. -/
  trusted : Option (Array String)
  /-- True for an illustration whose linked theorems the check refused. -/
  refused : Bool
  /-- The checker's identity. -/
  checker : String
  /-- Why the check refused each link that it refused, by theorem. -/
  refusals : Array String := #[]
deriving Inhabited, Repr

/-- The figures of the environment, each classified again (`figureStandingTrust`), in the order of
`sortedFigures`. A figure whose table `figures%` would refuse (another instance draws it, or its
picture is not drawn from its value) gives an error. -/
def auditFigures : MetaM (Array (Except String AuditedFigure)) := do
  let env ← getEnv
  (sortedFigures env).mapM fun r => do
    try
      if let some m ← figureCodeProblem? r.decl then
        return .error s!"{r.decl}: {← m.toString}"
      let (s, roots) ← figureStandingTrust r
      let texts ← trustedRootTexts roots
      let env ← getEnv
      let mut refusals := #[]
      for l in strongLinks env r.decl ++ weakLinks env r.decl do
        if let .error m ← linkClass r.decl l.thm { named := l.trusts } then
          refusals := refusals.push s!"{l.thm}: {← m.toString}"
      return .ok {
        module := r.module.toString, decl := r.decl.toString, standing := s.word,
        theorems := s.fields.2, trusted := if texts.isEmpty then none else some texts,
        refused := s matches .illustration _ true, checker := checkerId, refusals }
    catch e => return .error s!"{r.decl}: {← e.toMessageData.toString}"

/-- The differences between what the build gives a figure (`a`) and what a manifest entry or a
source record says (`standing`, `theorems`, `trusted`, `refused`, `checker`), each as a line. The
place `what` names the entry or the file. -/
def auditDifferences (a : AuditedFigure) (what : String) (standing : Option String)
    (theorems trusted : Option (Array String)) (refused : Bool) (checker : Option String) :
    Array String :=
  let show_ := fun {α : Type} [Repr α] (x : α) => toString (repr x)
  (if standing != some a.standing then
    #[s!"{what}: standing {show_ standing}, the build gives {a.standing}"] else #[]) ++
  (if theorems != a.theorems then
    #[s!"{what}: theorems {show_ theorems}, the build gives {show_ a.theorems}"] else #[]) ++
  (if trusted != a.trusted then
    #[s!"{what}: trusted libraries {show_ trusted}, the build gives {show_ a.trusted}"]
    else #[]) ++
  (if refused != a.refused then
    #[s!"{what}: refused {refused}, the build gives {a.refused}"] else #[]) ++
  (if checker != some a.checker then
    #[s!"{what}: checker {show_ checker}, the build's is {a.checker}"] else #[])

/-- The modules whose `.olean` files are below the folder `dir`: one name for each file
`A/B/C.olean` (`A.B.C`). -/
partial def oleanModulesBelow (dir : System.FilePath) (pre : Name := .anonymous) :
    IO (Array Name) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← oleanModulesBelow e.path (pre.str e.fileName))
    else if e.fileName.endsWith ".olean" then
      out := out.push (pre.str (e.fileName.dropEnd 6).toString)
  return out

/-- The modules of `env` that have declarations with `@[init]` (the `initialize` declarations), with
the Lake package recorded in each. Importing them with their environment extensions runs these
initializers. `env` is imported without running anything (`loadExts := false`). -/
def initModules (env : Environment) : Array (Name × Option String) := Id.run do
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless (regularInitAttr.ext.getModuleEntries env i).isEmpty do
      out := out.push (env.header.moduleNames[i], env.getModulePackageByIdx? i)
  return out

/-- The modules that the audit sends to the kernel again (`kernelReplayProblem?`): the modules of
the Lake packages of the figures and of their linked theorems, without the trusted libraries'
(Lean's own and PILean's library). -/
def authorModules (env : Environment) : Array Name := Id.run do
  let mut pkgs : Array String := #[]
  for r in registeredFigures env do
    if let some p := modulePackage? env r.module then
      unless pkgs.contains p do pkgs := pkgs.push p
  for l in figureTheoremExt.getState env ++ weakTheoremExt.getState env do
    if let some p := modulePackage? env (declModule env l.thm) then
      unless pkgs.contains p do pkgs := pkgs.push p
  return env.header.moduleNames.filter fun m =>
    !(toolchainRoots.contains m.getRoot || libraryRoots.contains m.getRoot) &&
      (modulePackage? env m).any pkgs.contains

/-- The reason that the kernel refuses a declaration of the modules `mods` of `env`, if it does.
The other modules that `mods` import are imported again without them, and every declaration of
`mods` is sent to the kernel on that environment, in the order of its dependencies
(`Lean.Kernel.Environment.replay`). This finds a declaration that the build added without the
kernel's check, for example under the option `debug.skipKernelTC`. -/
def kernelReplayProblem? (env : Environment) (mods : Array Name) : IO (Option String) := do
  if mods.isEmpty then return none
  let mut base : Array Import := #[]
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless mods.contains m do continue
    let some d := env.header.moduleData[i]? | continue
    for imp in d.imports do
      unless mods.contains imp.module || base.any (·.module == imp.module) do
        base := base.push { module := imp.module }
    for c in d.constants do consts := consts.insert c.name c
  let baseEnv ← importModules base {} (loadExts := false)
  try
    discard <| baseEnv.toKernelEnv.replay consts
    return none
  catch e => return some (toString e)

/-- The `main` of `pilean-audit`. It imports the modules named on the command line (or every module
of the folder given with `--lib`), classifies every figure again (`auditFigures`), and compares
each figure of the manifest given with `--manifest` and the source record of each of its files.
It prints `ok: DECL [standing]` for a figure that agrees, and a line for each difference. The exit
code is 0 when nothing differs, 1 when something differs or a figure cannot be classified, and 2
on a wrong command line or when the modules cannot be imported. Without `--manifest`, it prints the
standings.

Before it compares, it sends every declaration of the build's own packages (`authorModules`) to the
kernel again (`kernelReplayProblem?`), and reports a declaration that the kernel refuses.

Importing modules with their environment extensions runs their initializers (`initialize`). The
tool first imports the modules without running anything (`initModules`). It refuses to go on when a
module of the package of a module named on the command line has initializers, other than PILean's
library, which is part of this program, and it names the other packages whose initializers the
import runs. -/
unsafe def auditMain (args : List String) : IO UInt32 := do
  let rec parse : List String → Option String → Option String → Array Name →
      Option (Option String × Option String × Array Name)
    | [], m, l, ms => some (m, l, ms)
    | "--manifest" :: f :: rest, _, l, ms => parse rest (some f) l ms
    | "--lib" :: d :: rest, m, _, ms => parse rest m (some d) ms
    | a :: rest, m, l, ms => if a.startsWith "--" then none else parse rest m l (ms.push a.toName)
  let some (manifest?, lib?, mods) := parse args none none #[] | do
    IO.eprintln "usage: pilean-audit [--manifest FILE] MODULE... | --lib DIR"
    return 2
  let mods ← match lib? with
    | some d => pure (mods ++ (← oleanModulesBelow d))
    | none => pure mods
  if mods.isEmpty then
    IO.eprintln "pilean-audit: no module to import"
    return 2
  initSearchPath (← findSysroot)
  -- first without running anything, to find the modules whose initializers an import would run
  let env0 ← try importModules (mods.map ({ module := · })) {} (loadExts := false)
    catch e =>
      IO.eprintln s!"pilean-audit: the modules cannot be imported: {e}"
      return 2
  let inits := initModules env0
  let own := mods.filterMap (modulePackage? env0 ·)
  -- PILean's own library is part of this program, so its initializers run here anyway
  let inits := inits.filter fun (m, _) => !libraryRoots.contains m.getRoot
  if let some (m, p) := inits.find? fun (_, p) => p.any own.contains then
    IO.eprintln s!"pilean-audit: the module {m} of the build's own package {p.getD ""} has \
      initializers (`initialize`), which an import runs: the audit refuses to run them"
    return 2
  let others := (inits.filterMap (·.2)).toList.eraseDups
  unless others.isEmpty do
    IO.println s!"note: the import runs the initializers of modules of the packages {others}"
  enableInitializersExecution
  let env ← try importModules (mods.map ({ module := · })) {} (loadExts := true)
    catch e =>
      IO.eprintln s!"pilean-audit: the modules cannot be imported: {e}"
      return 2
  let ctx : Core.Context := {
    fileName := "<pilean-audit>", fileMap := default,
    options := maxHeartbeats.set {} 0, maxHeartbeats := 0 }
  let (figs, _) ← (auditFigures.run' {} {}).toIO ctx { env }
  let mut bad := false
  let authors := authorModules env
  match ← kernelReplayProblem? env authors with
  | some why =>
    IO.println s!"the kernel refuses a declaration of the build's own modules: {escapeControl why}"
    bad := true
  | none =>
    IO.println s!"kernel: the {authors.size} modules of the build's own packages check again"
  let mut found : Std.HashMap String AuditedFigure := {}
  for f in figs do
    match f with
    | .ok a => found := found.insert (a.module ++ "\n" ++ a.decl) a
    | .error e =>
      IO.println s!"cannot classify: {escapeControl e}"
      bad := true
  let some mf := manifest? | do
    for (_, a) in found.toArray.qsort (fun x y => x.1 < y.1) do
      IO.println s!"{a.decl}: {a.standing} {repr a.theorems} trusted {repr a.trusted}"
      for w in a.refusals do IO.println s!"  the build refuses the link of {escapeControl w}"
    return if bad then 1 else 0
  let bytes ← IO.FS.readBinFile mf
  let entries ← match Manifest.parse bytes with
    | .ok es => pure es
    | .error e =>
      IO.eprintln s!"pilean-audit: the manifest is invalid: {escapeControl e}"
      return 1
  let root := (System.FilePath.mk mf).parent.getD "."
  let mut seen : Std.HashSet String := {}
  for m in entries do
    let key := m.module ++ "\n" ++ m.decl
    let some a := found[key]? | do
      IO.println s!"not registered in the build: {escapeControl m.decl} ({escapeControl m.path})"
      bad := true
    let mut lines := auditDifferences a s!"manifest {m.path}" m.standing m.theorems m.trusted
      m.refused m.checker
    match ← locateInside root m.path with
    | .ok (some p) =>
      match Source.read? (← IO.FS.readBinFile p) with
      | .ok s =>
        lines := lines ++
          auditDifferences a s!"record {m.path}" s.standing s.theorems s.trusted s.refused s.checker
      | .error e => lines := lines.push s!"record {m.path}: {e}"
    | _ => lines := lines.push s!"record {m.path}: the file is missing"
    for l in lines do IO.println (escapeControl l)
    unless lines.isEmpty do
      bad := true
      unless seen.contains key do
        for w in a.refusals do IO.println s!"  the build refuses the link of {escapeControl w}"
    unless seen.contains key do
      seen := seen.insert key
      if lines.isEmpty then IO.println s!"ok: {escapeControl a.decl} [{a.standing}]"
  return if bad then 1 else 0

end PILean.Trust
