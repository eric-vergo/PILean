/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILean.Trust.Fingerprint
import PILean.Trust.Opacity
import PILean.Trust.Decode

/-!
# The `@[figure]` attribute and `figures%`

`@[figure]` on a definition whose type has a `ToOutputs` instance records facts in an environment
extension. These are the declaration's module, name, repository-relative file, line and column, and
the SHA-256 of its source text. The source text is taken from the file that is elaborated.
`figures%` is a term that becomes an `Array FigureEntry` in the module where it is used. The array
holds every registered declaration of the environment (imported modules included), sorted by module
and then declaration name.

`@[figure illustration]` registers the declaration the same way and marks it openly as an
illustration: a figure to which no theorem is linked.

`@[figure]` refuses a declaration whose picture would not be drawn from the value that the kernel
checked (`figureCodeProblem?`). Such a declaration is unsafe, partial, opaque, `@[implemented_by]`
or `@[extern]`, or its value uses such a constant of its own Lake package. It also refuses a
`noncomputable` declaration. The constructor index that Lean makes for a type is accepted
(`isLeanCtorIdx`).

PILean trusts the code of Lean's own libraries and of its own library `PILean`, decided by the Lake
package recorded in each module's `.olean` file, and the roots that a link names in a clause
`trusting` (`trustedModules`, `namedTrustProblem?`). A link walks every other constant that the
figure's value reaches, asks the equation of the figure to pin it, and asks the instance that
draws the figure to be trusted (`pictureProblem?`, `figurePinProblem?`, `rendererProblem?`).

A theorem is linked to a figure with one of two commands. The check classifies each linked theorem
(`linkClass`), and the class gives the figure its standing (`Standing`). The author does not choose
it:

* `linked`: the theorem is an unconditional equation of the figure (`unconditionalProblem?`). It is
  proved from the standard axioms and its statement names the figure (`figureTheoremProblem?`). The
  statement has no hypothesis in front of it. Each variable in front of it ranges over a type with
  an element. It states `fig = t`, and `t` is not built from the figure. It also states the value
  of each definition outside the trusted libraries that `t` uses (`figurePinProblem?`).
* `partial`: the theorem is proved, names the figure and passes the checks of the binders, also
  after the head of its statement is reduced (`leadingBinderProblem?`). One part of it names the
  figure and has no hypothesis in it (`conditionProblem?`). It is not an unconditional equation of
  the figure.
* `conditional`: the theorem is proved and names the figure, but a hypothesis, or a variable over a
  type that the check cannot show to have an element, is in front of its statement or in each part
  of it that names the figure.

No link command links a theorem to a figure whose picture can differ from its value
(`pictureProblem?`): no label would be true of the picture.

* `figure_links fig thm` fails unless the theorem is `linked`. `figure_proves` is another name for
  the same command.
* `figure_links_weak fig thm` links any theorem that the check classifies. Its refusal messages and
  those of `figure_links` name the class. `figure_links_under_hypotheses` is another name for the
  same command.
* Each command takes a clause `trusting A, B`, the roots of further libraries to trust.

`figures%` classifies every link again where it is elaborated, and gives each figure the first
standing of the order `linked`, `partial`, `conditional` that one of its theorems has. Without a
link that passes, the figure is an illustration, marked or not, and `refused` when theorems are
linked to it. The instance that draws a linked figure there must be the one its links were checked
with (`figureStandingTrust`). For a picture of the standing `linked` or `linked-floating`, the value
that its compiled code gives there must be the picture rebuilt from the kernel's term of its value
(`compiledPictureProblem?`, `PILean.Trust.Decode`), as the audit rebuilds it.

`#assert_standard_axioms A` checks the axioms of every declaration of the modules whose names start
with `A`. It walks the modules, not a list of names. `#assert_modules_imported A` checks that every
file below the folder `A` is among the modules that such a check sees. A package that builds on
PILean can run both on its own modules.

This module, the modules of the checks that it imports (`PILean.Trust.Opacity`,
`PILean.Trust.Decode`) and the audit's modules import `Lean`. The library proper does not import it.
-/

open Lean Elab Term Meta

namespace PILean.Trust

/-- What the attribute records about one declaration. -/
structure FigureRecord where
  /-- The declaration's name. -/
  decl : Name
  /-- The module it is declared in. -/
  module : Name
  /-- The file of the module, relative to the repository (`A/B.lean` for `A.B`). -/
  file : String
  /-- The line (from 1) and the column where the declaration starts. -/
  line : Nat
  /-- The column. -/
  column : Nat
  /-- The SHA-256 of the declaration's source text, in hexadecimal. -/
  sourceHash : String
  /-- True if the declaration is marked as an illustration (`@[figure illustration]`). -/
  illustration : Bool := false
deriving Inhabited

/-- The file of a module, relative to the repository root: its name with `/` for `.`, and
`.lean`. -/
def moduleFile (m : Name) : String :=
  "/".intercalate (m.components.map Name.toString) ++ ".lean"

/-- The modules whose source texts make up the checker: this module (which classifies the linked
theorems), `PILean.Trust.Figure` (the standings and their words), `PILean.Trust.Fingerprint`
(which writes them into a source record) and the Verso adapters' `site_figures%`
(`PILeanVersoManual.Table`, in the folder `verso/manual` of PILean's repository). Each is paired
with its text as it was when PILean's library was compiled (`include_str`). -/
def checkerSources : Array (String × String) :=
  #[("PILean/Trust/Attr.lean", include_str "Attr.lean"),
    ("PILean/Trust/Figure.lean", include_str "Figure.lean"),
    ("PILean/Trust/Fingerprint.lean", include_str "Fingerprint.lean"),
    ("verso/manual/PILeanVersoManual/Table.lean",
      include_str "../../verso/manual/PILeanVersoManual/Table.lean")]

/-- The identity of the checker: the lowercase hexadecimal SHA-256 of the header `PILean checker 1`
and a line feed, then for each module of `checkerSources`, in order, its path and a line feed, the
length of its text in bytes and a line feed, and the text. It is a constant of the compiled library:
a changed copy of the checker has another identity. Each source record and manifest of a figure
with a standing names it. -/
def checkerId : String :=
  Sha256.hex (Sha256.hashString (checkerSources.foldl (init := "PILean checker 1\n")
    fun acc (path, text) => acc ++ path ++ "\n" ++ toString text.utf8ByteSize ++ "\n" ++ text))

/-- The number of the layout of the entries that PILean's environment extensions keep in an
`.olean` file: the fields of `FigureRecord` and `LinkRecord`. It is part of each extension's name
(`layoutName`), so a PILean of another layout does not read these entries as its own: it finds no
entry under its names. A change to the fields of one of these structures raises this number. -/
def recordLayout : Nat := 2

/-- The name of the extension `base` for the layout `recordLayout`. -/
def layoutName (base : Name) : Name := base.str s!"layout{recordLayout}"

/-- The extensions whose entries have a layout (`recordLayout`), by the names of their
declarations: the registered figures and the links of the two commands. -/
def layoutExtensions : Array Name :=
  #[`PILean.Trust.figureExt, `PILean.Trust.figureTheoremExt, `PILean.Trust.weakTheoremExt]

/-- One of the extension names `exts`, as an `.olean` file lists them with its entries, that is an
extension of `layoutExtensions` in another layout than `recordLayout`, if there is one: the name
without a layout, as PILean wrote it before the layouts had numbers, or with another number. -/
def otherLayout? (exts : Array Name) : Option Name :=
  exts.find? fun e =>
    layoutExtensions.any fun b => e == b || (e.getPrefix == b && e != layoutName b)

/-- The registered declarations: the entries of this module and of every import. -/
initialize figureExt : SimplePersistentEnvExtension FigureRecord (Array FigureRecord) ←
  registerSimplePersistentEnvExtension {
    name := layoutName `PILean.Trust.figureExt
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- The records of every registered declaration in the environment. -/
def registeredFigures (env : Environment) : Array FigureRecord :=
  figureExt.getState env

/-- The declarations that the attribute was applied to whose source positions are not yet known.
Lean records a declaration's range after the attributes are applied. Thus `figureCommand` completes
the records when the command is done. -/
initialize pendingExt : EnvExtension (Array (Name × Bool)) ← registerEnvExtension (pure #[])

/-- Records `decl`, whose range is known. It records the module, the file, the start of the
declaration's range, and the hash of its source text. It also records whether it is marked as an
illustration (`illustration`). -/
def recordFigure (decl : Name) (illustration : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let fm ← getFileMap
  match ← findDeclarationRanges? decl with
  | none => logError m!"@[figure]: no source position is known for {decl}"
  | some ranges =>
    let r := ranges.range
    let src := String.Pos.Raw.extract fm.source (fm.ofPosition r.pos) (fm.ofPosition r.endPos)
    modifyEnv fun env => figureExt.addEntry env
      { decl, module := env.mainModule, file := moduleFile env.mainModule,
        line := r.pos.line, column := r.pos.column,
        sourceHash := Sha256.hex (Sha256.hashString src), illustration }

/-- Records the queued declarations (after the command that declared them). -/
def completeFigures : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let pending := pendingExt.getState env
  if pending.isEmpty then return
  setEnv (pendingExt.setState env #[])
  for (decl, illustration) in pending do
    if (← getEnv).contains decl then recordFigure decl illustration

/-- True if the attribute's syntax marks the figure as an illustration: `figure` alone is not
marked, `figure illustration` is, and any other argument is an error. -/
def illustrationArg (stx : Syntax) : AttrM Bool := do
  match stx[1].getOptional? with
  | none => return false
  | some a =>
    if a.isIdent && a.getId == `illustration then return true
    throwErrorAt a "@[figure] takes no argument other than `illustration`"

/-! ### The trust boundary -/

/-- The module of the declaration `n` in the environment: the current module for a declaration
of the file being elaborated. -/
def declModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- The Lake package of the module `m`, as Lean records it in the module's `.olean` file: the name
of the package that built it. It is none for a module of Lean's own libraries, which Lake does not
build, and for a module that is not in the environment. For the current module, it is the package
that Lake gave Lean, if any. -/
def modulePackage? (env : Environment) (m : Name) : Option String :=
  match env.getModuleIdx? m with
  | some i => env.getModulePackageByIdx? i
  | none => if m == env.mainModule then env.getModulePackage? else none

/-- The roots of the modules of Lean's own libraries, which come with the toolchain. -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

/-- The roots of the modules of PILean's library: the drawing library that PILean ships, without
its tests (`PILeanTest`, `PILeanTestAux`) and its other packages. -/
def libraryRoots : List Name := [`PILean]

/-- The Lake package of PILean's library: the package of the module that declares this check. -/
def pileanPackage? (env : Environment) : Option String :=
  modulePackage? env (declModule env ``FigureRecord)

/-- The roots of the modules of LeAnTeX, PILean's typesetter (`PILean.Text.TeX`), which PILean's
library imports and a check trusts without a clause (`builtinLibraries`). -/
def leantexLibraryRoots : List Name := [`LeAnTeX, `LeAnTeXFonts]

/-- A library whose code a check trusts without a clause, besides Lean's own libraries: its name,
the roots of its modules, the Lake package that must have built them (`none` for PILean's own
package, `pileanPackage?`), the module whose folder of `.olean` files must hold all of them, and its
revision as the build recorded it, when it has one. -/
structure TrustedLibrary where
  /-- The name, as the texts say it. -/
  name : String
  /-- The roots of its modules. -/
  roots : List Name
  /-- The Lake package that built its modules; `none` for the package of this check. -/
  package : Option String
  /-- The module whose folder holds its modules. -/
  anchor : Name
  /-- The revision, as the build recorded it. -/
  revision : Option String := none
  deriving Inhabited, Repr

/-- The libraries that a check trusts without a clause: PILean's library, from the package and the
folder of this check's module, and LeAnTeX at the revision of the build's record
(`PILean.Trust.leantexBuild`), from the package `leantex` and the folder of its module `LeAnTeX`.
`trustedModules` holds each to these origins. -/
def builtinLibraries : Array TrustedLibrary :=
  #[{ name := "PILean", roots := libraryRoots, package := none, anchor := `PILean.Trust.Attr },
    { name := "LeAnTeX", roots := leantexLibraryRoots, package := some "leantex",
      anchor := `LeAnTeX, revision := some leantexBuild.revision }]

/-! ### The files that the modules were loaded from -/

/-- What `moduleLibDir?` found for each module, by name. -/
initialize libDirCache : IO.Ref (Std.HashMap Name (Option String)) ← IO.mkRef {}

/-- The folder of the `.olean` file of the module `m`: the file that `findOLean` finds for it on
the search path of this process, as Lean finds it when it imports the module by name, with
every symbolic link resolved (`IO.FS.realPath`), and without the part `A/B/C.olean` that the
module's name gives. It is none when no such file exists or the path cannot be resolved. -/
def moduleLibDir? (m : Name) : IO (Option String) := do
  if let some d := (← libDirCache.get)[m]? then return d
  let d ← try
      let p ← findOLean m
      if !(← p.pathExists) then pure none
      else
        let real ← IO.FS.realPath p
        let dir := m.components.foldl (init := some real) fun p _ => p.bind (·.parent)
        pure (dir.map (·.toString))
    catch _ => pure none
  libDirCache.modify (·.insert m d)
  return d

/-- What `toolchainLibDir` found, once per process. -/
initialize toolchainLibCache : IO.Ref (Option String) ← IO.mkRef none

/-- The library folder of the toolchain that runs, with every symbolic link resolved: the folder of
the running `lean` (`getBuildDir`) when it holds `Init.olean`, as in an elaboration, and otherwise
the toolchain that `findSysroot` finds, as in a program such as `pilean-audit`. -/
def toolchainLibDir : IO String := do
  if let some d := ← toolchainLibCache.get then return d
  let own ← getLibDir (← getBuildDir)
  let dir ← if ← (own / "Init.olean").pathExists then pure own
    else getLibDir (← findSysroot)
  let d := (← IO.FS.realPath dir).toString
  toolchainLibCache.set (some d)
  return d

/-- What `workspacePackageDirs` read, once per process. -/
initialize workspaceCache : IO.Ref (Option (Array (String × String × Option String))) ←
  IO.mkRef none

/-- The package names as Lake writes them in a manifest (`«a-b»` for `a-b`) and as Lean records
them in an `.olean` file can differ in the guillemets. This is the name without them. -/
def plainPackageName (p : String) : String :=
  if p.startsWith "«" && p.endsWith "»" then ((p.drop 1).dropEnd 1).toString else p

/-- The folder of a package that Lake clones, as Lake makes it: the folder of the package's name
without guillemets (`plainPackageName`) in the folder of packages `pkgsDir`, and inside it the
folder `subDir` when the manifest records one (`require … from git … / "sub/dir"`). -/
def clonedPackageDir (pkgsDir : System.FilePath) (name : String) (subDir : Option String) :
    System.FilePath :=
  let clone := pkgsDir / plainPackageName name
  match subDir with
  | some s => if s.isEmpty then clone else clone / s
  | none => clone

/-- The Lake packages of the workspace in the folder `cwd`, as its `lake-manifest.json`
records them, each with its folder (resolved, as text) and, for a package that Lake clones, its
source as `URL at REV`. The root package's folder is `cwd`, and the folder of a
package that Lake clones is `clonedPackageDir`. The file is read as data; nothing is run. Empty when
there is no such file or it cannot be read. -/
def workspacePackagesIn (cwd : System.FilePath) : IO (Array (String × String × Option String)) := do
  try
      let text ← IO.FS.readFile (cwd / "lake-manifest.json")
      let .ok j := Json.parse text | pure #[]
      let pkgsDir := (j.getObjValAs? String "packagesDir").toOption.getD ".lake/packages"
      let mut out : Array (String × String × Option String) := #[]
      if let .ok root := j.getObjValAs? String "name" then
        out := out.push (root, (← IO.FS.realPath cwd).toString, none)
      let .ok pkgs := j.getObjValAs? (Array Json) "packages" | pure out
      for p in pkgs do
        let .ok name := p.getObjValAs? String "name" | continue
        let dir : System.FilePath := match p.getObjValAs? String "dir" with
          | .ok d => if (d : System.FilePath).isAbsolute then d else cwd / d
          | .error _ =>
            clonedPackageDir (cwd / pkgsDir) name (p.getObjValAs? String "subDir").toOption
        let src := match p.getObjValAs? String "url", p.getObjValAs? String "rev" with
          | .ok u, .ok r => some s!"{u} at {r}"
          | _, _ => none
        let real ← try pure (← IO.FS.realPath dir).toString catch _ => pure dir.toString
        out := out.push (name, real, src)
      pure out
    catch _ => pure #[]

/-- The Lake packages of the workspace in the current directory (`workspacePackagesIn`), read once
per process. -/
def workspacePackages : IO (Array (String × String × Option String)) := do
  if let some ps := ← workspaceCache.get then return ps
  let ps ← workspacePackagesIn (← IO.currentDir)
  workspaceCache.set (some ps)
  return ps

/-- True if the module `m` is a module of Lean's own libraries. Its root is one of
`toolchainRoots`, it is an imported module, no Lake package built it (`modulePackage?`), and the
`.olean` file that the search path gives for it is in the library folder of the toolchain that runs
(`moduleLibDir?`, `toolchainLibDir`). A package that names one of its modules `Lean.Evil` or
`Std.Evil` fails the package or folder conditions, and so does an `.olean` file of the name of a
toolchain module put in a folder that comes first on the search path. -/
def isToolchainModule (env : Environment) (m : Name) : IO Bool := do
  unless toolchainRoots.contains m.getRoot do return false
  if (env.getModuleIdx? m).isNone || (modulePackage? env m).isSome then return false
  return (← moduleLibDir? m) == some (← toolchainLibDir)

/-- The folders of `.olean` files that the modules of the environment were loaded from
(`moduleLibDir?`), each with the distinct Lake packages that its modules record. -/
def libDirPackages (env : Environment) : IO (Std.HashMap String (Array (Option String))) := do
  let mut out : Std.HashMap String (Array (Option String)) := {}
  for m in env.header.moduleNames do
    let some d ← moduleLibDir? m | continue
    let p := modulePackage? env m
    let ps := out.getD d #[]
    unless ps.contains p do out := out.insert d (ps.push p)
  return out

/-- The reason that the file of the module `m` and the Lake package recorded in it do not agree,
if there is one (`dirs` is `libDirPackages`). The folder of the file of `m`
(`moduleLibDir?`) must hold modules of one package only (or of none). When the workspace's
manifest names the package (`workspacePackages`), the folder must be inside that package's
folder. -/
def originProblem? (env : Environment) (dirs : Std.HashMap String (Array (Option String)))
    (m : Name) : IO (Option String) := do
  let some dir ← moduleLibDir? m | return some s!"no .olean file of {m} is on the search path"
  if (dirs.getD dir #[]).size != 1 then
    return some s!"the module {m} was loaded from the folder {dir}, which also holds modules that \
      record another Lake package"
  if let some p := modulePackage? env m then
    if let some (_, pdir, _) := (← workspacePackages).find? (plainPackageName ·.1 ==
        plainPackageName p) then
      unless dir.startsWith (pdir ++ "/") do
        return some s!"the module {m} records the Lake package {p}, but it was loaded from {dir}, \
          outside that package's folder {pdir}"
  return none

/-- What a check of a figure trusts besides Lean's own libraries and PILean's library. -/
structure TrustScope where
  /-- The module roots that the link names in its clause `trusting`. -/
  named : Array Name := #[]
  /-- The class whose instance draws the figure: `ToOutputs`, or a site's `SiteOutputs`. The
  modules of the class's own Lake package that have the root of the class's module are trusted
  too. They are the renderer that runs the check. -/
  renderer : Name := ``ToOutputs
  deriving Inhabited

/-- The reason that the roots that `scope` names cannot be trusted for the figure `fig`, if there
is one. Each named root must satisfy these conditions:

* It is not a root of Lean's own libraries or of PILean's library, which are trusted already.
* At least one module of the environment has it.
* All its modules come from one Lake package (`modulePackage?`), and were loaded from one folder
  of `.olean` files (`moduleLibDir?`). The file of each agrees with its package
  (`originProblem?`).
* That folder is not the toolchain's, PILean's or the figure's.
* That package is not the package of the figure's module or of the current module. The author's
  own code is checked, not trusted.
* Every module of that package in the environment has a named root.

A package that names a module `Mathlib.Evil` puts that module in its own package, so the root
`Mathlib` would come from two packages. -/
def namedTrustProblem? (env : Environment) (scope : TrustScope) (fig : Name) :
    IO (Option MessageData) := do
  let own := [modulePackage? env (declModule env fig), env.getModulePackage?]
  let dirs ← libDirPackages env
  let others := [some (← toolchainLibDir), ← moduleLibDir? (declModule env ``FigureRecord),
    ← moduleLibDir? (declModule env fig)]
  for r in scope.named do
    if toolchainRoots.contains r || builtinLibraries.any (·.roots.contains r) then
      return some m!"{r} is a root of Lean's own libraries, of PILean's library or of LeAnTeX, \
        which PILean trusts without a clause"
    let mods := env.header.moduleNames.filter (·.getRoot == r)
    let some first := mods[0]? | return some m!"no module of the root {r} is imported"
    let some p := modulePackage? env first |
      return some m!"the module {first} of {r} comes from no Lake package"
    if let some m := mods.find? (modulePackage? env · != some p) then
      return some m!"the modules of {r} come from more than one Lake package: {first} from {p}, \
        {m} from another"
    if own.contains (some p) then
      return some m!"{r} is of the Lake package {p}, which holds the figure or this module. PILean \
        checks the author's own code; it does not trust it"
    if let some m := env.header.moduleNames.find? fun m =>
        modulePackage? env m == some p && !scope.named.contains m.getRoot then
      return some m!"the Lake package {p} of {r} also holds the module {m}, whose root the clause \
        does not name"
    let dir ← moduleLibDir? first
    if dir.isNone || others.contains dir then
      return some m!"the module {first} of {r} was not loaded from a folder of its own package"
    for m in mods do
      if (← moduleLibDir? m) != dir then
        return some m!"the modules of {r} were loaded from more than one folder: {first} and {m}"
      if let some why ← originProblem? env dirs m then return some m!"{why}"
  return none

/-- The modules whose code a check of the figure `fig` trusts. The file of each, on the search path,
must agree with its Lake package (`originProblem?`), and:

* the modules of Lean's own libraries (`isToolchainModule`: no package, loaded from the toolchain's
  library folder)
* the modules of PILean's library: the roots `libraryRoots`, of PILean's own Lake package, loaded
  from the folder that the module of this check was loaded from
* the modules of LeAnTeX: the roots `leantexLibraryRoots`, of the Lake package `leantex`, loaded
  from the folder of the module `LeAnTeX`, which is neither the toolchain's, PILean's nor the
  figure's (`builtinLibraries`)
* the modules of the renderer's package (`TrustScope.renderer`) with the root of the renderer's
  module, loaded from the folder of that module
* the modules of the roots that `scope` names.

The module of the figure and the current module are never trusted. The caller first checks the
named roots (`namedTrustProblem?`). -/
def trustedModules (scope : TrustScope) (fig : Name) : CoreM (Std.HashSet Name) := do
  let env ← getEnv
  let pilean := pileanPackage? env
  let pileanDir ← moduleLibDir? (declModule env ``FigureRecord)
  let rmod := declModule env scope.renderer
  let rpkg := modulePackage? env rmod
  let rDir ← moduleLibDir? rmod
  let figMod := declModule env fig
  let dirs ← libDirPackages env
  -- LeAnTeX: the package `leantex`, from the folder of its module `LeAnTeX`, which is not a
  -- folder of the toolchain, of PILean or of the figure
  let texPkg := modulePackage? env `LeAnTeX
  let texDir ← moduleLibDir? `LeAnTeX
  let texOk := (env.getModuleIdx? `LeAnTeX).isSome &&
    texPkg.map plainPackageName == some "leantex" && texDir.isSome && texDir != pileanDir &&
    texDir != some (← toolchainLibDir) && texDir != (← moduleLibDir? figMod)
  let mut out : Std.HashSet Name := {}
  for m in env.header.moduleNames do
    if m == figMod then continue
    let pkg := modulePackage? env m
    let dir ← moduleLibDir? m
    let ok ← if toolchainRoots.contains m.getRoot then isToolchainModule env m
      else pure ((pkg.isSome && pkg == pilean && libraryRoots.contains m.getRoot &&
          dir.isSome && dir == pileanDir) ||
        (texOk && leantexLibraryRoots.contains m.getRoot && pkg == texPkg && dir == texDir) ||
        (rpkg.isSome && pkg == rpkg && m.getRoot == rmod.getRoot && dir.isSome && dir == rDir) ||
        scope.named.contains m.getRoot)
    if ok && (← originProblem? env dirs m).isNone then out := out.insert m
  return out

/-- True if the constant `c` is declared in one of the modules `trusted`. -/
def isTrustedConst (env : Environment) (trusted : Std.HashSet Name) (c : Name) : Bool :=
  trusted.contains (declModule env c)

/-! ### The value that the kernel checked and the code that runs -/

/-- True if `c` is a `partial def`: an opaque constant whose compiled code is a separate unsafe
definition. -/
def isPartialDef (env : Environment) (c : Name) : Bool :=
  env.find? c matches some (.opaqueInfo _) && env.contains (Compiler.mkUnsafeRecName c)

/-- What a `deriving` clause makes a `partial def` for, said after the refusal of such a
definition when it looks derived: its name has macro scopes, is private, or is a field of an
instance. -/
def derivedPartialHint (env : Environment) (c : Name) : MessageData :=
  if c.hasMacroScopes || isPrivateName c || (c.getPrefix != .anonymous && isInstanceCore env
      c.getPrefix) then
    m!". A `deriving` clause makes such a definition for BEq, Repr, Hashable or Ord on a recursive \
      or mutual type: write that instance by structural recursion, or keep it out of the figure's \
      value"
  else m!""

/-- The reason that the code which runs for the constant `c` can differ from the value that the
kernel checked, if there is one:

* `c` is unsafe, so the kernel did not check it
* `c` is a `partial def`, so a separate unsafe definition runs
* `c` has `@[implemented_by]`, so another definition runs
* `c` has `@[extern]`, so code outside Lean runs
* `c` is opaque, so the kernel cannot unfold it.

The constructor index of an inductive type has `@[implemented_by]`, which `ctorIdxProblem?` accepts
when Lean made it. -/
def implementationProblem? (env : Environment) (c : Name) : Option MessageData :=
  match env.find? c with
  | none => some m!"{c} is not declared"
  | some info =>
    if info.isUnsafe then some m!"{c} is unsafe, so the kernel did not check it"
    else if isPartialDef env c then
      some m!"{c} is a partial def, so a separate unsafe definition runs in its place\
        {derivedPartialHint env c}"
    else if let some i := Compiler.getImplementedBy? env c then
      some m!"{c} is implemented by {i}, so another definition runs in its place"
    else if isExtern env c then some m!"{c} is @[extern], so code outside Lean runs in its place"
    else if info matches .opaqueInfo _ then some m!"{c} is opaque, so the kernel cannot unfold it"
    else none

/-- The type and value of the constructor index `I.ctorIdx` of the inductive type `info`, as Lean
builds them (`Lean.mkCtorIdx`): `I.casesOn x` with the index of each constructor as its case. -/
def ctorIdxDecl (info : InductiveVal) : MetaM (Expr × Expr) := do
  let us := info.levelParams.map mkLevelParam
  forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ => do
    let params := xs.extract 0 info.numParams
    let indices := xs.extract info.numParams xs.size
    let indType := mkAppN (mkConst info.name us) xs
    let declType ← mkForallFVars xs (← mkArrow indType (mkConst ``Nat))
    let value ← withLocalDeclD `x indType fun x => do
      let motive ← mkLambdaFVars (indices.push x) (mkConst ``Nat)
      let mut value := mkAppN (mkConst (mkCasesOnName info.name) (Level.one :: us)) params
      value := mkAppN (mkApp value motive) indices
      value := mkApp value x
      for c in info.ctors do
        let cInfo ← getConstInfoCtor c
        let cType ← instantiateForall cInfo.type params
        value := mkApp value (← forallBoundedTelescope cType cInfo.numFields fun ys _ =>
          mkLambdaFVars ys (mkRawNatLit cInfo.cidx))
      mkLambdaFVars (xs.push x) value
    return (declType, value)

/-- True if the constant `c` with `@[implemented_by]` is the constructor index of an inductive type
`I` as Lean makes it, so that the code which runs is the tag of the value's constructor. All of
these conditions must hold:

* `c` is `I.ctorIdx` for an inductive type `I` (`isCtorIdxCore?`), and its implementation is
  exactly `I.ctorIdx._impl`
* `I`, `c` and the implementation are declared in the same module
* `I` is safe, has at least two constructors and is not a type that the runtime represents in its
  own way (`Lean.Compiler.LCNF.isRuntimeBuiltinType`)
* the value of `c` that the kernel checked is the term that `Lean.mkCtorIdx` builds
  (`ctorIdxDecl`), rebuilt here and compared
* the implementation is unsafe, of the same type, and its value is exactly
  `fun … x => getObjTagNat x`.

A name of that form or an attribute written by hand is not enough. -/
def isLeanCtorIdx (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some ind := isCtorIdxCore? env c | return false
  let some i := Compiler.getImplementedBy? env c | return false
  unless i == Name.str c "_impl" do return false
  let m := declModule env ind.name
  unless declModule env c == m && declModule env i == m do return false
  unless !ind.isUnsafe && ind.numCtors ≥ 2 && !Compiler.LCNF.isRuntimeBuiltinType ind.name do
    return false
  let some (.defnInfo cv) := env.find? c | return false
  let some (.defnInfo iv) := env.find? i | return false
  unless cv.safety == .safe && iv.safety == .unsafe && cv.levelParams == ind.levelParams &&
      iv.levelParams == ind.levelParams && iv.type == cv.type do
    return false
  let (ty, val) ← ctorIdxDecl ind
  unless cv.type == ty && cv.value == val do return false
  let impl ← forallTelescope cv.type fun args _ => do
    let some discr := args.back? | return none
    let indType ← inferType discr
    return some (← mkLambdaFVars args
      (mkApp2 (mkConst ``getObjTagNat [← getLevel indType]) indType discr))
  return impl == some iv.value

/-- The constants through which PILean's library reaches LeAnTeX (`opaqueConstants`), each with the
implementation that PILean's library gives it. -/
def opaqueImplementations : Array (Name × Name) :=
  #[(`PILean.Text.TeX.set, `PILean.Text.TeX.setImpl),
    (`PILean.Text.TeX.pieces, `PILean.Text.TeX.piecesImpl)]

/-- True if the module `m` is a module of PILean's library as a check trusts it: of the root
`PILean`, built by PILean's own Lake package (`pileanPackage?`), and loaded from the folder of the
module of this check. -/
def isLibraryModule (env : Environment) (m : Name) : IO Bool := do
  return libraryRoots.contains m.getRoot && (env.getModuleIdx? m).isSome &&
    modulePackage? env m == pileanPackage? env && (pileanPackage? env).isSome &&
    (← moduleLibDir? m) == (← moduleLibDir? (declModule env ``FigureRecord))

/-- The reason that the constant `c`, outside PILean's library, uses one of the opaque constants of
the typesetter (`opaqueConstants`) itself, if it does. Their result is what LeAnTeX's compiled code
gives, not a value that the kernel checked; only PILean's library may call them, to set the texts
that it draws. A figure whose own code calls them is refused. -/
def typesetterUseProblem? (c : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  let some info := env.find? c | return none
  let some v := info.value? (allowOpaque := true) | return none
  let some d := v.getUsedConstants.find? opaqueConstants.contains | return none
  if ← isLibraryModule env (declModule env c) then return none
  return some m!"{c} uses {d}, through which PILean's library sets texts with LeAnTeX: its result \
    is what LeAnTeX's compiled code gives, not a value that the kernel checked. Only PILean's \
    library may use it"

/-- True if an opaque constant of the typesetter (`opaqueImplementations`) is exempt from the check
of its code (`runProblem?`), given what the environment says of it: it is declared in the module
`cModule`, implemented by `implementedBy`, its implementation in PILean's library is `impl`,
declared in the module `implModule`, and `library` says whether `PILean.Text.TeX` is a module of
PILean's library as the check trusts it (`isLibraryModule`). Each condition is needed: the module of
the constant and of its implementation, the implementation itself, and the library. -/
def opaqueExempt (cModule : Name) (implementedBy : Option Name) (impl implModule : Name)
    (library : Bool) : Bool :=
  cModule == `PILean.Text.TeX && implementedBy == some impl && implModule == `PILean.Text.TeX &&
    library

/-- The reason that the code which runs for `c` can differ from the value that the kernel checked
(`implementationProblem?`), except for a constructor index as Lean makes it (`isLeanCtorIdx`), and
except for the opaque constants through which PILean's library reaches LeAnTeX's typesetter
(`opaqueConstants`, `PILean.Trust.Opacity`). A figure's value names its text engine, and
LeAnTeX's code runs for these two constants by design: they give the boxes and the glyphs of the
texts, which no theorem can state (the kernel cannot unfold them, and
`#assert_typesetter_opaque` checks that no theorem depends on their implementations), so the data
of the figure are still the value that the kernel checked. The exemption holds only for the
constants of PILean's library itself: declared in `PILean.Text.TeX`, a module of PILean's own Lake
package loaded from the folder of this check's module (`isLibraryModule`), each implemented by its
implementation of that module (`opaqueImplementations`). A constant of another package or folder
with one of these names, or with another implementation, is refused as any other opaque constant.
That the figure's own code does not call them is `typesetterUseProblem?`. -/
def runProblem? (c : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  if let some (_, impl) := opaqueImplementations.find? (·.1 == c) then
    if opaqueExempt (declModule env c) (Compiler.getImplementedBy? env c) impl
        (declModule env impl) (← isLibraryModule env `PILean.Text.TeX) then
      return none
  let some m := implementationProblem? env c | return none
  if (Compiler.getImplementedBy? env c).isSome && (← isLeanCtorIdx c) then return none
  return some m

/-- The constant whose code runs in place of `c` in code compiled now, by a `@[csimp]` theorem, if
there is one. Its equation with `c` is proved, but its own code must be walked too. -/
def csimpReplacement? (env : Environment) (c : Name) : Option Name :=
  ((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName)

/-- The reason that the code which runs for the constants `start`, and for every constant that
their values use, directly or through other values, can differ from the values that the kernel
checked, if there is one (`runProblem?`). The walk follows a constant when `follow` holds for it. It
also follows the constant that a `@[csimp]` theorem swaps in for any constant that it meets
(`csimpReplacement?`). The code that the compiler made of a library's instance can be swapped too,
where it is inlined into the figure's code. So every constant that a `@[csimp]` theorem of the
environment swaps in for a constant that the walk does not follow is walked, when `follow` holds
for it. The value of a theorem is a proof and does not run, so it is not walked. -/
def codeProblem? (follow : Name → Bool) (start : Array Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let swapped := (Compiler.CSimp.ext.getState env).map.fold (init := #[]) fun out _ e =>
    if follow e.toDeclName && !follow e.fromDeclName then out.push e.toDeclName else out
  let mut todo := start ++ swapped
  while true do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some m ← runProblem? c then return some m
    if let some m ← typesetterUseProblem? c then return some m
    let some info := env.find? c | continue
    if info matches .thmInfo _ then continue
    let some v := info.value? (allowOpaque := true) | continue
    for d in v.getUsedConstants do
      if !seen.contains d && follow d then todo := todo.push d
      if let some r := csimpReplacement? env d then
        if !seen.contains r && follow r then todo := todo.push r
  return none

/-- True if the module `m` is of the Lake package of the figure `fig`: the package of its module
(`modulePackage?`), the current module included when Lake gave Lean that package. Without a
package, the modules with the root of the figure's module and the current module. -/
def ownPackageModule (env : Environment) (fig : Name) (m : Name) : Bool :=
  let fm := declModule env fig
  match modulePackage? env fm with
  | some p => modulePackage? env m == some p
  | none => m == fm || m == env.mainModule ||
    (m.getRoot == fm.getRoot && (modulePackage? env m).isNone && !toolchainRoots.contains m.getRoot)

/-- The reason that `@[figure]` refuses the figure `fig`, if there is one: the code that runs for
it can differ from the value that the kernel checked (`codeProblem?`). The walk follows `fig` and
the constants of its own Lake package (`ownPackageModule`). A link walks every constant outside the
libraries that it trusts (`pictureProblem?`). -/
def figureCodeProblem? (fig : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  codeProblem? (fun d => ownPackageModule env fig (declModule env d)) #[fig]

/-- Checks that the declaration `decl` can be a figure: it is not private and not
`noncomputable`, its type has a `ToOutputs` instance, and its picture is drawn from the value that
the kernel checked (`figureCodeProblem?`). Then it queues the declaration, marked as an
illustration when `illustration`. -/
def queueFigure (decl : Name) (illustration : Bool := false) : AttrM Unit := do
  let env ← getEnv
  let some info := env.find? decl | throwError "unknown declaration {decl}"
  if isPrivateName decl then throwError "@[figure] needs a declaration that is not private"
  if isNoncomputable env decl then
    throwError "@[figure] needs a computable declaration, but {decl} is noncomputable: there is no \
      code that draws its picture"
  let problem? ← (do
    let cls := mkApp (mkConst ``ToOutputs) info.type
    unless (← synthInstance? cls).isSome do
      throwError "@[figure] needs a type with a ToOutputs instance, but {decl} has type \
        {info.type}"
    figureCodeProblem? decl : MetaM (Option MessageData)).run'
  if let some m := problem? then
    throwError "@[figure] needs a figure whose picture is drawn from the value that the kernel \
      checked, but {m}"
  modifyEnv fun env => pendingExt.modifyState env (·.push (decl, illustration))

/-- Registers a definition as a figure that the build renders. `@[figure illustration]` also marks
it openly as an illustration. -/
initialize registerBuiltinAttribute {
  name := `figure
  descr := "registers a definition as a figure for pilean-build (`figure illustration`: marked \
    as an illustration, a figure to which no theorem is linked)"
  applicationTime := .afterCompilation
  add := fun decl stx _ => do queueFigure decl (← illustrationArg stx) }

/-- The name of the (unregistered) option that is set while `withFigures` elaborates a command,
so that it does not wrap its own call. -/
def insideOption : Name := `pilean.figure.inside

/-- True if the syntax has an attribute `figure`. -/
def mentionsFigure (stx : Syntax) : Bool :=
  (stx.find? fun s => s.isOfKind ``Lean.Parser.Attr.simple && s[0].getId == `figure).isSome

/-- Elaborates the command as usual and then records the figures queued by it, when Lean has
stored the range of its declarations. -/
def withFigures (stx : Syntax) : Lean.Elab.Command.CommandElabM Unit := do
  if (← getOptions).getBool insideOption || !mentionsFigure stx then throwUnsupportedSyntax
  Lean.Elab.Command.withScope (fun sc => { sc with opts := sc.opts.setBool insideOption true }) <|
    Lean.Elab.Command.elabCommand stx
  completeFigures

/-- A declaration with an attribute `figure` is elaborated as usual, then its figure is recorded.
Any other declaration is passed on. -/
@[command_elab Lean.Parser.Command.declaration]
def figureDeclaration : Lean.Elab.Command.CommandElab := withFigures

/-- An `attribute [figure] decl` command, treated the same way. -/
@[command_elab Lean.Parser.Command.attribute]
def figureAttribute : Lean.Elab.Command.CommandElab := withFigures

/-! ### A theorem about a figure -/

/-- The axioms that a theorem linked to a figure can depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- One step of the reduction that the rule applies to a statement, if `e` admits one:

* a `let` or `have` is replaced by its body with the value put for the variable
* `letFun v f` (the form that `have` took in earlier versions of Lean) becomes `f v`
* an application of a `fun` to arguments is beta-reduced.

No constant is unfolded. -/
def ruleStep? (e : Expr) : Option Expr :=
  match e with
  | .letE _ _ v b _ => some (b.instantiate1 v)
  | _ =>
    if e.isAppOf ``letFun && e.getAppNumArgs ≥ 4 then
      let args := e.getAppArgs
      some (mkAppN (mkApp args[3]! args[2]!) (args.extract 4 args.size))
    else if e.isHeadBetaTarget then some e.headBeta
    else none

/-- The statement `type` as the rule reads it. Every `let` and `have` is replaced by its value, and
every beta-redex is reduced, everywhere in the term, until none is left (`ruleStep?`). A name that
occurs only in the value of a binding that the statement does not use is gone. So is a name that
occurs only as the argument of a `fun` that discards it. Nothing is unfolded, and eta-reduction is
not applied. Eta-reduction removes a binder and a variable, never a constant, so it cannot change
which constants occur. The statement of a declaration has no metavariables, so there are none to
instantiate. -/
def ruleStatement (type : Expr) : CoreM Expr :=
  Core.transform type
    (pre := fun e => return match ruleStep? e with | some e' => .visit e' | none => .continue)
    (post := fun e => return match ruleStep? e with | some e' => .visit e' | none => .done e)

/-- True if the statement of the declaration `thm` names the figure `fig`. This is so when the
constant `fig` occurs in the statement as it is elaborated. The rule first replaces the statement's
`let`s by their values and reduces its beta-redexes (`ruleStatement`). The fields of the figure are
applications of projections to `fig`. Thus a statement about `fig.panels`, `fig.edges` or
`fig.frameSeq` names it. Nothing is unfolded. A statement about a definition that the figure is
built from, or about a term equal to the figure, does not name it. -/
def statementNamesFigure (fig thm : Name) : CoreM Bool := do
  let some info := (← getEnv).find? thm | return false
  return (← ruleStatement info.type).getUsedConstants.contains fig

/-- What prevents `thm` from being linked to the figure `fig` as a theorem about it, if anything.
These conditions apply:

* `thm` must be a theorem.
* It must not depend on `sorryAx` or on any axiom other than `allowedAxioms`.
* Its statement must name the figure itself (`statementNamesFigure`). A statement about a definition
  that the figure is built from is refused, because the figure can change and leave the statement
  true.

The rule is about names. It does not judge what the statement says. A statement that names the
figure and says nothing of substance about it passes. Examples are `fig = fig`, or the figure in a
hypothesis that is never used. -/
def figureTheoremProblem? (fig thm : Name) : CoreM (Option MessageData) := do
  let env ← getEnv
  let some info := env.find? thm | return some m!"unknown declaration {thm}"
  unless info matches .thmInfo _ do
    return some m!"{thm} is not a theorem; a figure is linked only to a theorem about it"
  let axioms ← collectAxioms thm
  if axioms.contains ``sorryAx then
    return some m!"{thm} depends on `sorry`; a figure is linked only to a proved theorem"
  for a in axioms do
    unless allowedAxioms.contains a do
      return some m!"{thm} depends on the axiom {a}; a figure is linked only to theorems \
        that use propext, Classical.choice and Quot.sound at most"
  unless ← statementNamesFigure fig thm do
    return some m!"the statement of {thm} does not mention the figure {fig}. A theorem linked \
      to a figure must be a statement about the figure itself: state it of {fig} or of its \
      fields (for instance, begin with an equation that says which series, edges or frames \
      {fig} holds), not only of definitions it is built from"
  return none

/-! ### A theorem that determines its figure -/

/-- The conjuncts of a statement: `a ∧ b` split into those of `a` and of `b`, anything else
itself. A reducible definition at the head of a conjunct is unfolded first (`whnfR`), so the
conjuncts of `Id (a ∧ b)` for a reducible `Id` are those of `a ∧ b`. -/
partial def conjuncts (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  match e.and? with
  | some (a, b) => return (← conjuncts a) ++ (← conjuncts b)
  | none => return [e]

/-- The pins that a conjunct states: `c = t`, or `∀ x₁ … xₙ, c x₁ … xₙ = t`, when `reversed` is
false, and `t = c` or `∀ x₁ … xₙ, t = c x₁ … xₙ` when it is true. In the second form, the bound
variables, in order, are the only arguments of the constant `c`. Each pin is `c` and the value `t`
as a function of `x₁ … xₙ` (`fun x₁ … xₙ => t`). A pin is given only if this value mentions no free
variable, so no variable bound outside the conjunct. A reducible definition at the head of the
conjunct or of its equation is unfolded first. -/
def pinOf? (conj : Expr) (reversed : Bool) : MetaM (Option (Name × Expr)) :=
  withReducible <| forallTelescopeReducing conj fun xs body => do
    let some (_, lhs, rhs) := (← whnfR body).eq? | return none
    let (side, other) := if reversed then (rhs, lhs) else (lhs, rhs)
    let .const c _ := side.getAppFn | return none
    unless side.getAppArgs == xs do return none
    let v ← mkLambdaFVars xs other
    if v.hasFVar || v.hasMVar then return none
    return some (c, v)

/-- The pins a statement states (`pinOf?`): its leading universal quantifiers and hypotheses
opened, then each conjunct of what remains (`conjuncts`). The pins `c = t` of all conjuncts come
first, then the reversed pins `t = c`. With `once`, a conjunct that gives a pin `c = t` gives no
reversed pin: `fig = other` then pins `fig` only. A constant pinned twice keeps its first pin. This
function does not judge the leading binders. A pin under a hypothesis or under a variable of an
empty type does not hold, so each caller first checks them (`leadingBinderProblem?`). -/
def statementPins (type : Expr) (once : Bool := false) : MetaM (Array (Name × Expr)) :=
  withReducible <| forallTelescopeReducing type fun _ body => do
    let cs ← conjuncts body
    let mut out := #[]
    let mut forward : Array Nat := #[]
    for reversed in [false, true] do
      for (c, i) in cs.zipIdx do
        if reversed && once && forward.contains i then continue
        if let some p ← pinOf? c reversed then
          unless reversed do forward := forward.push i
          unless out.any (·.1 == p.1) do out := out.push p
    return out

/-- The most constants that `elementProblem?` walks in an instance. An instance that reaches more
is refused. -/
def maxInstanceConstants : Nat := 200000

/-- The reason that the instance term `inst` does not show that a type has an element, if there is
one. The check walks every constant that the term uses, directly or through the values and types
of other constants. Each constant must be safe, and no axiom other than `allowedAxioms` (so not
`sorryAx`) is among them. A constant outside Lean's own libraries (`isToolchainModule`) must not
be a `partial def` (`isPartialDef`). Lean's own libraries define some functions with
`partial def`, and the kernel checked each of them as an opaque constant. -/
def elementProblem? (inst : Expr) : CoreM (Option MessageData) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := inst.getUsedConstants
  while true do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if seen.size > maxInstanceConstants then
      return some m!"it uses more than {maxInstanceConstants} constants"
    let some info := env.find? c | return some m!"{c} is not declared"
    if info.isUnsafe then return some m!"it uses {c}, which is unsafe"
    if isPartialDef env c && !(← isToolchainModule env (declModule env c)) then
      return some m!"it uses {c}, which is a partial def"
    if let .axiomInfo _ := info then
      unless allowedAxioms.contains c do return some m!"it uses the axiom {c}"
    for d in info.type.getUsedConstants do
      unless seen.contains d do todo := todo.push d
    if let some v := info.value? (allowOpaque := true) then
      for d in v.getUsedConstants do
        unless seen.contains d do todo := todo.push d
  return none

/-- True if the kernel accepts `value` as a safe definition of type `type`, both closed over the
local variables `xs`. The declaration is checked on a copy of the environment and not kept. -/
def kernelAccepts (xs : Array Expr) (type value : Expr) : MetaM Bool := do
  let ty ← instantiateMVars (← mkForallFVars xs type)
  let val ← instantiateMVars (← mkLambdaFVars xs value)
  if ty.hasFVar || ty.hasMVar || val.hasFVar || val.hasMVar then return false
  let levelParams := (collectLevelParams (collectLevelParams {} ty) val).params.toList
  let name ← mkFreshUserName `_pilean_element
  let decl := Declaration.defnDecl
    { name, levelParams, type := ty, value := val, hints := .opaque, safety := .safe }
  let maxHeartbeats := (Core.getMaxHeartbeats (← getOptions)).toUSize
  let maxDepth := (maxRecDepth.get (← getOptions)).toUSize
  withoutModifyingEnv do
    match (← getEnv).addDeclCore maxHeartbeats maxDepth decl none with
    | .ok _ => return true
    | .error _ => return false

/-- The constants of every instance term that `noElementReason?` accepted in this process.
`pilean-audit` sends them to the kernel again with the rest of what a figure's standing rests on. -/
initialize elementInstanceConstants : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

/-- The reason that `type` is not known to have an element, if there is one. It has one by an
instance that instance synthesis finds: an instance of `Nonempty type`, or of `Inhabited type`,
which gives one. The variables `xs` are the binders in front of `type`. Two checks of the instance
term follow:

* it passes `elementProblem?`: no unsafe constant, no `partial def` outside Lean's own libraries, no
  `sorry` and no axiom other than `allowedAxioms`, directly or through the constants it uses
* the kernel accepts it as a safe definition of `Nonempty type`, closed over `xs`
  (`kernelAccepts`).

A failure or a timeout of the synthesis is a reason. The constants of an accepted instance are
added to `elementInstanceConstants`. -/
def noElementReason? (xs : Array Expr) (type : Expr) : MetaM (Option MessageData) := do
  try
    let cls ← mkAppM ``Nonempty #[type]
    let some inst ← synthInstance? cls |
      return some m!"Lean finds no instance of Nonempty or Inhabited for it"
    let inst ← instantiateMVars inst
    if inst.hasMVar then return some m!"its instance is not fully determined"
    if let some m ← elementProblem? inst then return some m!"its instance is refused: {m}"
    unless ← kernelAccepts xs cls inst do
      return some m!"the kernel does not accept its instance as a safe definition"
    elementInstanceConstants.modify fun s => inst.getUsedConstants.foldl (·.insert ·) s
    return none
  catch _ => return some m!"Lean finds no instance of Nonempty or Inhabited for it"

/-- True if `type` has an element that PILean can check (`noElementReason?`). -/
def hasElement (xs : Array Expr) (type : Expr) : MetaM Bool :=
  return (← noElementReason? xs type).isNone

/-- The negation that `e` is, if it is one: `¬ p`, or `p → False` for a proposition `p`, gives
`p`. -/
def negation? (e : Expr) : MetaM (Option Expr) := do
  if let some p := e.not? then return some p
  if let .forallE _ d b _ := e then
    if !b.hasLooseBVars && b.isConstOf ``False && (← isProp d) then return some d
  return none

/-- The statement `e` reduced at its head (`whnf`), at every transparency. Every definition at the
head is unfolded. A `let`, a beta-redex, a projection, and `ite`, `dite`, `cond`, a `match` or a
recursor on a literal or a constructor are reduced. A negation is kept: `¬ p`, and `p → False`
where the reduction gives it, is `¬ p`. A negation is a statement, not a hypothesis `p` in front of
`False`. It throws when the reduction runs out of heartbeats. -/
def headForm (e : Expr) : MetaM Expr := do
  let e ← whnfR e
  if e.isAppOfArity ``Not 1 then return e
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
  match ← negation? e with
  | some p => return mkNot p
  | none => return e

/-- What makes the leading binders of the statement `type` a condition, if anything. The leading
binders are the universal quantifiers and hypotheses in front of the statement, with reducible
definitions at the head unfolded (`whnfR`). With `unfold`, every definition at the head is
unfolded (`headForm`), so a hypothesis behind a definition counts too. They are examined from the
left, each in the context of the binders before it only:

* A binder whose type is a proposition is a hypothesis, and it is refused.
* An instance binder (`[C a]`) whose class mentions a variable before it is a hypothesis about that
  variable, and it is refused. `[Inhabited α]` for a variable type `α` assumes that `α` has an
  element.
* Any other binder is a variable. Its type must have an element (`noElementReason?`), for every
  value of the variables before it. Otherwise it is refused. An empty type such as `Empty` makes the
  statement true for no value. A type with no instance is not known to have an element.

When no binder is refused, the variables can all take a value together. Thus a conclusion that
does not mention them holds without condition. With `unfold`, it throws when `headForm` does. -/
partial def leadingBinderProblem? (type : Expr) (unfold : Bool := false) :
    MetaM (Option MessageData) :=
  go type #[]
where
  /-- The check of the binders of `type`, after the variables `xs`. -/
  go (type : Expr) (xs : Array Expr) : MetaM (Option MessageData) := do
    match ← if unfold then headForm type else whnfR type with
    | .forallE n d b bi =>
      -- The binder's type is printed here, where the variables before it are in the context.
      let ty := toString (← ppExpr d)
      let name := if n.hasMacroScopes then ty else s!"{n} : {ty}"
      if ← isProp d then
        let hyp := if bi.isInstImplicit then s!"[{name}]" else name
        return some m!"it has the hypothesis {hyp} in front of its statement"
      if bi.isInstImplicit && d.hasFVar then
        let what ← if d.isAppOfArity ``Inhabited 1 || d.isAppOfArity ``Nonempty 1 then
            pure m!"assumes that {← ppExpr d.appArg!} has an element"
          else pure m!"assumes something of a variable before it"
        return some m!"it has the instance argument [{name}], which {what}: a hypothesis in \
          front of its statement"
      if let some why ← noElementReason? xs d then
        let what := if bi.isInstImplicit then m!"instance argument [{name}]" else
          m!"variable {n.eraseMacroScopes}, which ranges over {ty},"
        return some m!"its {what} is not known to have an element: {why}. An empty type makes \
          the statement true for no value"
      withLocalDecl n bi d fun x => go (b.instantiate1 x) (xs.push x)
    | _ => return none

/-- The modules that are `m` or import it, directly or not, among the modules of the environment.
The declarations of any other module cannot mention a constant of `m`. -/
def modulesUsing (env : Environment) (m : Name) : Std.HashSet Name := Id.run do
  let mods := env.header.moduleNames.zip env.header.moduleData
  let mut out : Std.HashSet Name := ({} : Std.HashSet Name).insert m
  let mut changed := true
  while changed do
    changed := false
    for (n, d) in mods do
      if !out.contains n && d.imports.any (out.contains ·.module) then
        out := out.insert n
        changed := true
  return out

/-- The constants through which the value `v` reaches the constant `fig`, if it does: the path from
a constant of `v` to `fig`, each constant used by the type or the value of the one before it. The
walk follows every constant of the current module and of the modules that import the module of
`fig` (`modulesUsing`). No other constant can lead to `fig`. Thus the result is none exactly when
no definition, theorem or other declaration that `v` uses, directly or not, mentions `fig`. -/
def valueReaches? (fig : Name) (v : Expr) : CoreM (Option (List Name)) := do
  let env ← getEnv
  let users := modulesUsing env (declModule env fig)
  let follow := fun (c : Name) => match env.getModuleIdxFor? c with
    | none => true
    | some i => users.contains env.header.moduleNames[i.toNat]!
  let mut parent : Std.HashMap Name (Option Name) := {}
  let mut todo : Array Name := #[]
  for c in v.getUsedConstants do
    unless parent.contains c do
      parent := parent.insert c none
      todo := todo.push c
  let mut i := 0
  while h : i < todo.size do
    let c := todo[i]
    i := i + 1
    if c == fig then
      let mut path := [c]
      let mut p := parent.getD c none
      for _ in [0:todo.size] do
        let some q := p | break
        path := q :: path
        p := parent.getD q none
      return some path
    unless follow c do continue
    let some info := env.find? c | continue
    let next := info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for d in next do
      unless parent.contains d do
        parent := parent.insert d (some c)
        todo := todo.push d
  return none

/-- The instance of the class `cls` that Lean finds here for the type of the figure `fig`, with
the scoped and local instances of this place, or the reason that it finds none. -/
def rendererInstance (cls fig : Name) : MetaM (Except MessageData Expr) := do
  let some info := (← getEnv).find? fig | return .error m!"{fig} is not declared"
  let inst? ← try synthInstance? (← mkAppM cls #[info.type]) catch _ => pure none
  let some inst := inst? | return .error m!"Lean finds no instance of {cls} for it"
  let inst ← instantiateMVars inst
  if inst.hasMVar || inst.hasFVar then
    return .error m!"its instance of {cls} is not fully determined"
  return .ok inst

/-- The constants of the instance term `inst` other than inductive types, sorted by name: the
constants whose code can run when the instance draws a figure. Two places that find instances with
the same constants find the same instance. -/
def instanceConstants (env : Environment) (inst : Expr) : Array Name :=
  (inst.getUsedConstants.filter fun c => !(env.find? c matches some (.inductInfo _))).qsort
    (·.toString < ·.toString)

/-- The reason that the picture of the figure `fig` may not be drawn from its value by a trusted
library, if there is one. The picture is drawn by the instance of the class `cls` that Lean finds
here for the figure's type (`rendererInstance`): `ToOutputs` for a build, or a site's own class.
Each constant of that instance (`instanceConstants`) must be of a trusted module (`trusted`,
`trustedModules`). PILean does not check what another instance draws, so it can draw another value
than the figure's. -/
def rendererProblem? (cls fig : Name) (trusted : Std.HashSet Name) :
    MetaM (Option MessageData) := do
  match ← rendererInstance cls fig with
  | .error m => return some m
  | .ok inst =>
    let env ← getEnv
    if let some c := (instanceConstants env inst).find? (!isTrustedConst env trusted ·) then
      return some m!"it is drawn by {c}, which is not of Lean's own libraries, of PILean's \
        library or of a library that the link trusts. PILean does not check what such an \
        instance draws"
    return none

/-- A path of constants (`valueReaches?`) as text: the names joined by arrows. -/
def pathText (path : List Name) : String := " → ".intercalate (path.map (·.toString))

/-! ### Definitions that Lean derives from a declaration

Lean makes some definitions from the declaration of an inductive type, a structure or a `match`.
The kernel checked their values, and the declaration fixes them, so a pin of such a definition
would only repeat it. The check accepts them without a pin by their values alone. It reads no flag
of the environment for this (`markAuxRecursor`, `addMatcherInfo`, `addProjectionFnInfo` and
`markNoConfusion` are public, so any code can set them). -/

/-- The prefix of the names of the copy of an inductive type that `rebuiltConstructions` declares
on a scratch environment. -/
def rebuildPrefix : Name := `_pilean_rebuild

/-- `e` with each constant and the structure of each projection renamed by `f`. -/
partial def renameConsts (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (f n) us)
    | .proj s i b => some (.proj (f s) i (renameConsts f b))
    | _ => none

/-- What `rebuiltConstructions` found for each inductive type of an imported module. -/
initialize rebuildCache : IO.Ref (Std.HashMap Name (Std.HashMap Name (List Name × Expr))) ←
  IO.mkRef {}

/-- The definitions that Lean's own constructions derive from the inductive type `ind` and the
other types of its group, with their universe parameters and values. These are `casesOn`, `recOn`,
`ctorIdx`, `ctorElim` and the `elim` of each constructor, `noConfusionType`, `noConfusion` and the
`noConfusion` of each constructor, `below` and `brecOn`, made in the order that Lean's elaborator
makes them (`Lean.Elab.Command.mkAuxConstructions`). They are made on a scratch copy of the
environment, from a copy of the group declared under new names (`rebuildPrefix`) and compiled, and
then named back. The scratch environment and every message are discarded. The map is empty for a nested or
unsafe type, and when a construction fails. -/
def rebuiltConstructions (ind : Name) : MetaM (Std.HashMap Name (List Name × Expr)) := do
  let env ← getEnv
  let imported := (env.getModuleIdxFor? ind).isSome
  if imported then
    if let some m := (← rebuildCache.get)[ind]? then return m
  let some (.inductInfo info) := env.find? ind | return {}
  if info.numNested > 0 || info.isUnsafe then return {}
  let group := info.all
  let mut ctors : Array Name := #[]
  for n in group do
    let some (.inductInfo i) := env.find? n | return {}
    ctors := ctors ++ i.ctors.toArray
  let ren := fun (n : Name) => if group.contains n || ctors.contains n then rebuildPrefix ++ n
    else n
  let out ← withoutModifyingState do
    try
      let types ← group.mapM fun n => do
        let some (.inductInfo i) := env.find? n | throwError "{n} is not an inductive type"
        let cs ← i.ctors.mapM fun c => do
          let some (.ctorInfo ci) := env.find? c | throwError "{c} is not a constructor"
          return { name := ren c, type := renameConsts ren ci.type : Constructor }
        return { name := ren n, type := renameConsts ren i.type, ctors := cs : InductiveType }
      addDecl (.inductDecl info.levelParams info.numParams types info.isUnsafe)
      -- the constructor index needs the compiled type; a program such as `pilean-audit` does not
      -- compile what it declares unless asked
      try compileDecls (group.map ren).toArray catch _ => pure ()
      let e ← getEnv
      for n in group do
        if e.contains ``PUnit then mkCasesOn (ren n)
        mkRecOn (ren n)
        if e.contains ``Nat then
          mkCtorIdx (ren n)
          mkCtorElim (ren n)
        if e.contains ``PUnit && e.contains ``Eq && e.contains ``HEq then mkNoConfusion (ren n)
        if e.contains ``PUnit && e.contains ``Prod then mkBelow (ren n)
      for n in group do
        if e.contains ``PUnit && e.contains ``Prod then mkBRecOn (ren n)
      let back := fun (n : Name) => n.replacePrefix rebuildPrefix .anonymous
      let mut m : Std.HashMap Name (List Name × Expr) := {}
      for (n, ci) in (← getEnv).constants.map₂.toList do
        unless rebuildPrefix.isPrefixOf n do continue
        if let .defnInfo d := ci then
          m := m.insert (back n) (d.levelParams, renameConsts back d.value)
      return m
    catch _ => return {}
  if imported then rebuildCache.modify (·.insert ind out)
  return out

/-- True if the value of the definition `c` is exactly the definition of that name that Lean's
own constructions derive from an inductive type (`rebuiltConstructions`), up to the names of the
universe parameters. The type is `c`'s prefix, or the prefix of that for a constructor's
`noConfusion` and `elim`. -/
def isDerivedConstruction (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo v) := env.find? c | return false
  for ind in [c.getPrefix, c.getPrefix.getPrefix] do
    unless env.find? ind matches some (.inductInfo _) do continue
    if let some (lps, val) := (← rebuiltConstructions ind)[c]? then
      return lps.length == v.levelParams.length &&
        val.instantiateLevelParams lps (v.levelParams.map mkLevelParam) == v.value
  return false

/-- True if the definition `c` is a projection of a structure by its value: `fun ps self =>
self.i`, with the parameters `ps` of an inductive type `S` with one constructor, no indices and no
recursion, `self` of type `S ps`, and `i` a field of the constructor. Such a value takes the field
`i` and nothing else. -/
def isStructureProjection (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo v) := env.find? c | return false
  let rec strip (e : Expr) (doms : Array Expr) : Array Expr × Expr :=
    match e with
    | .lam _ d b _ => strip b (doms.push d)
    | _ => (doms, e)
  let (doms, body) := strip v.value #[]
  let .proj s i (.bvar 0) := body | return false
  let some (.inductInfo sv) := env.find? s | return false
  unless sv.numCtors == 1 && sv.numIndices == 0 && !sv.isRec && !sv.isUnsafe do return false
  let some (.ctorInfo cv) := env.find? sv.ctors[0]! | return false
  let p := sv.numParams
  unless doms.size == p + 1 && i < cv.numFields && v.levelParams == sv.levelParams do return false
  let selfType := mkAppN (.const s (sv.levelParams.map mkLevelParam))
    ((Array.range p).map fun j => .bvar (p - 1 - j))
  return doms[p]! == selfType

/-- True if applying the constant `c` to arguments gives a proof: its type ends in a proposition.
Such an application carries no data. -/
def isProofConst (c : Name) : MetaM Bool := do
  let some info := (← getEnv).find? c | return false
  forallTelescope info.type fun _ b => isProp b

/-- The constructor applications and variables of a pattern, as a tree that `patternsOverlap`
compares: a constructor with its fields (its parameters dropped), or `none` for a variable. -/
inductive PatternTree where
  /-- A variable: it matches anything. -/
  | var
  /-- A constructor with the trees of its fields. -/
  | ctor (c : Name) (fields : List PatternTree)
  deriving Inhabited

/-- True if two patterns can match a common value. -/
partial def PatternTree.overlaps : PatternTree → PatternTree → Bool
  | .var, _ => true
  | _, .var => true
  | .ctor c fs, .ctor d gs => c == d && fs.length == gs.length &&
    (fs.zip gs).all fun (a, b) => a.overlaps b

/-- The tree of the pattern `t` of a matcher's alternative whose variables are `ys`, if `t` is a
pattern of constructors and variables of `ys`, each variable at most once. The variables met are
added to `used`. A natural number literal up to 64 counts as its constructors. Any other term
(another literal, a function, an arithmetic operation) is not a pattern here. -/
partial def patternTree? (ys : Array Expr) (used : IO.Ref (Array Expr)) (t : Expr) :
    MetaM (Option PatternTree) := do
  let t := t.consumeMData
  if t.isFVar then
    unless ys.contains t do return none
    if (← used.get).contains t then return none
    used.modify (·.push t)
    return some .var
  let natLit? : Option Nat := match t with
    | .lit (.natVal n) => some n
    | _ => if t.isAppOfArity ``OfNat.ofNat 3 && t.appFn!.appFn!.appArg!.isConstOf ``Nat &&
          t.appArg!.isAppOf ``instOfNatNat then
        match t.appFn!.appArg! with
        | .lit (.natVal n) => some n
        | _ => none
      else none
  if let some n := natLit? then
    if n > 64 then return none
    return some (n.repeat (fun p => .ctor ``Nat.succ [p]) (.ctor ``Nat.zero []))
  let .const c _ := t.getAppFn | return none
  let some (.ctorInfo cv) := (← getEnv).find? c | return none
  let args := t.getAppArgs
  unless args.size == cv.numParams + cv.numFields do return none
  let mut fields := #[]
  for a in args.extract cv.numParams args.size do
    let some f ← patternTree? ys used a | return none
    fields := fields.push f
  return some (.ctor c fields.toList)

/-- True if the value `e` of a matcher, in a position where it gives data, is a tree of `casesOn`
applications whose leaves apply bound variables (the alternatives) to bound variables, fields,
`Unit.unit` and proofs. The `casesOn` constants must be those that Lean derives
(`isDerivedConstruction`). Their parameters and motive are types and are not read. Types (inductive
types applied to types) may occur as other arguments. No literal, no recursor other than `casesOn`,
and no other constant occurs, so the value takes no data from anywhere but its arguments. -/
partial def matcherValueOk (e : Expr) : MetaM Bool := do
  match e with
  | .bvar _ | .sort _ | .forallE .. => return true
  | .lam _ _ b _ => matcherValueOk b
  | .mdata _ b => matcherValueOk b
  | .proj _ _ b => matcherValueOk b
  | .letE _ _ v b _ => return (← matcherValueOk v) && (← matcherValueOk b)
  | .const n _ => return n == ``Unit.unit || n == ``PUnit.unit ||
      (← getEnv).find? n matches some (.inductInfo _) || (← isProofConst n)
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .bvar _ => args.allM matcherValueOk
    | .lam .. => return (← matcherValueOk e.getAppFn) && (← args.allM matcherValueOk)
    | .const n _ =>
      if ← isProofConst n then return true
      if (← getEnv).find? n matches some (.inductInfo _) then return ← args.allM matcherValueOk
      unless n.isStr && n.getString! == "casesOn" do return false
      let some (.inductInfo iv) := (← getEnv).find? n.getPrefix | return false
      unless ← isDerivedConstruction n do return false
      -- the parameters and the motive are types
      (args.extract (iv.numParams + 1) args.size).allM matcherValueOk
    | _ => return false
  | _ => return false

/-- True if the definition `c` is a matcher by its type and its value, as Lean compiles a `match`
whose patterns are constructors and variables:

* Its type is `(motive : (x₁ : D₁) → … → Sort u) → (x₁ : D₁) → … → alternatives → motive x₁ …`.
* Each alternative is `(ys) → motive t₁ …`, with each `tⱼ` a pattern of constructors and
  variables of `ys` (`patternTree?`). Each variable occurs once, except a variable of type `Unit` or
  a proof, which occurs nowhere.
* No two alternatives match a common value (`PatternTree.overlaps`). A `match` with a final `_` or
  with literals that are not small natural numbers therefore needs a pin.
* Its value is a tree of `casesOn` that hands each case to an alternative (`matcherValueOk`).

The motive is a bound variable, so the kernel accepts the value only if each case gives the
alternative whose patterns are that case, with the fields in their places. Thus the value is
fixed by its type. -/
def isPlainMatcher (c : Name) : MetaM Bool := do
  let some (.defnInfo v) := (← getEnv).find? c | return false
  unless ← matcherValueOk v.value do return false
  forallTelescope v.type fun xs body => do
    let some motive := xs[0]? | return false
    let (nd, sortOk) ← forallTelescope (← inferType motive) fun ds b => return (ds.size, b.isSort)
    unless sortOk && nd ≥ 1 && xs.size ≥ 1 + nd do return false
    unless body == mkAppN motive (xs.extract 1 (1 + nd)) do return false
    let mut trees : Array (List PatternTree) := #[]
    for h in xs.extract (1 + nd) xs.size do
      let some ts ← forallTelescope (← inferType h) fun ys b => do
          unless b.getAppFn == motive && b.getAppNumArgs == nd do return none
          let used ← IO.mkRef #[]
          let mut ts := #[]
          for t in b.getAppArgs do
            let some tree ← patternTree? ys used t | return none
            ts := ts.push tree
          for y in ys do
            if (← used.get).contains y then continue
            let ty ← whnfR (← inferType y)
            unless ty.isConstOf ``Unit || ty.isConstOf ``PUnit || ty.isAppOf ``PUnit ||
                (← isProp ty) do
              return none
          return some ts.toList
        | return false
      if trees.any fun us => (us.zip ts).all fun (a, b) => a.overlaps b then return false
      trees := trees.push ts
    return true

/-- True if the constant `c` is one that a pin must give the value of, when its module is not
trusted. It must be a definition, an opaque constant or an axiom whose type is not a proposition.
Lean makes some definitions from the declaration of a type or of a `match`, and the declaration
fixes them. These need no pin, and the check knows them by their values:

* the definitions that Lean's constructions derive from an inductive type, such as `casesOn`,
  `recOn`, `below`, `brecOn` and `noConfusion`: rebuilt and compared (`isDerivedConstruction`)
* projections of structures (`isStructureProjection`)
* matchers of constructor patterns that do not overlap (`isPlainMatcher`)
* constructor indices as Lean makes them (`isLeanCtorIdx`, or `I.ctorIdx` of a type with one
  constructor, whose value is `0`).

No flag of the environment and no name counts: a definition marked as a matcher, an auxiliary
recursor, a projection or a `noConfusion` by meta code needs a pin, and so does a private
definition or a definition named `proof_1`, `eq_2` or `helper.match_3`. Inductive types,
constructors and recursors are determined by their declarations. A proof does not change a
value. -/
def needsPin (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some info := env.find? c | return false
  unless info matches .defnInfo _ || info matches .opaqueInfo _ || info matches .axiomInfo _ do
    return false
  if ← isProp info.type then return false
  if (← isStructureProjection c) || (← isDerivedConstruction c) || (← isPlainMatcher c) then
    return false
  if let some ind := isCtorIdxCore? env c then
    if (Compiler.getImplementedBy? env c).isNone then
      if let .defnInfo cv := info then
        if ind.numCtors ≥ 1 && declModule env c == declModule env ind.name then
          let (ty, val) ← ctorIdxDecl ind
          if ind.numCtors == 1 then
            if cv.type == ty && cv.value == (← forallTelescope ty fun xs _ =>
                mkLambdaFVars xs (mkRawNatLit 0)) then return false
          else if cv.type == ty && cv.value == val then return false
    else if ← isLeanCtorIdx c then return false
  return true

/-- The reason that the statement of `thm` does not determine the whole value of the figure `fig`,
if there is one. The statement determines it when these conditions hold:

* it pins the figure (`fig = t`, `pinOf?`)
* it pins in turn every constant that `t` mentions whose module is local (`isLocal`: a module
  that the check does not trust, `trustedModules`)
  and is a value (`needsPin`). These pins are read with each conjunct read once (`statementPins`
  with `once`), so the equation of the figure does not also pin its value.
* it pins every such constant that their values mention, and so on
* no pin mentions the constant that it pins, or leads back to it, and no pin's value is built
  from the constant that it pins, through any declaration (`valueReaches?`)
* its leading binders are no condition (`leadingBinderProblem?`): no hypothesis, and each variable
  ranges over a type with an element. Thus each pin holds without condition.

The constants of the other modules are vocabulary: the trusted libraries whose definitions the
statement relies on. Then, because the statement is proved, the figure is equal to a term built from
vocabulary alone, which the statement writes out. Thus a change to the definitions of the local
modules that changes the figure's value, in any of its fields, makes the statement false. Then the
theorem fails to build. -/
def figurePinProblem? (isLocal : Name → Bool) (fig thm : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  let some info := env.find? thm | return some m!"unknown declaration {thm}"
  let type ← ruleStatement info.type
  if let some m ← leadingBinderProblem? type then
    return some m!"the statement of {thm} is not unconditional: {m}"
  let pins ← statementPins type
  -- the definitions that the value uses are pinned by conjuncts read once: `fig = other` does not
  -- also pin `other` as `fig`
  let others ← statementPins type (once := true)
  let mut done : Array Name := #[]
  let mut todo : List (Name × List Name) := [(fig, [])]
  while true do
    let (c, path) :: rest := todo | break
    todo := rest
    if done.contains c then continue
    done := done.push c
    let some (_, v) := (if c == fig then pins else others).find? (·.1 == c) |
      let via := if path.isEmpty then m!"" else m!" (used by {path})"
      return some m!"the statement of {thm} does not pin {c}{via}: it should state \
        `{c} = …` (or `∀ x, {c} x = …`) with a value that uses no other definition of these \
        modules unless that is pinned too"
    if let some via ← valueReaches? c v then
      return some m!"the pin of {c} in {thm} has a value built from {c} itself \
        (through {pathText via})"
    for d in v.getUsedConstants do
      if !isLocal (declModule env d) || !(← needsPin d) then continue
      if d == c || path.contains d then
        return some m!"the pin of {c} in {thm} mentions {d}, which is pinned through it"
      todo := todo ++ [(d, c :: path)]
  return none

/-- The reason that the picture of the figure `fig` can differ from its value, if there is one.
The modules `trusted` are those whose code the check trusts (`trustedModules`). Two reasons are
checked:

* The code that runs for the figure can differ from the value that the kernel checked
  (`codeProblem?`). The walk follows `fig` and every constant outside the trusted modules that its
  value uses, directly or through other values, and every constant that a `@[csimp]` theorem swaps
  in for one of them.
* The instance of the class `cls` that draws it is not of the trusted modules (`rendererProblem?`).

No label of a linked theorem would be true of such a picture, so no link command links a theorem
to it. -/
def pictureProblem? (fig : Name) (trusted : Std.HashSet Name) (cls : Name := ``ToOutputs) :
    MetaM (Option MessageData) := do
  let env ← getEnv
  if let some m ← codeProblem? (!isTrustedConst env trusted ·) #[fig] then
    return some m!"the picture of {fig} is not drawn from the value that the kernel checked: {m}"
  if let some m ← rendererProblem? cls fig trusted then
    return some m!"the picture of {fig} is not drawn from its value by a trusted library: {m}"
  return none

/-! ### Pictures: floating parts and features that hide a mark -/

/-- The field `K` of the figure `fig` when its type is a picture, `PILean.Picture K`. -/
def pictureField? (fig : Name) : MetaM (Option Expr) := do
  let info ← getConstInfo fig
  let ty ← whnfR (← instantiateMVars info.type)
  return if ty.isAppOfArity ``PILean.Picture 1 then some ty.appArg! else none

/-- The field `K` of the picture `fig` and the instance of `PILean.Picture.Scalar K` that draws it:
the arguments of PILean's instance of `ToOutputs` for pictures (`instToOutputsPicture`) that Lean
finds for the figure's type (`rendererInstance`), when every constant of that instance is of the
modules `trusted` (`isTrustedConst`). The kernel's decisions about a picture (`pictureListIsEmpty`)
use this instance and no other: no instance is looked for in the author's environment for them, so
an instance that the author declares (with a higher priority, or for the proposition that is
decided) takes no part. `none` when the figure is not a picture, or when its instance of
`ToOutputs` is not PILean's or not trusted. -/
def pictureScalar? (fig : Name) (trusted : Std.HashSet Name) : MetaM (Option (Expr × Expr)) := do
  let some _ ← pictureField? fig | return none
  let .ok inst ← rendererInstance ``ToOutputs fig | return none
  unless inst.isAppOfArity ``instToOutputsPicture 3 do return none
  let env ← getEnv
  if (instanceConstants env inst).any (!isTrustedConst env trusted ·) then return none
  let args := inst.getAppArgs
  return some (args[0]!, args[1]!)

/-- True if the kernel computes `true` for the Boolean `b`: it accepts `Eq.refl true` as a proof of
`b = true`, checked on a copy of the environment that is not kept. The proof is that one term, so
no instance is synthesized and no axiom is used; the kernel reduces `b` itself. No compiled code
runs. A term that the kernel does not reduce to `true`, and a check that runs past the heartbeats,
give false. -/
def kernelComputesTrue (b : Expr) : MetaM Bool := do
  try
    let ty ← instantiateMVars (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) b
      (mkConst ``Bool.true))
    if ty.hasFVar || ty.hasMVar then return false
    let val := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let name ← mkFreshUserName `_pilean_decide
    let decl := Declaration.thmDecl { name, levelParams := [], type := ty, value := val }
    let maxHeartbeats := (Core.getMaxHeartbeats (← getOptions)).toUSize
    let maxDepth := (maxRecDepth.get (← getOptions)).toUSize
    withoutModifyingEnv do
      match (← getEnv).addDeclCore maxHeartbeats maxDepth decl none with
      | .ok _ => return true
      | .error _ => return false
  catch _ => return false

/-- The Boolean `(f fig).isEmpty` for the function `f` of pictures (`PILean.Picture.inexact`,
`PILean.Picture.hidden`), for the picture `fig` over the field `k` with the instance `s` of
`Scalar k` (`pictureScalar?`). The term is built from `f`, `List.isEmpty`, `fig`, `k` and `s`
alone; it fails unless every constant in it other than `fig` is of the modules `trusted`. -/
def pictureListIsEmpty (f fig : Name) (k s : Expr) (trusted : Std.HashSet Name) :
    MetaM Expr := do
  let info ← getConstInfo fig
  let figE := Lean.mkConst fig (info.levelParams.map fun _ => Level.zero)
  let list := mkApp3 (mkConst f) k s figE
  let ty ← whnfR (← inferType list)
  unless ty.isAppOfArity ``List 1 do throwError "{f} {fig} is not a list"
  let b := mkApp2 (mkConst ``List.isEmpty [Level.zero]) ty.appArg! list
  let env ← getEnv
  if let some c := b.getUsedConstants.find? (fun c => c != fig && !isTrustedConst env trusted c)
  then throwError "the decision about {fig} would use {c}, which is not trusted"
  return b

/-- True if the figure `fig` is a picture that may have floating parts: the kernel does not compute
that `(PILean.Picture.inexact fig).isEmpty` is `true`, with the instance of `Scalar` that draws the
picture (`pictureScalar?`, `kernelComputesTrue`). A figure that is not a picture has none; a
picture whose instance is not PILean's trusted one may have some. The figure then has the standing
`linked-floating` where it would be `linked`. -/
def pictureFloating (fig : Name) (trusted : Std.HashSet Name) : MetaM Bool := do
  let some _ ← pictureField? fig | return false
  let some (k, s) ← pictureScalar? fig trusted | return true
  try
    return !(← kernelComputesTrue (← pictureListIsEmpty ``PILean.Picture.inexact fig k s trusted))
  catch _ => return true

/-- The reason that the picture `fig` may hide a mark or show a thing that no mark has, if there is
one: the kernel does not compute that `(PILean.Picture.hidden fig).isEmpty` is `true`, with the
instance of `Scalar` that draws the picture (`pictureScalar?`, `kernelComputesTrue`;
`PILean.Picture.Hiding`: a clip, an ink that differs too little from the page, a low opacity, a
filled mark over another mark, a transformation that makes marks too small, a text with a command
that can move or hide its ink, and the other routes). A figure that is not a picture has none. -/
def pictureHidingProblem? (fig : Name) (trusted : Std.HashSet Name) :
    MetaM (Option MessageData) := do
  let some _ ← pictureField? fig | return none
  let ok ← match ← pictureScalar? fig trusted with
    | none => pure false
    | some (k, s) =>
      try kernelComputesTrue (← pictureListIsEmpty ``PILean.Picture.hidden fig k s trusted)
      catch _ => pure false
  if ok then return none
  return some m!"the picture {fig} has a feature that can hide a mark or show a thing that no mark \
    has: the kernel does not compute that ({fig}.hidden).isEmpty is true (`#eval {fig}.hidden` \
    lists the places and the routes; docs/TRUST.md, \"What a picture can hide\")"

/-- Why the compiled code of the picture `fig` may not give the value that the kernel checked, if it
may not: its value rebuilt from the kernel's term (`PILean.Trust.Decode.rebuild`, as the audit
rebuilds it) must equal the value of its compiled code, which this function runs
(`Lean.Meta.evalExpr`). `none` also when `fig` is not a picture drawn by PILean's instance of
`ToOutputs`. A command of a module can replace the compiled code of a definition, so the code that
the build runs is checked against the kernel's term in the environment where the build takes it.
The audit does not call this function: it runs no compiled code of the project. -/
unsafe def compiledPictureProblemImpl (fig : Name) : MetaM (Option String) := do
  let .ok inst ← rendererInstance ``ToOutputs fig | return none
  unless inst.isAppOfArity ``instToOutputsPicture 3 do return none
  let args := inst.getAppArgs
  let info ← getConstInfo fig
  let figE := Lean.mkConst fig (info.levelParams.map fun _ => Level.zero)
  let ty := mkApp (mkConst ``PILean.Picture) args[0]!
  let differs := "its compiled code gives another picture than the kernel's term of its value"
  try
    match Decode.rebuild (← getEnv) args[0]! args[1]! args[2]! figE with
    | .error why => return some s!"its value cannot be rebuilt from the kernel's term: {why}"
    | .ok (.rat p) =>
      let q ← Meta.evalExpr (PILean.Picture Rat) ty figE
      return if p == q then none else some differs
    | .ok (.qsqrt d _ p) =>
      let q ← Meta.evalExpr (PILean.Picture (PILean.Exact.QSqrt d)) ty figE
      return if p == q then none else some differs
    | .ok (.realCyc m p) =>
      let q ← Meta.evalExpr (PILean.Picture (PILean.Exact.RealCyc m)) ty figE
      return if p == q then none else some differs
  catch e => return some s!"its compiled code does not run here: {← e.toMessageData.toString}"

@[implemented_by compiledPictureProblemImpl, inherit_doc compiledPictureProblemImpl]
opaque compiledPictureProblem? (fig : Name) : MetaM (Option String)

/-- What prevents the theorem `thm` from being an unconditional equation of the figure `fig`, if
anything. The modules `trusted` are those whose code the check trusts (`trustedModules`). The
statement, as the rule reads it (`ruleStatement`), must satisfy these conditions:

* Its leading binders are no condition (`leadingBinderProblem?`): no hypothesis in front of the
  statement, and each variable in front of it ranges over a type with an element.
* One of its conjuncts under those binders states the figure (`statementPins`): `fig = t` or
  `t = fig`, or `∀ x₁ … xₙ, fig x₁ … xₙ = t`. The value `t` must not mention a variable of the
  statement.
* The value `t` is not built from the figure: no constant that it uses, directly or through other
  declarations, is `fig` (`valueReaches?`).
* The picture of `fig` is drawn from the value that the kernel checked, by an instance of
  `ToOutputs` of the trusted modules (`pictureProblem?`).
* A picture has no feature that hides a mark or adds one (`pictureHidingProblem?`).
* The statement also pins each definition outside the trusted modules that `t` uses, directly or
  through other such definitions (`figurePinProblem?`). Thus the value is written out in the
  statement down to the definitions of trusted libraries, and a page that shows the statement shows
  it. A value that is only the name of another definition, such as another registered figure, does
  not pass unless that definition is pinned too.

Then the theorem gives `fig = t` without condition. -/
def unconditionalProblem? (fig thm : Name) (trusted : Std.HashSet Name) :
    MetaM (Option MessageData) := do
  let some info := (← getEnv).find? thm | return some m!"unknown declaration {thm}"
  let type ← ruleStatement info.type
  if let some m ← leadingBinderProblem? type then
    return some m!"the statement of {thm} is not unconditional: {m}"
  let some (_, v) := (← statementPins type).find? (·.1 == fig) |
    return some m!"the statement of {thm} does not state {fig} as an equation. figure_links \
      needs an unconditional equation `{fig} = …` among the conjuncts of the statement"
  if let some path ← valueReaches? fig v then
    let how := if path.length ≤ 1 then m!"that mentions {fig}" else
      m!"built from {fig} through {pathText path}"
    return some m!"the equation of {fig} in {thm} has a value {how}, so it holds whatever {fig} \
      is"
  if let some m ← pictureProblem? fig trusted then return some m
  if let some m ← pictureHidingProblem? fig trusted then return some m
  if let some m ← figurePinProblem? (!trusted.contains ·) fig thm then
    return some m!"the value of {fig} in {thm} is not written out down to the definitions of \
      trusted libraries: {m}"
  return none

/-! ### The parts of a statement that have no hypothesis

A part of a statement counts as free of hypotheses only if it is built from a small closed grammar
(`plainProblem?`). Everything outside the grammar makes the part not free of hypotheses, so the
check errs toward the weaker class. -/

/-- The most propositions that `plainProblem?` and `partProblem?` examine in one statement. A
statement with more is classified `conditional`. -/
def maxScanSteps : Nat := 4096

/-- The instances of `LE`, `LT` and `Membership` of Lean's own libraries whose relations the
grammar takes as atoms, without reducing them: the order of `Nat`, `Int`, `Float`, `Rat`, `Char`
and `String`, and membership in a `List` or an `Array`. Each is a relation between two values with
no hypothesis in it. -/
def atomInstances : List Name :=
  [``instLENat, ``instLTNat, ``Int.instLEInt, ``Int.instLTInt, ``instLEFloat, ``instLTFloat,
    ``Rat.instLE, ``Rat.instLT, ``Char.instLE, ``Char.instLT, ``String.instLE, ``String.instLT,
    ``List.instMembership, ``Array.instMembership]

/-- What `isPropFormer` found for each constant, by name. -/
initialize propFormerCache : IO.Ref (Std.HashMap Name (Bool × Bool)) ← IO.mkRef {}

/-- Whether the constant `c` forms propositions (its type ends in `Prop`) and whether applying it
gives a proof (its type ends in a proposition). A constant of a module that is being elaborated is
examined each time. -/
def constKind (c : Name) : MetaM (Bool × Bool) := do
  let env ← getEnv
  let imported := (env.getModuleIdxFor? c).isSome
  if imported then
    if let some k := (← propFormerCache.get)[c]? then return k
  let some info := env.find? c | return (false, false)
  let k ← forallTelescope info.type fun _ b => do
    let b ← whnfR b
    return (b.isProp, ← isProp b)
  if imported then propFormerCache.modify (·.insert c k)
  return k

/-- True if the constant `c` is a definition of a type: a definition whose type ends in a sort
other than `Prop`, such as `def T : Type := PLift P`. `propFree` reads its value. -/
def isTypeDefinition (c : Name) : MetaM Bool := do
  let some (.defnInfo v) := (← getEnv).find? c | return false
  forallTelescope v.type fun _ b => do
    let b ← whnfR b
    return b.isSort && !b.sortLevel!.isZero

/-- True if no proposition occurs in the term `e`, outside the proofs in it. A proposition is an
occurrence of `Prop` itself, of a universal quantifier or implication whose type is `Prop`, or of
a constant whose type ends in `Prop`, such as `Eq`, `And` or `LE.le`, applied or not. A proof,
an application of a constant whose type ends in a proposition, is not read: it does not change
what the statement says. A definition of a type (`isTypeDefinition`) is unfolded and its value is
read, at most `fuel` times on one path, so that `def T : Type := PLift P` does not hide `P`; when
the fuel runs out, the term counts as having a proposition. Other definitions are not unfolded. -/
partial def propFree (e : Expr) (fuel : Nat := 64) : MetaM Bool := do
  match e with
  | .sort l => return !l.isZero
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => return true
  | .const .. | .app .. =>
    if let .const c us := e.getAppFn then
      let (former, proof) ← constKind c
      if proof then return true
      if former then return false
      if ← isTypeDefinition c then
        if fuel == 0 then return false
        let some info := (← getEnv).find? c | return false
        let some v := info.value? | return false
        let unfolded := (mkAppN (v.instantiateLevelParams info.levelParams us)
          e.getAppArgs).headBeta
        return ← propFree unfolded (fuel - 1)
    e.getAppArgs.allM (propFree · fuel)
  | .lam _ d b _ => propFree d fuel <&&> propFree b fuel
  | .forallE _ d b _ =>
    if b.isSort && b.sortLevel!.isZero then return false
    propFree d fuel <&&> propFree b fuel
  | .letE _ t v b _ => propFree t fuel <&&> propFree v fuel <&&> propFree b fuel
  | .mdata _ b => propFree b fuel
  | .proj _ _ b => propFree b fuel

/-- The atom that `p` is, without reducing it, if it is one: an equation (`Eq`, `HEq`) or a relation
of `atomInstances`. It gives the terms that the atom relates, with their type. -/
def atomArgs? (p : Expr) : MetaM (Option (Array Expr)) := do
  if p.isAppOfArity ``Eq 3 || p.isAppOfArity ``HEq 4 then return some p.getAppArgs
  if p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``Membership.mem 5 then
    let args := p.getAppArgs
    let inst := if p.isAppOf ``Membership.mem then args[2]! else args[1]!
    let .const i _ := inst.getAppFn | return none
    unless atomInstances.contains i do return none
    unless ← isToolchainModule (← getEnv) (declModule (← getEnv) i) do return none
    let rest := if p.isAppOf ``Membership.mem then #[args[0]!, args[1]!, args[3]!, args[4]!]
      else #[args[0]!, args[2]!, args[3]!]
    return some (rest ++ (inst.getAppArgs))
  return none

/-- The proposition `q` of `decide q = true`, if `p` is that equation. -/
def decideEq? (p : Expr) : Option Expr :=
  if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true &&
      p.appFn!.appArg!.isAppOfArity ``Decidable.decide 2 then
    some p.appFn!.appArg!.appFn!.appArg!
  else none

mutual

/-- The reason that the proposition `p` is not in the grammar of parts free of hypotheses, if it is
not. `xs` are the variables in context, and `seen` the inductive propositions being read. The
proposition is first taken as it is (with reducible definitions unfolded, `whnfR`), then reduced at
its head (`headForm`, every definition unfolded). The grammar:

* `True` and `False`
* an atom: an equation `a = b` or `HEq a b`, or a relation of `atomInstances` (`a ≤ b`, `a < b`,
  `a ∈ l` on the types listed there), whose terms and type have no proposition in them
  (`propFree`)
* `decide q = true` with `q` in the grammar
* `a ∧ b` and `a ∨ b` with `a` and `b` in the grammar
* `∃ x : T, b` and `∀ x : T, b` with `T` a type that is not a proposition, has no proposition in
  it, and has an element (`noElementReason?`), and `b` in the grammar
* `¬ a` with `a` negatable (`negatableProblem?`)
* an inductive proposition whose parameters and indices have no proposition in them, and whose
  constructors each have fields that are either data with no proposition in their types, or
  propositions in the grammar (a field of an inductive proposition being read counts as in the
  grammar). Examples are `a ∈ l` for a list and `a ≤ b` for natural numbers.

Anything else is outside: an implication, a universal quantifier over a proposition or over a type
not shown to have an element, `↔`, a proposition inside a type or a term, an inductive proposition
with another field, and anything that cannot be reduced. -/
partial def plainProblem? (steps : IO.Ref Nat) (seen : List Name) (xs : Array Expr) (p : Expr) :
    MetaM (Option MessageData) := do
  steps.modify (· + 1)
  if (← steps.get) > maxScanSteps then
    return some m!"it has more than {maxScanSteps} propositions to examine"
  let p ← whnfR p
  if let some q := decideEq? p then return ← plainProblem? steps seen xs q
  if let some args ← atomArgs? p then
    if ← args.allM propFree then return none
    return some m!"the terms of {← ppExpr p} have a proposition in them"
  if let some q := p.not? then return ← negatableProblem? steps xs q
  let p ← headForm p
  if p.isConstOf ``True || p.isConstOf ``False then return none
  if let some q := p.not? then return ← negatableProblem? steps xs q
  if let some args ← atomArgs? p then
    if ← args.allM propFree then return none
    return some m!"the terms of {← ppExpr p} have a proposition in them"
  if let some (a, b) := p.and? then
    if let some m ← plainProblem? steps seen xs a then return some m
    return ← plainProblem? steps seen xs b
  if p.isAppOfArity ``Or 2 then
    if let some m ← plainProblem? steps seen xs p.appFn!.appArg! then return some m
    return ← plainProblem? steps seen xs p.appArg!
  if p.isAppOfArity ``Exists 2 then
    let .lam n t b bi := p.appArg! |
      return some m!"{← ppExpr p} is an existential quantifier that PILean does not read"
    return ← boundProblem? steps seen xs n t b bi "there is"
  if let .forallE n t b bi := p then
    if ← isProp t then
      return some m!"it has the hypothesis {← ppExpr t}"
    return ← boundProblem? steps seen xs n t b bi "for all"
  let .const ind _ := p.getAppFn |
    return some m!"PILean does not read the form {← ppExpr p}"
  if seen.contains ind then return none
  let some (.inductInfo iv) := (← getEnv).find? ind |
    return some m!"PILean does not read the form {← ppExpr p}"
  unless p.getAppNumArgs == iv.numParams + iv.numIndices && !iv.isUnsafe do
    return some m!"PILean does not read the form {← ppExpr p}"
  unless ← p.getAppArgs.allM propFree do
    return some m!"{← ppExpr p} has a proposition in its arguments"
  let params := p.getAppArgs.extract 0 iv.numParams
  let us := p.getAppFn.constLevels!
  for c in iv.ctors do
    let cInfo ← getConstInfoCtor c
    let cType ← instantiateForall (cInfo.type.instantiateLevelParams cInfo.levelParams us) params
    let r ← forallBoundedTelescope cType cInfo.numFields fun ys res => do
      unless ← res.getAppArgs.allM propFree do
        return some m!"a constructor of {ind} has a proposition in its indices"
      for y in ys do
        let ty ← inferType y
        if ← isProp ty then
          if let some m ← plainProblem? steps (iv.all ++ seen) (xs ++ ys) ty then
            return some m!"a constructor of {ind} has a field {← ppExpr ty} outside the forms \
              that PILean reads: {m}"
        else unless ← propFree ty do
          return some m!"a constructor of {ind} has a field of type {← ppExpr ty}, which has a \
            proposition in it"
      return none
    if let some m := r then return some m
  return none

/-- The reason that `∃ x : t, b` or `∀ x : t, b` (`what`) is not in the grammar, if it is not:
`t` must be a type that is not a proposition, with no proposition in it (`propFree`) and with an
element (`noElementReason?`), and `b` must be in the grammar. -/
partial def boundProblem? (steps : IO.Ref Nat) (seen : List Name) (xs : Array Expr) (n : Name)
    (t b : Expr) (bi : BinderInfo) (what : String) : MetaM (Option MessageData) := do
  if ← isProp t then
    return some m!"\"{what}\" ranges over the proposition {← ppExpr t}"
  unless ← propFree t do
    return some m!"\"{what}\" ranges over {← ppExpr t}, which has a proposition in it"
  if let some why ← noElementReason? xs t then
    return some m!"\"{what}\" ranges over {← ppExpr t}, which is not known to have an element: \
      {why}"
  withLocalDecl n bi t fun x => plainProblem? steps seen (xs.push x) (b.instantiate1 x)

/-- The reason that the negation of `q` is not in the grammar, if it is not. A negatable
proposition is `True`, `False`, an atom whose terms have no proposition in them (as in
`plainProblem?`), or `a ∨ b` with `a` and `b` negatable. A negated conjunction, existential
quantifier, implication or other inductive proposition is outside the grammar: `¬ (a ∧ b)` is an
implication, and `¬ ∃ x, b` a universal quantifier. -/
partial def negatableProblem? (steps : IO.Ref Nat) (xs : Array Expr) (q : Expr) :
    MetaM (Option MessageData) := do
  steps.modify (· + 1)
  if (← steps.get) > maxScanSteps then
    return some m!"it has more than {maxScanSteps} propositions to examine"
  let q ← whnfR q
  if let some args ← atomArgs? q then
    if ← args.allM propFree then return none
    return some m!"the terms of {← ppExpr q} have a proposition in them"
  let q ← headForm q
  if q.isConstOf ``True || q.isConstOf ``False then return none
  if let some args ← atomArgs? q then
    if ← args.allM propFree then return none
    return some m!"the terms of {← ppExpr q} have a proposition in them"
  if q.isAppOfArity ``Or 2 then
    if let some m ← negatableProblem? steps xs q.appFn!.appArg! then return some m
    return ← negatableProblem? steps xs q.appArg!
  return some m!"it negates {← ppExpr q}, which PILean does not read under a negation"

end

/-- Whether the proposition `p` has a part that names the figure `fig` and is free of hypotheses
(`plainProblem?`), and else why the first part that names it is not. The parts of `p` are the
parts of its conjuncts and of the fields of a structure of propositions (an inductive proposition
with one constructor, no indices and only propositions as fields, such as `Iff` or `HideHyp P`
for a structure `HideHyp`), with `p` reduced at its head (`headForm`). Any other proposition is one
part. -/
partial def partProblem? (fig : Name) (steps : IO.Ref Nat) (xs : Array Expr) (p : Expr) :
    MetaM (Bool × Option MessageData) := do
  steps.modify (· + 1)
  if (← steps.get) > maxScanSteps then
    return (false, some m!"it has more than {maxScanSteps} propositions to examine")
  let p ← headForm p
  if let some (a, b) := p.and? then
    let (clean, w) ← partProblem? fig steps xs a
    if clean then return (true, none)
    let (clean', w') ← partProblem? fig steps xs b
    return (clean', if clean' then none else w <|> w')
  if p.not?.isNone then
    if let .const n us := p.getAppFn then
      if let some (.inductInfo iv) := (← getEnv).find? n then
        if iv.numCtors == 1 && iv.numIndices == 0 && p.getAppNumArgs == iv.numParams then
          let cInfo ← getConstInfoCtor iv.ctors[0]!
          let cType ← instantiateForall (cInfo.type.instantiateLevelParams cInfo.levelParams us)
            p.getAppArgs
          let split ← forallBoundedTelescope cType cInfo.numFields fun ys _ => do
            let tys ← ys.mapM inferType
            unless ← tys.allM isProp do return none
            -- the fields are propositions about the parameters only when no field mentions another
            if tys.any (·.hasAnyFVar fun f => ys.contains (.fvar f)) then return none
            return some tys
          if let some tys := split then
            let mut why : Option MessageData := none
            for ty in tys do
              let (clean, w) ← partProblem? fig steps xs ty
              if clean then return (true, none)
              why := why <|> w
            return (false, why)
  unless p.getUsedConstants.contains fig do return (false, none)
  match ← plainProblem? steps [] xs p with
  | none => return (true, none)
  | some m => return (false, some m)

/-- The leading binders of `type` opened, each definition at the head unfolded first
(`headForm`), and `k` applied to the variables and the rest. -/
partial def withLeadingBinders {α : Type} (type : Expr) (xs : Array Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  match ← headForm type with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x => withLeadingBinders (b.instantiate1 x) (xs.push x) k
  | e => k xs e

/-- What makes the theorem `thm` a theorem under hypotheses about the figure `fig`, if anything.
These conditions make it one:

* Its leading binders are a condition, with every definition at the head of the statement unfolded
  (`leadingBinderProblem?` with `unfold`).
* No part of the statement under those binders names the figure and is in the grammar of parts
  free of hypotheses (`partProblem?`, `plainProblem?`). The parts are the conjuncts and the fields
  of a structure of propositions. A part outside the grammar may have no hypothesis in fact: the
  check errs toward the class `conditional`.

It throws when the statement cannot be reduced (`headForm`). -/
def conditionProblem? (fig thm : Name) : MetaM (Option MessageData) := do
  let some info := (← getEnv).find? thm | return some m!"unknown declaration {thm}"
  let type ← ruleStatement info.type
  if let some m ← leadingBinderProblem? type (unfold := true) then return some m
  let steps ← IO.mkRef 0
  withLeadingBinders type #[] fun xs body => do
    let (clean, why) ← partProblem? fig steps xs body
    if clean then return none
    return some (why.getD m!"no part of its statement names {fig}")

/-! ### The class of a linked theorem -/

/-- How the check classifies a theorem linked to a figure. It gives the figure its standing
(`Standing`), in the order `linked`, `partialStatement`, `conditional`. -/
inductive LinkClass where
  /-- An unconditional equation of the figure (`unconditionalProblem?`). -/
  | linked
  /-- No condition in front of the statement and a part that names the figure without a
  hypothesis in it, but not an unconditional equation of the figure. -/
  | partialStatement
  /-- A hypothesis, or a variable over a type not shown to have an element, in front of the
  statement or in every part of it that names the figure (`conditionProblem?`). -/
  | conditional
deriving BEq, Repr, Inhabited

/-- The word of the standing that the class gives (`Standing.word`). -/
def LinkClass.word : LinkClass → String
  | .linked => "linked"
  | .partialStatement => "partial"
  | .conditional => "conditional"

/-- The label of the standing that the class gives (`linkedLabel`, `partialLabel`,
`conditionalLabel`). -/
def LinkClass.label : LinkClass → String
  | .linked => linkedLabel
  | .partialStatement => partialLabel
  | .conditional => conditionalLabel

/-- The class of the theorem `thm` linked to the figure `fig`, with the libraries that `scope`
names trusted, or the reason that no link command links it. The reasons are these:

* it is not a theorem about the figure (`figureTheoremProblem?`)
* the roots that `scope` names cannot be trusted (`namedTrustProblem?`)
* the picture of the figure can differ from its value (`pictureProblem?`, with the modules of
  `trustedModules`)
* its statement cannot be reduced (`headForm`).

Otherwise its class is the first that holds:

* `linked`: it is an unconditional equation of the figure (`unconditionalProblem?`)
* `conditional`: a hypothesis is in front of its statement or in each part that names the figure
  (`conditionProblem?`)
* `partialStatement`: otherwise. -/
def linkClass (fig thm : Name) (scope : TrustScope := {}) :
    MetaM (Except MessageData LinkClass) := do
  if let some m ← figureTheoremProblem? fig thm then return .error m
  if let some m ← namedTrustProblem? (← getEnv) scope fig then
    return .error m!"the libraries that the link of {thm} trusts cannot be trusted: {m}"
  let trusted ← trustedModules scope fig
  if let some m ← pictureProblem? fig trusted scope.renderer then
    return .error m!"{m}. No link command links a theorem to such a figure"
  try
    if (← unconditionalProblem? fig thm trusted).isNone then return .ok .linked
    match ← conditionProblem? fig thm with
    | some _ => return .ok .conditional
    | none => return .ok .partialStatement
  catch e =>
    return .error m!"PILean cannot check the statement of {thm}: {e.toMessageData}"

/-! ### The link commands -/

/-- What a link command records: the figure, the theorem, the libraries that the link trusts and
the instance that drew the figure where the link was made. -/
structure LinkRecord where
  /-- The figure. -/
  fig : Name
  /-- The theorem. -/
  thm : Name
  /-- The module roots that the link names in its clause `trusting`. -/
  trusts : Array Name := #[]
  /-- The constants of the instance of `ToOutputs` that Lean found for the figure where the link
  was made (`instanceConstants`). -/
  renderer : Array Name := #[]
  deriving Inhabited

/-- The links recorded by `figure_links`: a figure and an unconditional equation of it. -/
initialize figureTheoremExt : SimplePersistentEnvExtension LinkRecord (Array LinkRecord) ←
  registerSimplePersistentEnvExtension {
    name := layoutName `PILean.Trust.figureTheoremExt
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- The links recorded by `figure_links_weak`: a figure and a theorem about it that the check
classifies. -/
initialize weakTheoremExt : SimplePersistentEnvExtension LinkRecord (Array LinkRecord) ←
  registerSimplePersistentEnvExtension {
    name := layoutName `PILean.Trust.weakTheoremExt
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- The links to the figure `fig` recorded by `figure_links`, in the environment. -/
def strongLinks (env : Environment) (fig : Name) : Array LinkRecord :=
  (figureTheoremExt.getState env).filter (·.fig == fig)

/-- The links to the figure `fig` recorded by `figure_links_weak`, in the environment. -/
def weakLinks (env : Environment) (fig : Name) : Array LinkRecord :=
  (weakTheoremExt.getState env).filter (·.fig == fig)

/-- The theorems linked to the figure `fig` by `figure_links`, in the environment. -/
def figureTheorems (env : Environment) (fig : Name) : Array Name :=
  (strongLinks env fig).map (·.thm)

/-- The theorems linked to the figure `fig` by `figure_links_weak`, in the environment. -/
def weakTheorems (env : Environment) (fig : Name) : Array Name :=
  (weakLinks env fig).map (·.thm)

/-- The clause `trusting A, B, …` of a link command: the module roots of further libraries whose
code PILean trusts without checking it, for this link only. -/
syntax trustingClause := " trusting " sepBy1(ident, ", ")

/-- `figure_links fig thm` links the theorem `thm` to the figure `fig`, a declaration with the
attribute `@[figure]` (of this module or an imported one). The command fails, and with it the
build, unless the check classifies `thm` as `linked` (`linkClass`):

* `thm` is a theorem about the figure (`figureTheoremProblem?`). It is free of `sorry` and of
  axioms other than `propext`, `Classical.choice` and `Quot.sound`. Its statement names the figure
  itself.
* `thm` is an unconditional equation of the figure (`unconditionalProblem?`). Its statement has no
  hypothesis. Each of its leading variables ranges over a type with an instance of `Nonempty` or
  `Inhabited`. It states `fig = t`, and it writes out `t` down to the definitions of trusted
  libraries.

PILean trusts the code of Lean's own libraries and of PILean's library. `figure_links fig thm
trusting Mathlib` also trusts the modules of the root `Mathlib` (`namedTrustProblem?`). The figure's
records and pages name each library that a link trusts. When the command fails, the message names
the class that `figure_links_weak` would give the theorem. What the rest of the statement says is
not checked. -/
syntax (name := figureLinks) "figure_links " ident ppSpace ident (trustingClause)? : command

/-- `figure_proves fig thm` is the same command as `figure_links fig thm`. -/
syntax (name := figureProves) "figure_proves " ident ppSpace ident (trustingClause)? : command

/-- `figure_links_weak fig thm` links the theorem `thm` to the figure `fig`, a declaration with the
attribute `@[figure]`. The check classifies the theorem (`linkClass`): `linked`, `partial` or
`conditional`. The author does not choose the class. The command fails, and with it the build,
when no class applies: `thm` is not a theorem about the figure (`figureTheoremProblem?`), or the
picture of the figure can differ from its value (`pictureProblem?`). A clause `trusting A, B`
trusts further libraries, as for `figure_links`. -/
syntax (name := figureLinksWeak) "figure_links_weak " ident ppSpace ident (trustingClause)? :
  command

/-- `figure_links_under_hypotheses fig thm` is the same command as `figure_links_weak fig thm`. -/
syntax (name := figureLinksUnderHypotheses)
  "figure_links_under_hypotheses " ident ppSpace ident (trustingClause)? : command

/-- Why `figure_links` refuses the theorem `thm` of the class `c` (not `linked`) for the figure
`fig`, with the modules `trusted` trusted. For a theorem of the class `conditional`, it is the
condition in front of the statement, found with the definitions at its head unfolded when it is
behind one, or the hypothesis in the parts that name the figure (`conditionProblem?`). For another
theorem, it is the reason of `unconditionalProblem?`. -/
def refusal (fig thm : Name) (c : LinkClass) (trusted : Std.HashSet Name) : MetaM MessageData := do
  let fallback := m!"{thm} is not an unconditional equation of {fig}"
  if c == .conditional then
    let some info := (← getEnv).find? thm | return fallback
    let type ← ruleStatement info.type
    if let some m ← leadingBinderProblem? type then
      return m!"the statement of {thm} is not unconditional: {m}"
    if let some m ← leadingBinderProblem? type (unfold := true) then
      return m!"the statement of {thm} is not unconditional once the definitions at its head are \
        unfolded: {m}"
    if let some m ← conditionProblem? fig thm then
      return m!"each part of the statement of {thm} that names {fig} has a hypothesis in it: {m}"
  return (← unconditionalProblem? fig thm trusted).getD fallback

/-- The roots that the optional clause `trusting` of a link command names, in order, each once. -/
def trustingRoots (clause : Syntax) : Array Name :=
  match clause.getOptional? with
  | some c => c[1].getSepArgs.foldl (init := #[]) fun out a =>
    if out.contains a.getId then out else out.push a.getId
  | none => #[]

/-- The figure and the theorem of a link command, checked, with the roots `named` that the link
trusts. The figure must have the attribute `@[figure]` and no marking as an illustration. The check
must classify the theorem (`linkClass`), and as `linked` when `unconditional`. A refusal by
`figure_links` names the class that `figure_links_weak` gives the theorem. The record keeps the
constants of the instance of `ToOutputs` that drew the figure here (`instanceConstants`). -/
def checkLink (fig thm : Ident) (named : Array Name) (unconditional : Bool) :
    TermElabM LinkRecord := do
  let figName ← realizeGlobalConstNoOverloadWithInfo fig
  unless (registeredFigures (← getEnv)).any (·.decl == figName) do
    throwErrorAt fig "{figName} does not have the attribute @[figure]"
  if (registeredFigures (← getEnv)).any (fun r => r.decl == figName && r.illustration) then
    throwErrorAt fig "{figName} is marked @[figure illustration]; a figure with a linked \
      theorem is not an illustration: remove the marking"
  let thmName ← realizeGlobalConstNoOverloadWithInfo thm
  let scope : TrustScope := { named }
  match ← linkClass figName thmName scope with
  | .error msg => throwErrorAt thm msg
  | .ok .linked => pure ()
  | .ok c =>
    if unconditional then
      let trusted ← trustedModules scope figName
      throwErrorAt thm m!"{← refusal figName thmName c trusted}. figure_links_weak links it with \
        the label \"{c.label}\""
  let renderer ← match ← rendererInstance ``ToOutputs figName with
    | .ok inst => pure (instanceConstants (← getEnv) inst)
    | .error m => throwErrorAt fig m
  return { fig := figName, thm := thmName, trusts := named, renderer }

/-- The elaborator of `figure_links` and `figure_proves`. -/
@[command_elab figureLinks, command_elab figureProves]
def elabFigureLinks : Lean.Elab.Command.CommandElab := fun stx => do
  let link ← Lean.Elab.Command.liftTermElabM
    (checkLink ⟨stx[1]⟩ ⟨stx[2]⟩ (trustingRoots stx[3]) true)
  modifyEnv fun env => figureTheoremExt.addEntry env link

/-- The elaborator of `figure_links_weak` and `figure_links_under_hypotheses`. -/
@[command_elab figureLinksWeak, command_elab figureLinksUnderHypotheses]
def elabFigureLinksWeak : Lean.Elab.Command.CommandElab := fun stx => do
  let link ← Lean.Elab.Command.liftTermElabM
    (checkLink ⟨stx[1]⟩ ⟨stx[2]⟩ (trustingRoots stx[3]) false)
  modifyEnv fun env => weakTheoremExt.addEntry env link

/-! ### The pins of a figure, written by a command -/

/-- The key of the annotation (`Expr.mdata`) that `figure_pins%` puts around the pins it writes,
with their number. A figure's page reads it to show the pins folded. -/
def figurePinsKey : Name := `pilean.figurePins

/-- The definitions that a statement must pin for the figure `fig`, with the modules `trusted`
trusted (`trustedModules`), in a fixed order, each with the universe levels of its first use: the
definitions outside `trusted` that need a pin (`needsPin`) and that the value of `fig` uses,
directly or through the values of other such definitions. The order is that of a walk in breadth
from the value of `fig`, each value's constants in the order `Expr.getUsedConstants` gives them.
`fig` itself is not among them. -/
def figurePinTargets (fig : Name) (trusted : Std.HashSet Name) :
    MetaM (Array (Name × List Level)) := do
  let env ← getEnv
  let some info := env.find? fig | throwError "unknown declaration {fig}"
  let some v := info.value? (allowOpaque := true) | throwError "{fig} has no value"
  let mut out : Array (Name × List Level) := #[]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert fig
  let mut todo : Array Expr := #[v]
  let mut i := 0
  while h : i < todo.size do
    let e := todo[i]
    i := i + 1
    for d in e.getUsedConstants do
      if seen.contains d then continue
      seen := seen.insert d
      if trusted.contains (declModule env d) || !(← needsPin d) then continue
      let us := match e.find? (·.isConstOf d) with
        | some (.const _ us) => us
        | _ => []
      let some dInfo := env.find? d | continue
      let some dv := dInfo.value? (allowOpaque := true) |
        throwError "{d} has no value that a pin could state"
      unless dInfo.levelParams.length == us.length do
        throwError "{d} is used at universe levels that PILean cannot read"
      out := out.push (d, us)
      todo := todo.push (dv.instantiateLevelParams dInfo.levelParams us)
  return out

/-- `figure_pins% fig` is the conjunction `c₁ = v₁ ∧ … ∧ cₙ = vₙ` of the pins of the figure
`fig`: each definition `cᵢ` outside the trusted libraries that the figure's value uses, directly
or not, and that needs a pin, with its value `vᵢ` as the kernel checked it (`figurePinTargets`).
It is `True` when there is none. A clause `trusting A, B` trusts further libraries, as for
`figure_links`, so their definitions are not pinned.

An author writes `theorem t : fig = … ∧ figure_pins% fig := ⟨rfl, by figure_pins⟩`. The statement
that the kernel checks holds every pin written out, and `figure_links` reads them as it reads pins
written by hand. A figure's page shows them folded, with their number. -/
syntax (name := figurePinsTerm) "figure_pins% " ident (trustingClause)? : term

/-- The elaborator of `figure_pins%`. -/
@[term_elab figurePinsTerm]
def elabFigurePins : TermElab := fun stx _ => do
  let fig ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let named := trustingRoots stx[2]
  if let some m ← namedTrustProblem? (← getEnv) { named } fig then
    throwErrorAt stx[2] "figure_pins%: the libraries of the clause cannot be trusted: {m}"
  let trusted ← trustedModules { named } fig
  let targets ← figurePinTargets fig trusted
  let env ← getEnv
  let mut eqs : Array Expr := #[]
  for (c, us) in targets do
    let some info := env.find? c | throwError "unknown declaration {c}"
    let some v := info.value? (allowOpaque := true) | throwError "{c} has no value"
    eqs := eqs.push (← mkEq (.const c us) (v.instantiateLevelParams info.levelParams us))
  let conj := match eqs.back? with
    | none => mkConst ``True
    | some last => eqs.pop.foldr (fun e acc => mkAnd e acc) last
  return .mdata (KVMap.empty.insert figurePinsKey (.ofNat targets.size)) conj

/-- The proof of a conjunction of pins `c₁ = v₁ ∧ … ∧ cₙ = vₙ` (or of `True`), each `vᵢ` the
value of `cᵢ`, as `figure_pins%` writes it: `⟨rfl, …, rfl⟩`. The kernel checks each `rfl` by
unfolding `cᵢ`, also where the elaborator would not unfold it. -/
partial def pinsProof (goal : Expr) : MetaM Expr := do
  let goal ← whnfR goal
  if goal.isConstOf ``True then return mkConst ``True.intro
  if let some (a, b) := goal.and? then
    return mkApp4 (mkConst ``And.intro) a b (← pinsProof a) (← pinsProof b)
  let some (ty, lhs, _) := goal.eq? | throwError "figure_pins: {goal} is not a pin"
  return mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty lhs

/-- `figure_pins` proves the conjunction that `figure_pins%` writes (`pinsProof`). -/
elab "figure_pins" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (← pinsProof (← instantiateMVars (← g.getType)))
  Lean.Elab.Tactic.replaceMainGoal []

/-- `#assert_figures_pinned A B … except M N …` fails unless two conditions hold:

* For every figure in scope, every theorem linked to it by `figure_links` determines its whole value
  (`figurePinProblem?`). The definitions that must be pinned are those outside the modules that the
  link trusts (`trustedModules`), as for `figure_links`.
* At least one such link is checked.

A figure is in scope when it is declared in a module whose name starts with `A`, `B`, …. The figures
`M`, `N`, … and the figures of the modules named `M`, `N`, … are not in scope. The command walks
the links of the environment, not a list of names. -/
syntax (name := assertFiguresPinned)
  "#assert_figures_pinned" (ppSpace ident)+ (" except" (ppSpace ident)+)? : command

/-- The elaborator of `#assert_figures_pinned`. -/
@[command_elab assertFiguresPinned]
def elabAssertFiguresPinned : Lean.Elab.Command.CommandElab := fun stx => do
  let roots := stx[1].getArgs.map (·.getId)
  let skip := if stx[2].getNumArgs == 0 then #[] else stx[2][1].getArgs.map (·.getId)
  let env ← getEnv
  let mut checked := 0
  let mut bad : Array MessageData := #[]
  for l in figureTheoremExt.getState env do
    let m := declModule env l.fig
    if !roots.any (·.isPrefixOf m) || skip.contains m || skip.contains l.fig then continue
    checked := checked + 1
    let msg? ← Lean.Elab.Command.liftTermElabM do
      if let some why ← namedTrustProblem? env { named := l.trusts } l.fig then
        return some why
      let trusted ← trustedModules { named := l.trusts } l.fig
      figurePinProblem? (!trusted.contains ·) l.fig l.thm
    if let some msg := msg? then bad := bad.push m!"{l.fig}: {msg}"
  unless bad.isEmpty do
    throwError "linked theorems that do not determine their figure:\
      {indentD (MessageData.joinSep bad.toList "\n")}"
  if checked == 0 then throwError "no link from a figure of {roots} was checked"

/-! ### The axioms of a package -/

/-- The declarations of the environment whose module (`declModule`, the current module included)
satisfies `inScope`. Each is paired with each axiom outside `allowedAxioms` that it declares or
depends on:

* An `axiom` is reported with itself, whether anything uses it or not.
* Every other declaration is reported with each axiom that `collectAxioms` finds it depends on.
  These declarations are theorems, definitions or opaque constants, inductive types, constructors,
  recursors and quotient constants. -/
def nonStandardAxioms (inScope : Name → Bool) : CoreM (Array (Name × Name)) := do
  let env ← getEnv
  let decls := env.constants.fold (init := #[]) fun acc c info =>
    if inScope (declModule env c) then acc.push (c, info) else acc
  let mut bad := #[]
  for (c, info) in decls do
    match info with
    | .axiomInfo _ =>
      unless allowedAxioms.contains c do bad := bad.push (c, c)
    | _ =>
      for a in ← collectAxioms c do
        unless allowedAxioms.contains a do bad := bad.push (c, a)
  return bad

/-- `#assert_standard_axioms A B …` fails unless two conditions hold:

* No declaration of the imported modules (and of this one) whose module names start with `A`, `B`, …
  is an axiom. Also, no such declaration depends on an axiom other than those of `allowedAxioms`.
* Each prefix has at least one theorem.

It walks the modules, not a list of names. Thus a declaration added later is covered without an
addition to a list. An `axiom` declared in one of them is reported whether anything uses it or not.
-/
elab "#assert_standard_axioms " roots:(ppSpace ident)+ : command => do
  let env ← getEnv
  let roots := roots.map (·.getId)
  for r in roots do
    let found := env.constants.fold (init := false) fun acc c info =>
      acc || (info matches .thmInfo _ && r.isPrefixOf (declModule env c))
    unless found do
      throwError "no theorem found in the modules of {r}: nothing was checked"
  let bad ← Lean.Elab.Command.liftCoreM (nonStandardAxioms fun m => roots.any (·.isPrefixOf m))
  unless bad.isEmpty do
    let lines := bad.toList.map fun (c, a) =>
      if c == a then m!"the axiom {a} is declared" else m!"{c} depends on the axiom {a}"
    throwError "declarations with a non-standard axiom:{indentD (MessageData.joinSep lines "\n")}"

/-- The modules below the folder `dir`: one name for each `.lean` file. Each name has `pre` as the
first component, and the names of the folders and the file below `dir` after it. -/
partial def modulesBelow (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← modulesBelow e.path (pre.str e.fileName))
    else if e.fileName.endsWith ".lean" then
      out := out.push (pre.str (e.fileName.dropEnd 5).toString)
  return out

/-- The modules below the folder `dir` (named from `pre`, as in `modulesBelow`) that are not in
`known`. -/
def unknownModules (dir : System.FilePath) (pre : Name) (known : Array Name) :
    IO (Array Name) := do
  return (← modulesBelow dir pre).filter (!known.contains ·)

/-- The folder that the module `m` is found from, given its source file `file`. It is `file` without
its last `n` components, where `n` is the number of components of `m`. For example, `a/b/A/B.lean`
for `A.B` gives `a/b`, and a relative `A/B.lean` gives `.`. -/
def sourceRoot (file : System.FilePath) (m : Name) : System.FilePath :=
  m.components.foldl (init := file) fun p _ =>
    match p.parent with
    | some q => if q.toString.isEmpty then "." else q
    | none => "."

/-- `#assert_modules_imported A` fails unless every `.lean` file below the folder `A` is the current
module or a module that it imports, directly or not. Thus no module of the folder is outside the
checks that run in the current module, such as `#assert_standard_axioms A`. The folder is found next
to the current module's own source tree (`sourceRoot`). Thus the check does not depend on the
directory that Lean runs in. -/
elab "#assert_modules_imported " root:ident : command => do
  let env ← getEnv
  let r := root.getId
  let dir := sourceRoot (← getFileName) env.mainModule / r.toString
  if (← modulesBelow dir r).isEmpty then throwError "no module found below the folder {dir}"
  let missing ← unknownModules dir r (env.header.moduleNames.push env.mainModule)
  unless missing.isEmpty do
    throwError "modules that are not imported, and so not checked: {missing}"

/-! ### `figures%` -/

/-- The records of the environment sorted by module and then declaration name, each once. -/
def sortedFigures (env : Environment) : Array FigureRecord :=
  let lt := fun (a b : FigureRecord) =>
    (Ordering.then (compare a.module.toString b.module.toString)
      (compare a.decl.toString b.decl.toString)) == .lt
  (registeredFigures env).qsort lt |>.foldl (init := #[]) fun out r =>
    match out.back? with
    | some p => if p.module == r.module && p.decl == r.decl then out else out.push r
    | none => out.push r

/-- Two registered figures among `figs` that are different declarations whose names are written
alike (`Name.toString`), if there are two. Lean writes a component that holds `»` as it is, so the
name with the one component `«x y»` and a name whose last component is the text `«x y»` are
written alike, and so are `«?a».b` and `«?a.b»`. A record, a page and a line of the audit name a
figure by that text, so a table of figures with two such figures is refused. -/
def figuresAlike? (figs : Array FigureRecord) : Option (FigureRecord × FigureRecord) := Id.run do
  let mut seen : Std.HashMap String FigureRecord := {}
  for r in figs do
    match seen[r.decl.toString]? with
    | some q => if q.decl != r.decl then return some (q, r)
    | none => seen := seen.insert r.decl.toString r
  return none

/-- Throws when two registered figures of the environment are written alike (`figuresAlike?`). -/
def checkFiguresAlike (figs : Array FigureRecord) : MetaM Unit := do
  if let some (a, b) := figuresAlike? figs then
    throwError "the figures of the modules {a.module} and {b.module} are different declarations \
      whose names are written alike, {a.decl.toString}. PILean refuses a table of figures with \
      them: a record and a page name a figure by that text"

/-- The name of the theorem `t` as a standing records it: its full name, or for a private theorem
the name that its declaration gives it (`privateToUserName?`). -/
def theoremName (t : Name) : String := ((privateToUserName? t).getD t).toString

/-- Two different declarations among `ts` that a standing records under one name (`theoremName`),
if there are two: a private theorem and a public one of that name, or two private theorems of two
modules. -/
def sameRecordedName? (ts : Array Name) : Option (Name × Name) := Id.run do
  let mut seen : Std.HashMap String Name := {}
  for t in ts do
    match seen[theoremName t]? with
    | some u => if u != t then return some (u, t)
    | none => seen := seen.insert (theoremName t) t
  return none

/-- The standing of a registered figure in the current environment, with the module roots that
the links of its theorems trust and the declarations of its theorems. Each theorem linked to it, by
either command, is classified again now (`linkClass`), with the roots that its link names. A theorem
that no class applies to now is left out. The standing is the first of these with a theorem:

* `linked`, with the theorems of the class `linked`
* `partialStatement`, with the theorems of the class `partialStatement`
* `conditional`, with the theorems of the class `conditional`
* otherwise an illustration, marked as the record says, and `refused` when theorems are linked.

The theorems of the other classes are not recorded. The theorems are those of `figure_links` in
the order of its links, then those of `figure_links_weak` in the order of its links, each once. The
standing records each by `theoremName`; the declarations are the theorems themselves, by full name,
in the same order, so the name at each place of the standing is `theoremName` of the declaration at
that place. The roots are those of the links of the recorded theorems, in order, each once.

A standing names a theorem by a text, and that text must be the name of one declaration. So it
throws when two different theorems linked to the figure, whatever their classes, have one recorded
name (`sameRecordedName?`).

For each link, the instance of `ToOutputs` that Lean finds here must be the instance that it found
where the link was made (`LinkRecord.renderer`). Otherwise it throws: a scoped, local or other
instance here would draw another picture than the one that the link was checked for. -/
def figureStandingDecls (r : FigureRecord) : MetaM (Standing × Array Name × Array Name) := do
  let env ← getEnv
  let here ← rendererInstance ``ToOutputs r.decl
  let mut found : Array (LinkClass × Name × Array Name) := #[]
  let links := strongLinks env r.decl ++ weakLinks env r.decl
  if let some (a, b) := sameRecordedName? (links.map (·.thm)) then
    throwError "the figure {r.decl} has links to two theorems, {a} and {b}, that a standing \
      records under the one name {theoremName a}. PILean refuses a figure with such links: the \
      name in a record must be the name of one declaration"
  for l in links do
    let inst ← match here with
      | .ok inst => pure (instanceConstants env inst)
      | .error m => throwError "the figure {r.decl}: {m}"
    unless inst == l.renderer do
      throwError "the figure {r.decl} is drawn here by the instance of ToOutputs with the \
        constants {inst}, but where {l.thm} was linked by the instance with the constants \
        {l.renderer}. PILean refuses a table of figures where another instance draws a linked \
        figure"
    match ← linkClass r.decl l.thm { named := l.trusts } with
    | .ok c => found := found.push (c, l.thm, l.trusts)
    | .error _ => pure ()
  let pick := fun (c : LinkClass) => found.filter (·.1 == c)
  let decls := fun (fs : Array (LinkClass × Name × Array Name)) =>
    fs.foldl (init := #[]) fun out f => if out.contains f.2.1 then out else out.push f.2.1
  let roots := fun (fs : Array (LinkClass × Name × Array Name)) =>
    fs.foldl (init := #[]) fun out f =>
      f.2.2.foldl (init := out) fun o n => if o.contains n then o else o.push n
  for c in [LinkClass.linked, .partialStatement, .conditional] do
    let fs := pick c
    unless fs.isEmpty do
      let ds := decls fs
      let names := ds.map theoremName
      let s : Standing ← match c with
        | .linked =>
          let trusted ← trustedModules { named := roots fs } r.decl
          if ← pictureFloating r.decl trusted then pure (.linkedFloating names)
          else pure (.linked names)
        | .partialStatement => pure (.partialStatement names)
        | .conditional => pure (.conditional names)
      return (s, roots fs, ds)
  return (.illustration r.illustration (!links.isEmpty), #[], #[])

/-- The standing of a registered figure in the current environment, with the module roots that
the links of its theorems trust (`figureStandingDecls`). -/
def figureStandingTrust (r : FigureRecord) : MetaM (Standing × Array String) := do
  let (s, roots, _) ← figureStandingDecls r
  return (s, roots.map (·.toString))

/-- How the records and the page name each root of `roots` that the links of a figure trust
(`trustedRootText`): the root, the Lake package recorded in the `.olean` files of its modules, and
the package's source as the workspace's `lake-manifest.json` records it, if it does
(`workspacePackages`). -/
def trustedRootTexts (roots : Array Name) : CoreM (Array String) := do
  let env ← getEnv
  let ws ← workspacePackages
  roots.mapM fun root => do
    let r := root.toString
    let pkg := (env.header.moduleNames.find? (·.getRoot == root)).bind (modulePackage? env)
    let pkgName := pkg.getD "none"
    let src := (ws.find? (plainPackageName ·.1 == plainPackageName pkgName)).bind (·.2.2)
    return trustedRootText r pkgName src

/-- The standing of a registered figure in the current environment (`figureStandingTrust`). -/
def figureStanding (r : FigureRecord) : MetaM Standing :=
  return (← figureStandingTrust r).1

/-- The term that builds the standing `s`. -/
def quoteStanding (s : Standing) : TermElabM Term :=
  let names := fun (ts : Array String) => ts.map fun t => (quote t : Term)
  match s with
  | .linked ts => `(PILean.Trust.Standing.linked #[$(names ts),*])
  | .linkedFloating ts => `(PILean.Trust.Standing.linkedFloating #[$(names ts),*])
  | .partialStatement ts => `(PILean.Trust.Standing.partialStatement #[$(names ts),*])
  | .conditional ts => `(PILean.Trust.Standing.conditional #[$(names ts),*])
  | .illustration m r => `(PILean.Trust.Standing.illustration $(quote m) $(quote r))

/-- The term of the outputs of the registered figure `r` by the class `cls` (`ToOutputs`, or a
site's class whose method is `method`), with the instance that Lean finds here, written into the
term. Thus the instance that the check saw is the instance that draws the figure. -/
def outputsTerm (cls method : Name) (r : FigureRecord) : TermElabM Term := do
  let some info := (← getEnv).find? r.decl | throwError "unknown declaration {r.decl}"
  match ← rendererInstance cls r.decl with
  | .error m => throwError "the figure {r.decl}: {m}"
  | .ok inst =>
    let fig := Lean.mkConst r.decl (info.levelParams.map fun _ => Level.zero)
    exprToSyntax (mkAppN (Lean.mkConst method) #[info.type, inst, fig])

/-- `figures%` is the `Array PILean.Trust.FigureEntry` of every declaration with the attribute
`figure` in the imported modules and the current one so far. It is sorted by module and then name.
The outputs of each carry its standing, the libraries that its links trust with their Lake packages
(`figureStandingTrust`, `trustedRootTexts`) and the checker (`checkerId`). Each figure is drawn by
the instance of `ToOutputs` that Lean finds here, which must be the instance that each of its
accepted links was checked with. A picture of the standing `linked` or `linked-floating` whose
compiled code here gives another picture than the kernel's term of its value fails the term
(`compiledPictureProblem?`). -/
syntax (name := figuresTerm) "figures%" : term

/-- The elaborator of `figures%`. -/
@[term_elab figuresTerm]
def elabFigures : TermElab := fun _ expected? => do
  let env ← getEnv
  unless (pendingExt.getState env).isEmpty do
    throwError "figures%: the declaration {(pendingExt.getState env)[0]!} has no source position"
  checkFiguresAlike (sortedFigures env)
  let entries ← (sortedFigures env).mapM fun r => do
    if let some m ← figureCodeProblem? r.decl then
      throwError "figures%: the picture of {r.decl} is not drawn from the value that the kernel \
        checked: {m}"
    let (s, trusted, _) ← figureStandingDecls r
    if s matches .linked _ | .linkedFloating _ then
      if let some m ← compiledPictureProblem? r.decl then
        throwError "figures%: the picture of {r.decl} has the standing {s.word}, but {m}"
    let standing ← quoteStanding s
    let outputs ← outputsTerm ``ToOutputs ``ToOutputs.outputs r
    let trusted := (← trustedRootTexts trusted).map fun t => (quote t : Term)
    `(PILean.Trust.FigureEntry.mk
        (PILean.Trust.SourceData.mk $(quote r.module.toString) $(quote r.decl.toString)
          $(quote r.file) $(quote r.line) $(quote r.column) $(quote r.sourceHash))
        (fun _ => PILean.Trust.withStandingUnchecked $standing $outputs #[$trusted,*]
          $(quote checkerId)))
  elabTerm (← `(show Array PILean.Trust.FigureEntry from #[$entries,*])) expected?

end PILean.Trust
