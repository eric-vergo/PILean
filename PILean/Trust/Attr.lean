/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILean.Trust.Fingerprint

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
with (`figureStandingTrust`).

`#assert_standard_axioms A` checks the axioms of every declaration of the modules whose names start
with `A`. It walks the modules, not a list of names. `#assert_modules_imported A` checks that every
file below the folder `A` is among the modules that such a check sees. A package that builds on
PILean can run both on its own modules.

This is the only part of `PILean` that imports `Lean`. The library proper does not import it.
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

/-- The registered declarations: the entries of this module and of every import. -/
initialize figureExt : SimplePersistentEnvExtension FigureRecord (Array FigureRecord) ←
  registerSimplePersistentEnvExtension {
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

/-- What `isToolchainModule` found for each module, by name. -/
initialize toolchainModuleCache : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- True if the module `m` is a module of Lean's own libraries. Its root is one of
`toolchainRoots`, it is an imported module, no Lake package built it (`modulePackage?`), and its
`.olean` file is in the library folder of the toolchain that runs. A package that names one of its
modules `Lean.Evil` or `Std.Evil` fails the last two conditions. -/
def isToolchainModule (env : Environment) (m : Name) : IO Bool := do
  unless toolchainRoots.contains m.getRoot do return false
  if (env.getModuleIdx? m).isNone || (modulePackage? env m).isSome then return false
  if let some b := (← toolchainModuleCache.get)[m]? then return b
  let b ← (modToFilePath (← getLibDir (← getBuildDir)) m "olean").pathExists
  toolchainModuleCache.modify (·.insert m b)
  return b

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
* All its modules come from one Lake package (`modulePackage?`).
* That package is not the package of the figure's module or of the current module. The author's
  own code is checked, not trusted.
* Every module of that package in the environment has a named root.

A package that names a module `Mathlib.Evil` puts that module in its own package, so the root
`Mathlib` would come from two packages. -/
def namedTrustProblem? (env : Environment) (scope : TrustScope) (fig : Name) :
    Option MessageData := Id.run do
  let own := [modulePackage? env (declModule env fig), env.getModulePackage?]
  for r in scope.named do
    if toolchainRoots.contains r || libraryRoots.contains r then
      return some m!"{r} is a root of Lean's own libraries or of PILean's library, which PILean \
        trusts without a clause"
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
  return none

/-- The modules whose code a check of the figure `fig` trusts: the modules of Lean's own libraries
(`isToolchainModule`), the modules of PILean's library (`libraryRoots`, in PILean's own Lake
package), the modules of the renderer's package (`TrustScope.renderer`) and the modules of the roots
that `scope` names. The module of the figure and the current module are never trusted. The caller
first checks the named roots (`namedTrustProblem?`). -/
def trustedModules (scope : TrustScope) (fig : Name) : CoreM (Std.HashSet Name) := do
  let env ← getEnv
  let pilean := pileanPackage? env
  let rmod := declModule env scope.renderer
  let rpkg := modulePackage? env rmod
  let figMod := declModule env fig
  let mut out : Std.HashSet Name := {}
  for m in env.header.moduleNames do
    if m == figMod then continue
    let pkg := modulePackage? env m
    let ok ← if toolchainRoots.contains m.getRoot then isToolchainModule env m
      else pure ((pkg.isSome && pkg == pilean && libraryRoots.contains m.getRoot) ||
        (rpkg.isSome && pkg == rpkg && m.getRoot == rmod.getRoot) ||
        scope.named.contains m.getRoot)
    if ok then out := out.insert m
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

/-- The reason that the code which runs for `c` can differ from the value that the kernel checked
(`implementationProblem?`), except for a constructor index as Lean makes it (`isLeanCtorIdx`). -/
def runProblem? (c : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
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

/-- The reason that `type` is not known to have an element, if there is one. It has one by an
instance that instance synthesis finds: an instance of `Nonempty type`, or of `Inhabited type`,
which gives one. The variables `xs` are the binders in front of `type`. Two checks of the instance
term follow:

* it passes `elementProblem?`: no unsafe constant, no `partial def` outside Lean's own libraries, no
  `sorry` and no axiom other than `allowedAxioms`, directly or through the constants it uses
* the kernel accepts it as a safe definition of `Nonempty type`, closed over `xs`
  (`kernelAccepts`).

A failure or a timeout of the synthesis is a reason. -/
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
  let e ← withTransparency .all (whnf e)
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

/-- True if the constant `c` is one that a pin must give the value of, when its module is not
trusted. It must be a definition, an opaque constant or an axiom whose type is not a proposition.
Lean makes some definitions from the declaration of a type or of a `match`, and the kernel
determines them from it. These need no pin: matchers (`isMatcher`), auxiliary recursors such as
`casesOn` (`isAuxRecursor`), projections, `noConfusion` constructions and constructor indices as
Lean makes them (`isLeanCtorIdx`, or `I.ctorIdx` of a type with one constructor, whose value is
`0`). The check is by structure, not by name: a private definition, or a definition named
`proof_1`, `eq_2` or `helper.match_3`, needs a pin. Inductive types, constructors and recursors are
determined by their declarations. A proof does not change a value. -/
def needsPin (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some info := env.find? c | return false
  unless info matches .defnInfo _ || info matches .opaqueInfo _ || info matches .axiomInfo _ do
    return false
  if isAuxRecursor env c || isNoConfusion env c || env.isProjectionFn c then return false
  if (← isMatcher c) then return false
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
  return !(← isProp info.type)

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
  if let some m ← figurePinProblem? (!trusted.contains ·) fig thm then
    return some m!"the value of {fig} in {thm} is not written out down to the definitions of \
      trusted libraries: {m}"
  return none

/-! ### Hypotheses inside a statement -/

/-- The most propositions that `hypothesisIn?` and `cleanPartProblem?` examine in one statement.
A statement with more is classified `conditional`. -/
def maxScanSteps : Nat := 4096

/-- The inductive proposition at the head of `p`, with its arguments, if the scan reads the fields
of its constructors. It is an inductive type of propositions with no indices that is not recursive
and is not `Iff`. Examples are `And`, `Or`, `Exists`, `True`, `False` and a structure of
propositions. -/
def readableInductive? (p : Expr) : MetaM (Option (InductiveVal × List Level × Array Expr)) := do
  let .const n us := p.getAppFn | return none
  if n == ``Iff then return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.numIndices != 0 || info.isRec || info.isUnsafe || p.getAppNumArgs != info.numParams then
    return none
  return some (info, us, p.getAppArgs)

/-- The types of the fields of the constructor `c` of the inductive type `info`, applied to the
universe levels `us` and the parameters `params`, given to `k` with the fields as local variables
(`ys`). -/
def withCtorFields {α : Type} (c : Name) (us : List Level) (params : Array Expr)
    (k : Array Expr → MetaM α) : MetaM α := do
  let cInfo ← getConstInfoCtor c
  let cType ← inferType (mkAppN (mkConst c us) params)
  forallBoundedTelescope cType cInfo.numFields fun ys _ => k ys

/-- True if the term `e` may be a proposition, so that `hypothesisIn?` reads it: a universal
quantifier, or an application of a constant whose type ends in `Prop`. A cheap test before
`isProp`. -/
def maybeProp (e : Expr) : MetaM Bool := do
  if e.isForall then return true
  let .const c _ := e.getAppFn | return false
  let some info := (← getEnv).find? c | return false
  return info.type.getForallBody.isProp

mutual

/-- The first hypothesis in the proposition `p`, if there is one, and whether `p` names the figure
`fig`. `xs` are the variables in context, and `pos` is false inside an odd number of negations. The
scan reduces each proposition at its head (`headForm`) and reads it:

* A negation `¬ q`: `q` is read with `pos` inverted.
* An implication `d → b` with `pos`: `d` is a hypothesis. Without `pos`, the negation of `d → b` is
  `d ∧ ¬ b`, so `d` is read with `pos` and `b` without.
* A universal quantifier `∀ x : T, b` with `pos`: a hypothesis unless `T` is known to have an
  element (`noElementReason?`). Then `b` is read.
* `a ↔ b`: `a` and `b` are read with `pos`. An equivalence is not a hypothesis.
* An inductive proposition that `readableInductive?` accepts (`∧`, `∨`, `∃`, a structure of
  propositions): the fields of its constructors that are propositions are read.
* Any other proposition, such as an equation: every proposition inside it, at any depth, is read
  with `pos` (`hypothesisInside?`). Thus `(False → P) = True` has the hypothesis `False`.

After `maxScanSteps` propositions, the statement counts as one with a hypothesis. -/
partial def hypothesisIn? (fig : Name) (steps : IO.Ref Nat) (pos : Bool) (xs : Array Expr)
    (p : Expr) : MetaM (Option MessageData × Bool) := do
  steps.modify (· + 1)
  if (← steps.get) > maxScanSteps then
    return (some m!"it has more than {maxScanSteps} propositions to examine", true)
  let p ← headForm p
  let names := p.getUsedConstants.contains fig
  let join := fun (r : Option MessageData × Bool) => (r.1, r.2 || names)
  if let some q := p.not? then return join (← hypothesisIn? fig steps (!pos) xs q)
  match p with
  | .forallE n d b bi =>
    if ← isProp d then
      if pos then return (some m!"it has the hypothesis {← ppExpr d}", names)
      let r ← hypothesisIn? fig steps true xs d
      if r.1.isSome then return join r
      return ← withLocalDecl n bi d fun x => do
        let r' ← hypothesisIn? fig steps false (xs.push x) (b.instantiate1 x)
        return (r'.1, r.2 || r'.2 || names)
    if pos then
      if let some why ← noElementReason? xs d then
        return (some m!"it has the variable {n.eraseMacroScopes} over {← ppExpr d}, which is not \
          known to have an element: {why}", names)
    withLocalDecl n bi d fun x => return join (← hypothesisIn? fig steps pos (xs.push x)
      (b.instantiate1 x))
  | _ =>
    if p.isAppOfArity ``Iff 2 then
      let r ← hypothesisIn? fig steps true xs p.appFn!.appArg!
      if r.1.isSome then return join r
      let r' ← hypothesisIn? fig steps true xs p.appArg!
      return (r'.1, r.2 || r'.2 || names)
    let some (info, us, params) ← readableInductive? p |
      return (← hypothesisInside? fig steps pos xs p, names)
    let mut out : Option MessageData × Bool := (none, names)
    for c in info.ctors do
      let r ← withCtorFields c us params fun ys => do
        let mut acc : Option MessageData × Bool := (none, false)
        for y in ys do
          let ty ← inferType y
          if ← isProp ty then
            let r ← hypothesisIn? fig steps pos (xs ++ ys) ty
            acc := (acc.1 <|> r.1, acc.2 || r.2)
            if acc.1.isSome then break
        return acc
      out := (out.1 <|> r.1, out.2 || r.2)
      if out.1.isSome then break
    return out

/-- The first hypothesis in a proposition inside the term `e`, at any depth: in its arguments, the
bodies of its `fun`s, its projections and its annotations (`hypothesisIn?` on each subterm that is a
proposition, `maybeProp`). `e` itself is not read. -/
partial def hypothesisInside? (fig : Name) (steps : IO.Ref Nat) (pos : Bool) (xs : Array Expr)
    (e : Expr) : MetaM (Option MessageData) := do
  let visit := fun (a : Expr) (xs : Array Expr) => do
    if (← maybeProp a) && (← isProp a) then return (← hypothesisIn? fig steps pos xs a).1
    hypothesisInside? fig steps pos xs a
  match e with
  | .app .. =>
    for a in e.getAppArgs do
      if let some m ← visit a xs then return some m
    return none
  | .lam n d b bi => withLocalDecl n bi d fun x => visit (b.instantiate1 x) (xs.push x)
  | .letE _ _ v b _ => visit (b.instantiate1 v) xs
  | .mdata _ b => visit b xs
  | .proj _ _ b => visit b xs
  | _ => return none

end

/-- Whether the proposition `p` has a part that names the figure `fig` and has no hypothesis in it
(`hypothesisIn?`), and else the hypothesis of the first part that names it. The parts of `p` are
the parts of its conjuncts and of the fields of a structure of propositions, with `p` reduced at its
head (`headForm`): the inductive propositions of one constructor that `readableInductive?` accepts,
such as `∧`, `∃` and `HideHyp P` for a structure `HideHyp`. Any other proposition is one part, with
its leading binders. -/
partial def cleanPartProblem? (fig : Name) (steps : IO.Ref Nat) (xs : Array Expr) (p : Expr) :
    MetaM (Bool × Option MessageData) := do
  steps.modify (· + 1)
  if (← steps.get) > maxScanSteps then
    return (false, some m!"it has more than {maxScanSteps} propositions to examine")
  let p ← headForm p
  if let some (info, us, params) ← readableInductive? p then
    if info.numCtors == 1 && p.not?.isNone then
      return ← withCtorFields info.ctors[0]! us params fun ys => do
        let mut why : Option MessageData := none
        for y in ys do
          let ty ← inferType y
          if ← isProp ty then
            let (clean, w) ← cleanPartProblem? fig steps (xs ++ ys) ty
            if clean then return (true, none)
            why := why <|> w
        return (false, why)
  let (hyp, names) ← hypothesisIn? fig steps true xs p
  if names && hyp.isNone then return (true, none)
  return (false, if names then hyp else none)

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
* No part of the statement under those binders names the figure without a hypothesis in it
  (`cleanPartProblem?`). The parts are the conjuncts and the fields of a structure of propositions.
  A hypothesis is an implication or a variable over a type not known to have an element, at any
  depth inside the part, also inside `∨`, `↔`, `∃` and negations (`hypothesisIn?`).

It throws when the statement cannot be reduced (`headForm`). -/
def conditionProblem? (fig thm : Name) : MetaM (Option MessageData) := do
  let some info := (← getEnv).find? thm | return some m!"unknown declaration {thm}"
  let type ← ruleStatement info.type
  if let some m ← leadingBinderProblem? type (unfold := true) then return some m
  let steps ← IO.mkRef 0
  withLeadingBinders type #[] fun xs body => do
    let (clean, why) ← cleanPartProblem? fig steps xs body
    if clean then return none
    return some (why.getD m!"no part of its statement names {fig} without a hypothesis in it")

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
  if let some m := namedTrustProblem? (← getEnv) scope fig then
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
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- The links recorded by `figure_links_weak`: a figure and a theorem about it that the check
classifies. -/
initialize weakTheoremExt : SimplePersistentEnvExtension LinkRecord (Array LinkRecord) ←
  registerSimplePersistentEnvExtension {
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
      if let some why := namedTrustProblem? env { named := l.trusts } l.fig then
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

/-- The name of the theorem `t` as a standing records it: its full name, or for a private theorem
the name that its declaration gives it (`privateToUserName?`). -/
def theoremName (t : Name) : String := ((privateToUserName? t).getD t).toString

/-- The standing of a registered figure in the current environment, with the module roots that
the links of its theorems trust. Each theorem linked to it, by either command, is classified again
now (`linkClass`), with the roots that its link names. A theorem that no class applies to now is
left out. The standing is the first of these with a theorem:

* `linked`, with the theorems of the class `linked`
* `partialStatement`, with the theorems of the class `partialStatement`
* `conditional`, with the theorems of the class `conditional`
* otherwise an illustration, marked as the record says, and `refused` when theorems are linked.

The theorems of the other classes are not recorded. The theorems are those of `figure_links` in
the order of its links, then those of `figure_links_weak` in the order of its links, each once, by
`theoremName`. The roots are those of the links of the recorded theorems, in order, each once.

For each link, the instance of `ToOutputs` that Lean finds here must be the instance that it found
where the link was made (`LinkRecord.renderer`). Otherwise it throws: a scoped, local or other
instance here would draw another picture than the one that the link was checked for. -/
def figureStandingTrust (r : FigureRecord) : MetaM (Standing × Array String) := do
  let env ← getEnv
  let here ← rendererInstance ``ToOutputs r.decl
  let mut found : Array (LinkClass × String × Array Name) := #[]
  let links := strongLinks env r.decl ++ weakLinks env r.decl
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
    | .ok c => found := found.push (c, theoremName l.thm, l.trusts)
    | .error _ => pure ()
  let pick := fun (c : LinkClass) => found.filter (·.1 == c)
  let names := fun (fs : Array (LinkClass × String × Array Name)) =>
    fs.foldl (init := #[]) fun out f => if out.contains f.2.1 then out else out.push f.2.1
  let roots := fun (fs : Array (LinkClass × String × Array Name)) =>
    fs.foldl (init := #[]) fun out f =>
      f.2.2.foldl (init := out) fun o n => if o.contains n.toString then o else o.push n.toString
  for c in [LinkClass.linked, .partialStatement, .conditional] do
    let fs := pick c
    unless fs.isEmpty do
      let s : Standing := match c with
        | .linked => .linked (names fs)
        | .partialStatement => .partialStatement (names fs)
        | .conditional => .conditional (names fs)
      return (s, roots fs)
  return (.illustration r.illustration (!links.isEmpty), #[])

/-- The standing of a registered figure in the current environment (`figureStandingTrust`). -/
def figureStanding (r : FigureRecord) : MetaM Standing :=
  return (← figureStandingTrust r).1

/-- The theorem linked to the figure `fig`, by either command, whose name a standing records as
`t` (`theoremName`), if there is one. -/
def linkedTheoremNamed? (env : Environment) (fig : Name) (t : String) : Option Name :=
  (figureTheorems env fig ++ weakTheorems env fig).find? (theoremName · == t)

/-- The term that builds the standing `s`. -/
def quoteStanding (s : Standing) : TermElabM Term :=
  let names := fun (ts : Array String) => ts.map fun t => (quote t : Term)
  match s with
  | .linked ts => `(PILean.Trust.Standing.linked #[$(names ts),*])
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
The outputs of each carry its standing and the libraries that its links trust
(`figureStandingTrust`). Each figure is drawn by the instance of `ToOutputs` that Lean finds here,
which must be the instance that each of its accepted links was checked with. -/
syntax (name := figuresTerm) "figures%" : term

/-- The elaborator of `figures%`. -/
@[term_elab figuresTerm]
def elabFigures : TermElab := fun _ expected? => do
  let env ← getEnv
  unless (pendingExt.getState env).isEmpty do
    throwError "figures%: the declaration {(pendingExt.getState env)[0]!} has no source position"
  let entries ← (sortedFigures env).mapM fun r => do
    if let some m ← figureCodeProblem? r.decl then
      throwError "figures%: the picture of {r.decl} is not drawn from the value that the kernel \
        checked: {m}"
    let (s, trusted) ← figureStandingTrust r
    let standing ← quoteStanding s
    let outputs ← outputsTerm ``ToOutputs ``ToOutputs.outputs r
    let trusted := trusted.map fun t => (quote t : Term)
    `(PILean.Trust.FigureEntry.mk
        (PILean.Trust.SourceData.mk $(quote r.module.toString) $(quote r.decl.toString)
          $(quote r.file) $(quote r.line) $(quote r.column) $(quote r.sourceHash))
        (fun _ => PILean.Trust.withStanding $standing $outputs #[$trusted,*]))
  elabTerm (← `(show Array PILean.Trust.FigureEntry from #[$entries,*])) expected?

end PILean.Trust
