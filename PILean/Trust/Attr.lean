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
or `@[extern]`, or its value uses such a constant of its own package.

A theorem is linked to a figure with one of two commands. The check classifies each linked theorem
(`linkClass`), and the class gives the figure its standing (`Standing`). The author does not choose
it:

* `linked`: the theorem is an unconditional equation of the figure (`unconditionalProblem?`). It is
  proved from the standard axioms and its statement names the figure (`figureTheoremProblem?`). The
  statement has no hypothesis in front of it. Each variable in front of it ranges over a type with
  an element. It states `fig = t`, and `t` is not built from the figure. It also states the value
  of each definition of the figure's own package that `t` uses (`figurePinProblem?`).
* `partial`: the theorem is proved, names the figure and passes the checks of the binders, also
  after the definitions at the head of its statement are unfolded (`leadingBinderProblem?`). It is
  not an unconditional equation of the figure.
* `conditional`: the theorem is proved and names the figure, but it has a hypothesis in front of
  its statement, or a variable over a type that the check cannot show to have an element.

No link command links a theorem to a figure whose picture can differ from its value
(`pictureProblem?`): no label would be true of the picture.

* `figure_links fig thm` fails unless the theorem is `linked`. `figure_proves` is another name for
  the same command.
* `figure_links_weak fig thm` links any theorem that the check classifies. Its refusal messages and
  those of `figure_links` name the class. `figure_links_under_hypotheses` is another name for the
  same command.

`figures%` classifies every link again where it is elaborated, and gives each figure the first
standing of the order `linked`, `partial`, `conditional` that one of its theorems has. Without a
link that passes, the figure is an illustration, marked or not.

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

/-! ### The value that the kernel checked and the code that runs -/

/-- The module of the declaration `n` in the environment: the current module for a declaration
of the file being elaborated. -/
def declModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- True if `c` is a `partial def`: an opaque constant whose compiled code is a separate unsafe
definition. -/
def isPartialDef (env : Environment) (c : Name) : Bool :=
  env.find? c matches some (.opaqueInfo _) && env.contains (Compiler.mkUnsafeRecName c)

/-- The reason that the code which runs for the constant `c` can differ from the value that the
kernel checked, if there is one:

* `c` is unsafe, so the kernel did not check it
* `c` is a `partial def`, so a separate unsafe definition runs
* `c` has `@[implemented_by]`, so another definition runs
* `c` has `@[extern]`, so code outside Lean runs
* `c` is opaque, so the kernel cannot unfold it. -/
def implementationProblem? (env : Environment) (c : Name) : Option MessageData :=
  match env.find? c with
  | none => some m!"{c} is not declared"
  | some info =>
    if info.isUnsafe then some m!"{c} is unsafe, so the kernel did not check it"
    else if isPartialDef env c then
      some m!"{c} is a partial def, so a separate unsafe definition runs in its place"
    else if let some i := Compiler.getImplementedBy? env c then
      some m!"{c} is implemented by {i}, so another definition runs in its place"
    else if isExtern env c then some m!"{c} is @[extern], so code outside Lean runs in its place"
    else if info matches .opaqueInfo _ then some m!"{c} is opaque, so the kernel cannot unfold it"
    else none

/-- The root of the module of `c`: the name of its package, as this check takes it. -/
def packageRoot (env : Environment) (c : Name) : Name := (declModule env c).getRoot

/-- The reason that the picture of the figure `fig` can differ from the value that theorems about
`fig` describe, if there is one. The check walks `fig` and every constant that its value uses,
directly or through other values, whose module has the same root as the module of `fig`. Each must
pass `implementationProblem?`. The constants of other packages, such as Lean's core library and
PILean, are not walked. -/
def figureCodeProblem? (env : Environment) (fig : Name) : Option MessageData := Id.run do
  let root := packageRoot env fig
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[fig]
  while true do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some m := implementationProblem? env c then return some m
    if let some info := env.find? c then
      if let some v := info.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          if !seen.contains d && packageRoot env d == root then todo := todo.push d
  return none

/-- Checks that the type of `decl` has a `ToOutputs` instance, and that its picture is drawn from
the value that the kernel checked (`figureCodeProblem?`). Then it queues the declaration, marked as
an illustration when `illustration`. -/
def queueFigure (decl : Name) (illustration : Bool := false) : AttrM Unit := do
  let env ← getEnv
  let some info := env.find? decl | throwError "unknown declaration {decl}"
  let ok ← (do
    let cls := mkApp (mkConst ``ToOutputs) info.type
    pure ((← synthInstance? cls).isSome) : MetaM Bool).run'
  if isPrivateName decl then throwError "@[figure] needs a declaration that is not private"
  unless ok do
    throwError "@[figure] needs a type with a ToOutputs instance, but {decl} has type {info.type}"
  if let some m := figureCodeProblem? env decl then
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

/-- The roots of the modules of Lean's own libraries, which come with the toolchain. -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

/-- The reason that the instance term `inst` does not show that a type has an element, if there is
one. The check walks every constant that the term uses, directly or through the values and types
of other constants. Each constant must be safe, and no axiom other than `allowedAxioms` (so not
`sorryAx`) is among them. A constant outside Lean's own libraries (`toolchainRoots`) must not be a
`partial def` (`isPartialDef`). Lean's own libraries define some functions with `partial def`, and
the kernel checked each of them as an opaque constant. -/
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
    if isPartialDef env c && !toolchainRoots.contains (packageRoot env c) then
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

/-- The most definitions that `headForm` unfolds at the head of a statement. -/
def maxHeadUnfolds : Nat := 64

/-- The statement `e` with the definitions at its head unfolded, at every transparency, until its
head is a binder, a negation `¬ p` or no definition. Reducible definitions are unfolded first
(`whnfR`). A negation is kept: `¬ p` is a statement, not a hypothesis `p` in front of `False`.
After `maxHeadUnfolds` definitions, it throws. -/
partial def headForm (e : Expr) (fuel : Nat := maxHeadUnfolds) : MetaM Expr := do
  let e ← whnfR e
  if e.isForall || e.isAppOfArity ``Not 1 then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' =>
    if fuel == 0 then throwError "more than {maxHeadUnfolds} definitions at the head"
    headForm e' (fuel - 1)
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

/-- The reason that the picture of the figure `fig` may not be drawn from its value by a library,
if there is one. The picture is drawn by the instance of the class `cls` that Lean finds for the
figure's type: `ToOutputs` for a build, or a site's own class. The reason is that this instance
uses a constant of the figure's own package (`packageRoot`). PILean does not check what such an
instance draws, so it can draw another value than the figure's. -/
def rendererProblem? (cls fig : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  let some info := env.find? fig | return some m!"{fig} is not declared"
  let root := packageRoot env fig
  let inst? ← try synthInstance? (← mkAppM cls #[info.type]) catch _ => pure none
  let some inst := inst? | return some m!"Lean finds no instance of {cls} for it"
  for c in (← instantiateMVars inst).getUsedConstants do
    if packageRoot env c == root then
      return some m!"it is drawn by {c}, which its own package declares. PILean does not check \
        what such an instance draws"
  return none

/-- A path of constants (`valueReaches?`) as text: the names joined by arrows. -/
def pathText (path : List Name) : String := " → ".intercalate (path.map (·.toString))

/-- True if the constant `c` is one that a pin must give the value of, when its module is local. It
must be a definition, an opaque constant or an axiom whose type is not a proposition. It must not be
a matcher, an auxiliary recursor, a projection or a declaration with an internal name (such as an
auxiliary proof `_proof_1`). Inductive types, constructors and recursors are determined by their
declarations. A proof does not change a value. -/
def needsPin (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some info := env.find? c | return false
  unless info matches .defnInfo _ || info matches .opaqueInfo _ || info matches .axiomInfo _ do
    return false
  if c.isInternalDetail || isAuxRecursor env c || env.isProjectionFn c then return false
  if (← isMatcher c) then return false
  return !(← isProp info.type)

/-- The reason that the statement of `thm` does not determine the whole value of the figure `fig`,
if there is one. The statement determines it when these conditions hold:

* it pins the figure (`fig = t`, `pinOf?`)
* it pins in turn every constant that `t` mentions that is declared in a local module (`isLocal`)
  and is a value (`needsPin`). These pins are read with each conjunct read once (`statementPins`
  with `once`), so the equation of the figure does not also pin its value.
* it pins every such constant that their values mention, and so on
* no pin mentions the constant that it pins, or leads back to it, and no pin's value is built
  from the constant that it pins, through any declaration (`valueReaches?`)
* its leading binders are no condition (`leadingBinderProblem?`): no hypothesis, and each variable
  ranges over a type with an element. Thus each pin holds without condition.

The constants of the other modules are vocabulary: the library whose definitions the statement
relies on. Then, because the statement is proved, the figure is equal to a term built from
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

/-- True if the module `m` is of the package of the figure `fig`: its root is the root of the
module of `fig` (`packageRoot`). -/
def samePackage (env : Environment) (fig : Name) (m : Name) : Bool :=
  m.getRoot == packageRoot env fig

/-- The reason that the picture of the figure `fig` can differ from its value, if there is one:
its value is not what the kernel checked (`figureCodeProblem?`), or an instance of `ToOutputs`
that its own package declares draws it (`rendererProblem?`). No label of a linked theorem would be
true of such a picture, so no link command links a theorem to it. -/
def pictureProblem? (fig : Name) : MetaM (Option MessageData) := do
  if let some m := figureCodeProblem? (← getEnv) fig then
    return some m!"the picture of {fig} is not drawn from the value that the kernel checked: {m}"
  if let some m ← rendererProblem? ``ToOutputs fig then
    return some m!"the picture of {fig} is not drawn by a library from its value: {m}"
  return none

/-- What prevents the theorem `thm` from being an unconditional equation of the figure `fig`, if
anything. Its statement, as the rule reads it (`ruleStatement`), must satisfy these conditions:

* Its leading binders are no condition (`leadingBinderProblem?`): no hypothesis in front of the
  statement, and each variable in front of it ranges over a type with an element.
* One of its conjuncts under those binders states the figure (`statementPins`): `fig = t` or
  `t = fig`, or `∀ x₁ … xₙ, fig x₁ … xₙ = t`. The value `t` must not mention a variable of the
  statement.
* The value `t` is not built from the figure: no constant that it uses, directly or through other
  declarations, is `fig` (`valueReaches?`).
* The picture of `fig` is drawn from the value that the kernel checked, by an instance of
  `ToOutputs` that its own package does not declare (`pictureProblem?`).
* The statement also pins each definition of the figure's own package (`samePackage`) that `t`
  uses, directly or through other such definitions (`figurePinProblem?`). Thus the value is
  written out in the statement down to the definitions of other packages, and a page that shows
  the statement shows it. A value that is only the name of another definition of the package, such
  as another registered figure, does not pass unless that definition is pinned too.

Then the theorem gives `fig = t` without condition. -/
def unconditionalProblem? (fig thm : Name) : MetaM (Option MessageData) := do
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
  if let some m ← pictureProblem? fig then return some m
  let env ← getEnv
  if let some m ← figurePinProblem? (samePackage env fig) fig thm then
    return some m!"the value of {fig} in {thm} is not written out down to the definitions of \
      other packages: {m}"
  return none

/-! ### The class of a linked theorem -/

/-- How the check classifies a theorem linked to a figure. It gives the figure its standing
(`Standing`), in the order `linked`, `partialStatement`, `conditional`. -/
inductive LinkClass where
  /-- An unconditional equation of the figure (`unconditionalProblem?`). -/
  | linked
  /-- No condition in front of the statement, but not an unconditional equation of the figure. -/
  | partialStatement
  /-- A hypothesis, or a variable over a type not shown to have an element, in front of the
  statement. -/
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

/-- The class of the theorem `thm` linked to the figure `fig`, or the reason that no link command
links it. The reasons are these: it is not a theorem about the figure (`figureTheoremProblem?`),
the picture of the figure can differ from its value (`pictureProblem?`), or the check of its
binders fails. Otherwise its class is the first that holds:

* `linked`: it is an unconditional equation of the figure (`unconditionalProblem?`)
* `conditional`: its leading binders are a condition, with every definition at the head of the
  statement unfolded (`leadingBinderProblem?` with `unfold`)
* `partialStatement`: otherwise. -/
def linkClass (fig thm : Name) : MetaM (Except MessageData LinkClass) := do
  if let some m ← figureTheoremProblem? fig thm then return .error m
  if let some m ← pictureProblem? fig then
    return .error m!"{m}. No link command links a theorem to such a figure"
  if (← unconditionalProblem? fig thm).isNone then return .ok .linked
  let some info := (← getEnv).find? thm | return .error m!"unknown declaration {thm}"
  let type ← ruleStatement info.type
  try
    match ← leadingBinderProblem? type (unfold := true) with
    | some _ => return .ok .conditional
    | none => return .ok .partialStatement
  catch e =>
    return .error m!"PILean cannot check the binders in front of the statement of {thm}: \
      {e.toMessageData}"

/-! ### The link commands -/

/-- The links recorded by `figure_links`: a figure and an unconditional equation of it. -/
initialize figureTheoremExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- The links recorded by `figure_links_weak`: a figure and a theorem about it that the check
classifies. -/
initialize weakTheoremExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }

/-- The theorems linked to the figure `fig` by `figure_links`, in the environment. -/
def figureTheorems (env : Environment) (fig : Name) : Array Name :=
  (figureTheoremExt.getState env).filterMap fun (f, t) => if f == fig then some t else none

/-- The theorems linked to the figure `fig` by `figure_links_weak`, in the environment. -/
def weakTheorems (env : Environment) (fig : Name) : Array Name :=
  (weakTheoremExt.getState env).filterMap fun (f, t) => if f == fig then some t else none

/-- `figure_links fig thm` links the theorem `thm` to the figure `fig`, a declaration with the
attribute `@[figure]` (of this module or an imported one). The command fails, and with it the
build, unless the check classifies `thm` as `linked` (`linkClass`):

* `thm` is a theorem about the figure (`figureTheoremProblem?`). It is free of `sorry` and of
  axioms other than `propext`, `Classical.choice` and `Quot.sound`. Its statement names the figure
  itself.
* `thm` is an unconditional equation of the figure (`unconditionalProblem?`). Its statement has no
  hypothesis. Each of its leading variables ranges over a type with an instance of `Nonempty` or
  `Inhabited`. It states `fig = t`, and it writes out `t` down to the definitions of other
  packages.

When it fails, the message names the class that `figure_links_weak` would give the theorem. What
the rest of the statement says is not checked. -/
syntax (name := figureLinks) "figure_links " ident ppSpace ident : command

/-- `figure_proves fig thm` is the same command as `figure_links fig thm`. -/
syntax (name := figureProves) "figure_proves " ident ppSpace ident : command

/-- `figure_links_weak fig thm` links the theorem `thm` to the figure `fig`, a declaration with the
attribute `@[figure]`. The check classifies the theorem (`linkClass`): `linked`, `partial` or
`conditional`. The author does not choose the class. The command fails, and with it the build,
when no class applies: `thm` is not a theorem about the figure (`figureTheoremProblem?`), or the
picture of the figure can differ from its value (`pictureProblem?`). -/
syntax (name := figureLinksWeak) "figure_links_weak " ident ppSpace ident : command

/-- `figure_links_under_hypotheses fig thm` is the same command as `figure_links_weak fig thm`. -/
syntax (name := figureLinksUnderHypotheses)
  "figure_links_under_hypotheses " ident ppSpace ident : command

/-- Why `figure_links` refuses the theorem `thm` of the class `c` (not `linked`) for the figure
`fig`. For a theorem of the class `conditional`, it is the condition in front of the statement,
found with the definitions at its head unfolded when it is behind one. For another theorem, it is
the reason of `unconditionalProblem?`. -/
def refusal (fig thm : Name) (c : LinkClass) : MetaM MessageData := do
  let fallback := m!"{thm} is not an unconditional equation of {fig}"
  let some info := (← getEnv).find? thm | return fallback
  let type ← ruleStatement info.type
  if c == .conditional then
    if let some m ← leadingBinderProblem? type then
      return m!"the statement of {thm} is not unconditional: {m}"
    if let some m ← leadingBinderProblem? type (unfold := true) then
      return m!"the statement of {thm} is not unconditional once the definitions at its head are \
        unfolded: {m}"
  return (← unconditionalProblem? fig thm).getD fallback

/-- The figure and the theorem of a link command, checked. The figure must have the attribute
`@[figure]` and no marking as an illustration. The check must classify the theorem
(`linkClass`), and as `linked` when `unconditional`. A refusal by `figure_links` names the class
that `figure_links_weak` gives the theorem. -/
def checkLink (fig thm : Ident) (unconditional : Bool) : TermElabM (Name × Name) := do
  let figName ← realizeGlobalConstNoOverloadWithInfo fig
  unless (registeredFigures (← getEnv)).any (·.decl == figName) do
    throwErrorAt fig "{figName} does not have the attribute @[figure]"
  if (registeredFigures (← getEnv)).any (fun r => r.decl == figName && r.illustration) then
    throwErrorAt fig "{figName} is marked @[figure illustration]; a figure with a linked \
      theorem is not an illustration: remove the marking"
  let thmName ← realizeGlobalConstNoOverloadWithInfo thm
  match ← linkClass figName thmName with
  | .error msg => throwErrorAt thm msg
  | .ok .linked => pure ()
  | .ok c =>
    if unconditional then
      throwErrorAt thm m!"{← refusal figName thmName c}. figure_links_weak links it with the \
        label \"{c.label}\""
  return (figName, thmName)

/-- The elaborator of `figure_links` and `figure_proves`. -/
@[command_elab figureLinks, command_elab figureProves]
def elabFigureLinks : Lean.Elab.Command.CommandElab := fun stx => do
  let link ← Lean.Elab.Command.liftTermElabM (checkLink ⟨stx[1]⟩ ⟨stx[2]⟩ true)
  modifyEnv fun env => figureTheoremExt.addEntry env link

/-- The elaborator of `figure_links_weak` and `figure_links_under_hypotheses`. -/
@[command_elab figureLinksWeak, command_elab figureLinksUnderHypotheses]
def elabFigureLinksWeak : Lean.Elab.Command.CommandElab := fun stx => do
  let link ← Lean.Elab.Command.liftTermElabM (checkLink ⟨stx[1]⟩ ⟨stx[2]⟩ false)
  modifyEnv fun env => weakTheoremExt.addEntry env link

/-- `#assert_figures_pinned A B … except M N …` fails unless two conditions hold:

* For every figure in scope, every theorem linked to it by `figure_links` determines its whole value
  (`figurePinProblem?`).
* At least one such link is checked.

A figure is in scope when it is declared in a module whose name starts with `A`, `B`, …. The figures
`M`, `N`, … and the figures of the modules named `M`, `N`, … are not in scope. The local modules are
those whose names start with `A`, `B`, …. The command walks the links of the environment, not a list
of names. -/
syntax (name := assertFiguresPinned)
  "#assert_figures_pinned" (ppSpace ident)+ (" except" (ppSpace ident)+)? : command

/-- The elaborator of `#assert_figures_pinned`. -/
@[command_elab assertFiguresPinned]
def elabAssertFiguresPinned : Lean.Elab.Command.CommandElab := fun stx => do
  let roots := stx[1].getArgs.map (·.getId)
  let skip := if stx[2].getNumArgs == 0 then #[] else stx[2][1].getArgs.map (·.getId)
  let env ← getEnv
  let isLocal := fun (m : Name) => roots.any (·.isPrefixOf m)
  let mut checked := 0
  let mut bad : Array MessageData := #[]
  for (fig, thm) in figureTheoremExt.getState env do
    let m := declModule env fig
    if !isLocal m || skip.contains m || skip.contains fig then continue
    checked := checked + 1
    if let some msg ← Lean.Elab.Command.liftTermElabM (figurePinProblem? isLocal fig thm) then
      bad := bad.push m!"{fig}: {msg}"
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

/-- The standing of a registered figure in the current environment. Each theorem linked to it, by
either command, is classified again now (`linkClass`). A theorem that no class applies to now is
left out. The standing is the first of these with a theorem:

* `linked`, with the theorems of the class `linked`
* `partialStatement`, with the theorems of the class `partialStatement`
* `conditional`, with the theorems of the class `conditional`
* otherwise an illustration, marked as the record says.

The theorems of the other classes are not recorded. The theorems are those of `figure_links` in
the order of its links, then those of `figure_links_weak` in the order of its links, each once, by
`theoremName`. -/
def figureStanding (r : FigureRecord) : MetaM Standing := do
  let env ← getEnv
  let mut linked : Array String := #[]
  let mut partials : Array String := #[]
  let mut conditionals : Array String := #[]
  for t in figureTheorems env r.decl ++ weakTheorems env r.decl do
    let n := theoremName t
    match ← linkClass r.decl t with
    | .ok .linked => unless linked.contains n do linked := linked.push n
    | .ok .partialStatement => unless partials.contains n do partials := partials.push n
    | .ok .conditional => unless conditionals.contains n do conditionals := conditionals.push n
    | .error _ => pure ()
  return if !linked.isEmpty then .linked linked
    else if !partials.isEmpty then .partialStatement partials
    else if !conditionals.isEmpty then .conditional conditionals
    else .illustration r.illustration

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
  | .illustration true => `(PILean.Trust.Standing.illustration true)
  | .illustration false => `(PILean.Trust.Standing.illustration false)

/-- `figures%` is the `Array PILean.Trust.FigureEntry` of every declaration with the attribute
`figure` in the imported modules and the current one so far. It is sorted by module and then name.
The outputs of each carry its standing (`figureStanding`). -/
syntax (name := figuresTerm) "figures%" : term

/-- The elaborator of `figures%`. -/
@[term_elab figuresTerm]
def elabFigures : TermElab := fun _ expected? => do
  let env ← getEnv
  unless (pendingExt.getState env).isEmpty do
    throwError "figures%: the declaration {(pendingExt.getState env)[0]!} has no source position"
  let entries ← (sortedFigures env).mapM fun r => do
    if let some m := figureCodeProblem? env r.decl then
      throwError "figures%: the picture of {r.decl} is not drawn from the value that the kernel \
        checked: {m}"
    let outputs := mkCIdent ``ToOutputs.outputs
    let standing ← quoteStanding (← figureStanding r)
    `(PILean.Trust.FigureEntry.mk
        (PILean.Trust.SourceData.mk $(quote r.module.toString) $(quote r.decl.toString)
          $(quote r.file) $(quote r.line) $(quote r.column) $(quote r.sourceHash))
        (fun _ => PILean.Trust.withStanding $standing ($outputs $(mkCIdent r.decl))))
  elabTerm (← `(show Array PILean.Trust.FigureEntry from #[$entries,*])) expected?

end PILean.Trust
