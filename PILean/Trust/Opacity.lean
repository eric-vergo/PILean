/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# No proof unfolds the typesetter

A theorem about a figure holds for every measure of its text: the measure is a parameter of
resolution (`PILean.Picture.Measure`), and the measure of the default text engine, LeAnTeX, is
opaque to the kernel (`PILean.Text.TeX.set`). So no proof can depend on how LeAnTeX sets a text,
and no proof makes the kernel run the typesetter.

`#assert_typesetter_opaque A B …` checks this when a module is compiled. It fails unless:

* each constant of `opaqueConstants` is an opaque constant (the kernel cannot unfold it);
* no statement of the modules whose names start with `A`, `B`, … depends on LeAnTeX: no theorem
  (private ones included) and no definition whose type is a proposition (an instance of a class
  of propositions included) mentions, in its type or its value, a constant of LeAnTeX's modules
  other than those of `leantexAllowed` (its types and the identity data of its fonts), directly or
  through the values of the definitions that it uses, followed to any depth. Two kinds of
  constant are not followed: the opaque constants (the kernel cannot unfold them) and the
  default text engines (`engineConstants`), which the next condition checks;
* the default text engines do not depend on LeAnTeX's typesetting: each reaches the constants of
  LeAnTeX's modules only through the opaque constants, or through the reading of its fonts
  (`engineAllowed`).

The search follows the constants of every module that imports LeAnTeX, directly or not, and of
the module that is being compiled; no other module can refer to LeAnTeX. A package built on
PILean runs the command on its own modules; the Mathlib package does.

## Main definitions

* `opaqueConstants`, `engineConstants`, `leantexAllowed`, `engineAllowed`.
* `typesetterDependency?`, `typesetterProblems`.
* `#assert_typesetter_opaque`.
-/

namespace PILean.Trust

open Lean Meta Elab Command

/-- The constants through which PILean reaches LeAnTeX's typesetter, which must be opaque. -/
def opaqueConstants : Array Name := #[`PILean.Text.TeX.set, `PILean.Text.TeX.pieces]

/-- The default text engines, which must reach LeAnTeX's typesetting only through
`opaqueConstants`. -/
def engineConstants : Array Name :=
  #[`PILean.TextEngine.tex, `PILean.TextEngine.texSans, `PILean.TextEngine.texFull]

/-- The roots of LeAnTeX's modules. -/
def leantexModuleRoots : Array Name := #[`LeAnTeX, `LeAnTeXFonts]

/-- The constants of LeAnTeX that a statement may mention: the types of the arguments of the
opaque constants, and the identity data of the fonts (the lists of files, each file's name and
SHA-256, the version of the fonts). Every constant of a module of `LeAnTeXFonts` that holds one
font file is identity data too (`isFontFile`). These are not followed. -/
def leantexAllowed : Array Name :=
  #[`LeAnTeX.Backend.Fonts, `LeAnTeX.Text.Family, `LeAnTeX.Text.Family.roman,
    `LeAnTeX.Text.Family.sans, `LeAnTeX.Text.Family.mono, `LeAnTeX.Fonts.Embedded,
    `LeAnTeX.Fonts.Embedded.name, `LeAnTeX.Fonts.Embedded.sha256, `LeAnTeX.Fonts.packageVersion,
    `LeAnTeX.Fonts.defaultFiles, `LeAnTeX.Fonts.smallFiles, `LeAnTeX.Fonts.sansFiles,
    `LeAnTeX.Fonts.monoFiles, `LeAnTeX.Fonts.figureFiles, `LeAnTeX.Fonts.fullFiles]

/-- What the default engines may use of LeAnTeX besides `leantexAllowed`: the reading of their
fonts from the embedded files (no text is set by it). -/
def engineAllowed : Array Name :=
  #[`LeAnTeX.Fonts.ofEmbedded, `LeAnTeX.Backend.Fonts.sans]

/-- The module of the constant `n`, if it is imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- True if the module `m` is one of LeAnTeX's. -/
def isLeantexModule (m : Name) : Bool := leantexModuleRoots.any (·.isPrefixOf m)

/-- True if the constant `n` is of a module of `LeAnTeXFonts` that holds one font file
(`LeAnTeXFonts.NewCM10Book` and the others): identity data. -/
def isFontFile (env : Environment) (n : Name) : Bool :=
  match moduleOf? env n with
  | some m => (`LeAnTeXFonts).isPrefixOf m && m.components.length == 2 &&
      (m.components.getLast!.toString).startsWith "NewCM"
  | none => false

/-- The modules that import one of LeAnTeX's modules, directly or not, and LeAnTeX's own: the
only modules whose constants can lead to LeAnTeX. -/
def reachingModules (env : Environment) : NameSet := Id.run do
  let names := env.header.moduleNames
  let mut reach : NameSet := {}
  -- the modules are in the order of the import graph: a module after its imports
  for h : i in [0:names.size] do
    let m := names[i]
    let imports := (env.header.moduleData[i]?.map (·.imports)).getD #[]
    if isLeantexModule m || imports.any (reach.contains ·.module) then
      reach := reach.insert m
  return reach

/-- The constants that the kernel reaches from `n` when it checks it: those of its type, and
those of its value when it has one that the kernel can unfold (a definition or a theorem; not an
opaque constant). -/
def reachedFrom (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some c => c.type.getUsedConstants
  | none => #[]

/-- The first constant of LeAnTeX that `n` depends on and that `allowed` does not accept, through
the values of the definitions that it uses (`reachedFrom`), with the results for the constants
seen so far. The constants of `stop` and the allowed ones are not followed; a constant of a
module that does not reach LeAnTeX (`reach`) cannot lead to it and is not followed either. -/
partial def typesetterDependency? (env : Environment) (reach : NameSet)
    (allowed : Name → Bool) (stop : NameSet) (n : Name) :
    StateM (Std.HashMap Name (Option Name)) (Option Name) := do
  if let some r := (← get)[n]? then return r
  if let some m := moduleOf? env n then
    if isLeantexModule m then
      return if allowed n then none else some n
    if !reach.contains m then return none
  if stop.contains n then return none
  -- a constant in progress counts as clean; a cycle adds no new constant
  modify (·.insert n none)
  for d in reachedFrom env n do
    if let some b ← typesetterDependency? env reach allowed stop d then
      modify (·.insert n (some b))
      return some b
  return none

/-- What is wrong in the environment `env` for the statements `statements` (see the module
docstring), as messages; empty when nothing is. -/
def typesetterProblems (env : Environment) (statements : Array Name) : Array String := Id.run do
  let mut out := #[]
  for n in opaqueConstants do
    match env.find? n with
    | some (.opaqueInfo _) => pure ()
    | some _ => out := out.push s!"{n} is not opaque: the kernel can unfold it"
    | none => out := out.push s!"{n} is not declared"
  let reach := reachingModules env
  let stop := (opaqueConstants ++ engineConstants).foldl (·.insert ·) NameSet.empty
  let opaques := opaqueConstants.foldl (·.insert ·) NameSet.empty
  let fontData := fun (n : Name) => leantexAllowed.contains n || isFontFile env n
  -- the engines: through the opaque constants and the reading of their fonts only
  let mut seen : Std.HashMap Name (Option Name) := {}
  for n in engineConstants do
    if env.contains n then
      let (r, s) := (typesetterDependency? env reach
        (fun c => fontData c || engineAllowed.contains c) opaques n).run seen
      seen := s
      if let some b := r then
        out := out.push s!"the engine {n} depends on {b}, not only on the opaque constants"
  -- the statements: no constant of LeAnTeX but its types and the identity data of its fonts
  seen := {}
  for n in statements do
    let (r, s) := (typesetterDependency? env reach fontData stop n).run seen
    seen := s
    if let some b := r then
      out := out.push s!"the statement {n} depends on {b}"
  return out

/-- The statements of the modules whose names start with one of `roots`, and of the module being
compiled: its theorems, private ones included, and its definitions and opaque constants whose
type is a proposition. -/
def statementsOf (roots : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let inRoots := fun (n : Name) => match moduleOf? env n with
    | some m => roots.any (·.isPrefixOf m)
    | none => true
  let mut out := #[]
  for (n, c) in env.constants.toList do
    if inRoots n then
      match c with
      | .thmInfo _ => out := out.push n
      | .defnInfo _ | .opaqueInfo _ =>
        if ← (isProp c.type <|> pure false) then out := out.push n
      | _ => pure ()
  return out

/-- `#assert_typesetter_opaque A B …` fails if the typesetter is not opaque to the statements of
the modules with the prefixes `A`, `B`, … (see the module docstring). -/
elab "#assert_typesetter_opaque " roots:(ppSpace ident)+ : command => do
  let statements ← liftTermElabM (statementsOf (roots.map (·.getId)))
  let ps := typesetterProblems (← getEnv) statements
  unless ps.isEmpty do
    throwError "the typesetter is not opaque to the theorems:\n{"\n".intercalate ps.toList}"

end PILean.Trust
