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
* no theorem of the modules whose names start with `A`, `B`, … depends on a constant of
  `implementationConstants` (the implementations of the opaque constants and LeAnTeX's own
  typesetting functions): not in its statement, not in its proof, and not through the value of a
  definition that it uses, followed to any depth. The value of an opaque constant is not
  followed, because the kernel cannot unfold it;
* the default text engines (`engineConstants`) do not depend on such a constant either: each
  reaches LeAnTeX only through the opaque constants.

The search follows only constants of the modules of PILean, of its tests and of LeAnTeX, since no
other module can refer to them. A package built on PILean runs the command on its own modules;
the Mathlib package does.

## Main definitions

* `opaqueConstants`, `implementationConstants`, `engineConstants`.
* `typesetterDependency?`, `typesetterProblems`.
* `#assert_typesetter_opaque`.
-/

namespace PILean.Trust

open Lean Elab Command

/-- The constants through which PILean reaches LeAnTeX's typesetter, which must be opaque. -/
def opaqueConstants : Array Name := #[`PILean.Text.TeX.set, `PILean.Text.TeX.pieces]

/-- The constants that no theorem may depend on: the implementations of `opaqueConstants` and the
functions of LeAnTeX that set a text. -/
def implementationConstants : Array Name :=
  #[`PILean.Text.TeX.setImpl, `PILean.Text.TeX.piecesImpl, `LeAnTeX.typesetLabel,
    `LeAnTeX.measureLabel, `LeAnTeX.typesetMath, `LeAnTeX.Text.typeset]

/-- The default text engines, which must reach LeAnTeX only through `opaqueConstants`. -/
def engineConstants : Array Name :=
  #[`PILean.TextEngine.tex, `PILean.TextEngine.texSans, `PILean.TextEngine.texFull]

/-- True if the constant `n` is declared in a module of PILean, of its tests or of LeAnTeX, or in
the module that is being compiled. -/
def followed (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    [`PILean, `PILeanTest, `PILeanTestAux, `PILeanMathlib, `LeAnTeX, `LeAnTeXFonts].any
      (·.isPrefixOf m)

/-- The constants that the kernel reaches from `n` when it checks it: those of its type, and
those of its value when it has one that the kernel can unfold (a definition or a theorem; not an
opaque constant). -/
def reachedFrom (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some c => c.type.getUsedConstants
  | none => #[]

/-- The first constant of `bad` that `n` depends on, through the values of the definitions that
it uses (`reachedFrom`), with the results for the constants seen so far. -/
partial def typesetterDependency? (env : Environment) (bad : NameSet) (n : Name) :
    StateM (Std.HashMap Name (Option Name)) (Option Name) := do
  if bad.contains n then return some n
  if let some r := (← get)[n]? then return r
  if !followed env n then return none
  -- a constant in progress counts as clean; a cycle adds no new constant
  modify (·.insert n none)
  for m in reachedFrom env n do
    if let some b ← typesetterDependency? env bad m then
      modify (·.insert n (some b))
      return some b
  return none

/-- What is wrong in the environment `env` for the modules with the prefixes `roots` (see the
module docstring), as messages; empty when nothing is. -/
def typesetterProblems (env : Environment) (roots : Array Name) : Array String := Id.run do
  let mut out := #[]
  for n in opaqueConstants do
    match env.find? n with
    | some (.opaqueInfo _) => pure ()
    | some _ => out := out.push s!"{n} is not opaque: the kernel can unfold it"
    | none => out := out.push s!"{n} is not declared"
  let bad := implementationConstants.foldl (·.insert ·) NameSet.empty
  let inRoots := fun (n : Name) => match env.getModuleIdxFor? n with
    | some i => roots.any (·.isPrefixOf env.header.moduleNames[i.toNat]!)
    | none => true
  let mut seen : Std.HashMap Name (Option Name) := {}
  for n in engineConstants do
    if env.contains n then
      let (r, s) := (typesetterDependency? env bad n).run seen
      seen := s
      if let some b := r then
        out := out.push s!"the engine {n} depends on {b}, not only on the opaque constants"
  for (n, c) in env.constants.toList do
    if let .thmInfo _ := c then
      if inRoots n && !n.isInternal then
        let (r, s) := (typesetterDependency? env bad n).run seen
        seen := s
        if let some b := r then
          out := out.push s!"the theorem {n} depends on {b}"
  return out

/-- `#assert_typesetter_opaque A B …` fails if the typesetter is not opaque to the theorems of the
modules with the prefixes `A`, `B`, … (see the module docstring). -/
elab "#assert_typesetter_opaque " roots:(ppSpace ident)+ : command => do
  let env ← getEnv
  let ps := typesetterProblems env (roots.map (·.getId))
  unless ps.isEmpty do
    throwError "the typesetter is not opaque to the theorems:\n{"\n".intercalate ps.toList}"

end PILean.Trust
