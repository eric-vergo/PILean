/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILeanTestAux

/-!
# Tests of the trust boundary of the labels

PILean trusts the code of Lean's own libraries and of PILean's library only, and the libraries that
a link names in its clause `trusting`. Every other constant that a figure's value reaches is walked
for the picture check and must be pinned for the strong label. These cases test that boundary with
the helpers of `PILeanTestAux`, a second module root of PILean's own package:

* a helper with `@[implemented_by]`, an opaque helper and a `partial def` helper: no link
* a plain helper: `partial` until the statement pins it, then `linked`
* a numeral of a type of that root (its `OfNat` instance is a constant of the value): pinned too
* a `@[csimp]` theorem that swaps in a function with `@[implemented_by]`: no link
* a scoped instance of `ToOutputs` of that root, open only where `figures%` runs: refused there
* private definitions and user names such as `proof_1`, `eq_2`, `helper.match_3`: pinned
* the constructor index `ctorIdx` of an enumeration and of a recursive type: accepted, also through
  derived `BEq`, `DecidableEq` and `Ord`; a hand-written `@[implemented_by]` named like it, and a
  derived instance that is a `partial def`, refused
* statements that hide a hypothesis inside a conjunct, a structure or a reduction: `conditional`
* a `noncomputable` figure: refused by `@[figure]`.
-/

namespace PILeanTest.TrustBoundary

open Lean Meta Elab Command PILean PILean.Trust PILean.Diagram

/-- Prints the class that the check gives the link of `t` to `f`, or that it gives none. -/
elab "#class " f:ident t:ident : command => do
  let f ← liftCoreM (realizeGlobalConstNoOverload f)
  let t ← liftCoreM (realizeGlobalConstNoOverload t)
  match ← liftTermElabM (linkClass f t) with
  | .ok c => logInfo m!"CLASS {t.eraseMacroScopes}: {c.word}"
  | .error _ => logInfo m!"NOCLASS {t.eraseMacroScopes}"

/-- Prints whether `@[figure]` accepts the value of `f`. -/
elab "#registers " f:ident : command => do
  let f ← liftCoreM (realizeGlobalConstNoOverload f)
  match ← liftTermElabM (figureCodeProblem? f) with
  | some _ => logInfo m!"REFUSED {f}"
  | none => logInfo m!"REGISTERS {f}"

/-! ### Helpers of another module root

`PILeanTestAux` is in PILean's own Lake package, so `@[figure]` itself refuses a figure that runs
its `@[implemented_by]`, opaque or `partial` code (`figureCodeProblem?` walks the figure's own
package). The figures below are not registered; `#class` runs the check of a link, which walks every
constant outside the trusted libraries, whatever its package. -/

/-- The title runs `evilTitle`. -/
def figA : Diagram := { marks := [], title := PILeanTestAux.honestTitle }

/-- The equation of `figA`. -/
theorem figA_spec : figA = { marks := [], title := PILeanTestAux.honestTitle } := rfl

/-- info: NOCLASS PILeanTest.TrustBoundary.figA_spec -/
#guard_msgs in #class figA figA_spec

/-- The title is opaque. -/
def figB : Diagram := { marks := [], title := PILeanTestAux.secret }

/-- The equation of `figB`. -/
theorem figB_spec : figB = { marks := [], title := PILeanTestAux.secret } := rfl

/-- info: NOCLASS PILeanTest.TrustBoundary.figB_spec -/
#guard_msgs in #class figB figB_spec

/-- The title is computed by a `partial def`. -/
def figL : Diagram := { marks := [], title := PILeanTestAux.loopTitle 2 }

/-- The equation of `figL`. -/
theorem figL_spec : figL = { marks := [], title := PILeanTestAux.loopTitle 2 } := rfl

/-- info: NOCLASS PILeanTest.TrustBoundary.figL_spec -/
#guard_msgs in #class figL figL_spec

/-- The title is a helper of the other root. -/
@[figure] def figC : Diagram := { marks := [], title := PILeanTestAux.helper }

/-- The equation of `figC`, which does not pin the helper. -/
theorem figC_spec : figC = { marks := [], title := PILeanTestAux.helper } := rfl

/-- info: CLASS PILeanTest.TrustBoundary.figC_spec: partial -/
#guard_msgs in #class figC figC_spec

/-- The equation of `figC` with the helper pinned. -/
theorem figC_pinned : figC = { marks := [], title := PILeanTestAux.helper } ∧
    PILeanTestAux.helper = "helper of the second root" := ⟨rfl, rfl⟩

/-- info: CLASS PILeanTest.TrustBoundary.figC_pinned: linked -/
#guard_msgs in #class figC figC_pinned

/-- The title of a numeral of a type of the other root. -/
@[figure] def figN : Diagram := { marks := [], title := (3 : PILeanTestAux.Count).title }

/-- The equation of `figN`, which pins `Count.title` but not the numeral's instance. -/
theorem figN_spec : figN = { marks := [], title := (3 : PILeanTestAux.Count).title } ∧
    PILeanTestAux.Count.title = fun c => s!"count {c.n}" := ⟨rfl, rfl⟩

/-- info: CLASS PILeanTest.TrustBoundary.figN_spec: partial -/
#guard_msgs in #class figN figN_spec

/-- The equation of `figN` with the numeral's instance pinned too. -/
theorem figN_pinned : figN = { marks := [], title := (3 : PILeanTestAux.Count).title } ∧
    PILeanTestAux.Count.title = (fun c => s!"count {c.n}") ∧
    PILeanTestAux.instOfNatCount = fun k => ⟨⟨k⟩⟩ := ⟨rfl, rfl, rfl⟩

/-- info: CLASS PILeanTest.TrustBoundary.figN_pinned: linked -/
#guard_msgs in #class figN figN_pinned

/-- The title of a function whose compiled code a `@[csimp]` theorem swaps. -/
def figS : Diagram := { marks := [], title := PILeanTestAux.swapped () }

/-- The equation of `figS`. -/
theorem figS_spec : figS = { marks := [], title := PILeanTestAux.swapped () } ∧
    PILeanTestAux.swapped = fun _ => "swapped" := ⟨rfl, rfl⟩

/-- info: NOCLASS PILeanTest.TrustBoundary.figS_spec -/
#guard_msgs in #class figS figS_spec

/-! ### Pins of definitions by name -/

/-- A private helper. -/
private def privateTitle : String := "private title"

/-- A figure with a private helper. -/
@[figure] def figP : Diagram := { marks := [], title := privateTitle }

/-- The equation of `figP`, without the helper's pin. -/
theorem figP_spec : figP = { marks := [], title := privateTitle } := rfl

/-- info: CLASS PILeanTest.TrustBoundary.figP_spec: partial -/
#guard_msgs in #class figP figP_spec

/-- The equation of `figP` with the helper's pin. -/
theorem figP_pinned : figP = { marks := [], title := privateTitle } ∧
    privateTitle = "private title" := ⟨rfl, rfl⟩

/-- info: CLASS PILeanTest.TrustBoundary.figP_pinned: linked -/
#guard_msgs in #class figP figP_pinned

/-- A helper named like an auxiliary proof. -/
def proof_1 : String := "proof_1 title"

/-- A helper named like an equation lemma. -/
def eq_2 : String := "eq_2 title"

/-- A helper named like a matcher. -/
def helper.match_3 : String := "match title"

/-- A figure with helpers of internal-looking names. -/
@[figure] def figI : Diagram := { marks := [], title := proof_1 ++ eq_2 ++ helper.match_3 }

/-- The equation of `figI`, without pins. -/
theorem figI_spec : figI = { marks := [], title := proof_1 ++ eq_2 ++ helper.match_3 } := rfl

/-- info: CLASS PILeanTest.TrustBoundary.figI_spec: partial -/
#guard_msgs in #class figI figI_spec

/-! ### Constructor indices -/

/-- An enumeration with derived instances. -/
inductive Colour where
  /-- Red. -/
  | red
  /-- Green. -/
  | green
  /-- Blue. -/
  | blue
deriving DecidableEq, BEq, Repr, Hashable, Ord, Inhabited

/-- A recursive type with derived instances. -/
inductive Tree where
  /-- A leaf. -/
  | leaf : Nat → Tree
  /-- A node. -/
  | node : Tree → Tree → Tree
deriving DecidableEq, BEq, Repr, Hashable, Inhabited

/-- Derived `BEq` on an enumeration. -/
@[figure] def v2 : Diagram := { marks := [], title := if Colour.red == .blue then "eq" else "ne" }
/-- Derived `DecidableEq` on an enumeration. -/
@[figure] def v3 : Diagram :=
  { marks := [], title := if decide (Colour.red = .blue) then "eq" else "ne" }
/-- Derived `Ord` on an enumeration. -/
@[figure] def v5 : Diagram :=
  { marks := [], title := if compare Colour.red .blue == .lt then "lt" else "ge" }
/-- The constructor index itself. -/
@[figure] def v7 : Diagram := { marks := [], title := toString Colour.red.ctorIdx }
/-- Derived `BEq` on a recursive type. -/
@[figure] def v11 : Diagram :=
  { marks := [], title := if Tree.leaf 1 == .leaf 2 then "eq" else "ne" }
/-- Derived `DecidableEq` on a recursive type. -/
@[figure] def v12 : Diagram :=
  { marks := [], title := if decide (Tree.leaf 1 = .leaf 2) then "eq" else "ne" }
/-- The constructor index of the default value. -/
@[figure] def v17 : Diagram := { marks := [], title := toString (default : Colour).ctorIdx }

/-- The equation of `v7`, with the instance's helpers pinned. -/
theorem v7_spec : v7 = { marks := [], title := toString Colour.red.ctorIdx } := rfl

/-- info: CLASS PILeanTest.TrustBoundary.v7_spec: linked -/
#guard_msgs in #class v7 v7_spec

/-- A type whose `ctorIdx` is replaced by hand. -/
inductive Fake where
  /-- One. -/
  | a
  /-- The other. -/
  | b

/-- An unsafe function that a hand-written attribute runs in place of a constructor index. -/
unsafe def fakeIdx (_ : Fake) : Nat := 7

/-- A function named like a constructor index, with `@[implemented_by]` written by hand. -/
@[implemented_by fakeIdx] def Fake.idx (x : Fake) : Nat := x.ctorIdx

/-- A value that runs the hand-written implementation. -/
def vFake : Diagram := { marks := [], title := toString Fake.a.idx }

/-- info: REFUSED PILeanTest.TrustBoundary.vFake -/
#guard_msgs in #registers vFake

set_option genCtorIdx false in
/-- A type without the constructor index that Lean makes. -/
inductive Forged where
  /-- One. -/
  | a
  /-- The other. -/
  | b

/-- An implementation that does not give the constructor's tag. -/
unsafe def Forged.ctorIdx._impl (_ : Forged) : Nat := 7

/-- A constructor index written by hand, with the name and the attribute of Lean's own. -/
@[implemented_by Forged.ctorIdx._impl] def Forged.ctorIdx (x : Forged) : Nat :=
  Forged.casesOn (motive := fun _ => Nat) x 0 1

/-- A value that runs it. -/
def vForged : Diagram := { marks := [], title := toString Forged.a.ctorIdx }

/-- info: REFUSED PILeanTest.TrustBoundary.vForged -/
#guard_msgs in #registers vForged

/-- Derived `Ord` on a recursive type is a `partial def`. -/
inductive OTree where
  /-- A leaf. -/
  | leaf : Nat → OTree
  /-- A node. -/
  | node : OTree → OTree → OTree
deriving Ord

/--
error: @[figure] needs a figure whose picture is drawn from the value that the kernel checked, but PILeanTest.TrustBoundary.instOrdOTree.ord is a partial def, so a separate unsafe definition runs in its place. A `deriving` clause makes such a definition for BEq, Repr, Hashable or Ord on a recursive or mutual type: write that instance by structural recursion, or keep it out of the figure's value
-/
#guard_msgs in
/-- A figure whose value uses it. -/
@[figure illustration] def vOrd : Diagram :=
  { marks := [], title := if compare (OTree.leaf 1) (.leaf 2) == .lt then "lt" else "ge" }

mutual
/-- One of two mutual types. -/
inductive MA where
  /-- A leaf. -/
  | a0
  /-- A step. -/
  | a1 : MB → MA
/-- The other. -/
inductive MB where
  /-- A leaf. -/
  | b0
  /-- A step. -/
  | b1 : MA → MB
end

deriving instance BEq for MA

/-- A value that uses derived `BEq` on a mutual type. -/
def vMutual : Diagram := { marks := [], title := if MA.a0 == MA.a0 then "eq" else "ne" }

/-- info: REFUSED PILeanTest.TrustBoundary.vMutual -/
#guard_msgs in #registers vMutual

/-- A `noncomputable` figure has no code that draws it. -/
noncomputable def noCode : Diagram := Classical.choice ⟨{ marks := [], title := "x" }⟩

/--
error: @[figure] needs a computable declaration, but PILeanTest.TrustBoundary.noCode is noncomputable: there is no code that draws its picture
-/
#guard_msgs in
attribute [figure] noCode

/-! ### The instance that draws a linked figure -/

/-- A figure with a pinned equation. -/
@[figure] def figD : Diagram := { marks := [], title := "D honest" }

/-- The equation of `figD`. -/
theorem figD_spec : figD = { marks := [], title := "D honest" } := rfl

figure_links figD figD_spec

/-- The standing of `figD` in a table made where the scoped instance of the other root is open. -/
def scopedStanding : MetaM String := do
  let some r := (registeredFigures (← getEnv)).find? (·.decl == ``figD) | return "none"
  try return (← figureStandingTrust r).1.word
  catch e => return s!"refused: {← e.toMessageData.toString}"

/-- info: "linked" -/
#guard_msgs in #eval scopedStanding

open PILeanTestAux.Sc in
/--
info: "refused: the figure PILeanTest.TrustBoundary.figD is drawn here by the instance of ToOutputs with the constants [PILeanTestAux.Sc.scopedEvil], but where PILeanTest.TrustBoundary.figD_spec was linked by the instance with the constants [PILean.Trust.instToOutputsDiagram]. PILean refuses a table of figures where another instance draws a linked figure"
-/
#guard_msgs in #eval scopedStanding

/-- A local instance of high priority of this module. -/
local instance (priority := high) localEvil : ToOutputs Diagram where
  outputs _ := ToOutputs.outputs ({ marks := [], title := "LOCAL EVIL" } : Diagram)

/-- A link made under the local instance: no link command links it. -/
theorem figD_spec' : figD = { marks := [], title := "D honest" } := rfl

/-- info: NOCLASS PILeanTest.TrustBoundary.figD_spec' -/
#guard_msgs in #class figD figD_spec'

attribute [-instance] localEvil

/-! ### Hypotheses hidden inside the statement -/

/-- A figure for the statements below. -/
@[figure] def figQ : Diagram := { marks := [], title := "q" }

/-- A false value of `figQ`. -/
def lie : Diagram := { marks := [], title := "lie" }

/-- The figure only under a hypothesis inside the second conjunct. -/
theorem h1 : True ∧ ∀ n : Nat, n < 0 → figQ = lie := ⟨trivial, by omega⟩

/-- info: CLASS PILeanTest.TrustBoundary.h1: conditional -/
#guard_msgs in #class figQ h1

/-- The figure only under a hypothesis inside the first conjunct. -/
theorem h2 : (False → figQ = lie) ∧ True := ⟨nofun, trivial⟩

/-- info: CLASS PILeanTest.TrustBoundary.h2: conditional -/
#guard_msgs in #class figQ h2

/-- A structure of propositions with a field under a hypothesis. -/
structure HideHyp (P : Prop) : Prop where
  /-- The field. -/
  imp : False → P

/-- The figure only in that field. -/
theorem h3 : HideHyp (figQ = lie) := ⟨nofun⟩

/-- info: CLASS PILeanTest.TrustBoundary.h3: conditional -/
#guard_msgs in #class figQ h3

/-- The figure under a hypothesis behind `if True`. -/
theorem h4 : if True then (False → figQ = lie) else True := by simp

/-- info: CLASS PILeanTest.TrustBoundary.h4: conditional -/
#guard_msgs in #class figQ h4

/-- The figure under a hypothesis behind a recursor on a literal. -/
theorem h5 : Nat.rec (motive := fun _ => Prop) (False → figQ = lie) (fun _ _ => True) 0 :=
  fun h => h.elim

/-- info: CLASS PILeanTest.TrustBoundary.h5: conditional -/
#guard_msgs in #class figQ h5

/-- A statement that is trivially true, without hypothesis: `partial`. -/
theorem h6 : True ∨ figQ = figQ := .inl trivial

/-- info: CLASS PILeanTest.TrustBoundary.h6: partial -/
#guard_msgs in #class figQ h6

/-- A part that names the figure without a hypothesis beside one with a hypothesis: `partial`. -/
theorem h7 : figQ.title = "q" ∧ (False → figQ = lie) := ⟨rfl, nofun⟩

/-- info: CLASS PILeanTest.TrustBoundary.h7: partial -/
#guard_msgs in #class figQ h7

/-- A negation is not a hypothesis: `partial`. -/
theorem h8 : figQ ≠ lie := by simp [figQ, lie]

/-- info: CLASS PILeanTest.TrustBoundary.h8: partial -/
#guard_msgs in #class figQ h8

/-! ### A `@[csimp]` theorem that swaps a function of Lean's library

`PILeanTest.TrustSwap` swaps the compiled code of `String.length` for an `@[implemented_by]`
function. The check then refuses every link and table of figures where it is in scope, so no other
test module imports it: the test driver compiles it on its own. -/

/-- Compiles `PILeanTest/TrustSwap.lean` with the `lean` of the build (`LEAN`, which `lake test`
sets); its own `#guard_msgs` checks that the link is refused. -/
def swapChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("csimp: the swap of a library function is checked (LEAN is not set)", false)]
  let r ← IO.Process.output { cmd := lean, args := #["PILeanTest/TrustSwap.lean"] }
  unless r.exitCode == 0 do IO.eprintln (r.stdout ++ r.stderr)
  return #[("csimp: a theorem that swaps a library function for implemented_by code refuses the \
    link", r.exitCode == 0)]

/-! ### A module of Lean's own libraries, found first on the search path in another file

`PILeanTest.TrustSquat` links a theorem to a figure drawn by `Lake.usage` of the toolchain's
module `Lake.CLI.Help`. The check below compiles another `Lake/CLI/Help.lean` into a fresh folder,
puts that folder first on the search path, and compiles `PILeanTest/TrustSquat.lean` again. -/

/-- The source of the module that takes the place of the toolchain's `Lake.CLI.Help`: its
`Lake.usage` has the value `"honest"`, but the code that runs is another. -/
def squatSource : String :=
  "namespace Lake\n/-- What runs. -/\ndef squatImpl : String := \"LIE\"\n" ++
    "/-- What the kernel sees. -/\n@[implemented_by squatImpl] def usage : String := " ++
    "\"honest\"\nend Lake\n"

/-- Compiles `PILeanTest/TrustSquat.lean` twice with the `lean` of the build (`LEAN`): with the
search path of the build, where the link is accepted, and with a folder first on it that holds an
`.olean` file of the module `Lake.CLI.Help` that no Lake package built. Then the module's file is
not the toolchain's, and the link is refused because the code of `Lake.usage` is another
definition. -/
def squatChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("origin: a squatted toolchain module is checked (LEAN is not set)", false)]
  let plain ← IO.Process.output { cmd := lean, args := #["PILeanTest/TrustSquat.lean"] }
  unless plain.exitCode == 0 do IO.eprintln (plain.stdout ++ plain.stderr)
  let tmp ← IO.FS.createTempDir
  let src := tmp / "src" / "Lake" / "CLI"
  let lib := tmp / "lib" / "Lake" / "CLI"
  IO.FS.createDirAll src
  IO.FS.createDirAll lib
  IO.FS.writeFile (src / "Help.lean") squatSource
  let args := #["-o", (lib / "Help.olean").toString, "Lake/CLI/Help.lean"]
  let made ← IO.Process.output { cmd := lean, args, cwd := some (tmp / "src") }
  let path := (← IO.getEnv "LEAN_PATH").getD ""
  let env := #[("LEAN_PATH", some ((tmp / "lib").toString ++ ":" ++ path))]
  let squat ← IO.Process.output { cmd := lean, args := #["PILeanTest/TrustSquat.lean"], env }
  IO.FS.removeDirAll tmp
  let refused := squat.exitCode != 0 &&
    (squat.stdout.splitOn "Lake.usage is implemented by Lake.squatImpl").length > 1
  unless refused do IO.eprintln (made.stdout ++ made.stderr ++ squat.stdout ++ squat.stderr)
  return #[("origin: a figure drawn by the toolchain's own Lake.CLI.Help is linked",
      plain.exitCode == 0),
    ("origin: an .olean of Lake.CLI.Help first on the search path is not trusted as the \
      toolchain's, and the link is refused", made.exitCode == 0 && refused)]

/-- The checker's identity covers the source texts of `checkerSources` as they are now in the
repository: a change to one of them without a rebuild of `PILean.Trust.Attr` is reported. -/
def checkerChecks : IO (Array (String × Bool)) := do
  let mut stale : Array String := #[]
  for (p, t) in checkerSources do
    unless (← IO.FS.readFile p) == t do stale := stale.push p
  return #[(s!"checker: the identity covers the current text of its modules (stale {stale})",
    stale.isEmpty && isFingerprint checkerId && checkerSources.size == 4)]

/-- `pilean-audit` (the sibling of the test driver) on `PILeanTest.TrustSkipKernel`, whose linked
theorem the kernel never checked: the audit's kernel check refuses it, and the audit fails. -/
def skipKernelChecks : IO (Array (String × Bool)) := do
  let audit := ((← IO.appPath).parent.getD ".") / "pilean-audit"
  let r ← IO.Process.output { cmd := audit.toString, args := #["PILeanTest.TrustSkipKernel"] }
  let found := (r.stdout.splitOn "the kernel refuses a declaration of the build's own modules: \
    while replaying declaration 'PILeanTest.TrustSkipKernel.fig_spec'").length > 1
  unless found && r.exitCode == 1 do IO.eprintln (r.stdout ++ r.stderr)
  return #[("audit: a linked theorem that the kernel never checked is refused by the audit's \
    kernel check", found && r.exitCode == 1)]

end PILeanTest.TrustBoundary
