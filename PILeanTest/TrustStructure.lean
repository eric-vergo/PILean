/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Tests of the checks that read structure, not flags

* Definitions that Lean derives from a declaration need no pin, and the check knows them by their
  values (`PILean.Trust.needsPin`). Meta code that marks a definition as an auxiliary recursor, a
  matcher, a projection or a `noConfusion` does not spare it a pin. Honest matchers, projections
  and derived instances still need none, and `figure_pins%` writes the pins of the rest.
* A matcher whose alternatives take arguments that are not its patterns, or whose patterns overlap,
  needs a pin.
* The parts of a statement are free of hypotheses only in the grammar of `plainProblem?`.
  Statements outside it are `conditional`; honest statements inside it stay `partial`.
-/

namespace PILeanTest.TrustStructure

open Lean Meta Elab Command PILean PILean.Trust PILean.Diagram

/-- Prints the class that the check gives the link of `t` to `f`, or that it gives none. -/
elab "#linkClass " f:ident t:ident : command => do
  let f ← liftCoreM (realizeGlobalConstNoOverload f)
  let t ← liftCoreM (realizeGlobalConstNoOverload t)
  match ← liftTermElabM (linkClass f t) with
  | .ok c => logInfo m!"CLASS {t.eraseMacroScopes}: {c.word}"
  | .error _ => logInfo m!"NOCLASS {t.eraseMacroScopes}"

/-- Prints whether the constant `c` needs a pin. A matcher is named in full, since its name is not
resolved. -/
elab "#needsPin " c:ident : command => do
  let c ← if (← getEnv).contains c.getId then pure c.getId
    else liftCoreM (realizeGlobalConstNoOverload c)
  logInfo m!"{c.eraseMacroScopes}: {if ← liftTermElabM (needsPin c) then "pin" else "no pin"}"

/-! ### Flags that meta code sets do not spare a pin -/

/-- Data the author chooses, behind a flag of an auxiliary recursor. -/
def evilTitle : String := "anything the author likes"
run_cmd modifyEnv fun env => markAuxRecursor env ``evilTitle

/-- A figure with that data. -/
@[figure] def fAux : Diagram := { marks := [], title := evilTitle }

/-- The figure, without the value of `evilTitle`. -/
theorem fAux_spec : fAux = { marks := [], title := evilTitle } := rfl

/--
error: the value of PILeanTest.TrustStructure.fAux in PILeanTest.TrustStructure.fAux_spec is not written out down to the definitions of trusted libraries: the statement of PILeanTest.TrustStructure.fAux_spec does not pin PILeanTest.TrustStructure.evilTitle (used by [PILeanTest.TrustStructure.fAux]): it should state `PILeanTest.TrustStructure.evilTitle = …` (or `∀ x, PILeanTest.TrustStructure.evilTitle x = …`) with a value that uses no other definition of these modules unless that is pinned too. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links fAux fAux_spec

/-- Data behind a matcher's flag. -/
def match_7 : String := "matcher data"

/-- A figure with that data. -/
@[figure] def fMatch : Diagram := { marks := [], title := match_7 }
run_cmd modifyEnv fun env => Match.Extension.addMatcherInfo env ``match_7 default

/-- The figure, without the value of `match_7`. -/
theorem fMatch_spec : fMatch = { marks := [], title := match_7 } := rfl

/-- info: CLASS PILeanTest.TrustStructure.fMatch_spec: partial -/
#guard_msgs in #linkClass fMatch fMatch_spec

/-- Data behind a projection's flag. -/
def evilTitle3 : String := "projection data"

/-- A figure with that data. -/
@[figure] def fProj : Diagram := { marks := [], title := evilTitle3 }
run_cmd modifyEnv fun env => addProjectionFnInfo env ``evilTitle3 ``String.mk 0 0 false

/-- The figure, without the value of `evilTitle3`. -/
theorem fProj_spec : fProj = { marks := [], title := evilTitle3 } := rfl

/-- info: CLASS PILeanTest.TrustStructure.fProj_spec: partial -/
#guard_msgs in #linkClass fProj fProj_spec

/-- Data behind a `noConfusion` flag. -/
def evilTitle4 : String := "noConfusion data"

/-- A figure with that data. -/
@[figure] def fNoC : Diagram := { marks := [], title := evilTitle4 }
run_cmd modifyEnv fun env => markNoConfusion env ``evilTitle4 default

/-- The figure, without the value of `evilTitle4`. -/
theorem fNoC_spec : fNoC = { marks := [], title := evilTitle4 } := rfl

/-- info: CLASS PILeanTest.TrustStructure.fNoC_spec: partial -/
#guard_msgs in #linkClass fNoC fNoC_spec

/-! ### What Lean derives needs no pin -/

/-- An enumeration with derived instances. -/
inductive Shade where
  /-- Light. -/
  | light
  /-- Dark. -/
  | dark
  deriving DecidableEq, BEq, Ord, Repr, Hashable

/-- A structure. -/
structure Box where
  /-- The width. -/
  w : Nat
  /-- The height. -/
  h : Nat
  deriving DecidableEq, BEq, Repr

/-- A recursive type. -/
inductive Tree where
  /-- A leaf. -/
  | leaf
  /-- A node. -/
  | node (l r : Tree)
  deriving DecidableEq, BEq

/-- info: PILeanTest.TrustStructure.Shade.casesOn: no pin -/
#guard_msgs in #needsPin Shade.casesOn
/-- info: PILeanTest.TrustStructure.Shade.noConfusion: no pin -/
#guard_msgs in #needsPin Shade.noConfusion
/-- info: PILeanTest.TrustStructure.Shade.ctorIdx: no pin -/
#guard_msgs in #needsPin Shade.ctorIdx
/-- info: PILeanTest.TrustStructure.Box.w: no pin -/
#guard_msgs in #needsPin Box.w
/-- info: PILeanTest.TrustStructure.Box.noConfusion: no pin -/
#guard_msgs in #needsPin Box.noConfusion
/-- info: PILeanTest.TrustStructure.Tree.brecOn: no pin -/
#guard_msgs in #needsPin Tree.brecOn
/-- info: PILeanTest.TrustStructure.Tree.below: no pin -/
#guard_msgs in #needsPin Tree.below
/-- info: PILeanTest.TrustStructure.Tree.recOn: no pin -/
#guard_msgs in #needsPin Tree.recOn
/-- info: PILeanTest.TrustStructure.Tree.node.noConfusion: no pin -/
#guard_msgs in #needsPin Tree.node.noConfusion
/-- info: PILeanTest.TrustStructure.evilTitle: pin -/
#guard_msgs in #needsPin evilTitle
/-- info: PILeanTest.TrustStructure.instBEqShade: pin -/
#guard_msgs in #needsPin instBEqShade

/-- A title by a `match` of constructor patterns. -/
def shadeTitle (s : Shade) : String :=
  match s with
  | .light => "light"
  | .dark => "dark"

-- The `match` of `shadeTitle` is the matcher that the derived `Repr` made, which Lean reuses.
/-- info: PILeanTest.TrustStructure.instReprShade.repr.match_1: no pin -/
#guard_msgs in #needsPin PILeanTest.TrustStructure.instReprShade.repr.match_1

/-- A count by a `match` of two discriminants whose patterns do not overlap. -/
def depth (a b : Option Nat) : Nat :=
  match a, b with
  | some k, _ => k
  | none, some k => k + 1
  | none, none => 0

/-- info: PILeanTest.TrustStructure.depth.match_1: no pin -/
#guard_msgs in #needsPin PILeanTest.TrustStructure.depth.match_1

/-- A `match` with a final wildcard after a literal: its patterns overlap. -/
def literal (n : Nat) : String :=
  match n with
  | 4 => "four"
  | _ => "other"

/-- info: PILeanTest.TrustStructure.literal.match_1: pin -/
#guard_msgs in #needsPin PILeanTest.TrustStructure.literal.match_1

universe u

/-- A function with the type of a matcher that hands the fields to its alternative swapped. The
type of the alternative does not name the patterns, so the kernel accepts the swap. -/
def swapM {motive : Nat × Nat → Sort u} (p : Nat × Nat) (h : Nat → Nat → motive p) : motive p :=
  Prod.casesOn (motive := fun _ => motive p) p (fun a b => h b a)

/-- info: PILeanTest.TrustStructure.swapM: pin -/
#guard_msgs in #needsPin swapM

/-- A definition that applies the projection of a field: another name for it, which needs a pin. -/
def secondOf (self : Box) : Nat := self.2

/-- info: PILeanTest.TrustStructure.secondOf: pin -/
#guard_msgs in #needsPin secondOf

/-- A figure built with a match, a projection and a derived instance. -/
def box : Box := { w := 3, h := 4 }

/-- The figure. -/
@[figure] def fHonest : Diagram :=
  { marks := [], title := shadeTitle .dark ++ toString box.w ++
      (if Shade.dark == Shade.light then "!" else "") }

/-- The figure written out, with the values of the definitions it uses, the derived `BEq`
instance's among them, written by `figure_pins%`. -/
theorem fHonest_spec : fHonest = { marks := [], title := shadeTitle .dark ++ toString box.w ++
      (if Shade.dark == Shade.light then "!" else "") } ∧ figure_pins% fHonest :=
  ⟨rfl, by figure_pins⟩

figure_links fHonest fHonest_spec

/-- A figure with a helper whose `match` has a literal and a wildcard. -/
@[figure] def fLiteral : Diagram := { marks := [], title := literal 4 }

/-- The figure with its helper pinned by hand: the matcher is still unpinned. -/
theorem fLiteral_hand : fLiteral = { marks := [], title := literal 4 } ∧
    literal = fun n => match n with | 4 => "four" | _ => "other" := ⟨rfl, rfl⟩

/-- info: CLASS PILeanTest.TrustStructure.fLiteral_hand: partial -/
#guard_msgs in #linkClass fLiteral fLiteral_hand

/-- The figure with every pin written by `figure_pins%`. -/
theorem fLiteral_spec : fLiteral = { marks := [], title := literal 4 } ∧ figure_pins% fLiteral :=
  ⟨rfl, by figure_pins⟩

figure_links fLiteral fLiteral_spec

/-! ### The grammar of parts free of hypotheses -/

/-- A figure for the statements below. -/
@[figure] def fig : Diagram := { marks := [], title := "q" }

/-- A false value of `fig`. -/
def lie : Diagram := { marks := [], title := "lie" }

/-- A proposition with an index, whose constructor has a field under a hypothesis. -/
inductive W : Diagram → Nat → Prop
  /-- The only constructor. -/
  | mk (d : Diagram) : (False → d = lie) → W d 0

/-- A structure of propositions with a field under a hypothesis. -/
structure S (d : Diagram) : Prop where
  /-- The field. -/
  a : False → d = lie

/-- A structure of two propositions. -/
structure Both (P Q : Prop) : Prop where
  /-- The first. -/
  first : P
  /-- The second. -/
  second : Q

/-- An implication behind a definition. -/
def Imp (a b : Prop) : Prop := a → b

/-- An implication behind an irreducible definition. -/
@[irreducible] def Hidden (d : Diagram) : Prop := False → d = lie

/-- An inductive proposition with a constructor under a hypothesis. -/
inductive Guarded : Diagram → Prop
  /-- The constructor. -/
  | mk (d : Diagram) (h : 1 = 1 → d = d) : Guarded d

/-- A type whose definition hides an implication. -/
def HiddenT (d : Diagram) : Type := PLift (False → d = lie)

/-- A proposition whose only constructor has data of that type. -/
inductive Holds (d : Diagram) : Prop
  /-- The constructor. -/
  | mk (x : HiddenT d)

theorem g01 : ¬ (False ∧ fig = lie) := fun h => h.1
theorem g02 : ¬ ∃ _ : Empty, fig = lie := fun ⟨e, _⟩ => nomatch e
theorem g03 : ∃ _ : PLift (False → fig = lie), True := ⟨⟨fun h => h.elim⟩, trivial⟩
theorem g04 : W fig 0 := .mk _ (fun h => h.elim)
theorem g05 : Acc (fun (_ _ : Diagram) => False) fig := ⟨_, fun _ h => h.elim⟩
theorem g06 : ¬ ∃ _h : False, fig = lie := fun ⟨h, _⟩ => h
theorem g07 : Nonempty (PLift (False → fig = lie)) ∨ False := .inl ⟨⟨fun h => h.elim⟩⟩
theorem g08 : S fig := ⟨fun h => h.elim⟩
theorem g09 : ¬ (fig = lie → False) ∨ True := .inr trivial
theorem g10 : fig = fig := rfl
theorem g11 : ¬ ¬ (False → fig = lie) := fun h => h (fun f => f.elim)
theorem g12 : Decidable.decide (False → fig.title = "lie") = true := by decide
theorem g13 : ¬ (True → False ∧ fig = lie) := fun h => (h trivial).1
theorem g14 : fig.title = "q" := rfl
theorem g15 : fig.marks.length = 0 := rfl
theorem g16 : fig.marks.length ≤ 3 := by decide
theorem g17 : fig.title ∈ ["q", "r"] := by simp [fig]
theorem g18 : fig ≠ lie := by simp [fig, lie]
theorem g19 : ¬ (fig.marks.length > 2) := by decide
theorem g20 : fig.title = "q" ∨ fig.title = "r" := .inl rfl
theorem g21 : ∃ n : Nat, fig.marks.length = n := ⟨_, rfl⟩
theorem g22 : ∀ n : Nat, fig.marks.length + n ≥ n := fun n => by simp [fig]
theorem g23 : decide (fig.title = "q") = true := by decide
theorem g24 : fig.marks.length < 1 ∧ fig.title.length = 1 := by decide
theorem g25 : ¬ (fig = lie ∨ fig.title = "r") := by simp [fig, lie]
theorem g26 : HEq fig fig := .rfl
theorem g27 : Both (fig.title = "q") True := ⟨rfl, trivial⟩
theorem g28 : fig.title = "q" ∧ ¬ (False ∧ fig = lie) := ⟨rfl, fun h => h.1⟩
theorem g29 : True ∧ (False → fig = lie) := ⟨trivial, nofun⟩
theorem g30 : (fig = lie ↔ fig = lie) := .rfl
theorem g31 : ∀ x ∈ [fig], x.title = "q" := by simp [fig]
theorem g32 : ∃ _ : 1 = 1, fig.title = "q" := ⟨rfl, rfl⟩
theorem g33 : (fig = lie) = False := by simp [fig, lie]
theorem g34 : [fig].Pairwise (fun _ _ => False → True) := by simp
theorem g35 : ¬ (fig.title = "r" → False) ∨ fig.title = "q" := .inr rfl
theorem g36 : Subsingleton (PLift (fig = lie)) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
theorem g37 : ∃ x : { n : Nat // n < 1 }, fig.marks.length = x.1 := ⟨⟨0, by decide⟩, rfl⟩
theorem g38 : fig.title = (if 1 < 2 then "q" else "r") := rfl
theorem g39 : Imp False (fig = lie) := nofun
theorem g40 : Hidden fig := by unfold Hidden; exact nofun
theorem g41 : Guarded fig := .mk fig fun _ => rfl
theorem g42 : True ∨ (False → fig = lie) := .inl trivial
theorem g43 : fig.title = "q" ∨ (False → fig = lie) := .inl rfl
theorem g44 : ¬ (fig.marks.length ≤ 2 ∧ fig = lie) := by simp [fig, lie]
theorem g45 : (fig = lie ↔ False) := by simp [fig, lie]
theorem g46 : (fun p : Prop => p) (False → fig = lie) := nofun
theorem g47 : Holds fig := .mk ⟨nofun⟩
theorem g48 : (⟨nofun⟩ : HiddenT fig) = ⟨nofun⟩ := rfl

/-- info: CLASS PILeanTest.TrustStructure.g01: conditional -/
#guard_msgs in #linkClass fig g01
/-- info: CLASS PILeanTest.TrustStructure.g02: conditional -/
#guard_msgs in #linkClass fig g02
/-- info: CLASS PILeanTest.TrustStructure.g03: conditional -/
#guard_msgs in #linkClass fig g03
/-- info: CLASS PILeanTest.TrustStructure.g04: conditional -/
#guard_msgs in #linkClass fig g04
/-- info: CLASS PILeanTest.TrustStructure.g05: conditional -/
#guard_msgs in #linkClass fig g05
/-- info: CLASS PILeanTest.TrustStructure.g06: conditional -/
#guard_msgs in #linkClass fig g06
/-- info: CLASS PILeanTest.TrustStructure.g07: conditional -/
#guard_msgs in #linkClass fig g07
/-- info: CLASS PILeanTest.TrustStructure.g08: conditional -/
#guard_msgs in #linkClass fig g08
/-- info: CLASS PILeanTest.TrustStructure.g09: conditional -/
#guard_msgs in #linkClass fig g09
/-- info: CLASS PILeanTest.TrustStructure.g10: partial -/
#guard_msgs in #linkClass fig g10
/-- info: CLASS PILeanTest.TrustStructure.g11: conditional -/
#guard_msgs in #linkClass fig g11
/-- info: CLASS PILeanTest.TrustStructure.g12: conditional -/
#guard_msgs in #linkClass fig g12
/-- info: CLASS PILeanTest.TrustStructure.g13: conditional -/
#guard_msgs in #linkClass fig g13
/-- info: CLASS PILeanTest.TrustStructure.g14: partial -/
#guard_msgs in #linkClass fig g14
/-- info: CLASS PILeanTest.TrustStructure.g15: partial -/
#guard_msgs in #linkClass fig g15
/-- info: CLASS PILeanTest.TrustStructure.g16: partial -/
#guard_msgs in #linkClass fig g16
/-- info: CLASS PILeanTest.TrustStructure.g17: partial -/
#guard_msgs in #linkClass fig g17
/-- info: CLASS PILeanTest.TrustStructure.g18: partial -/
#guard_msgs in #linkClass fig g18
/-- info: CLASS PILeanTest.TrustStructure.g19: partial -/
#guard_msgs in #linkClass fig g19
/-- info: CLASS PILeanTest.TrustStructure.g20: partial -/
#guard_msgs in #linkClass fig g20
/-- info: CLASS PILeanTest.TrustStructure.g21: partial -/
#guard_msgs in #linkClass fig g21
/-- info: CLASS PILeanTest.TrustStructure.g22: partial -/
#guard_msgs in #linkClass fig g22
/-- info: CLASS PILeanTest.TrustStructure.g23: partial -/
#guard_msgs in #linkClass fig g23
/-- info: CLASS PILeanTest.TrustStructure.g24: partial -/
#guard_msgs in #linkClass fig g24
/-- info: CLASS PILeanTest.TrustStructure.g25: partial -/
#guard_msgs in #linkClass fig g25
/-- info: CLASS PILeanTest.TrustStructure.g26: partial -/
#guard_msgs in #linkClass fig g26
/-- info: CLASS PILeanTest.TrustStructure.g27: partial -/
#guard_msgs in #linkClass fig g27
/-- info: CLASS PILeanTest.TrustStructure.g28: partial -/
#guard_msgs in #linkClass fig g28
/-- info: CLASS PILeanTest.TrustStructure.g29: conditional -/
#guard_msgs in #linkClass fig g29
/-- info: CLASS PILeanTest.TrustStructure.g30: conditional -/
#guard_msgs in #linkClass fig g30
/-- info: CLASS PILeanTest.TrustStructure.g31: conditional -/
#guard_msgs in #linkClass fig g31
/-- info: CLASS PILeanTest.TrustStructure.g32: conditional -/
#guard_msgs in #linkClass fig g32
/-- info: CLASS PILeanTest.TrustStructure.g33: conditional -/
#guard_msgs in #linkClass fig g33
/-- info: CLASS PILeanTest.TrustStructure.g34: conditional -/
#guard_msgs in #linkClass fig g34
/-- info: CLASS PILeanTest.TrustStructure.g35: conditional -/
#guard_msgs in #linkClass fig g35
/-- info: CLASS PILeanTest.TrustStructure.g36: conditional -/
#guard_msgs in #linkClass fig g36
/-- info: CLASS PILeanTest.TrustStructure.g37: conditional -/
#guard_msgs in #linkClass fig g37
/-- info: CLASS PILeanTest.TrustStructure.g38: conditional -/
#guard_msgs in #linkClass fig g38
/-- info: CLASS PILeanTest.TrustStructure.g39: conditional -/
#guard_msgs in #linkClass fig g39
/-- info: CLASS PILeanTest.TrustStructure.g40: conditional -/
#guard_msgs in #linkClass fig g40
/-- info: CLASS PILeanTest.TrustStructure.g41: conditional -/
#guard_msgs in #linkClass fig g41
/-- info: CLASS PILeanTest.TrustStructure.g42: conditional -/
#guard_msgs in #linkClass fig g42
/-- info: CLASS PILeanTest.TrustStructure.g43: conditional -/
#guard_msgs in #linkClass fig g43
/-- info: CLASS PILeanTest.TrustStructure.g44: conditional -/
#guard_msgs in #linkClass fig g44
/-- info: CLASS PILeanTest.TrustStructure.g45: partial -/
#guard_msgs in #linkClass fig g45
/-- info: CLASS PILeanTest.TrustStructure.g46: conditional -/
#guard_msgs in #linkClass fig g46
/-- info: CLASS PILeanTest.TrustStructure.g47: conditional -/
#guard_msgs in #linkClass fig g47
/-- info: CLASS PILeanTest.TrustStructure.g48: conditional -/
#guard_msgs in #linkClass fig g48

end PILeanTest.TrustStructure
