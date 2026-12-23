/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Derivation

/-!
# Natural deduction for propositional logic

The rules of Gentzen's natural deduction for `∧`, `∨`, `→` and `⊥` as a `Checker` of derivations,
with a function for each rule that computes the conclusion:

```
open scoped PILean.Logic.Formula
open PILean.Logic.Natural

def swap (A B : Formula) : Derivation Formula :=
  impI "1" (A ⋏ B) (andI (andR (hyp (A ⋏ B) "1")) (andL (hyp (A ⋏ B) "1")))
```

`(swap "A" "B").Valid Natural.check` is decided by the kernel, and `Natural.sound` says that the
conclusion of a valid derivation is true whenever its open hypotheses are. So the conclusion of a
valid derivation without open hypotheses is a tautology (`Natural.tautology`).

The rule `⊥E` gives every formula from `⊥`. The rule `RAA` closes `¬A` over a derivation of `⊥` and
gives `A`; it is the only rule that is not intuitionistic (`Natural.checkIntuitionistic` refuses
it).
A negation `¬A` is `A → ⊥`, and is written as a negation.

## Main definitions

* `Formula`, `Formula.eval`, `Formula.Entails`.
* `Natural.check`, `Natural.checkIntuitionistic`.
* `Natural.hyp`, `andI`, `andL`, `andR`, `orL`, `orR`, `orE`, `impI`, `impE`, `botE`, `raa`.

## Main results

* `Natural.sound`, `Natural.tautology`.
-/

namespace PILean.Logic

/-- A formula of propositional logic. -/
inductive Formula where
  /-- A variable, by its LaTeX. -/
  | var (s : String)
  /-- The false formula. -/
  | bot
  /-- A conjunction. -/
  | and (a b : Formula)
  /-- A disjunction. -/
  | or (a b : Formula)
  /-- An implication. -/
  | imp (a b : Formula)
  deriving DecidableEq, Repr, Inhabited

instance : Coe String Formula := ⟨.var⟩

namespace Formula

/-- The negation of a formula: it implies the false one. -/
def neg (a : Formula) : Formula := .imp a .bot

@[inherit_doc] scoped infixr:35 " ⋏ " => Formula.and
@[inherit_doc] scoped infixr:30 " ⋎ " => Formula.or
@[inherit_doc] scoped infixr:25 " ➝ " => Formula.imp
@[inherit_doc] scoped prefix:max "∼" => Formula.neg

/-- The LaTeX of a formula, in parentheses when it binds less than `prec`: 0 for none, 1 for the
side of an implication, 2 for a member of a conjunction or a disjunction, 3 for a negation. -/
def texAt : Formula → Nat → String
  | .var s, _ => s
  | .bot, _ => "\\bot"
  | .imp a .bot, _ => s!"\\neg {a.texAt 3}"
  | .imp a b, p => paren (0 < p) s!"{a.texAt 1} \\to {b.texAt 1}"
  | .and a b, p => paren (1 < p) s!"{a.texAt 2} \\land {b.texAt 2}"
  | .or a b, p => paren (1 < p) s!"{a.texAt 2} \\lor {b.texAt 2}"
where
  /-- The text, in parentheses when `b` is true. -/
  paren (b : Bool) (s : String) : String := if b then s!"({s})" else s

instance : Judgement Formula := ⟨fun a => a.texAt 0⟩

/-- The truth of a formula when the variables have the truth values `v`. -/
def eval (v : String → Prop) : Formula → Prop
  | .var s => v s
  | .bot => False
  | .and a b => a.eval v ∧ b.eval v
  | .or a b => a.eval v ∨ b.eval v
  | .imp a b => a.eval v → b.eval v

/-- The property that `a` is true whenever all formulas of `Γ` are. -/
def Entails (Γ : List Formula) (a : Formula) : Prop :=
  ∀ v : String → Prop, (∀ g ∈ Γ, g.eval v) → a.eval v

end Formula

namespace Natural

open Formula

/-- The names of the rules, as formulas. -/
def names : List String :=
  ["{\\land}\\mathrm{I}", "{\\land}\\mathrm{E}_1", "{\\land}\\mathrm{E}_2", "{\\lor}\\mathrm{I}_1",
    "{\\lor}\\mathrm{I}_2", "{\\lor}\\mathrm{E}", "{\\to}\\mathrm{I}", "{\\to}\\mathrm{E}",
    "{\\bot}\\mathrm{E}", "\\mathrm{RAA}"]

/-- The rules of natural deduction without the reduction to absurdity. A rule may close only
hypotheses that are the formula it is about, and may close none. -/
def checkIntuitionistic : Checker Formula := fun rule ps c =>
  if rule = "{\\land}\\mathrm{I}" then match ps, c with
    | [⟨a, []⟩, ⟨b, []⟩], .and a' b' => a = a' ∧ b = b'
    | _, _ => false
  else if rule = "{\\land}\\mathrm{E}_1" then match ps with
    | [⟨.and a _, []⟩] => a = c
    | _ => false
  else if rule = "{\\land}\\mathrm{E}_2" then match ps with
    | [⟨.and _ b, []⟩] => b = c
    | _ => false
  else if rule = "{\\lor}\\mathrm{I}_1" then match ps, c with
    | [⟨a, []⟩], .or a' _ => a = a'
    | _, _ => false
  else if rule = "{\\lor}\\mathrm{I}_2" then match ps, c with
    | [⟨b, []⟩], .or _ b' => b = b'
    | _, _ => false
  else if rule = "{\\lor}\\mathrm{E}" then match ps with
    | [⟨.or a b, []⟩, ⟨c₁, as⟩, ⟨c₂, bs⟩] =>
      c₁ = c ∧ c₂ = c ∧ (∀ x ∈ as, x = a) ∧ (∀ x ∈ bs, x = b)
    | _ => false
  else if rule = "{\\to}\\mathrm{I}" then match ps, c with
    | [⟨b, as⟩], .imp a b' => b = b' ∧ ∀ x ∈ as, x = a
    | _, _ => false
  else if rule = "{\\to}\\mathrm{E}" then match ps with
    | [⟨.imp a b, []⟩, ⟨a', []⟩] => a = a' ∧ b = c
    | _ => false
  else if rule = "{\\bot}\\mathrm{E}" then match ps with
    | [⟨.bot, []⟩] => true
    | _ => false
  else false

/-- The rules of natural deduction: those of `checkIntuitionistic`, and the reduction to
absurdity. -/
def check : Checker Formula := fun rule ps c =>
  checkIntuitionistic rule ps c ||
    if rule = "\\mathrm{RAA}" then match ps with
      | [⟨.bot, as⟩] => ∀ x ∈ as, x = .neg c
      | _ => false
    else false

/-! ### The rules -/

/-- The hypothesis `a`, with a mark when a rule closes it. -/
def hyp (a : Formula) (mark : String := "") : Derivation Formula := .assume a mark

/-- From `A` and `B` to `A ∧ B`. -/
def andI (d e : Derivation Formula) : Derivation Formula :=
  .infer "{\\land}\\mathrm{I}" [d, e] (.and d.concl e.concl)

/-- From `A ∧ B` to `A`. -/
def andL (d : Derivation Formula) : Derivation Formula :=
  .infer "{\\land}\\mathrm{E}_1" [d] (match d.concl with | .and a _ => a | _ => .bot)

/-- From `A ∧ B` to `B`. -/
def andR (d : Derivation Formula) : Derivation Formula :=
  .infer "{\\land}\\mathrm{E}_2" [d] (match d.concl with | .and _ b => b | _ => .bot)

/-- From `A` to `A ∨ B`. -/
def orL (d : Derivation Formula) (b : Formula) : Derivation Formula :=
  .infer "{\\lor}\\mathrm{I}_1" [d] (.or d.concl b)

/-- From `B` to `A ∨ B`. -/
def orR (a : Formula) (d : Derivation Formula) : Derivation Formula :=
  .infer "{\\lor}\\mathrm{I}_2" [d] (.or a d.concl)

/-- From `A ∨ B`, a derivation of `C` from `A` and one from `B` to `C`; the hypotheses with the mark
`mark` are closed. -/
def orE (mark : String) (d e f : Derivation Formula) : Derivation Formula :=
  .infer "{\\lor}\\mathrm{E}" [d, e, f] e.concl [mark]

/-- From a derivation of `B` to `A → B`; the hypotheses `A` with the mark `mark` are closed. -/
def impI (mark : String) (a : Formula) (d : Derivation Formula) : Derivation Formula :=
  .infer "{\\to}\\mathrm{I}" [d] (.imp a d.concl) [mark]

/-- From `A → B` and `A` to `B`. -/
def impE (d e : Derivation Formula) : Derivation Formula :=
  .infer "{\\to}\\mathrm{E}" [d, e] (match d.concl with | .imp _ b => b | _ => .bot)

/-- From `⊥` to `C`. -/
def botE (c : Formula) (d : Derivation Formula) : Derivation Formula :=
  .infer "{\\bot}\\mathrm{E}" [d] c

/-- From a derivation of `⊥` to `C`; the hypotheses `¬C` with the mark `mark` are closed. -/
def raa (mark : String) (c : Formula) (d : Derivation Formula) : Derivation Formula :=
  .infer "\\mathrm{RAA}" [d] c [mark]

/-! ### Soundness -/

private theorem entails_closed {Γ as : List Formula} {a b : Formula} (h : Entails (as ++ Γ) b)
    (has : ∀ x ∈ as, x = a) {v : String → Prop} (hv : ∀ g ∈ Γ, g.eval v) (ha : a.eval v) :
    b.eval v :=
  h v fun g hg => (List.mem_append.1 hg).elim (fun hg => has g hg ▸ ha) (hv g)

private theorem keeps_intuitionistic : Derivation.Keeps checkIntuitionistic Entails := by
  intro r ps c Γ h H v hv
  unfold checkIntuitionistic at h
  repeat' split at h
  all_goals simp only [decide_eq_true_eq, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.nil_append] at h H
  · exact ⟨h.1 ▸ H.1 v hv, h.2 ▸ H.2 v hv⟩
  · exact h ▸ (H v hv).1
  · exact h ▸ (H v hv).2
  · exact Or.inl (h ▸ H v hv)
  · exact Or.inr (h ▸ H v hv)
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨H1, H2, H3⟩ := H
    rcases H1 v hv with ha | hb
    · exact h1 ▸ entails_closed H2 h3 hv ha
    · exact h2 ▸ entails_closed H3 h4 hv hb
  · exact fun ha => h.1 ▸ entails_closed H h.2 hv ha
  · exact h.2 ▸ H.1 v hv (h.1 ▸ H.2 v hv)
  · exact (H v hv).elim

private theorem keeps_check : Derivation.Keeps check Entails := by
  intro r ps c Γ h H
  simp only [check, Bool.or_eq_true] at h
  rcases h with h | h
  · exact keeps_intuitionistic r ps c Γ h H
  · intro v hv
    repeat' split at h
    all_goals simp only [decide_eq_true_eq, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at h H
    exact Classical.byContradiction fun hc => entails_closed H h hv hc

/-- The conclusion of a valid derivation is true whenever its open hypotheses are. -/
theorem sound {D : Derivation Formula} (h : D.Valid check) : Entails D.openHyps D.concl :=
  Derivation.sound (fun _ j hj _ hv => hv j hj) keeps_check h

/-- The conclusion of a valid derivation without open hypotheses is a tautology. -/
theorem tautology {D : Derivation Formula} (h : D.Valid check) (ho : D.openHyps = [])
    (v : String → Prop) : D.concl.eval v :=
  sound h v (by simp [ho])

end Natural

end PILean.Logic
