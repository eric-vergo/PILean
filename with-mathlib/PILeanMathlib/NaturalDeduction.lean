/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import PILean.Logic.Natural

/-!
# Natural deduction in Mathlib's Heyting and Boolean algebras

A formula of propositional logic has a value in each `HeytingAlgebra` when its variables have one:
`∧` is `⊓`, `∨` is `⊔`, `→` is `⇨` and `⊥` is `⊥`. A drawn derivation of natural deduction
(`PILean.Logic.Natural`) whose rules the kernel has checked is a proof of an inequality in every
such algebra: the meet of the open hypotheses is below the conclusion.

```
open PILean PILean.Logic PILean.Logic.Natural
open scoped PILean.Logic.Formula

/-- `A ∧ B → B ∧ A`. -/
def swap : Derivation Formula :=
  impI "1" ("A" ⋏ "B") (andI (andR (hyp ("A" ⋏ "B") "1")) (andL (hyp ("A" ⋏ "B") "1")))

#check swap.picture

example {H : Type*} [HeytingAlgebra H] (a b : H) : a ⊓ b ⇨ b ⊓ a = ⊤ :=
  Natural.value_eq_top (D := swap) (by decide) (by decide) fun s => if s = "A" then a else b
```

With the rule RAA, the same holds in each `BooleanAlgebra`. The theorems are about soundness: they
do not say that each true inequality has a derivation.

## Main definitions

* `Formula.value`: the value of a formula in a Heyting algebra.
* `Formula.EntailsIn`: the meet of formulas is below a formula, for all values of the variables.

## Main results

* `Natural.entailsIn`, `Natural.entailsIn_classical`: the open hypotheses of a valid derivation
  entail its conclusion in every Heyting algebra, and with RAA in every Boolean algebra.
* `Natural.value_eq_top`, `Natural.value_eq_top_classical`: the conclusion of a valid derivation
  without open hypotheses is `⊤`.
* `Natural.not_excludedMiddle`: no valid derivation without RAA and without open hypotheses ends in
  `A ∨ ¬A`.
-/

namespace PILean.Logic

namespace Formula

variable {H : Type*} [HeytingAlgebra H] (v : String → H)

/-- The value of a formula in a Heyting algebra, for the values `v` of the variables. -/
def value : Formula → H
  | .var s => v s
  | .bot => ⊥
  | .and a b => a.value ⊓ b.value
  | .or a b => a.value ⊔ b.value
  | .imp a b => a.value ⇨ b.value

@[simp] theorem value_var (s : String) : (var s).value v = v s := rfl
@[simp] theorem value_bot : bot.value v = ⊥ := rfl
@[simp] theorem value_and (a b : Formula) : (and a b).value v = a.value v ⊓ b.value v := rfl
@[simp] theorem value_or (a b : Formula) : (or a b).value v = a.value v ⊔ b.value v := rfl
@[simp] theorem value_imp (a b : Formula) : (imp a b).value v = a.value v ⇨ b.value v := rfl

/-- The value of a negation is the pseudocomplement. -/
@[simp] theorem value_neg (a : Formula) : a.neg.value v = (a.value v)ᶜ := himp_bot _

/-- In the Heyting algebra `Prop` the value of a formula is its truth. -/
theorem value_prop (v : String → Prop) (a : Formula) : a.value v = a.eval v := by
  induction a with
  | var | bot => rfl
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb => simp only [value, eval, iha, ihb]; rfl

/-- The property that the meet of the formulas `Γ` is below the formula `a` in the Heyting algebra
`H`, for all values of the variables. -/
def EntailsIn (H : Type*) [HeytingAlgebra H] (Γ : List Formula) (a : Formula) : Prop :=
  ∀ v : String → H, (Γ.map (value v)).foldr (· ⊓ ·) ⊤ ≤ a.value v

private theorem le_foldr_iff {x : H} {l : List H} : x ≤ l.foldr (· ⊓ ·) ⊤ ↔ ∀ y ∈ l, x ≤ y := by
  induction l with
  | nil => simp
  | cons y l ih => simp [ih]

/-- An element below all hypotheses is below the conclusion. -/
theorem entailsIn_iff {Γ : List Formula} {a : Formula} : EntailsIn H Γ a ↔
    ∀ (v : String → H) (x : H), (∀ g ∈ Γ, x ≤ g.value v) → x ≤ a.value v := by
  refine forall_congr' fun v => ⟨fun h x hx => le_trans (le_foldr_iff.2 ?_) h, fun h => h _ ?_⟩
  · simpa using hx
  · simpa using le_foldr_iff.1 (le_refl ((Γ.map (value v)).foldr (· ⊓ ·) ⊤))

end Formula

namespace Natural

open Formula

variable {H : Type*}

private theorem closed [HeytingAlgebra H] {Γ as : List Formula} {a b : Formula}
    (h : EntailsIn H (as ++ Γ) b) (has : ∀ x ∈ as, x = a) {v : String → H} {x : H}
    (hv : ∀ g ∈ Γ, x ≤ g.value v) : x ⊓ a.value v ≤ b.value v :=
  entailsIn_iff.1 h v _ fun g hg => (List.mem_append.1 hg).elim (fun hg => has g hg ▸ inf_le_right)
    fun hg => inf_le_left.trans (hv g hg)

private theorem keeps_checkIntuitionistic [HeytingAlgebra H] :
    Derivation.Keeps checkIntuitionistic (EntailsIn H) := by
  intro r ps c Γ h H'
  rw [entailsIn_iff]
  intro v x hv
  have use : ∀ {a : Formula}, EntailsIn H Γ a → x ≤ a.value v := fun h => entailsIn_iff.1 h v x hv
  unfold checkIntuitionistic at h
  repeat' split at h
  all_goals simp only [decide_eq_true_eq, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.nil_append] at h H'
  · exact le_inf (h.1 ▸ use H'.1) (h.2 ▸ use H'.2)
  · exact h ▸ (use H').trans inf_le_left
  · exact h ▸ (use H').trans inf_le_right
  · exact (h ▸ use H').trans le_sup_left
  · exact (h ▸ use H').trans le_sup_right
  · obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨H1, H2, H3⟩ := H'
    have e1 := closed H2 h3 hv
    have e2 := closed H3 h4 hv
    rw [h1] at e1
    rw [h2] at e2
    calc x ≤ x ⊓ (_ ⊔ _) := le_inf le_rfl (use H1)
      _ = _ := inf_sup_left _ _ _
      _ ≤ _ := sup_le e1 e2
  · exact le_himp_iff.2 (h.1 ▸ closed H' h.2 hv)
  · have e1 := use H'.1
    have e2 := use H'.2
    rw [← h.1] at e2
    exact h.2 ▸ (le_inf e1 e2).trans himp_inf_le
  · exact (use H').trans bot_le

private theorem keeps_check [BooleanAlgebra H] : Derivation.Keeps check (EntailsIn H) := by
  intro r ps c Γ h H'
  simp only [check, Bool.or_eq_true] at h
  rcases h with h | h
  · exact keeps_checkIntuitionistic r ps c Γ h H'
  · rw [entailsIn_iff]
    intro v x hv
    repeat' split at h
    all_goals simp only [decide_eq_true_eq, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at h H'
    have := closed H' h hv
    rw [value_neg, value_bot] at this
    simpa using (disjoint_iff_inf_le.2 this).le_compl_right

private theorem entailsIn_of_mem [HeytingAlgebra H] (Γ : List Formula) (j : Formula) (hj : j ∈ Γ) :
    EntailsIn H Γ j :=
  entailsIn_iff.2 fun _ _ hv => hv j hj

/-- **In every Heyting algebra the meet of the open hypotheses of a valid derivation is below its
conclusion.** -/
theorem entailsIn [HeytingAlgebra H] {D : Derivation Formula} (h : D.Valid checkIntuitionistic) :
    EntailsIn H D.openHyps D.concl :=
  Derivation.sound entailsIn_of_mem keeps_checkIntuitionistic h

/-- In every Boolean algebra the same holds for derivations that may use RAA. -/
theorem entailsIn_classical [BooleanAlgebra H] {D : Derivation Formula} (h : D.Valid check) :
    EntailsIn H D.openHyps D.concl :=
  Derivation.sound entailsIn_of_mem keeps_check h

/-- The conclusion of a valid derivation without open hypotheses is `⊤` in every Heyting algebra. -/
theorem value_eq_top [HeytingAlgebra H] {D : Derivation Formula} (h : D.Valid checkIntuitionistic)
    (ho : D.openHyps = []) (v : String → H) : D.concl.value v = ⊤ := by
  have := entailsIn (H := H) h v
  rwa [ho, List.map_nil, List.foldr_nil, top_le_iff] at this

/-- The conclusion of a valid derivation without open hypotheses, which may use RAA, is `⊤` in every
Boolean algebra. -/
theorem value_eq_top_classical [BooleanAlgebra H] {D : Derivation Formula} (h : D.Valid check)
    (ho : D.openHyps = []) (v : String → H) : D.concl.value v = ⊤ := by
  have := entailsIn_classical (H := H) h v
  rwa [ho, List.map_nil, List.foldr_nil, top_le_iff] at this

/-- Without RAA there is no valid derivation of `A ∨ ¬A` without open hypotheses, because its value
is not `⊤` in the chain of three elements. -/
theorem not_excludedMiddle {D : Derivation Formula} (h : D.Valid checkIntuitionistic)
    (ho : D.openHyps = []) : D.concl ≠ .or "A" (.neg "A") := by
  intro hc
  have := value_eq_top h ho fun _ => (1 : Fin 3)
  rw [hc] at this
  exact absurd this (by decide)

end Natural

end PILean.Logic
