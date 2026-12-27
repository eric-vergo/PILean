/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Computability.EpsilonNFA
import PILean.Logic.Automaton
import PILeanMathlib.Enumeration

/-!
# Mathlib's automata as state diagrams

The state diagram of a `DFA`, an `NFA` or an `εNFA` of Mathlib, in one call:

```
open PILean PILean.Logic

abbrev div3 : DFA (Fin 2) (Fin 3) where
  step r b := 2 * r + b.castLE (by decide)
  start := 0
  accept := {0}

#check (Automaton.ofDFA div3).picture
```

The types of the letters and of the states need a `FinEnum`, which lists their elements, and the
sets of the automaton need to be decidable. Lean finds that by itself when the automaton is an
`abbrev`. The names in the picture come from `PILean.Diagram.PicName`; the arguments `name` and
`letter` replace them. For a type of your own, `deriving FinEnum, PILean.Diagram.PicName` gives
both.

An `Automaton` of PILean knows its states and letters by their names only. So the names must be
different, and the empty name is a transition that reads nothing. When the names that are given do
not have this property, `distinctNames` numbers the states `q_0, q_1, …` and `letterNames` the
letters `a_0, a_1, …` instead. `letterNames` also does this when a letter has a name that looks like
`ε`, the sign of a transition that reads nothing. Names are different when they are different
strings: `1` and `{1}` are, although they look the same.

`(Automaton.ofDFA M).picture (word := some w)` marks a path of the word `w`, a list of names of
letters. After a renumbering these are the new names.

The places of the states are found for small automata. For a large one,
`(Automaton.ofDFA M).picture (.places ps)` draws the states at the points `ps`.

## Main definitions

* `distinctNames`: names that are different and not empty.
* `letterNames`: names of letters that are also different from `ε`.
* `Automaton.ofDFA`, `Automaton.ofNFA`, `Automaton.ofεNFA`: the automaton to draw.
-/

namespace PILean.Logic

open PILean.Diagram (picName PicName)

variable {α σ : Type*}

/-! ### Names that are different -/

/-- The names `name` when they are different and none is empty, and else the names `base_0`,
`base_1`, … by the numbers of the elements. -/
def distinctNames [FinEnum α] (base : String) (name : α → String) (a : α) : String :=
  if Function.Injective name ∧ ∀ b, name b ≠ "" then name a
  else base ++ "_{" ++ (FinEnum.equiv a : ℕ).repr ++ "}"

section distinctNames

variable [FinEnum α] (base : String) {name : α → String}

/-- The names of a letter that look like the sign `ε` of a transition that reads nothing. -/
def epsilonNames : List String := ["ε", "ϵ", "\\varepsilon", "\\epsilon", "$ε$", "$ϵ$",
  "$\\varepsilon$", "$\\epsilon$"]

/-- The names of the letters: `letter` when these names are different, none is empty and none looks
like `ε`, and else `a_0`, `a_1`, … by the numbers of the letters. -/
def letterNames (letter : α → String) : α → String :=
  distinctNames "a" (if ∀ a, letter a ∉ epsilonNames then letter else fun _ => "")

end distinctNames

namespace Automaton

/-! ### Automata with silent moves -/

/-- The letter of a transition of an `εNFA` as PILean writes it: the empty string for `none`. -/
def symbol (letter : α → String) : Option α → String
  | none => ""
  | some a => letter a

/-- The automaton of a Mathlib `εNFA`. Its states are all elements of `σ`, named by `name` and in
the order of `FinEnum`, and its letters are named by `letter`. The names are made different when
they are not (`distinctNames`, `letterNames`). -/
def ofεNFA [FinEnum α] [FinEnum σ] (M : εNFA α σ)
    (name : σ → String := by exact PILean.Diagram.picName)
    (letter : α → String := by exact PILean.Diagram.picName) [∀ s a t, Decidable (t ∈ M.step s a)]
    [DecidablePred (· ∈ M.start)] [DecidablePred (· ∈ M.accept)] : Automaton where
  states := (FinEnum.toList σ).map (distinctNames "q" name)
  transitions := (FinEnum.toList σ).flatMap fun s =>
    (none :: (FinEnum.toList α).map some).flatMap fun a =>
      ((FinEnum.toList σ).filter (· ∈ M.step s a)).map fun t =>
        (distinctNames "q" name s, symbol (letterNames letter) a, distinctNames "q" name t)
  initial := ((FinEnum.toList σ).filter (· ∈ M.start)).map (distinctNames "q" name)
  accepting := ((FinEnum.toList σ).filter (· ∈ M.accept)).map (distinctNames "q" name)

/-! ### Automata without silent moves -/

section NFA

variable (M : NFA α σ)

instance [∀ s a t, Decidable (t ∈ M.step s a)] : ∀ s a t, Decidable (t ∈ M.toεNFA.step s a)
  | _, none, _ => .isFalse id
  | s, some a, t => inferInstanceAs (Decidable (t ∈ M.step s a))

instance [h : DecidablePred (· ∈ M.start)] : DecidablePred (· ∈ M.toεNFA.start) := h

instance [h : DecidablePred (· ∈ M.accept)] : DecidablePred (· ∈ M.toεNFA.accept) := h

variable [FinEnum α] [FinEnum σ]

/-- The automaton of a Mathlib `NFA`. Its states are all elements of `σ`, named by `name` and in the
order of `FinEnum`, and its letters are named by `letter`. -/
def ofNFA (name : σ → String := by exact PILean.Diagram.picName)
    (letter : α → String := by exact PILean.Diagram.picName)
    [∀ s a t, Decidable (t ∈ M.step s a)] [DecidablePred (· ∈ M.start)]
    [DecidablePred (· ∈ M.accept)] : Automaton :=
  ofεNFA M.toεNFA name letter

variable (name : σ → String) (letter : α → String) [∀ s a t, Decidable (t ∈ M.step s a)]
  [DecidablePred (· ∈ M.start)] [DecidablePred (· ∈ M.accept)]

end NFA

/-! ### Deterministic automata -/

section DFA

variable (M : DFA α σ)

instance [DecidableEq σ] : ∀ s a t, Decidable (t ∈ M.toNFA.step s a) :=
  fun s a t => inferInstanceAs (Decidable (t = M.step s a))

instance [DecidableEq σ] : DecidablePred (· ∈ M.toNFA.start) :=
  fun s => inferInstanceAs (Decidable (s = M.start))

instance [h : DecidablePred (· ∈ M.accept)] : DecidablePred (· ∈ M.toNFA.accept) := h

section Product

universe u v

variable {α : Type u} {σ τ : Type v} (M : DFA α σ) (N : DFA α τ)

instance [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] :
    DecidablePred (· ∈ (M.inter N).accept) :=
  fun s => inferInstanceAs (Decidable (s.1 ∈ M.accept ∧ s.2 ∈ N.accept))

instance [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] :
    DecidablePred (· ∈ (M.union N).accept) :=
  fun s => inferInstanceAs (Decidable (s.1 ∈ M.accept ∨ s.2 ∈ N.accept))

end Product

variable [FinEnum α] [FinEnum σ]

/-- The automaton of a Mathlib `DFA`. Its states are all elements of `σ`, named by `name` and in the
order of `FinEnum`, and its letters are named by `letter`. -/
def ofDFA (name : σ → String := by exact PILean.Diagram.picName)
    (letter : α → String := by exact PILean.Diagram.picName)
    [DecidablePred (· ∈ M.accept)] : Automaton :=
  ofNFA M.toNFA name letter

variable (name : σ → String) (letter : α → String) [DecidablePred (· ∈ M.accept)]

end DFA

end Automaton

end PILean.Logic
