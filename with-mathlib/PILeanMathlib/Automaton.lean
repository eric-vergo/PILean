/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Computability.EpsilonNFA
import PILean.Logic.Automaton
import PILeanMathlib.Enumeration
import Std.Data.String.ToNat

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
`ε`, the sign of a transition that reads nothing. Thus the theorems below hold for every automaton
and all names. Names are different when they are different strings: `1` and `{1}` are, although they
look the same.

`(Automaton.ofDFA M).picture (word := some w)` marks a path of the word `w`, a list of names of
letters. After a renumbering these are the new names.

The places of the states are found for small automata. For a large one,
`(Automaton.ofDFA M).picture (.places ps)` draws the states at the points `ps`.

## Main definitions

* `distinctNames`: names that are different and not empty.
* `letterNames`: names of letters that are also different from `ε`.
* `Automaton.ofDFA`, `Automaton.ofNFA`, `Automaton.ofεNFA`: the automaton to draw.

## Main results

* `Automaton.accepts_ofDFA`, `Automaton.accepts_ofNFA`, `Automaton.accepts_ofεNFA`: the automaton
  that is drawn accepts exactly the words that Mathlib's automaton accepts.
* `Automaton.arrow_ofDFA`, `Automaton.arrow_ofNFA`, `Automaton.arrow_ofεNFA`: the letter `a` is
  written at the arrow from `s` to `t` exactly when `a` leads from `s` to `t`.
* `Automaton.allStates_ofεNFA`, `Automaton.mem_initial_ofεNFA`, `Automaton.mem_accepting_ofεNFA`:
  the states that are drawn, those with a start arrow and those with a ring.
* `Automaton.path_ofDFA`: a word leads in the drawing to the state `M.eval w` and to no other one.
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

/-- Names that are different and not empty stay as they are. -/
theorem distinctNames_eq (hn : Function.Injective name) (h0 : ∀ a, name a ≠ "") :
    distinctNames base name = name := by
  funext a
  exact ite_eq_left ⟨hn, h0⟩

/-- Different elements have different names. -/
theorem distinctNames_injective (name : α → String) :
    Function.Injective (distinctNames base name) := by
  intro a b h
  unfold distinctNames at h
  split_ifs at h with hn
  · exact hn.1 h
  · have h' := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq,
      List.append_cancel_right_eq] at h'
    exact FinEnum.equiv.injective (Fin.ext (Nat.repr_injective (String.toList_injective h')))

/-- No name is empty. -/
theorem distinctNames_ne_empty (name : α → String) (a : α) : distinctNames base name a ≠ "" := by
  unfold distinctNames
  split_ifs with hn
  · exact hn.2 a
  · intro h
    simpa using congrArg String.toList h

/-- The names of a letter that look like the sign `ε` of a transition that reads nothing. -/
def epsilonNames : List String := ["ε", "ϵ", "\\varepsilon", "\\epsilon", "$ε$", "$ϵ$",
  "$\\varepsilon$", "$\\epsilon$"]

/-- The names of the letters: `letter` when these names are different, none is empty and none looks
like `ε`, and else `a_0`, `a_1`, … by the numbers of the letters. -/
def letterNames (letter : α → String) : α → String :=
  distinctNames "a" (if ∀ a, letter a ∉ epsilonNames then letter else fun _ => "")

/-- Names that are different, not empty and not `ε` stay as they are. -/
theorem letterNames_eq {letter : α → String} (hn : Function.Injective letter)
    (h0 : ∀ a, letter a ≠ "") (hε : ∀ a, letter a ∉ epsilonNames) :
    letterNames letter = letter := by
  rw [letterNames, ite_eq_left hε, distinctNames_eq "a" hn h0]

/-- Different letters have different names. -/
theorem letterNames_injective (letter : α → String) : Function.Injective (letterNames letter) :=
  distinctNames_injective "a" _

/-- No name of a letter is empty. -/
theorem letterNames_ne_empty (letter : α → String) (a : α) : letterNames letter a ≠ "" :=
  distinctNames_ne_empty "a" _ a

/-- No name of a letter looks like the sign `ε` of a transition that reads nothing. -/
theorem letterNames_notMem_epsilonNames (letter : α → String) (a : α) :
    letterNames letter a ∉ epsilonNames := by
  unfold letterNames distinctNames
  split_ifs with h1 h2 h2
  · exact h1 a
  · intro h
    have ha : ∀ s ∈ epsilonNames, s.toList.head? ≠ some 'a' := by decide
    exact ha _ h (by simp)
  · exact absurd rfl (h2.2 a)
  · intro h
    have ha : ∀ s ∈ epsilonNames, s.toList.head? ≠ some 'a' := by decide
    exact ha _ h (by simp)

end distinctNames

namespace Automaton

/-! ### Automata with silent moves -/

/-- The letter of a transition of an `εNFA` as PILean writes it: the empty string for `none`. -/
def symbol (letter : α → String) : Option α → String
  | none => ""
  | some a => letter a

/-- Different symbols are written differently. -/
theorem symbol_injective {letter : α → String} (hl : Function.Injective letter)
    (h0 : ∀ a, letter a ≠ "") : Function.Injective (symbol letter) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (h0 b)
  · exact absurd h (h0 a)
  · exact congrArg some (hl h)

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

section εNFA

variable [FinEnum α] [FinEnum σ] (M : εNFA α σ) (name : σ → String) (letter : α → String)
  [∀ s a t, Decidable (t ∈ M.step s a)] [DecidablePred (· ∈ M.start)]
  [DecidablePred (· ∈ M.accept)]

private theorem mem_transitions_ofεNFA {p b q : String} :
    (p, b, q) ∈ (ofεNFA M name letter).transitions ↔
      ∃ s a t, t ∈ M.step s a ∧ p = distinctNames "q" name s ∧
        b = symbol (letterNames letter) a ∧ q = distinctNames "q" name t := by
  simp only [ofεNFA, List.mem_flatMap, List.mem_map, List.mem_filter, FinEnum.mem_toList,
    true_and, decide_eq_true_eq, Prod.mk.injEq, List.mem_cons]
  constructor
  · rintro ⟨s, a, -, t, h, rfl, rfl, rfl⟩
    exact ⟨s, a, t, h, rfl, rfl, rfl⟩
  · rintro ⟨s, a, t, h, rfl, rfl, rfl⟩
    exact ⟨s, a, by cases a <;> simp, t, h, rfl, rfl, rfl⟩

/-- A state has a start arrow exactly when it is a start state of `M`. -/
theorem mem_initial_ofεNFA (s : σ) :
    distinctNames "q" name s ∈ (ofεNFA M name letter).initial ↔ s ∈ M.start := by
  simp [ofεNFA, (distinctNames_injective "q" name).eq_iff]

/-- A state has the ring of an accepting state exactly when it is one of `M`. -/
theorem mem_accepting_ofεNFA (s : σ) :
    distinctNames "q" name s ∈ (ofεNFA M name letter).accepting ↔ s ∈ M.accept := by
  simp [ofεNFA, (distinctNames_injective "q" name).eq_iff]

/-- The states that are drawn are the elements of `σ`, each one time. -/
theorem allStates_ofεNFA :
    (ofεNFA M name letter).allStates = (FinEnum.toList σ).map (distinctNames "q" name) := by
  have hall : ∀ p, p ∈ (ofεNFA M name letter).allStates ↔ p ∈ (ofεNFA M name letter).states := by
    intro p
    simp only [allStates, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨?_, fun h => .inl (.inl (.inl h))⟩
    have hs : ∀ s, distinctNames "q" name s ∈ (ofεNFA M name letter).states := fun s =>
      List.mem_map_of_mem (FinEnum.mem_toList s)
    rintro (((h | h) | ⟨⟨p', b, q⟩, h, rfl | rfl⟩) | h)
    · exact h
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
      exact hs s
    · obtain ⟨s, a, t, -, rfl, -, -⟩ := (mem_transitions_ofεNFA M name letter).1 h
      exact hs s
    · obtain ⟨s, a, t, -, -, -, rfl⟩ := (mem_transitions_ofεNFA M name letter).1 h
      exact hs t
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
      exact hs s
  have hn : (ofεNFA M name letter).states.Nodup :=
    FinEnum.nodup_toList.map (distinctNames_injective "q" name)
  have hd : (ofεNFA M name letter).states.eraseDups = (ofεNFA M name letter).states := by
    generalize (ofεNFA M name letter).states = l at hn
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hn
      rw [List.eraseDups_cons, List.filter_eq_self.2, ih hl]
      intro b hb
      simpa using fun h : b = a => ha (h ▸ hb)
  rw [allStates, List.append_assoc, List.append_assoc, List.eraseDups_append, hd]
  rw [show List.removeAll _ (ofεNFA M name letter).states = [] from ?_]
  · simp [ofεNFA]
  · refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
    simp only [List.removeAll, List.mem_filter, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hp
    refine hp.2 ((hall p).1 ?_)
    rw [allStates, List.mem_eraseDups, List.append_assoc, List.append_assoc]
    exact List.mem_append_right _ hp.1

/-- The symbol `a`, which is `ε` for `none`, is written at the arrow from `s` to `t` exactly when
`M` has this transition. -/
theorem arrow_ofεNFA (s t : σ) (a : Option α) :
    (∃ as, (distinctNames "q" name s, distinctNames "q" name t, as) ∈
        (ofεNFA M name letter).edges ∧ symbol (letterNames letter) a ∈ as) ↔
      t ∈ M.step s a := by
  rw [← mem_edges, mem_transitions_ofεNFA]
  constructor
  · rintro ⟨s', a', t', h, h1, h2, h3⟩
    rwa [distinctNames_injective _ _ h1, symbol_injective (letterNames_injective _)
      (letterNames_ne_empty _) h2, distinctNames_injective _ _ h3]
  · exact fun h => ⟨s, a, t, h, rfl, rfl, rfl⟩

/-- The paths of the drawing from a state are the paths of `M` from there. -/
theorem path_ofεNFA {s : σ} {u : List String} {q : String} :
    (ofεNFA M name letter).Path (distinctNames "q" name s) u q ↔
      ∃ t x, q = distinctNames "q" name t ∧
        u = x.reduceOption.map (letterNames letter) ∧ M.IsPath s t x := by
  have h0 := letterNames_ne_empty letter
  constructor
  · intro h
    generalize hp : distinctNames "q" name s = p at h
    induction h generalizing s with
    | refl p => exact ⟨s, [], hp.symm, rfl, .nil s⟩
    | silent h _ ih =>
      obtain ⟨s', a, t, ht, rfl, ha, rfl⟩ := (mem_transitions_ofεNFA M name letter).1 h
      obtain rfl := distinctNames_injective _ _ hp
      obtain ⟨r, x, rfl, rfl, hx⟩ := ih rfl
      cases a with
      | none => exact ⟨r, none :: x, rfl, by simp, .cons _ _ _ _ _ ht hx⟩
      | some a => exact absurd ha.symm (h0 a)
    | read hb h _ ih =>
      obtain ⟨s', a, t, ht, rfl, rfl, rfl⟩ := (mem_transitions_ofεNFA M name letter).1 h
      obtain rfl := distinctNames_injective _ _ hp
      obtain ⟨r, x, rfl, rfl, hx⟩ := ih rfl
      cases a with
      | none => exact absurd rfl hb
      | some a => exact ⟨r, some a :: x, rfl, by simp [symbol], .cons _ _ _ _ _ ht hx⟩
  · rintro ⟨t, x, rfl, rfl, h⟩
    induction h with
    | nil s => exact .refl _
    | cons t s u a x ht _ ih =>
      have := (mem_transitions_ofεNFA M name letter).2 ⟨s, a, t, ht, rfl, rfl, rfl⟩
      cases a with
      | none => simpa using Path.silent this ih
      | some a => simpa using Path.read (h0 a) this ih

/-- The strings that the drawing accepts are the words of the language of `M`, letter by letter in
their names. So a string that is not the name of a letter is in no word. -/
theorem accepts_ofεNFA_iff_exists (u : List String) :
    (ofεNFA M name letter).accepts u = true ↔
      ∃ w ∈ M.accepts, u = w.map (letterNames letter) := by
  rw [accepts_iff, Accepts]
  simp only [M.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    simp only [ofεNFA, List.mem_map, List.mem_filter, FinEnum.mem_toList, true_and,
      decide_eq_true_eq] at hp hq
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨f, hf, rfl⟩ := hq
    obtain ⟨t, x, ht, rfl, hx⟩ := (path_ofεNFA M name letter).1 h
    obtain rfl := distinctNames_injective _ _ ht
    exact ⟨_, ⟨s, f, x, hs, hf, rfl, hx⟩, rfl⟩
  · rintro ⟨_, ⟨s, t, x, hs, ht, rfl, hx⟩, rfl⟩
    exact ⟨_, (mem_initial_ofεNFA M name letter s).2 hs, _,
      (mem_accepting_ofεNFA M name letter t).2 ht,
      (path_ofεNFA M name letter).2 ⟨t, x, rfl, rfl, hx⟩⟩

/-- **The state diagram of an `εNFA` accepts exactly its words.** -/
theorem accepts_ofεNFA (w : List α) :
    (ofεNFA M name letter).accepts (w.map (letterNames letter)) = true ↔ w ∈ M.accepts := by
  rw [accepts_ofεNFA_iff_exists]
  exact ⟨fun ⟨v, hv, h⟩ => List.map_injective_iff.2 (letterNames_injective _) h ▸ hv,
    fun h => ⟨w, h, rfl⟩⟩

end εNFA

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

/-- The letter `a` is written at the arrow from `s` to `t` exactly when `M` has this
transition. -/
theorem arrow_ofNFA (s t : σ) (a : α) :
    (∃ as, (distinctNames "q" name s, distinctNames "q" name t, as) ∈
        (ofNFA M name letter).edges ∧ letterNames letter a ∈ as) ↔ t ∈ M.step s a :=
  arrow_ofεNFA M.toεNFA name letter s t (some a)

/-- **The state diagram of an `NFA` accepts exactly its words.** -/
theorem accepts_ofNFA (w : List α) :
    (ofNFA M name letter).accepts (w.map (letterNames letter)) = true ↔ w ∈ M.accepts := by
  rw [ofNFA, accepts_ofεNFA, NFA.toεNFA_correct]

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

/-- The letter `a` is written at the arrow from `s` to `t` exactly when `M.step s a` is `t`. -/
theorem arrow_ofDFA (s t : σ) (a : α) :
    (∃ as, (distinctNames "q" name s, distinctNames "q" name t, as) ∈
        (ofDFA M name letter).edges ∧ letterNames letter a ∈ as) ↔ M.step s a = t :=
  (arrow_ofNFA M.toNFA name letter s t a).trans eq_comm

/-- **The state diagram of a `DFA` accepts exactly its words.** -/
theorem accepts_ofDFA (w : List α) :
    (ofDFA M name letter).accepts (w.map (letterNames letter)) = true ↔ w ∈ M.accepts := by
  rw [ofDFA, accepts_ofNFA, DFA.toNFA_correct]

omit [FinEnum α] [FinEnum σ] [DecidablePred (· ∈ M.accept)] in
private theorem eq_evalFrom_of_isPath {s t : σ} {x : List (Option α)}
    (h : M.toNFA.toεNFA.IsPath s t x) : t = M.evalFrom s x.reduceOption := by
  induction h with
  | nil s => rfl
  | cons t s u a x ht _ ih =>
    cases a with
    | none => exact ht.elim
    | some a =>
      obtain rfl : t = M.step s a := ht
      simpa using ih

/-- Reading the word `w` in the drawing leads to the state `M.eval w`, and to no other one. -/
theorem path_ofDFA (w : List α) (q : String) :
    (ofDFA M name letter).Path (distinctNames "q" name M.start)
      (w.map (letterNames letter)) q ↔ q = distinctNames "q" name (M.eval w) := by
  rw [ofDFA, ofNFA, path_ofεNFA]
  constructor
  · rintro ⟨t, x, rfl, hw, h⟩
    rw [eq_evalFrom_of_isPath M h,
      ← List.map_injective_iff.2 (letterNames_injective _) hw]
    rfl
  · rintro rfl
    refine ⟨_, w.map some, rfl, by simp [List.reduceOption], ?_⟩
    rw [DFA.eval]
    generalize M.start = s
    induction w generalizing s with
    | nil => exact .nil s
    | cons a w ih => exact .cons _ _ _ _ _ rfl (ih _)

end DFA

end Automaton

end PILean.Logic
