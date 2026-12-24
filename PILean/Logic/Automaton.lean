/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Basic

/-!
# Finite automata

An `Automaton` has transitions between states, initial states and accepting states. The states are
their names (LaTeX):

```
def div3 : Automaton where
  initial := ["r_0"]
  accepting := ["r_0"]
  transitions := [("r_0", "0", "r_0"), ("r_0", "1", "r_1"), ("r_1", "0", "r_2"),
    ("r_1", "1", "r_0"), ("r_2", "0", "r_1"), ("r_2", "1", "r_2")]
```

The states of the drawing are those of `states`, and then those that only the other fields name. A
transition with the empty string goes without reading: it is written `ε`. `Automaton.ofFun` makes
the automaton of a transition function, over any type of states.

`A.Accepts w` says that a path from an initial state to an accepting one reads the word `w`.
`A.accepts w` computes it, and `accepts_iff` proves that the two agree, also for automata that are
not deterministic. So the kernel decides whether the automaton of a picture accepts a word.
`A.trace w` is a path of the word, an accepting one when there is one; the drawing colors it when
`word` is given.

## The drawing

Transitions between the same two states are one arrow with all their letters. The arrows, their
letters, the start arrows and the accepting states are the data (`Automaton.mem_edges`). The places
are a convention, exact rational points (`Automaton.Arrange`): by default a row for up to three
states and else columns by the distance from the initial states. The distance of the states grows
with the widths of the names and of the letters. The bends of the arrows, the places of their labels
and the sides of the loops are chosen so that arrows and labels avoid the states, the other labels
and each other as far as possible (`Automaton.routes`). This suits small automata. For a large one,
or for places of your own, give the places of the states with `Arrange.places`.

| Part | Name |
|---|---|
| state `i` | `v0`, `v1`, … |
| the ring of an accepting state | `ring0`, … |
| the arrow from state `i` to state `j` | `e0-1`; `e0-0` is a loop |
| the start arrow of state `i` | `start0`, … |

## Main definitions

* `Automaton`, `Automaton.ofFun`, `Automaton.Accepts`, `Automaton.accepts`,
  `Automaton.Deterministic`, `Automaton.trace`.
* `Automaton.edges`, `Automaton.Arrange`, `Automaton.routes`, `Automaton.elems`, `Automaton.draw`.

## Main results

* `Automaton.accepts_iff`: the computed answer is right.
* `Automaton.trace_of_accepts`: the path of a word that is accepted is an accepting path.
* `Automaton.mem_edges`: the letters at the arrows are exactly the transitions.
-/

namespace PILean.Logic

open PILean.Picture PILean.Picture.Vec PILean.Topology
open PILean.Algebra (refusal TextBox)

/-- A finite automaton. -/
structure Automaton where
  /-- The transitions: from a state, with a letter, to a state. The empty string is a transition
  without a letter. -/
  transitions : List (String × String × String)
  /-- The initial states. -/
  initial : List String
  /-- The accepting states. -/
  accepting : List String
  /-- The states in the order of the drawing. Those that only the other fields name come after
  them. -/
  states : List String := []
  deriving DecidableEq, Repr

namespace Automaton

/-- The automaton of the transition function `step` with the states `states`, whose names are
`name`. -/
def ofFun {σ : Type} (states : List σ) (letters : List String) (name : σ → String)
    (step : σ → String → σ) (start : σ) (accept : σ → Bool) : Automaton where
  states := states.map name
  transitions := states.flatMap fun s => letters.map fun a => (name s, a, name (step s a))
  initial := [name start]
  accepting := (states.filter accept).map name

/-- All states, each one time. -/
def allStates (A : Automaton) : List String :=
  (A.states ++ A.initial ++ A.transitions.flatMap (fun t => [t.1, t.2.2]) ++ A.accepting).eraseDups

/-- The letters, in the order of their first transitions. -/
def letters (A : Automaton) : List String :=
  (A.transitions.map (·.2.1)).filter (· ≠ "") |>.eraseDups

/-! ### Words -/

/-- A path from the first state to the second one that reads the word. -/
inductive Path (A : Automaton) : String → List String → String → Prop
  /-- The path without a transition. -/
  | refl (p : String) : Path A p [] p
  /-- A transition without a letter, and then a path. -/
  | silent {p q r : String} {w : List String} (h : (p, "", q) ∈ A.transitions) (hq : Path A q w r) :
      Path A p w r
  /-- A transition that reads a letter, and then a path. -/
  | read {p q r a : String} {w : List String} (ha : a ≠ "") (h : (p, a, q) ∈ A.transitions)
      (hq : Path A q w r) : Path A p (a :: w) r

/-- The property that the automaton accepts the word: a path from an initial state to an accepting
one reads it. -/
def Accepts (A : Automaton) (w : List String) : Prop :=
  ∃ p ∈ A.initial, ∃ q ∈ A.accepting, A.Path p w q

/-- The states to which one transition with the letter `a` goes from a state of `S`. -/
def next (A : Automaton) (a : String) (S : List String) : List String :=
  (A.transitions.filter fun t => t.2.1 = a ∧ t.1 ∈ S).map (·.2.2)

/-- The states that are reached from `S` by up to `fuel` rounds of transitions without a letter. -/
def closureFrom (A : Automaton) : Nat → List String → List String
  | 0, S => S
  | fuel + 1, S =>
    match (A.next "" S).filter (· ∉ S) with
    | [] => S
    | q :: _ => closureFrom A fuel (S ++ [q])

/-- The states that are reached from `S` without reading. -/
def closure (A : Automaton) (S : List String) : List String := A.closureFrom A.transitions.length S

/-- The states that are reached from `S` by reading the word. -/
def reach (A : Automaton) (S : List String) : List String → List String
  | [] => A.closure S
  | a :: w => reach A (if a = "" then [] else (A.next a (A.closure S)).eraseDups) w

/-- True if the automaton accepts the word. -/
def accepts (A : Automaton) (w : List String) : Bool :=
  (A.reach A.initial w).any A.accepting.contains

private theorem mem_next {A : Automaton} {a q : String} {S : List String} :
    q ∈ A.next a S ↔ ∃ p ∈ S, (p, a, q) ∈ A.transitions := by
  simp only [next, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, b, q'⟩, ⟨h, rfl, hp⟩, rfl⟩
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨(p, a, q), ⟨h, rfl, hp⟩, rfl⟩

private theorem subset_closureFrom (A : Automaton) (fuel : Nat) (S : List String) :
    ∀ q ∈ S, q ∈ A.closureFrom fuel S := by
  induction fuel generalizing S with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    intro q hq
    simp only [closureFrom]
    split
    · exact hq
    · exact ih _ q (List.mem_append_left _ hq)

private theorem closureFrom_sound (A : Automaton) (fuel : Nat) (S : List String) :
    ∀ q ∈ A.closureFrom fuel S, ∃ p ∈ S, A.Path p [] q := by
  induction fuel generalizing S with
  | zero => exact fun q h => ⟨q, h, .refl q⟩
  | succ fuel ih =>
    intro q hq
    simp only [closureFrom] at hq
    split at hq
    · exact ⟨q, hq, .refl q⟩
    · next r rs hr =>
      obtain ⟨p, hp, hpq⟩ := ih _ q hq
      rcases List.mem_append.1 hp with hp | e
      · exact ⟨p, hp, hpq⟩
      · have : r ∈ (A.next "" S).filter (· ∉ S) := hr ▸ List.mem_cons_self ..
        obtain ⟨p', hp', h⟩ := mem_next.1 (List.mem_filter.1 this).1
        exact ⟨p', hp', .silent h (List.mem_singleton.1 e ▸ hpq)⟩

/-- The transitions without a letter whose end is not in `S`. -/
private def missing (A : Automaton) (S : List String) : Nat :=
  (A.transitions.filter fun t => t.2.1 = "" ∧ t.2.2 ∉ S).length

private theorem closureFrom_closed (A : Automaton) (fuel : Nat) (S : List String)
    (h : A.missing S ≤ fuel) :
    ∀ p ∈ A.closureFrom fuel S, ∀ q, (p, "", q) ∈ A.transitions → q ∈ A.closureFrom fuel S := by
  induction fuel generalizing S with
  | zero =>
    intro p _ q hq
    have h0 : (A.transitions.filter fun t => t.2.1 = "" ∧ t.2.2 ∉ S) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    have := List.filter_eq_nil_iff.1 h0 _ hq
    simpa [closureFrom] using this
  | succ fuel ih =>
    simp only [closureFrom]
    split
    · next hn =>
      intro p hp q hq
      have := List.filter_eq_nil_iff.1 hn q (mem_next.2 ⟨p, hp, hq⟩)
      simpa using this
    · next r rs hr =>
      refine ih _ ?_
      have hr' : r ∈ (A.next "" S).filter (· ∉ S) := hr ▸ List.mem_cons_self ..
      obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr'
      obtain ⟨p, _, hpr⟩ := mem_next.1 hr1
      have : A.missing (S ++ [r]) < A.missing S := by
        unfold missing
        have hs : (A.transitions.filter fun t => t.2.1 = "" ∧ t.2.2 ∉ S ++ [r]) =
            (A.transitions.filter fun t => t.2.1 = "" ∧ t.2.2 ∉ S).filter fun t => t.2.2 ≠ r := by
          rw [List.filter_filter]
          congr 1
          funext t
          simp only [List.mem_append, List.mem_singleton, not_or, ne_eq, Bool.decide_and]
          cases decide (t.2.1 = "") <;> cases decide (¬ t.2.2 = r) <;>
            cases decide (t.2.2 ∉ S) <;> rfl
        rw [hs]
        refine List.length_filter_lt_length_iff_exists.2 ⟨(p, "", r), ?_, by simp⟩
        exact List.mem_filter.2 ⟨hpr, by simpa using hr2⟩
      omega

private theorem mem_closure (A : Automaton) (S : List String) (q : String) :
    q ∈ A.closure S ↔ ∃ p ∈ S, A.Path p [] q := by
  refine ⟨closureFrom_sound A _ S q, ?_⟩
  rintro ⟨p, hp, h⟩
  have hc := closureFrom_closed A A.transitions.length S (List.length_filter_le ..)
  have h0 : p ∈ A.closure S := subset_closureFrom A _ S p hp
  generalize hw : ([] : List String) = w at h
  clear hp
  induction h with
  | refl => exact h0
  | silent h _ ih => exact ih (hc _ h0 _ h) hw
  | read => simp at hw

private theorem path_cons {A : Automaton} {p r a : String} {w : List String} :
    A.Path p (a :: w) r ↔
      a ≠ "" ∧ ∃ q, A.Path p [] q ∧ ∃ q', (q, a, q') ∈ A.transitions ∧ A.Path q' w r := by
  constructor
  · intro h
    generalize hv : a :: w = v at h
    induction h with
    | refl => simp at hv
    | silent h _ ih =>
      obtain ⟨ha, q, h1, h2⟩ := ih hv
      exact ⟨ha, q, .silent h h1, h2⟩
    | read ha h hq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hv
      exact ⟨ha, _, .refl _, _, h, hq⟩
  · rintro ⟨ha, q, h1, q', h, h2⟩
    generalize hv : ([] : List String) = v at h1
    induction h1 with
    | refl => exact .read ha h h2
    | silent h' _ ih => exact .silent h' (ih h hv)
    | read => simp at hv

private theorem mem_reach (A : Automaton) (w S : List String) (q : String) :
    q ∈ A.reach S w ↔ ∃ p ∈ S, A.Path p w q := by
  induction w generalizing S with
  | nil => exact mem_closure A S q
  | cons a w ih =>
    simp only [reach]
    rw [ih]
    by_cases ha : a = ""
    · subst ha
      simp [path_cons]
    · simp only [ha, ite_false, List.mem_eraseDups, mem_next, mem_closure, path_cons, ne_eq,
        not_false_eq_true, true_and]
      constructor
      · rintro ⟨q', ⟨p', ⟨p, hp, h1⟩, h⟩, h2⟩
        exact ⟨p, hp, p', h1, q', h, h2⟩
      · rintro ⟨p, hp, p', h1, q', h, h2⟩
        exact ⟨q', ⟨p', ⟨p, hp, h1⟩, h⟩, h2⟩

/-- The automaton accepts a word exactly when `accepts` computes `true`. -/
theorem accepts_iff (A : Automaton) (w : List String) : A.accepts w = true ↔ A.Accepts w := by
  simp only [accepts, List.any_eq_true, List.contains_iff_mem, mem_reach, Accepts]
  constructor
  · rintro ⟨q, ⟨p, hp, h⟩, hq⟩
    exact ⟨p, hp, q, hq, h⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨q, ⟨p, hp, h⟩, hq⟩

instance (A : Automaton) (w : List String) : Decidable (A.Accepts w) :=
  decidable_of_iff _ (A.accepts_iff w)

/-- The property that the automaton has one initial state, no transition without a letter, and
exactly one transition from each state with each letter. -/
def Deterministic (A : Automaton) : Prop :=
  A.initial.length = 1 ∧ (∀ t ∈ A.transitions, t.2.1 ≠ "") ∧
    ∀ q ∈ A.allStates, ∀ a ∈ A.letters,
      (A.transitions.filter fun t => t.1 = q ∧ t.2.1 = a).length = 1

instance (A : Automaton) : Decidable A.Deterministic := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ### The path of a word -/

/-- States, each with the transitions of a path that ends there. -/
abbrev Reached := List (String × List (String × String × String))

/-- The path of the first state of `S` with a transition with the letter `a` to `q`, and that
transition after it. -/
def along (A : Automaton) (S : Reached) (a q : String) : List (String × String × String) :=
  ((S.find? fun s => (s.1, a, q) ∈ A.transitions).map fun s => s.2 ++ [(s.1, a, q)]).getD []

/-- The states of `closureFrom`, each with a path. -/
def silentFrom (A : Automaton) : Nat → Reached → Reached
  | 0, S => S
  | fuel + 1, S =>
    match (A.next "" (S.map (·.1))).filter (· ∉ S.map (·.1)) with
    | [] => S
    | q :: _ => silentFrom A fuel (S ++ [(q, A.along S "" q)])

/-- The states that are reached from those of `S` without reading, each with a path. -/
def silent (A : Automaton) (S : Reached) : Reached := A.silentFrom A.transitions.length S

/-- The states that are reached from those of `S` by one transition with the letter `a`, each with a
path. -/
def readFrom (A : Automaton) (S : Reached) (a : String) : Reached :=
  (A.next a (S.map (·.1))).eraseDups.map fun q => (q, A.along S a q)

/-- The path of the word from the states of `S` on (`trace`). -/
def traceFrom (A : Automaton) : Reached → List String → List (String × String × String)
  | S, [] =>
    let S := A.silent S
    (((S.find? fun s => s.1 ∈ A.accepting).or S.head?).map (·.2)).getD []
  | S, a :: w =>
    let S := A.silent S
    if a = "" then (S.head?.map (·.2)).getD []
    else match A.readFrom S a with
      | [] => (S.head?.map (·.2)).getD []
      | s :: T => traceFrom A (s :: T) w

/-- The transitions of a path of the word from an initial state, with those that read nothing. For a
word that the automaton accepts the path ends in an accepting state (`trace_of_accepts`), and for
each other word it goes as far as the word can be read. When there is more than one such path, it is
one of them. -/
def trace (A : Automaton) (w : List String) : List (String × String × String) :=
  A.traceFrom (A.initial.map (·, [])) w

/-- The property that the transitions are a walk from the first state to the second one: each is a
transition of the automaton and starts where the one before it ends. -/
def IsWalk (A : Automaton) : String → List (String × String × String) → String → Prop
  | p, [], q => p = q
  | p, t :: ts, q => t ∈ A.transitions ∧ t.1 = p ∧ IsWalk A t.2.2 ts q

/-- The letters that a walk reads. -/
def lettersOf (ts : List (String × String × String)) : List String :=
  (ts.map (·.2.1)).filter (· ≠ "")

/-- A walk reads its letters. -/
theorem IsWalk.path {A : Automaton} {p q : String} {ts : List (String × String × String)}
    (h : A.IsWalk p ts q) : A.Path p (lettersOf ts) q := by
  induction ts generalizing p with
  | nil => exact h ▸ .refl p
  | cons t ts ih =>
    obtain ⟨p', a, r⟩ := t
    obtain ⟨ht, rfl, hw⟩ := h
    by_cases ha : a = ""
    · subst ha
      simpa [lettersOf] using Path.silent ht (ih hw)
    · simpa [lettersOf, ha] using Path.read ha ht (ih hw)

private theorem IsWalk.concat {A : Automaton} {p q a r : String}
    {ts : List (String × String × String)} (h : A.IsWalk p ts q) (ht : (q, a, r) ∈ A.transitions) :
    A.IsWalk p (ts ++ [(q, a, r)]) r := by
  induction ts generalizing p with
  | nil =>
    obtain rfl : p = q := h
    exact ⟨ht, rfl, rfl⟩
  | cons t ts ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The property that each path of `S` is a walk from an initial state to its state, and reads
`v`. -/
private def Good (A : Automaton) (S : Reached) (v : List String) : Prop :=
  ∀ s ∈ S, ∃ p ∈ A.initial, A.IsWalk p s.2 s.1 ∧ lettersOf s.2 = v

private theorem good_along {A : Automaton} {S : Reached} {v : List String} {a q : String}
    (h : A.Good S v) (hq : q ∈ A.next a (S.map (·.1))) : ∃ p ∈ A.initial,
      A.IsWalk p (A.along S a q) q ∧ lettersOf (A.along S a q) = v ++ [a].filter (· ≠ "") := by
  obtain ⟨p, hp, hpq⟩ := mem_next.1 hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  cases hf : S.find? fun s => (s.1, a, q) ∈ A.transitions with
  | none => exact absurd hpq (by simpa using List.find?_eq_none.1 hf s hs)
  | some s' =>
    obtain ⟨p', hp', hw, hv⟩ := h s' (List.mem_of_find?_eq_some hf)
    have ht : (s'.1, a, q) ∈ A.transitions := by simpa using List.find?_some hf
    refine ⟨p', hp', ?_, ?_⟩
    · simpa [along, hf] using hw.concat ht
    · rw [← hv]
      simp [along, hf, lettersOf]

private theorem good_silentFrom {A : Automaton} (fuel : Nat) {S : Reached} {v : List String}
    (h : A.Good S v) : A.Good (A.silentFrom fuel S) v := by
  induction fuel generalizing S with
  | zero => exact h
  | succ fuel ih =>
    simp only [silentFrom]
    split
    · exact h
    · next q qs hq =>
      refine ih fun s hs => ?_
      rcases List.mem_append.1 hs with hs | hs
      · exact h s hs
      · obtain rfl := List.mem_singleton.1 hs
        have hm : q ∈ (A.next "" (S.map (·.1))).filter (· ∉ S.map (·.1)) :=
          hq ▸ List.mem_cons_self ..
        simpa using good_along h (List.mem_filter.1 hm).1

private theorem good_readFrom {A : Automaton} {S : Reached} {v : List String} {a : String}
    (ha : a ≠ "") (h : A.Good S v) : A.Good (A.readFrom S a) (v ++ [a]) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  simpa [ha] using good_along h (List.mem_eraseDups.1 hq)

private theorem map_silentFrom (A : Automaton) (fuel : Nat) (S : Reached) :
    (A.silentFrom fuel S).map (·.1) = A.closureFrom fuel (S.map (·.1)) := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    simp only [silentFrom, closureFrom]
    split
    · rfl
    · simp [ih]

private theorem map_readFrom (A : Automaton) (S : Reached) (a : String) :
    (A.readFrom S a).map (·.1) = (A.next a (S.map (·.1))).eraseDups := by
  simp [readFrom, Function.comp_def]

private theorem silentFrom_ne_nil (A : Automaton) (fuel : Nat) {S : Reached} (h : S ≠ []) :
    A.silentFrom fuel S ≠ [] := by
  induction fuel generalizing S with
  | zero => exact h
  | succ fuel ih =>
    simp only [silentFrom]
    split
    · exact h
    · exact ih (by simp)

private theorem not_mem_reach_nil (A : Automaton) (w : List String) (q : String) :
    q ∉ A.reach [] w := by simp [mem_reach]

private theorem traceFrom_accepting {A : Automaton} {S : Reached} {v w : List String}
    (h : A.Good S v) {q : String} (hq : q ∈ A.reach (S.map (·.1)) w) (ha : q ∈ A.accepting) :
    ∃ p ∈ A.initial, ∃ q ∈ A.accepting,
      A.IsWalk p (A.traceFrom S w) q ∧ lettersOf (A.traceFrom S w) = v ++ w := by
  induction w generalizing S v with
  | nil =>
    simp only [reach, closure, ← map_silentFrom] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
    cases hf : (A.silent S).find? fun s => s.1 ∈ A.accepting with
    | none => exact absurd ha (by simpa using List.find?_eq_none.1 hf s hs)
    | some s' =>
      obtain ⟨p, hp, hw⟩ := good_silentFrom _ h s' (List.mem_of_find?_eq_some hf)
      exact ⟨p, hp, s'.1, by simpa using List.find?_some hf, by simpa [traceFrom, hf] using hw⟩
  | cons a w ih =>
    simp only [reach] at hq
    by_cases h0 : a = ""
    · simp only [h0, ite_true] at hq
      exact absurd hq (not_mem_reach_nil A w q)
    · simp only [h0, ite_false, closure, ← map_silentFrom, ← map_readFrom] at hq
      have hg := good_readFrom h0 (good_silentFrom A.transitions.length h)
      simp only [traceFrom, h0, ite_false]
      split
      · next hn =>
        simp only [silent] at hn
        rw [hn] at hq
        exact absurd hq (not_mem_reach_nil A w q)
      · next s T hT =>
        rw [← hT]
        simpa [silent] using ih hg hq

private theorem traceFrom_prefix {A : Automaton} {S : Reached} {v w : List String}
    (h : A.Good S v) (hS : S ≠ []) : ∃ p ∈ A.initial, ∃ q,
      A.IsWalk p (A.traceFrom S w) q ∧ lettersOf (A.traceFrom S w) <+: v ++ w := by
  have hg := good_silentFrom A.transitions.length h
  obtain ⟨s, T, hs⟩ := List.exists_cons_of_ne_nil (A.silentFrom_ne_nil A.transitions.length hS)
  have hhead : ∀ w, ∃ p ∈ A.initial, ∃ q, A.IsWalk p s.2 q ∧ lettersOf s.2 <+: v ++ w := by
    intro w
    obtain ⟨p, hp, hw, hv⟩ := hg s (by simp [hs])
    exact ⟨p, hp, _, hw, hv ▸ List.prefix_append ..⟩
  induction w generalizing S v s T with
  | nil =>
    cases hf : (A.silent S).find? fun s => s.1 ∈ A.accepting with
    | none =>
      have hd : (A.silent S).head? = some s := by simp [silent, hs]
      simpa [traceFrom, hf, hd] using hhead []
    | some s' =>
      obtain ⟨p, hp, hw, hv⟩ := hg s' (List.mem_of_find?_eq_some hf)
      exact ⟨p, hp, _, by simpa [traceFrom, hf] using hw, by simp [traceFrom, hf, hv]⟩
  | cons a w ih =>
    by_cases h0 : a = ""
    · simpa [traceFrom, h0, silent, hs] using hhead (a :: w)
    · simp only [traceFrom, h0, ite_false]
      split
      · simpa [silent, hs] using hhead (a :: w)
      · next s' T' hT =>
        have hg' : A.Good (s' :: T') (v ++ [a]) := hT ▸ good_readFrom h0 hg
        obtain ⟨s₁, T₁, h₁⟩ := List.exists_cons_of_ne_nil
          (A.silentFrom_ne_nil A.transitions.length (List.cons_ne_nil s' T'))
        have hg₁ := good_silentFrom A.transitions.length hg'
        simpa using ih hg' (by simp) hg₁ s₁ T₁ h₁ fun w => by
          obtain ⟨p, hp, hw, hv⟩ := hg₁ s₁ (by simp [h₁])
          exact ⟨p, hp, _, hw, hv ▸ List.prefix_append ..⟩

private theorem good_initial (A : Automaton) : A.Good (A.initial.map (·, [])) [] := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  exact ⟨p, hp, rfl, rfl⟩

/-- **The path of an accepted word is accepting**: it goes along transitions from an initial state
to an accepting one, and it reads the word. -/
theorem trace_of_accepts {A : Automaton} {w : List String} (h : A.Accepts w) :
    ∃ p ∈ A.initial, ∃ q ∈ A.accepting, A.IsWalk p (A.trace w) q ∧ lettersOf (A.trace w) = w := by
  obtain ⟨p, hp, q, hq, hw⟩ := h
  refine traceFrom_accepting (v := []) A.good_initial (q := q) ?_ hq
  exact (mem_reach A w _ q).2 ⟨p, by simpa [Function.comp_def] using hp, hw⟩

/-- The path of each word goes along transitions from an initial state, and it reads the start of
the word. -/
theorem trace_prefix {A : Automaton} (h : A.initial ≠ []) (w : List String) :
    ∃ p ∈ A.initial, ∃ q, A.IsWalk p (A.trace w) q ∧ lettersOf (A.trace w) <+: w :=
  traceFrom_prefix (v := []) A.good_initial (by simpa using h)

/-! ### The arrows of the drawing -/

/-- The arrows: for each pair of states with a transition, the letters of the transitions between
them. -/
def edges (A : Automaton) : List (String × String × List String) :=
  (A.transitions.map fun t => (t.1, t.2.2)).eraseDups.map fun (p, q) =>
    (p, q, ((A.transitions.filter fun t => t.1 = p ∧ t.2.2 = q).map (·.2.1)).eraseDups)

/-- The letters at the arrows are exactly the transitions: there is one from `p` with `a` to `q`
exactly when an arrow from `p` to `q` has the letter `a`. -/
theorem mem_edges (A : Automaton) (p a q : String) :
    (p, a, q) ∈ A.transitions ↔ ∃ as, (p, q, as) ∈ A.edges ∧ a ∈ as := by
  simp only [edges, List.mem_map, List.mem_eraseDups]
  constructor
  · intro h
    refine ⟨_, ⟨(p, q), ⟨_, h, rfl⟩, rfl⟩, ?_⟩
    simp only [List.mem_eraseDups, List.mem_map, List.mem_filter]
    exact ⟨(p, a, q), ⟨h, by simp⟩, rfl⟩
  · rintro ⟨as, ⟨⟨p', q'⟩, -, he⟩, ha⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨⟨p, a, q⟩, ⟨h, rfl, rfl⟩, rfl⟩ := ha
    exact h

/-! ### Places -/

/-- How the states are placed. -/
inductive Arrange where
  /-- A row for up to three states, and else columns. -/
  | auto
  /-- In a row, in the order of the states. -/
  | row
  /-- On a circle, clockwise from the left. -/
  | circle
  /-- In columns: a state is in the column of its distance from the initial states. -/
  | columns
  /-- At these points, in the order of the states. -/
  | places (ps : List QPoint)
  deriving DecidableEq, Repr, Inhabited

/-- About the radius of the circle of each state: half of the greatest width of a name, with room,
and at least 11 points. -/
def radius (A : Automaton) : Rat :=
  greatest (points 11) (A.allStates.map fun q => roomOf q / 2 + points 5)

/-- The label of an arrow with the letters `as`. -/
def lettersTex (as : List String) : String :=
  s!"${",\\,".intercalate (as.map fun a => if a.isEmpty then "\\varepsilon" else a)}$"

/-- The distance of two neighbors in a row: 2 units, and more when the names or the letters are
wide, so that an arrow with its label has room between two circles. -/
def pace (A : Automaton) : Rat :=
  let labels := (A.edges.filter fun e => e.1 ≠ e.2.1).map fun e => roomOf (lettersTex e.2.2)
  max 2 (2 * A.radius + greatest (points 34) (labels.map (· + points 16)))

/-- The distance of two neighbors in a column. -/
def rise (A : Automaton) : Rat := max (9 / 5) (2 * A.radius + points 28)

/-- The states sorted into columns by the length of the shortest path from an initial state, and the
other states in a last column. -/
def levelsFrom (A : Automaton) : Nat → List String → List String → List (List String)
  | 0, _, rest => if rest.isEmpty then [] else [rest]
  | fuel + 1, front, rest =>
    if front.isEmpty then (if rest.isEmpty then [] else [rest])
    else
      let near := rest.filter fun q => A.transitions.any fun t => front.contains t.1 && t.2.2 = q
      front :: levelsFrom A fuel near (rest.filter (!near.contains ·))

/-- The columns of the states. -/
def levels (A : Automaton) : List (List String) :=
  let all := A.allStates
  A.levelsFrom (all.length + 1) (all.filter A.initial.contains)
    (all.filter (!A.initial.contains ·))

/-- The places of the states, in the order of `allStates`. -/
def positions (A : Automaton) (how : Arrange := .auto) : List QPoint :=
  let n := A.allStates.length
  let row := withReduced A.pace fun pace =>
    (List.range n).map fun (i : Nat) => ((i * pace, 0) : QPoint)
  let columns := withReduced (A.pace, A.rise) fun (pace, rise) =>
    let ls := A.levels
    A.allStates.map fun q =>
      let c := (ls.findIdx? (·.contains q)).getD 0
      let col := ls.getD c []
      ((c * pace, (((col.length : Rat) - 1) / 2 - col.idxOf q) * rise) : QPoint)
  match how with
  | .auto => if n ≤ 3 then row else columns
  | .row => row
  | .columns => columns
  | .circle =>
    withReduced (max 1 (n * A.pace / (44 / 7))) fun r =>
    (List.range n).map fun (i : Nat) => vsmul r (circlePoint (1 / 2 - (i : Rat) / n))
  | .places ps => ps

/-! ### Routes and labels

The arrows, loops and start arrows look for a route together: each has a list of routes, with the
bend or the side and the places of the label, and takes the one that costs least beside the others.
Then each looks again, until none moves. The points here have whole coordinates, in eighths of a
point, and are only as exact as the estimate of the widths of the names. -/

/-- A point or a vector in eighths of a point. -/
abbrev Dot := Int × Int

/-- The length `x`, in units of the picture, in eighths of a point. -/
def eighths (x : Rat) : Int := (x * 224).floor

/-- The length of a vector. -/
def Dot.length (v : Dot) : Int := natSqrt (v.1 * v.1 + v.2 * v.2).toNat

/-- The point at the distance `d` from `p` in the direction of the vector `v`. -/
def Dot.toward (p v : Dot) (d : Int) : Dot :=
  let l := max 1 v.length
  (p.1 + v.1 * d / l, p.2 + v.2 * d / l)

/-- The square of the distance of the point `c` from the segment from `p` to `q`. -/
def Dot.distSq (c p q : Dot) : Int :=
  let (dx, dy) := (q.1 - p.1, q.2 - p.2)
  let (x, y) := (c.1 - p.1, c.2 - p.2)
  let (t, l) := (x * dx + y * dy, dx * dx + dy * dy)
  if t ≤ 0 then x * x + y * y
  else if l ≤ t then (c.1 - q.1) * (c.1 - q.1) + (c.2 - q.2) * (c.2 - q.2)
  else (x * dy - y * dx) * (x * dy - y * dx) / l

/-- True if the segments from `p` to `q` and from `r` to `s` cross. -/
def Dot.cross (p q r s : Dot) : Bool :=
  let side := fun (a b c : Dot) =>
    decide (0 < (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
  side p q r != side p q s && side r s p != side r s q

/-- A box, by its least and its greatest coordinates. -/
structure Frame where
  /-- The corner on the left below. -/
  lo : Dot
  /-- The corner on the right above. -/
  hi : Dot
  deriving DecidableEq, Repr, Inhabited

namespace Frame

/-- The box with the center `c`. -/
def about (c : Dot) (half : Int × Int) : Frame :=
  ⟨(c.1 - half.1, c.2 - half.2), (c.1 + half.1, c.2 + half.2)⟩

/-- The least box with the points of the list. -/
def around : List Dot → Frame
  | [] => default
  | p :: ps => ps.foldl (fun b q => ⟨(min b.lo.1 q.1, min b.lo.2 q.2),
      (max b.hi.1 q.1, max b.hi.2 q.2)⟩) ⟨p, p⟩

/-- True if the two boxes are less than `gap` apart in both directions. -/
def meets (a b : Frame) (gap : Int) : Bool :=
  a.lo.1 < b.hi.1 + gap && b.lo.1 < a.hi.1 + gap && a.lo.2 < b.hi.2 + gap && b.lo.2 < a.hi.2 + gap

/-- True if the segment from `p` to `q` has a point in the box that is `gap` wider on each side. -/
def onSegment (b : Frame) (gap : Int) (p q : Dot) : Bool :=
  let (x0, y0, x1, y1) := (b.lo.1 - gap, b.lo.2 - gap, b.hi.1 + gap, b.hi.2 + gap)
  if (p.1 ≤ x0 && q.1 ≤ x0) || (x1 ≤ p.1 && x1 ≤ q.1) || (p.2 ≤ y0 && q.2 ≤ y0) ||
    (y1 ≤ p.2 && y1 ≤ q.2) then false
  else
    let side := fun (x y : Int) =>
      decide (0 < (q.1 - p.1) * (y - p.2) - (q.2 - p.2) * (x - p.1))
    let s := side x0 y0
    side x0 y1 != s || side x1 y0 != s || side x1 y1 != s

/-- True if the box is less than `r` from the point `c`. -/
def nearDot (b : Frame) (c : Dot) (r : Int) : Bool :=
  let x := max 0 (max (b.lo.1 - c.1) (c.1 - b.hi.1))
  let y := max 0 (max (b.lo.2 - c.2) (c.2 - b.hi.2))
  x * x + y * y < r * r

end Frame

/-- The segments between the points of a list, one after the other. -/
def segments (ps : List Dot) : List (Dot × Dot) := ps.zip (ps.drop 1)

/-- The way of an arrow, a loop or a start arrow. -/
inductive Way where
  /-- An arrow between two states with the bend `t` to its left. -/
  | bend (t : Rat)
  /-- A loop or a start arrow on this side of its state. -/
  | side (s : Side)
  deriving DecidableEq, Repr

/-- A label of an arrow. -/
structure Tag where
  /-- The place, as a fraction of the length of the arrow. -/
  pos : Rat := 1 / 2
  /-- True if the label is on the right. -/
  right : Bool := false
  /-- About the box of the label; there is none at a start arrow. -/
  frame : Option Frame := none
  /-- The cost of the place, whatever the other arrows do. -/
  cost : Nat := 0
  deriving Repr, Inhabited

/-- A route with the labels that it can have. -/
structure Track where
  /-- The way. -/
  way : Way
  /-- Points of the arrow, from one end to the other. -/
  curve : List Dot
  /-- The labels, the best ones first. -/
  tags : List Tag
  /-- The cost of the way, whatever the other arrows do. -/
  cost : Nat

/-- The route that an arrow takes. -/
structure Route where
  /-- The way. -/
  way : Way := .bend 0
  /-- The label. -/
  tag : Tag := {}
  /-- The segments of the arrow. -/
  segs : List (Dot × Dot) := []
  /-- The box of the arrow without its label. -/
  frame : Frame := default
  /-- The cost of the way and of the place of the label, whatever the other arrows do. -/
  cost : Nat := 0
  deriving Inhabited

/-- The states of the drawing as circles: the center and the radius. -/
abbrev Disks := List (Dot × Int)

/-- The circles of the states at the points `ps` with the radius `r`, with the rings of the
accepting states. -/
def disks (A : Automaton) (ps : List QPoint) (r : Rat) : Disks :=
  (A.allStates.zip ps).map fun (q, p) => ((eighths p.1, eighths p.2),
    eighths r + if A.accepting.contains q then 20 else 0)

/-- The cost of an arrow on states that are not its ends. -/
def onStates (disks : Disks) (i j : Nat) (segs : List (Dot × Dot)) : Nat :=
  1000 * (disks.zipIdx.filter fun ((c, r), k) => k != i && k != j &&
    segs.any fun (p, q) => c.distSq p q < (r + 32) * (r + 32)).length

/-- The cost of a label on states and on its own arrow. -/
def tagCost (disks : Disks) (segs : List (Dot × Dot)) (b : Frame) : Nat :=
  1000 * (disks.filter fun (c, r) => b.nearDot c (r + 8)).length +
    if segs.any fun (p, q) => b.onSegment 4 p q then 200 else 0

/-- Half of the width and of the height of a label. -/
def halfOf (label : String) : Int × Int := (eighths (roomOf label / 2), 34)

/-- The box of a label that is `24` from the point `p` in the direction of the vector `n`. -/
def boxBeside (p n : Dot) (half : Int × Int) : Frame :=
  .about (p.toward n (24 + (n.1.natAbs * half.1 + n.2.natAbs * half.2) / max 1 n.length)) half

/-- Points of the curve with the bend `t` from the circle at `p` to the one at `q`. The bend is that
of the line between the two ends, as in the drawing. -/
def curveBetween (p q : Dot × Int) (t : Rat) : List Dot :=
  let ends := fun (c d : Dot) => (p.1.toward (c.1 - p.1.1, c.2 - p.1.2) p.2,
    q.1.toward (d.1 - q.1.1, d.2 - q.1.2) q.2)
  let control := fun (a b : Dot) => (((a.1 + b.1) / 2 - 2 * t.num * (b.2 - a.2) / t.den,
    (a.2 + b.2) / 2 + 2 * t.num * (b.1 - a.1) / t.den) : Dot)
  let step := fun (a, b) => let c := control a b; ends c c
  let (a, b) := step (step (ends q.1 p.1))
  let c := control a b
  if t = 0 then [a, b] else (List.range 9).map fun (k : Nat) =>
    let (u, v) : Int × Int := (8 - k, k)
    ((u * u * a.1 + 2 * u * v * c.1 + v * v * b.1) / 64,
      (u * u * a.2 + 2 * u * v * c.2 + v * v * b.2) / 64)

/-- The labels of a curve: on its outer side and near its middle first. -/
def tagsOf (disks : Disks) (curve : List Dot) (outer : Bool) (label : String) : List Tag :=
  let half := halfOf label
  let segs := segments curve
  let lengths := segs.map fun (p, q) => Dot.length (q.1 - p.1, q.2 - p.2)
  let whole := max 1 lengths.sum
  let places : List (Dot × Dot × Rat × Nat) :=
    if curve.length = 2 then segs.flatMap fun (p, q) =>
      [(1 / 2, 0), (2 / 5, 4), (3 / 5, 4), (3 / 10, 8), (7 / 10, 8), (1 / 5, 14), (4 / 5, 14)].map
        fun ((u, c) : Rat × Nat) => ((p.1 + (q.1 - p.1) * u.num / u.den,
          p.2 + (q.2 - p.2) * u.num / u.den), (q.1 - p.1, q.2 - p.2), u, c)
    else [(4, 0), (3, 4), (5, 4), (2, 8), (6, 8), (1, 14), (7, 14)].map fun ((k, c) : Nat × Nat) =>
      let (a, b) := (curve.getD (k - 1) (0, 0), curve.getD (k + 1) (0, 0))
      (curve.getD k (0, 0), (b.1 - a.1, b.2 - a.2),
        if k = 4 then 1 / 2 else mkRat ((lengths.take k).sum * 100 / whole) 100, c)
  [outer, !outer].flatMap fun right => places.map fun (p, d, pos, c) =>
    let b := boxBeside p (if right then (d.2, -d.1) else (-d.2, d.1)) half
    { pos, right, frame := some b
      cost := c + (if right = outer then 0 else 2) + tagCost disks segs b }

/-- The routes of an arrow from state `i` to state `j`: straight, or bent to either side. When there
is an arrow back, the bends to the left come first. -/
def arrowTracks (disks : Disks) (back : Bool) (i j : Nat) (label : String) : List Track :=
  let (p, q) := (disks.getD i default, disks.getD j default)
  let bends : List (Rat × Nat) :=
    [(1 / 8, 10), (1 / 5, 12), (3 / 10, 16), (2 / 5, 26), (11 / 20, 40), (7 / 10, 56)]
  let ways := if back then bends ++ (0, 60) :: bends.map fun (t, c) => (-t, c + 50)
    else (0, 0) :: bends.flatMap fun (t, c) => [(t, c), (-t, c)]
  ways.map fun (t, c) =>
    let curve := curveBetween p q t
    { way := .bend t, curve, cost := c + onStates disks i j (segments curve)
      tags := tagsOf disks curve (t < 0) label }

/-- The point `x` along the side `s` from `p`, and `y` to the left of this direction. -/
def besideState (p : Dot) (s : Side) (x y : Int) : Dot :=
  let (dx, dy) := (s.dir.1.num, s.dir.2.num)
  (p.1 + x * dx - y * dy, p.2 + x * dy + y * dx)

/-- The routes of a loop at state `i`, on its four sides. -/
def loopTracks (disks : Disks) (i : Nat) (label : String) : List Track :=
  let (p, r) := disks.getD i default
  let half := halfOf label
  [(Side.above, 0), (.below, 2), (.right, 8), (.left, 10)].map fun (s, c) =>
    -- the cubic of `loopAt`, whose ends are 1/24 of a turn beside the direction of the side
    let (x, y) := (r * 97 / 100, r * 26 / 100)
    let curve := [besideState p s x y, besideState p s (x + 126) (y * 5 / 8 + 63),
      besideState p s (x + 168) 0, besideState p s (x + 126) (-(y * 5 / 8) - 63),
      besideState p s x (-y)]
    let b := boxBeside (besideState p s (x + 168) 0) (s.dir.1.num, s.dir.2.num) half
    { way := .side s, curve, cost := c + onStates disks i i (segments curve)
      tags := [{ frame := some b, cost := tagCost disks (segments curve) b }] }

/-- The length of a start arrow. -/
def startLength : Rat := points 20

/-- The routes of the start arrow of state `i`, on its four sides. -/
def startTracks (disks : Disks) (i : Nat) : List Track :=
  let (p, r) := disks.getD i default
  [(Side.left, 0), (.above, 20), (.below, 22), (.right, 40)].map fun (s, c) =>
    let curve := [besideState p s (r + eighths startLength) 0, besideState p s r 0]
    { way := .side s, curve, tags := [{}], cost := c + onStates disks i i (segments curve) }

/-- The number of the pairs of an end of the one arrow and an end of the other that are less than 6
points apart. It is two for arrows that lie on each other. -/
def closeEnds (a b : List (Dot × Dot)) : Nat :=
  let ends := fun (s : List (Dot × Dot)) => match s with
    | [] => []
    | x :: _ => [x.1, (s.getLast?.getD x).2]
  ((ends a).map fun p => ((ends b).filter fun q => p.distSq q q < 2304).length).sum

/-- The cost of two arrows on each other: each crossing, each point of the one that is less than 4
points from the other, and ends that are close to each other or the same. -/
def curveClash (a : List (Dot × Dot)) (frame : Frame) (b : Route) : Nat :=
  if frame.meets b.frame 32 then
    30 * (a.map fun (p, q) => (b.segs.filter fun (r, s) => p.cross q r s).length).sum +
      12 * ((a.drop 1).filter fun (p, _) => b.segs.any fun (r, s) => p.distSq r s < 1024).length +
      12 * ((b.segs.drop 1).filter fun (p, _) => a.any fun (r, s) => p.distSq r s < 1024).length +
      (match closeEnds a b.segs with | 0 => 0 | 1 => 25 | _ => 400)
  else 0

/-- The cost of a label on an arrow with the box `frame`. -/
def tagOnCurve (b : Option Frame) (frame : Frame) (segs : List (Dot × Dot)) : Nat :=
  match b with
  | some b => if b.meets frame 16 && segs.any fun (p, q) => b.onSegment 16 p q then 200 else 0
  | none => 0

/-- The cost of two labels on each other. -/
def tagClash : Option Frame → Option Frame → Nat
  | some a, some b => if a.meets b 40 then 300 else 0
  | _, _ => 0

/-- The cost of two routes beside each other. -/
def clash (a b : Route) : Nat :=
  curveClash a.segs a.frame b + tagOnCurve b.tag.frame a.frame a.segs +
    tagOnCurve a.tag.frame b.frame b.segs + tagClash a.tag.frame b.tag.frame

/-- The cost of a drawing: that of each route, and that of each two beside each other. -/
def total : List Route → Nat
  | [] => 0
  | r :: rs => r.cost + (rs.map (clash r)).sum + total rs

/-- The sum of `start` and the costs `f x`, or a number that is `bound` or more when the sum is. -/
def sumBelow {α : Type} (bound : Nat) (f : α → Nat) : Nat → List α → Nat
  | sum, [] => sum
  | sum, x :: xs => if bound ≤ sum then sum else sumBelow bound f (sum + f x) xs

/-- The cheapest of the routes beside the routes `others`, the first one of those with the same
cost. -/
def cheapest (others : List Route) (tracks : List Track) : Route :=
  (tracks.foldl (init := ((default : Route), 1000000000)) fun (best, bound) t =>
    if bound ≤ t.cost then (best, bound) else
      let segs := segments t.curve
      let frame := Frame.around t.curve
      let base := sumBelow bound (fun o => curveClash segs frame o +
        tagOnCurve o.tag.frame frame segs) t.cost others
      t.tags.foldl (init := (best, bound)) fun (best, bound) tag =>
        let sum := sumBelow bound (fun o => tagClash tag.frame o.tag.frame +
          tagOnCurve tag.frame o.frame o.segs) (base + tag.cost) others
        if sum < bound then (⟨t.way, tag, segs, frame, t.cost + tag.cost⟩, sum)
          else (best, bound)).1

/-- Each arrow takes the cheapest route beside those that have one so far. -/
def firstRoutes (tracks : List (List Track)) : List Route :=
  tracks.foldl (fun done ts => done ++ [cheapest done ts]) []

/-- Each arrow after those of `done` takes the cheapest route beside all others. -/
def improve : List Route → List (List Track) → List Route → List Route
  | done, ts :: tss, _ :: rest => improve (done ++ [cheapest (done ++ rest) ts]) tss rest
  | done, _, _ => done

/-- The routes after at most `n` rounds in which each arrow looks for a better one. -/
def settle (tracks : List (List Track)) : Nat → List Route → List Route
  | 0, rs => rs
  | n + 1, rs =>
    let next := improve [] tracks rs
    let same := (rs.zip next).all fun (a, b) => a.way = b.way && a.tag.pos = b.tag.pos &&
      a.tag.right = b.tag.right
    if same then rs else settle tracks n next

/-- The routes of the start arrows of the states `starts`, of the loops and of the arrows between
different states, in this order. A loop or an arrow is given with its label. The arrows look for
their routes in this order, in the one that starts in the middle, and in the opposite ones, and the
cheapest drawing is taken. -/
def routes (disks : Disks) (starts : List Nat) (loops : List (Nat × String))
    (between : List (Nat × Nat × String)) : List Route :=
  let tracks := starts.map (startTracks disks) ++ loops.map (fun (i, s) => loopTracks disks i s) ++
    between.map fun (i, j, s) =>
      arrowTracks disks (between.any fun e => e.1 = j && e.2.1 = i) i j s
  let find := fun (tracks : List (List Track)) => settle tracks 6 (firstRoutes tracks)
  let k := tracks.length / 2
  let middle := tracks.drop k ++ tracks.take k
  let back := fun (rs : List Route) => rs.drop (rs.length - k) ++ rs.take (rs.length - k)
  let first := find tracks
  let others := [(find tracks.reverse).reverse, back (find middle),
    back (find middle.reverse).reverse]
  (others.foldl (fun (best, least) rs =>
    let cost := total rs
    if cost < least then (rs, cost) else (best, least)) (first, total first)).1

/-! ### The drawing -/

/-- What is wrong with the data: two states or none at one place, or places for another number of
states. -/
def problems (A : Automaton) (how : Arrange := .auto) : List String :=
  let n := A.allStates.length
  (if n = 0 then ["there is no state"] else []) ++
  match how with
  | .places ps =>
    (if ps.length = n then [] else [s!"{ps.length} places of {n} states"]) ++
      (if ps.Nodup then [] else ["two states are at one place"])
  | _ => []

section Draw

variable {K : Type} [Scalar K]

/-- The name of the arrow from state `i` to state `j`. -/
def edgeName (i j : Nat) : String := s!"e{i}-{j}"

/-- A loop at the state `i` on the side `side`. For an accepting state it starts at the ring. -/
def loopAt (i : Nat) (accepting : Bool) (side : Side) : Elem K :=
  let out : Rat := if accepting then 5 / 2 else 0
  let (dx, dy) := side.dir
  let a : Coord K := .nudge (anchor s!"v{i}" (.angle (side.turn + 1 / 24))) (out * dx, out * dy)
  let b : Coord K := .nudge (anchor s!"v{i}" (.angle (side.turn - 1 / 24))) (out * dx, out * dy)
  Picture.draw (.segs [.move a, .cubic (.nudge a (28 * dx - 14 * dy, 28 * dy + 14 * dx))
    (.nudge b (28 * dx + 14 * dy, 28 * dy - 14 * dx)) b]) |>.use "every edge"
    |>.tips { head := [{}] }

/-- The elements of the automaton at the places `how`. When a word is given, the arrows of a path of
it (`Automaton.trace`) are drawn in an accent: an accepting path when there is one, with its silent
transitions, and else a path as far as the word can be read. The empty word is `some []`. For an
automaton with a problem (`Automaton.problems`) it is a problem of the picture. -/
def elems (A : Automaton) (how : Arrange := .auto) (word : Option (List String) := none) :
    List (Elem K) :=
  match A.problems how with
  | p :: _ => [refusal s!"the picture of an automaton: {p}"]
  | [] =>
    let all := A.allStates
    withReduced (A.positions how, A.radius) fun (ps, r) =>
    let used := ((word.map A.trace).getD []).map fun t => (all.idxOf t.1, all.idxOf t.2.2)
    let edges := A.edges.map fun (p, q, as) => (all.idxOf p, all.idxOf q, lettersTex as)
    let between := edges.filter fun e => e.1 ≠ e.2.1
    let loops := edges.filter fun e => e.1 = e.2.1
    let starts := (List.range all.length).filter fun i => A.initial.contains (all.getD i "")
    let rs := routes (A.disks ps r) starts (loops.map fun (i, _, s) => (i, s)) between
    let sideOf := fun (r : Route) => match r.way with | .side s => s | .bend _ => .above
    let look := fun (i j : Nat) (e : Elem K) =>
      let e := e.named (edgeName i j)
      if used.contains (i, j) then e.accent 1 |>.width (13 / 10) else e
    -- the side of the square in a circle of the radius `r`, in points
    let size : Rat := 56 * (7 / 10)
    let states : List (Elem K) := all.zipIdx.flatMap fun (q, i) =>
      let on := A.accepting.contains q
      let v : Elem K := state s!"v{i}" (Diagram.cdText q) |>.pos (pt (ps.getD i (0, 0)))
        |>.innerSep 2 |>.minSize (size * r) (size * r)
      if on then [v.outerSep (5 / 2), Picture.circle (s!"v{i}" : String)
        (.nudge (anchor s!"v{i}" .east) (5 / 2, 0)) |>.named s!"ring{i}"]
      else [v]
    states ++
      (starts.zip rs).map (fun (i, w) => let s := sideOf w
        withReduced (vadd (ps.getD i (0, 0)) (vsmul (r + startLength) s.dir)) fun p =>
          arrow (pt p) (s!"v{i}" : String) |>.named s!"start{i}") ++
      (between.zip (rs.drop (starts.length + loops.length))).map (fun ((i, j, s), w) =>
        let t := match w.way with | .bend t => t | .side _ => 0
        withReduced (t, w.tag.pos) fun (t, pos) =>
        let e : Elem K := arrow (s!"v{i}" : String) (s!"v{j}" : String)
        let e := (if t = 0 then e else e.bend t).label s (pos := pos)
        look i j (if w.tag.right then e.mirror else e)) ++
      (loops.zip (rs.drop starts.length)).map fun ((i, _, s), w) =>
        look i i (loopAt i (A.accepting.contains (all.getD i "")) (sideOf w) |>.label s)

/-- The corners of the box of the drawing: the states, with room for loops and start arrows. -/
def box (A : Automaton) (how : Arrange := .auto) : QPoint × QPoint :=
  let r := A.radius + points 30
  match A.positions how with
  | [] => ((0, 0), (0, 0))
  | p :: ps => ps.foldl (init := (vsub p (r, r), vadd p (r, r))) fun (a, b) q =>
    ((min a.1 (q.1 - r), min a.2 (q.2 - r)), (max b.1 (q.1 + r), max b.2 (q.2 + r)))

/-- The automaton as an element of a picture, with 28 points to the unit. When a word is given, the
arrows of a path of it are drawn in an accent: an accepting path when the automaton accepts the word
(`Automaton.trace_of_accepts`), and else a path as far as the word can be read. -/
def draw (A : Automaton) (how : Arrange := .auto) (word : Option (List String) := none)
    (name : String := "") : Elem K :=
  .scope { name } (A.elems how word)

end Draw

instance : ToPanel Automaton Rat where
  toPanel name A := { name, body := A.elems, lo := A.box.1, hi := A.box.2 }

/-- The picture of the automaton alone, with a path of the word `word` in an accent when it is
given. -/
def picture (A : Automaton) (how : Arrange := .auto) (word : Option (List String) := none)
    (title : String := "") (description : String := "") : Picture Rat :=
  sheet (A.elems how word) title description

end Automaton

end PILean.Logic
