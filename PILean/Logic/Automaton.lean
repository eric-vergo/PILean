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
  transitions := [("r_0", "0", "r_0"), ("r_0", "1", "r_1"), ("r_1", "0", "r_2"), ("r_1", "1", "r_0"),
    ("r_2", "0", "r_1"), ("r_2", "1", "r_2")]
```

The states of the drawing are those of `states`, and then those that only the other fields name. A
transition with the empty string goes without reading: it is written `ε`. `Automaton.ofFun` makes the
automaton of a transition function, over any type of states.

`A.Accepts w` says that a path from an initial state to an accepting one reads the word `w`.
`A.accepts w` computes it, and `accepts_iff` proves that the two agree, also for automata that are
not deterministic. So the kernel decides whether the automaton of a picture accepts a word.

## The drawing

Transitions between the same two states are one arrow with all their letters. The arrows, their
letters, the start arrows and the accepting states are the data (`Automaton.mem_edges`). The places are a convention, exact rational points
(`Automaton.Arrange`): by default a row for up to three states and else columns by the distance from
the initial states. The bends of the arrows and the sides of the loops and labels are chosen so that
they avoid the other states and labels as far as possible.

| Part | Name |
|---|---|
| state `i` | `v0`, `v1`, … |
| the ring of an accepting state | `ring0`, … |
| the arrow from state `i` to state `j` | `e0-1`; `e0-0` is a loop |
| the start arrow of state `i` | `start0`, … |

## Main definitions

* `Automaton`, `Automaton.ofFun`, `Automaton.Accepts`, `Automaton.accepts`,
  `Automaton.Deterministic`, `Automaton.trace`.
* `Automaton.edges`, `Automaton.Arrange`, `Automaton.elems`, `Automaton.draw`.

## Main results

* `Automaton.accepts_iff`: the computed answer is right.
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
    | q :: _ => closureFrom A fuel (q :: S)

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
    · exact ih _ q (List.mem_cons_of_mem _ hq)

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
      rcases List.mem_cons.1 hp with e | hp
      · have : r ∈ (A.next "" S).filter (· ∉ S) := hr ▸ List.mem_cons_self ..
        obtain ⟨p', hp', h⟩ := mem_next.1 (List.mem_filter.1 this).1
        exact ⟨p', hp', .silent h (e ▸ hpq)⟩
      · exact ⟨p, hp, hpq⟩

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
      have : A.missing (r :: S) < A.missing S := by
        unfold missing
        have hs : (A.transitions.filter fun t => t.2.1 = "" ∧ t.2.2 ∉ r :: S) =
            (A.transitions.filter fun t => t.2.1 = "" ∧ t.2.2 ∉ S).filter fun t => t.2.2 ≠ r := by
          rw [List.filter_filter]
          congr 1
          funext t
          simp only [List.mem_cons, not_or, ne_eq, Bool.decide_and]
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

/-- The transitions that the word takes from the first initial state, for a deterministic automaton;
where there is a choice, the first transition of the list. -/
def trace (A : Automaton) (w : List String) : List (String × String × String) :=
  (w.foldl (init := (A.initial.head?, ([] : List (String × String × String))))
    fun (q, ts) a => match q.bind fun q => A.transitions.find? fun t => t.1 = q ∧ t.2.1 = a with
      | some t => (some t.2.2, ts ++ [t])
      | none => (none, ts)).2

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

/-- The distance of two neighbors in a row, in units. -/
def pace : Rat := 2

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
  let row := (List.range n).map fun (i : Nat) => ((i * pace, 0) : QPoint)
  let columns :=
    let ls := A.levels
    A.allStates.map fun q =>
      let c := (ls.findIdx? (·.contains q)).getD 0
      let col := ls.getD c []
      ((c * pace, (((col.length : Rat) - 1) / 2 - col.idxOf q) * (9 / 5)) : QPoint)
  match how with
  | .auto => if n ≤ 3 then row else columns
  | .row => row
  | .columns => columns
  | .circle =>
    let r := max 1 (n * pace / (44 / 7))
    (List.range n).map fun (i : Nat) => vsmul r (circlePoint (1 / 2 - (i : Rat) / n))
  | .places ps => ps

/-! ### Routes and labels -/

/-- About the radius of the circle of each state: half of the greatest width of a name, with room,
and at least 11 points. -/
def radius (A : Automaton) : Rat :=
  greatest (points 11) (A.allStates.map fun q => roomOf q / 2 + points 5)

/-- The label of an arrow with the letters `as`. -/
def lettersTex (as : List String) : String :=
  s!"${",\\,".intercalate (as.map fun a => if a.isEmpty then "\\varepsilon" else a)}$"

/-- The way of an arrow between two different states. -/
structure Way where
  /-- The bend to the left. -/
  bend : Rat
  /-- True if the label is on the right. -/
  right : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Points of the curve from `p` to `q` with the bend `t`, from one end to the other. -/
def curvePoints (p q : QPoint) (t : Rat) : List QPoint :=
  let d := vsub q p
  let c := vadd (midpoint p q) (vsmul (2 * t) (vperp d))
  (if t = 0 then [0, 1 / 4, 1 / 2, 3 / 4, 1] else (List.range 13).map fun (i : Nat) => (i : Rat) / 12)
    |>.map fun u =>
      vadd (vadd (vsmul ((1 - u) * (1 - u)) p) (vsmul (2 * u * (1 - u)) c)) (vsmul (u * u) q)

/-- About the box of the label of an arrow from `p` to `q`. -/
def labelBox (p q : QPoint) (w : Way) (label : String) : TextBox Rat :=
  let n := vperp (vsub q p)
  let top := vadd (midpoint p q) (vsmul w.bend n)
  let half : Rat × Rat := (roomOf label / 2, points 4)
  let n := if w.right then vneg n else n
  let far := (approxSqrt (vnormSq n))
  let gap := points 3 / (if far = 0 then 1 else far)
  ⟨vadd top (vadd (TextBox.support n half) (vsmul gap n)), half⟩

/-- True if a segment of the curve through `ps` has a point in the box. -/
def meetsCurve (b : TextBox Rat) (gap : Rat) (ps : List QPoint) : Bool :=
  (ps.zip (ps.drop 1)).any fun (p, q) => b.onSegment p q gap

/-- What the arrows so far take up: the curves, and the boxes of the labels. -/
structure Taken where
  /-- The curves, each as points on it. -/
  curves : List (List QPoint) := []
  /-- The boxes of the labels and of the loops. -/
  boxes : List (TextBox Rat) := []

/-- The ways that an arrow can take, the first ones first: straight or bent, with its label on either
side; bent to its left when there is an arrow back. -/
def ways (back : Bool) : List Way :=
  if back then [1 / 8, 1 / 5, 3 / 10, 2 / 5, 11 / 20].map (⟨·, false⟩)
  else [⟨0, false⟩, ⟨0, true⟩] ++
    [1 / 5, 3 / 10, 2 / 5, 11 / 20, 7 / 10].flatMap fun t => [⟨t, false⟩, ⟨-t, true⟩]

/-- The first of the values with the least cost. -/
def cheapest {α : Type} [Inhabited α] (cost : α → Nat) : List α → α
  | [] => default
  | x :: xs => (xs.foldl (fun (best, c) y =>
      if c = 0 then (best, c) else let d := cost y; if d < c then (y, d) else (best, c))
        (x, cost x)).1

/-- The boxes around the circles of the states at the points `ps`. -/
def stateBoxes (ps : List QPoint) (r : Rat) : List (TextBox Rat) := ps.map fun p => ⟨p, (r, r)⟩

/-- The cost of a way from state `i` to state `j`: most for a third state on the curve or the label,
then for a label that meets a label or a curve. -/
def wayCost (ps : List QPoint) (r : Rat) (taken : Taken) (i j : Nat) (label : String) (w : Way) :
    Nat :=
  let (p, q) := (ps.getD i (0, 0), ps.getD j (0, 0))
  let curve := curvePoints p q w.bend
  let box := labelBox p q w label
  let states := stateBoxes ps r
  let others := (states.zipIdx.filter fun (_, k) => k ≠ i && k ≠ j).map (·.1)
  (others.filter (meetsCurve · (points 4) curve)).length * 1000 +
    (states.filter (box.meets · (points 1))).length * 1000 +
    (taken.boxes.filter (box.meets · (points 1))).length * 100 +
    (taken.boxes.filter (meetsCurve · (points 1) curve)).length * 100 +
    (taken.curves.filter (meetsCurve box (points 1) ·)).length * 100

/-- The arrows between different states with their ways, and what they take up. -/
def routes (ps : List QPoint) (r : Rat) :
    Taken → List (Nat × Nat × String) → List (Nat × Nat × String) → List Way × Taken
  | taken, _, [] => ([], taken)
  | taken, all, (i, j, label) :: rest =>
    let back := all.any fun e => e.1 = j && e.2.1 = i
    let w := cheapest (wayCost ps r taken i j label) (ways back)
    let (p, q) := (ps.getD i (0, 0), ps.getD j (0, 0))
    withReduced ((w.bend, w.right), curvePoints p q w.bend, labelBox p q w label)
      fun ((bend, right), curve, box) =>
    let (ws, taken) := routes ps r { curves := curve :: taken.curves, boxes := box :: taken.boxes }
      all rest
    (⟨bend, right⟩ :: ws, taken)

/-- The box that a loop or a start arrow of the state at `p` takes on the side `s`: `long` from the
circle on, and `wide` across. -/
def sideBox (p : QPoint) (r : Rat) (s : Side) (long wide : Rat) : TextBox Rat :=
  let d := s.dir
  let c := vadd p (vsmul (r + long / 2) d)
  ⟨c, if d.1 = 0 then (wide / 2, long / 2) else (long / 2, wide / 2)⟩

/-- The side of the state at `p` with the least that is in the way of a box on that side. -/
def freeSide (ps : List QPoint) (r : Rat) (taken : Taken) (p : QPoint) (long wide : Rat)
    (sides : List Side) : Side × TextBox Rat :=
  let s := cheapest (fun s =>
    let box := sideBox p r s long wide
    ((stateBoxes ps r).filter fun b => b.center ≠ p && b.meets box).length * 1000 +
      (taken.boxes.filter (·.meets box)).length * 100 +
      (taken.curves.filter (meetsCurve box 0 ·)).length * 100) sides
  (s, sideBox p r s long wide)

/-- The sides of loops and start arrows, one after the other. -/
def freeSides (ps : List QPoint) (r : Rat) (sides : List Side) :
    Taken → List (Nat × Rat × Rat) → List Side × Taken
  | taken, [] => ([], taken)
  | taken, (i, long, wide) :: rest =>
    let (s, box) := freeSide ps r taken (ps.getD i (0, 0)) long wide sides
    withReduced box fun box =>
    let (ss, taken) := freeSides ps r sides { taken with boxes := box :: taken.boxes } rest
    (s :: ss, taken)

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

/-- The length of a start arrow. -/
def startLength : Rat := points 20

/-- The room that a loop takes, with its label. -/
def loopLength (label : String) (s : Side) : Rat :=
  points 24 + if s.dir.1 = 0 then points 10 else roomOf label

/-- A loop at the state `i` on the side `side`. For an accepting state it starts at the ring. -/
def loopAt (i : Nat) (accepting : Bool) (side : Side) : Elem K :=
  let out : Rat := if accepting then 5 / 2 else 0
  let (dx, dy) := side.dir
  let a : Coord K := .nudge (anchor s!"v{i}" (.angle (side.turn + 1 / 24))) (out * dx, out * dy)
  let b : Coord K := .nudge (anchor s!"v{i}" (.angle (side.turn - 1 / 24))) (out * dx, out * dy)
  Picture.draw (.segs [.move a, .cubic (.nudge a (28 * dx - 14 * dy, 28 * dy + 14 * dx))
    (.nudge b (28 * dx + 14 * dy, 28 * dy - 14 * dx)) b]) |>.use "every edge"
    |>.tips { head := [{}] }

/-- The elements of the automaton at the places `how`. The transitions that the word `word` takes
(`Automaton.trace`) are drawn in an accent. For an automaton with a problem (`Automaton.problems`) it
is a problem of the picture. -/
def elems (A : Automaton) (how : Arrange := .auto) (word : List String := []) : List (Elem K) :=
  match A.problems how with
  | p :: _ => [refusal s!"the picture of an automaton: {p}"]
  | [] =>
    let all := A.allStates
    withReduced (A.positions how, A.radius) fun (ps, r) =>
    let used := (A.trace word).map fun t => (all.idxOf t.1, all.idxOf t.2.2)
    let edges := A.edges.map fun (p, q, as) => (all.idxOf p, all.idxOf q, lettersTex as)
    let between := edges.filter fun e => e.1 ≠ e.2.1
    let loops := edges.filter fun e => e.1 = e.2.1
    let starts := (List.range all.length).filter fun i => A.initial.contains (all.getD i "")
    -- the arrows leave room for the loops above the states
    let kept := loops.map fun (i, _, s) =>
      sideBox (ps.getD i (0, 0)) r .above (loopLength s .above) (points 18)
    let (ws, taken) := routes ps r { boxes := kept } between between
    let taken := { taken with boxes := taken.boxes.take between.length }
    let (startSides, taken) := freeSides ps r [.left, .above, .below, .right] taken
      (starts.map fun i => (i, startLength, points 6))
    let (loopSides, _) := freeSides ps r [.above, .below, .right, .left] taken
      (loops.map fun (i, _, s) => (i, loopLength s .above, points 18))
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
      (starts.zip startSides).map (fun (i, s) =>
        withReduced (vadd (ps.getD i (0, 0)) (vsmul (r + startLength) s.dir)) fun p =>
          arrow (pt p) (s!"v{i}" : String) |>.named s!"start{i}") ++
      (between.zip ws).map (fun ((i, j, s), w) =>
        let e : Elem K := arrow (s!"v{i}" : String) (s!"v{j}" : String)
        let e := (if w.bend = 0 then e else e.bend w.bend).label s
        look i j (if w.right then e.mirror else e)) ++
      (loops.zip loopSides).map fun ((i, _, s), side) =>
        look i i (loopAt i (A.accepting.contains (all.getD i "")) side |>.label s)

/-- The corners of the box of the drawing: the states, with room for loops and start arrows. -/
def box (A : Automaton) (how : Arrange := .auto) : QPoint × QPoint :=
  let r := A.radius + points 30
  match A.positions how with
  | [] => ((0, 0), (0, 0))
  | p :: ps => ps.foldl (init := (vsub p (r, r), vadd p (r, r))) fun (a, b) q =>
    ((min a.1 (q.1 - r), min a.2 (q.2 - r)), (max b.1 (q.1 + r), max b.2 (q.2 + r)))

/-- The automaton as an element of a picture, with 28 points to the unit. -/
def draw (A : Automaton) (how : Arrange := .auto) (word : List String := [])
    (name : String := "") : Elem K :=
  .scope { name } (A.elems how word)

end Draw

instance : ToPanel Automaton Rat where
  toPanel name A := { name, body := A.elems, lo := A.box.1, hi := A.box.2 }

/-- The picture of the automaton alone. -/
def picture (A : Automaton) (how : Arrange := .auto) (word : List String := [])
    (title : String := "") (description : String := "") : Picture Rat :=
  sheet (A.elems how word) title description

end Automaton

end PILean.Logic
