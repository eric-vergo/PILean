/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import PILeanMathlib.Automaton
import PILeanMathlib.Examples.LogicFigures
import PILeanMathlib.Grammar
import PILeanMathlib.LinearSystem
import PILeanMathlib.MatrixTable
import PILeanMathlib.NaturalDeduction
import PILeanMathlib.SortingNetwork

/-!
# Automata, matrices, networks and proofs of Mathlib: the theorems

Each figure of `PILeanMathlib.Examples.LogicFigures` is linked by `figure_links` to a theorem about
an object of Mathlib that is defined here. The theorem writes the figure out and states a fact about
the object that a reader sees in the picture. It also says that the call with the object, such as
`(Automaton.ofDFA div3).picture`, gives this figure.

## Main results

* `div3Figure_spec`, `thirdLastFigure_spec`, `sortedFigure_spec`: the state diagrams of a `DFA`, an
  `NFA` and an `εNFA` accept the words of the language that the title names.
* `systemFigure_spec`: each matrix of the picture has the solutions of `A *ᵥ x = b`, and there is
  one solution.
* `rankFigure_spec`: the last matrix has two rows with a leading entry, and `Matrix.rank` is 2.
* `cartanE8Figure_spec`, `gameFigure_spec`, `motionFigure_spec`: the tables of `CartanMatrix.E 8`,
  of a matrix over a type with three elements, and of `Matrix.fromBlocks`.
* `batcherFigure_spec`: the values at the right end are the tuple composed with `Tuple.sort`.
* `productFigure_spec`: the tree is a parse tree of a word of a `ContextFreeGrammar`.
* `curryFigure_spec`: the derivation proves an inequality in each Heyting algebra.
* `excludedMiddleFigure_spec`: a derivation with RAA proves an equation in each Boolean algebra that
  fails in a Heyting algebra.
-/

open PILean PILean.Logic
open PILean.Diagram (picName PicName)
open PILean.Logic.Natural (hyp andI impI impE orL orR raa)
open scoped PILean.Logic.Formula Matrix

namespace PILeanMathlib.Examples

/-! ### Automata -/

/-- The automaton that computes the remainder by three of a binary number, digit by digit. -/
abbrev div3 : DFA (Fin 2) (Fin 3) where
  step r d := Fin.ofNat 3 (2 * r + d)
  start := 0
  accept := {0}

/-- The number with the binary digits `w`, the highest one first. -/
def binaryValue (w : List (Fin 2)) : ℕ := Nat.ofDigits 2 (w.reverse.map Fin.val)

/-- The state of `div3` after the digits `w` is the remainder of their number by three. -/
theorem div3_eval (w : List (Fin 2)) : (div3.eval w : ℕ) = binaryValue w % 3 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d ih =>
    rw [DFA.eval_append_singleton]
    have hw : binaryValue (w ++ [d]) = d + 2 * binaryValue w := by
      simp [binaryValue, Nat.ofDigits_cons]
    change (2 * (div3.eval w : ℕ) + d) % 3 = _
    omega

/-- The figure is the state diagram of the `DFA` `div3`. It accepts a word of digits exactly when
three divides the binary number with these digits.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem div3Figure_spec :
    div3Figure =
      (div3Automaton.picture (title := "The binary numbers that are divisible by three")
      (description := "A state diagram with the states 0, 1 and 2 in a row. State 0 is the \
        start and the only accepting state. The digit d leads from state r to the remainder of 2r \
        + d by 3.") : Picture Rat) ∧
    div3Automaton =
      ({ states := ["0", "1", "2"]
         transitions := [("0", "0", "0"), ("0", "1", "1"), ("1", "0", "2"), ("1", "1", "0"),
         ("2", "0", "1"), ("2", "1", "2")]
         initial := ["0"]
         accepting := ["0"] } : Automaton) ∧
    (div3Figure = (Automaton.ofDFA div3).picture (title := div3Figure.title)
        (description := div3Figure.description) ∧
      (∀ w : List (Fin 2), div3Automaton.accepts (w.map picName) = true ↔ w ∈ div3.accepts) ∧
      ∀ w : List (Fin 2), w ∈ div3.accepts ↔ 3 ∣ binaryValue w) := by
  have h : div3Automaton = .ofDFA div3 := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, fun w => ?_, fun w => ?_⟩
  · have := Automaton.accepts_ofDFA div3 picName picName w
    rwa [letterNames_eq (by decide +kernel) (by decide +kernel)
      (by decide +kernel), ← h] at this
  · rw [Nat.dvd_iff_mod_eq_zero, ← div3_eval]
    exact (Fin.ext_iff (a := div3.eval w) (b := 0))

figure_links div3Figure div3Figure_spec

/-- The automaton that guesses in state 0 that the 1 that it reads is the third letter from the
end. -/
abbrev thirdLast : NFA (Fin 2) (Fin 4) where
  step s d := {t | (s = 0 ∧ (t = 0 ∨ t = 1 ∧ d = 1)) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 3)}
  start := {0}
  accept := {3}

/-- The states of `thirdLast` after the word `w`: state 0, and state `t + 1` when the letter `t`
from the end is 1. -/
theorem mem_thirdLast_eval (w : List (Fin 2)) (t : Fin 4) :
    t ∈ thirdLast.eval w ↔ t = 0 ∨ t ≠ 0 ∧ w.reverse[(t : ℕ) - 1]? = some 1 := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp [NFA.eval_nil]
  | append_singleton w d ih =>
    rw [NFA.eval_append_singleton, NFA.mem_stepSet]
    simp only [ih, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    fin_cases t <;> simp

/-- The figure is the state diagram of the `NFA` `thirdLast`. It accepts a word exactly when the
third letter from the end is 1. The statement begins with the figure written out, with the
definitions it is built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem thirdLastFigure_spec :
    thirdLastFigure =
      (thirdLastAutomaton.picture .row ["0", "1", "1", "0"]
      (title := "The words whose third letter from the end is 1")
      (description := "A state diagram with the states 0 to 3 in a row. State 0 has a loop with \
        the letters 0 and 1, and an arrow with the letter 1 to state 1. From there both letters \
        lead to state 2 and then to state 3, which accepts. The path of the word 0110 is \
        orange.") : Picture Rat) ∧
    thirdLastAutomaton =
      ({ states := ["0", "1", "2", "3"]
         transitions := [("0", "0", "0"), ("0", "1", "0"), ("0", "1", "1"), ("1", "0", "2"),
         ("1", "1", "2"), ("2", "0", "3"), ("2", "1", "3")]
         initial := ["0"]
         accepting := ["3"] } : Automaton) ∧
    (thirdLastFigure = (Automaton.ofNFA thirdLast).picture .row ["0", "1", "1", "0"]
        (title := thirdLastFigure.title) (description := thirdLastFigure.description) ∧
      (∀ w : List (Fin 2),
        thirdLastAutomaton.accepts (w.map picName) = true ↔ w ∈ thirdLast.accepts) ∧
      ∀ w : List (Fin 2), w ∈ thirdLast.accepts ↔ w.reverse[2]? = some 1) := by
  have h : thirdLastAutomaton = .ofNFA thirdLast := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, fun w => ?_, fun w => ?_⟩
  · have := Automaton.accepts_ofNFA thirdLast picName picName w
    rwa [letterNames_eq (by decide +kernel) (by decide +kernel)
      (by decide +kernel), ← h] at this
  · rw [NFA.mem_accepts]
    change (∃ t ∈ ({3} : Set (Fin 4)), t ∈ thirdLast.eval w) ↔ _
    simp [mem_thirdLast_eval]

figure_links thirdLastFigure thirdLastFigure_spec

/-- The automaton whose state `i` reads the letter `i`, and goes on to the next state without a
letter. -/
abbrev sortedWords : εNFA (Fin 3) (Fin 3) where
  step s a := {t | (a = none ∧ (t : ℕ) = s + 1) ∨ (a = some s ∧ t = s)}
  start := {0}
  accept := {2}

/-- Without a letter, `sortedWords` goes from a state to each later one. -/
theorem mem_sortedWords_εClosure (S : Set (Fin 3)) (t : Fin 3) :
    t ∈ sortedWords.εClosure S ↔ ∃ s ∈ S, s ≤ t := by
  constructor
  · intro h
    induction h with
    | base s hs => exact ⟨s, hs, le_rfl⟩
    | step s t ht _ ih =>
      obtain ⟨r, hr, hrs⟩ := ih
      have ht : (t : ℕ) = s + 1 := by simpa using ht
      exact ⟨r, hr, hrs.trans (Fin.le_def.2 (by omega))⟩
  · rintro ⟨s, hs, hst⟩
    obtain ⟨t, ht⟩ := t
    induction t with
    | zero =>
      obtain rfl : s = ⟨0, ht⟩ := Fin.le_zero_iff.1 hst
      exact εNFA.subset_εClosure _ _ hs
    | succ t ih =>
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact εNFA.subset_εClosure _ _ hs
      · have hlt : (s : ℕ) < t + 1 := hlt
        exact εNFA.mem_εClosure_of_mem_step (s := ⟨t, by omega⟩) _ (.inl ⟨rfl, rfl⟩)
          (ih _ (Fin.le_def.2 (Nat.le_of_lt_succ hlt)))

/-- The states of `sortedWords` after the word `w`: none when the letters are not in order, and else
the states from the last letter on. -/
theorem mem_sortedWords_eval (w : List (Fin 3)) (t : Fin 3) :
    t ∈ sortedWords.eval w ↔ w.Pairwise (· ≤ ·) ∧ ∀ a ∈ w, a ≤ t := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    rw [εNFA.eval_nil, mem_sortedWords_εClosure]
    simp
  | append_singleton w a ih =>
    rw [εNFA.eval_append_singleton, εNFA.mem_stepSet_iff]
    simp only [ih, mem_sortedWords_εClosure, List.pairwise_append, List.mem_append,
      List.mem_singleton, List.pairwise_singleton, forall_eq, true_and]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, u, ⟨h, -⟩ | ⟨h, rfl⟩, hut⟩
      · cases h
      obtain rfl := Option.some.inj h
      exact ⟨⟨h1, h2⟩, fun b hb => hb.elim (fun hb => (h2 b hb).trans hut) fun hb => hb ▸ hut⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a, ⟨h1, h2⟩, a, .inr ⟨rfl, rfl⟩, h3 a (.inr rfl)⟩

/-- The figure is the state diagram of the `εNFA` `sortedWords`, whose letters 0, 1, 2 have the
names a, b, c. It accepts a word exactly when its letters are in order. The statement begins with
the figure written out, with the definitions it is built from, so that it determines the whole
figure (`PILean.Trust.figurePinProblem?`). -/
theorem sortedFigure_spec :
    sortedFigure =
      (sortedAutomaton.picture .row ["a", "c", "c"]
      (title := "The words in a, b and c whose letters are in order")
      (description := "A state diagram with the states 0, 1 and 2 in a row. They have loops \
        with the letters a, b and c, and a transition without a letter goes from each to the next \
        one. State 0 is the start, and state 2 accepts. The path of the word acc is orange.") :
        Picture Rat) ∧
    sortedAutomaton =
      ({ states := ["0", "1", "2"]
         transitions := [("0", "", "1"), ("0", "a", "0"), ("1", "", "2"), ("1", "b", "1"),
         ("2", "c", "2")]
         initial := ["0"]
         accepting := ["2"] } : Automaton) ∧
    (sortedFigure = (Automaton.ofεNFA sortedWords (letter := !["a", "b", "c"])).picture .row
        ["a", "c", "c"] (title := sortedFigure.title) (description := sortedFigure.description) ∧
      (∀ w : List (Fin 3),
        sortedAutomaton.accepts (w.map !["a", "b", "c"]) = true ↔ w ∈ sortedWords.accepts) ∧
      ∀ w : List (Fin 3), w ∈ sortedWords.accepts ↔ w.Pairwise (· ≤ ·)) := by
  have h : sortedAutomaton = .ofεNFA sortedWords (letter := !["a", "b", "c"]) := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, fun w => ?_, fun w => ?_⟩
  · have := Automaton.accepts_ofεNFA sortedWords picName !["a", "b", "c"] w
    rwa [letterNames_eq (by decide +kernel) (by decide +kernel)
      (by decide +kernel), ← h] at this
  · change (∃ t ∈ ({2} : Set (Fin 3)), t ∈ sortedWords.eval w) ↔ _
    simp only [Set.mem_singleton_iff, exists_eq_left, mem_sortedWords_eval, and_iff_left_iff_imp]
    exact fun _ a _ => Fin.le_last a

figure_links sortedFigure sortedFigure_spec

/-! ### Linear systems and matrices -/

/-- The coefficients of three equations. -/
def systemMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 1; 1, 2, 3; 1, 2, 4]

/-- The right side of the three equations. -/
def systemRight : Fin 3 → ℚ := ![6, 14, 17]

/-- The figure is the elimination for the system `systemMatrix *ᵥ x = systemRight`. Each matrix of
the picture has exactly the solutions of the system, and the last one shows that the only solution
is `(1, 2, 3)`. The statement begins with the figure written out, with the definitions it is built
from, so that it determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem systemFigure_spec :
    systemFigure =
      (systemElimination.picture (title := "A linear system, solved by elimination")
      (description := "The augmented matrix of three equations with three unknowns, and the \
        matrices after each step of the elimination of Gauss and Jordan, with the row operations \
        over the arrows. The last one has the identity matrix on the left and 1, 2, 3 on the \
        right.") : Picture Rat) ∧
    systemElimination =
      ({ Elimination.gauss [[1, 1, 1, 6], [1, 2, 3, 14], [1, 2, 4, 17]] 3 with bar := some 3 } :
        Elimination) ∧
    (systemFigure = (Elimination.ofSystem systemMatrix systemRight).picture
        (title := systemFigure.title) (description := systemFigure.description) ∧
      (∀ M ∈ systemElimination.matrices, ∀ x : Fin 3 → ℚ,
        SolvesSystem (List.ofFn x) M ↔ systemMatrix *ᵥ x = systemRight) ∧
      systemElimination.last = [[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 3]] ∧
      ∀ x : Fin 3 → ℚ, systemMatrix *ᵥ x = systemRight ↔ x = ![1, 2, 3]) := by
  have h : systemElimination = .ofSystem systemMatrix systemRight := by decide +kernel
  have hs : ∀ M ∈ systemElimination.matrices, ∀ x : Fin 3 → ℚ,
      SolvesSystem (List.ofFn x) M ↔ systemMatrix *ᵥ x = systemRight := by
    rw [h]
    exact fun M hM x => Elimination.ofSystem_solutions _ _ hM x
  have hl : systemElimination.last = [[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 3]] := by
    decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, hs, hl, fun x => ?_⟩
  rw [← hs _ (List.mem_of_getLast? (Elimination.getLast?_matrices _)), hl,
    show ([[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 3]] : RatRows) =
      rowsOf !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, 1, 3] by decide +kernel, solvesSystem_rowsOf]
  simp [funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

figure_links systemFigure systemFigure_spec

/-- A matrix whose third row is the sum of the other two. -/
def rankMatrix : Matrix (Fin 3) (Fin 4) ℚ := !![1, 2, 0, 3; 2, 4, 1, 5; 3, 6, 1, 8]

/-- The figure is the elimination for `rankMatrix`. The last matrix is reduced and has two rows with
a leading entry, and the rank is 2. The statement begins with the figure written out, with the
definitions it is built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem rankFigure_spec :
    rankFigure =
      (rankElimination.picture (title := "A matrix of rank two")
      (description := "A matrix with three rows and four columns, and the matrices after each \
        step of the elimination. The last one has two rows with a leading 1 and a row of zeros.") :
        Picture Rat) ∧
    rankElimination =
      (Elimination.gauss [[1, 2, 0, 3], [2, 4, 1, 5], [3, 6, 1, 8]] 4 : Elimination) ∧
    (rankFigure = (Elimination.ofMatrix rankMatrix).picture
        (title := rankFigure.title) (description := rankFigure.description) ∧
      rankElimination.last = [[1, 2, 0, 3], [0, 0, 1, -1], [0, 0, 0, 0]] ∧
      rankMatrix.rank =
        (rankElimination.last.filter fun r => (leading? r).isSome).length ∧
      rankMatrix.rank = 2) := by
  have h : rankElimination = .ofMatrix rankMatrix := by decide +kernel
  have hr : rankMatrix.rank =
      (rankElimination.last.filter fun r => (leading? r).isSome).length := by
    rw [h]
    exact Elimination.ofMatrix_rank _
  exact ⟨rfl, rfl, by rw [← h]; rfl, by decide +kernel, hr, hr.trans (by decide +kernel)⟩

figure_links rankFigure rankFigure_spec

/-- The figure is the table of `CartanMatrix.E 8`, the Cartan matrix of `E₈` in Mathlib.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem cartanE8Figure_spec :
    cartanE8Figure =
      (cartanE8.picture (title := "The Cartan matrix of E8")
      (description := "A matrix with eight rows and columns. The diagonal has the entry 2, and \
        the entry is -1 for two nodes of the Dynkin diagram with a line between them, and else \
        0.") : Picture Rat) ∧
    cartanE8 =
      (matrix
      [[2, 0, -1, 0, 0, 0, 0, 0],
        [0, 2, 0, -1, 0, 0, 0, 0],
        [-1, 0, 2, -1, 0, 0, 0, 0],
        [0, -1, -1, 2, -1, 0, 0, 0],
        [0, 0, 0, -1, 2, -1, 0, 0],
        [0, 0, 0, 0, -1, 2, -1, 0],
        [0, 0, 0, 0, 0, -1, 2, -1],
        [0, 0, 0, 0, 0, 0, -1, 2]] : Table) ∧
    (cartanE8Figure = (Table.ofMatrix (CartanMatrix.E 8)).picture
        (title := cartanE8Figure.title) (description := cartanE8Figure.description) ∧
      ∀ i j : Fin 8, cartanE8.entry i j = .num (CartanMatrix.E 8 i j)) := by
  have h : cartanE8 = .ofMatrix (CartanMatrix.E 8) := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, fun i j => ?_⟩
  rw [h, Table.entry_ofMatrix]
  rfl

figure_links cartanE8Figure cartanE8Figure_spec

/-- The hand of a player. -/
inductive Hand
  /-- Rock wins against scissors. -/
  | rock
  /-- Paper wins against rock. -/
  | paper
  /-- Scissors win against paper. -/
  | scissors
  deriving DecidableEq, FinEnum

instance : PicName Hand := ⟨fun
  | .rock => "\\text{rock}"
  | .paper => "\\text{paper}"
  | .scissors => "\\text{scissors}"⟩

/-- What the row player wins. -/
def game : Matrix Hand Hand ℤ
  | .rock, .scissors | .paper, .rock | .scissors, .paper => 1
  | .scissors, .rock | .rock, .paper | .paper, .scissors => -1
  | _, _ => 0

/-- The figure is the table of the matrix `game`, whose rows and columns are the elements of the
type `Hand`. The matrix is antisymmetric: what one player wins, the other one loses. The statement
begins with the figure written out, with the definitions it is built from, so that it determines the
whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem gameFigure_spec :
    gameFigure =
      (gameTable.picture (title := "The matrix of rock, paper, scissors")
      (description := "A matrix with three rows and columns, which have the names rock, paper \
        and scissors. The entry is 1 where the row wins, -1 where the column wins, and 0 for a \
        draw.") : Picture Rat) ∧
    gameTable =
      (matrix [[0, -1, 1], [1, 0, -1], [-1, 1, 0]]
      |>.rowNames ["\\text{rock}", "\\text{paper}", "\\text{scissors}"]
      |>.colNames ["\\text{rock}", "\\text{paper}", "\\text{scissors}"] : Table) ∧
    (gameFigure = (Table.ofIndexed game).picture
        (title := gameFigure.title) (description := gameFigure.description) ∧
      (∀ i j : Fin 3, gameTable.entry i j =
        .num (game (Diagram.nth Hand i) (Diagram.nth Hand j))) ∧
      gameᵀ = -game) := by
  have h : gameTable = .ofIndexed game := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, fun i j => ?_, by decide +kernel⟩
  rw [h]
  exact Table.entry_ofIndexed game _ _ i j

figure_links gameFigure gameFigure_spec

/-- The rotation of the plane by a right angle. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- The translation by 3 and 2, as a column. -/
def translation : Matrix (Fin 2) (Fin 1) ℤ := !![3; 2]

/-- The rotation and then the translation, for points with a third coordinate 1. -/
def motion : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℤ := .fromBlocks quarterTurn translation 0 1

/-- The figure is the table of the block matrix `Matrix.fromBlocks quarterTurn translation 0 1`.
This matrix `motion` sends the point `(x, y)`, written with a third coordinate 1, to its image under
the rotation and the translation. The statement begins with the figure written out, with the
definitions it is built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem motionFigure_spec :
    motionFigure =
      (motionTable.picture (title := "A motion of the plane as a block matrix")
      (description := "A matrix with three rows and columns. Dashed lines divide it into a \
        rotation by a right angle, a column with the translation by 3 and 2, a row of zeros and \
        the entry 1.") : Picture Rat) ∧
    motionTable =
      (matrix [[0, -1, 3], [1, 0, 2], [0, 0, 1]] |>.partition [2] [2] : Table) ∧
    (motionFigure = (Table.ofBlocks motion).picture
        (title := motionFigure.title) (description := motionFigure.description) ∧
      (∀ i j, motionTable.entry (finSumFinEquiv i) (finSumFinEquiv j) =
        .num (motion i j)) ∧
      ∀ x y : ℤ, motion *ᵥ Sum.elim ![x, y] ![1] = Sum.elim ![-y + 3, x + 2] ![1]) := by
  have h : motionTable = .ofBlocks motion := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, fun i j => ?_, fun x y => ?_⟩
  · rw [h]
    exact Table.entry_ofBlocks motion _ _ i j
  · funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [motion, quarterTurn, translation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

figure_links motionFigure motionFigure_spec

/-! ### Sorting -/

/-- The tuple at the left end of the wires. -/
def batcherInput : Fin 8 → ℤ := ![3, 1, 4, 1, 5, 9, 2, 6]

/-- The figure is the network with the tuple `batcherInput`. The values at the right end are the
tuple composed with its sorting permutation `Tuple.sort`, and the network sorts each tuple of eight
elements of each linear order in this way. The statement begins with the figure written out, with
the definitions it is built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem batcherFigure_spec :
    batcherFigure =
      (batcher8.picture [3, 1, 4, 1, 5, 9, 2, 6] (title := "The sorting network of Batcher")
      (description := "Eight wires with the values 3, 1, 4, 1, 5, 9, 2, 6 at the left end and \
        1, 1, 2, 3, 4, 5, 6, 9 at the right end, with 19 comparators between them. A comparator \
        is a line between two wires, and it puts the smaller value on the upper wire.") :
        Picture Rat) ∧
    batcher8 =
      (SortingNetwork.batcher 3 : SortingNetwork) ∧
    (batcherFigure = (SortingNetwork.batcher 3).picture (List.ofFn batcherInput)
        (title := batcherFigure.title) (description := batcherFigure.description) ∧
      (batcher8.values (List.ofFn batcherInput)).getLast? =
        some (List.ofFn (batcherInput ∘ Tuple.sort batcherInput)) ∧
      (batcher8.values (List.ofFn batcherInput)).getLast? = some [1, 1, 2, 3, 4, 5, 6, 9] ∧
      ∀ (α : Type) [LinearOrder α] (f : Fin 8 → α),
        batcher8.output (List.ofFn f) = List.ofFn (f ∘ Tuple.sort f)) := by
  have h : batcher8.Sorts := by decide +kernel
  have hi : List.ofFn batcherInput = [3, 1, 4, 1, 5, 9, 2, 6] := by decide +kernel
  refine ⟨rfl, rfl, by rw [hi]; rfl, ?_, by decide +kernel, fun α _ f => ?_⟩
  · rw [SortingNetwork.getLast?_values (by decide +kernel) (by decide +kernel)]
    exact congrArg some (SortingNetwork.output_ofFn h batcherInput)
  · exact SortingNetwork.output_ofFn h f

figure_links batcherFigure batcherFigure_spec

/-! ### A parse tree -/

/-- The letters of the terms. -/
inductive Sign
  /-- A variable. -/
  | x
  /-- The sign of a sum. -/
  | plus
  /-- The sign of a product. -/
  | times
  /-- A bracket that opens. -/
  | left
  /-- A bracket that closes. -/
  | right
  deriving DecidableEq

instance : PicName Sign := ⟨fun
  | .x => "x"
  | .plus => "+"
  | .times => "*"
  | .left => "("
  | .right => ")"⟩

/-- The kinds of the terms. -/
inductive Phrase
  /-- A sum of products. -/
  | sum
  /-- A product of factors. -/
  | product
  /-- A variable, or a sum in brackets. -/
  | factor
  deriving DecidableEq

instance : PicName Phrase := ⟨fun
  | .sum => "$E$"
  | .product => "$T$"
  | .factor => "$F$"⟩

/-- The grammar of terms: `E → T + E | T`, `T → F * T | F`, `F → ( E ) | x`. -/
abbrev terms : ContextFreeGrammar Sign where
  NT := Phrase
  initial := .sum
  rules := {
    ⟨.sum, [.nonterminal .product, .terminal .plus, .nonterminal .sum]⟩,
    ⟨.sum, [.nonterminal .product]⟩,
    ⟨.product, [.nonterminal .factor, .terminal .times, .nonterminal .product]⟩,
    ⟨.product, [.nonterminal .factor]⟩,
    ⟨.factor, [.terminal .left, .nonterminal .sum, .terminal .right]⟩,
    ⟨.factor, [.terminal .x]⟩}

/-- The word `x*(x+x)`. -/
def productWord : List Sign := [.x, .times, .left, .x, .plus, .x, .right]

/-- The parse tree of `x*(x+x)`: the product of a variable and a sum. -/
def productParse : ParseTree Sign Phrase :=
  let x : ParseTree Sign Phrase := .node .factor [.leaf .x]
  .node .sum [.node .product [x, .leaf .times, .node .product [.node .factor
    [.leaf .left,
      .node .sum [.node .product [x], .leaf .plus, .node .sum [.node .product [x]]],
      .leaf .right]]]]

/-- The figure is the tree `productParse`, which is a parse tree of the word `x*(x+x)` for the
grammar `terms`. The leaves of the drawing spell the word, and the word is in the language of the
grammar. The statement begins with the figure written out, with the definitions it is built from, so
that it determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem productFigure_spec :
    productFigure =
      (productTree.picture (title := "A parse tree of x*(x+x)")
      (description := "A tree with the nonterminals E, T and F at its nodes and the letters x, \
        *, (, x, +, x and ) at its leaves from left to right. The root E has the product under \
        it, and the sum in the brackets has an E of its own.") : Picture Rat) ∧
    productTree =
      (.tree "$E$" [.tree "$T$"
      [.tree "$F$" [.tree "x" []], .tree "*" [], .tree "$T$" [.tree "$F$"
        [.tree "(" [],
          .tree "$E$" [.tree "$T$" [.tree "$F$" [.tree "x" []]], .tree "+" [],
            .tree "$E$" [.tree "$T$" [.tree "$F$" [.tree "x" []]]]],
          .tree ")" []]]]] : SyntaxTree) ∧
    (productFigure = productParse.toSyntaxTree.picture
        (title := productFigure.title) (description := productFigure.description) ∧
      productParse.Parses terms productWord ∧
      productTree.words = productWord.map picName ∧
      productWord ∈ terms.language) := by
  have h : productTree = productParse.toSyntaxTree := by rfl
  have hp : productParse.Parses terms productWord := by decide +kernel
  refine ⟨rfl, rfl, by rw [← h]; rfl, hp, ?_, hp.mem_language⟩
  rw [h, ParseTree.words_toSyntaxTree, hp.2.2]

figure_links productFigure productFigure_spec

/-! ### Natural deduction -/

/-- The derivation of the figure is valid without the rule RAA, and its one open hypothesis is
`A ∧ B → C`. So it proves the inequality `a ⊓ b ⇨ c ≤ a ⇨ b ⇨ c` in every Heyting algebra.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem curryFigure_spec :
    curryFigure =
      (curryProof.picture (title := "From A and B implies C to A implies B implies C")
      (description := "A derivation of natural deduction. Its hypothesis A and B implies C is \
        open, and the hypotheses A and B are in brackets, with the number of the rule that closes \
        them.") : Picture Rat) ∧
    curryProof =
      (impI "2" "A" (impI "1" "B"
        (impE (hyp ("A" ⋏ "B" ➝ "C")) (andI (hyp "A" "2") (hyp "B" "1")))) :
        Derivation Formula) ∧
    (curryProof.Valid Natural.checkIntuitionistic ∧
      curryProof.openHyps = ["A" ⋏ "B" ➝ "C"] ∧
      curryProof.concl = ("A" ➝ "B" ➝ "C") ∧
      ∀ (H : Type) [HeytingAlgebra H] (a b c : H), (a ⊓ b ⇨ c) ≤ a ⇨ b ⇨ c) := by
  have h : curryProof.Valid Natural.checkIntuitionistic := by decide +kernel
  have ho : curryProof.openHyps = ["A" ⋏ "B" ➝ "C"] := by decide +kernel
  have hc : curryProof.concl = ("A" ➝ "B" ➝ "C") := by decide +kernel
  refine ⟨rfl, rfl, h, ho, hc, fun H _ a b c => ?_⟩
  have := Natural.entailsIn h fun s => if s = "A" then a else if s = "B" then b else c
  rw [ho, hc] at this
  simpa only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, inf_top_eq,
    Formula.value_imp, Formula.value_and, Formula.value_var, ite_true, reduceCtorEq,
    String.reduceEq, ite_false] using this

figure_links curryFigure curryFigure_spec

/-- The figure is a valid derivation of `A ∨ ¬A` without open hypotheses. It uses the rule RAA, so
it proves the equation `a ⊔ aᶜ = ⊤` in every Boolean algebra. No derivation without RAA has its
conclusion, because the equation fails in a Heyting algebra.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem excludedMiddleFigure_spec :
    excludedMiddleFigure =
      (excludedMiddleProof.picture (title := "A or not A, by contradiction")
      (description := "A derivation of natural deduction. Every hypothesis is in brackets, with \
        the number of the rule that closes it. The last rule, RAA, closes the hypothesis not (A or \
        not A), which was used two times.") : Picture Rat) ∧
    excludedMiddleProof =
      (raa "2" ("A" ⋎ .neg "A") (impE (hyp (.neg ("A" ⋎ .neg "A")) "2")
        (orR "A" (impI "1" "A" (impE (hyp (.neg ("A" ⋎ .neg "A")) "2")
          (orL (hyp "A" "1") (.neg "A")))))) : Derivation Formula) ∧
    (excludedMiddleProof.Valid Natural.check ∧ excludedMiddleProof.openHyps = [] ∧
      excludedMiddleProof.concl = ("A" ⋎ .neg "A") ∧
      (∀ (B : Type) [BooleanAlgebra B] (a : B), a ⊔ aᶜ = ⊤) ∧
      ∀ D : Derivation Formula, D.Valid Natural.checkIntuitionistic → D.openHyps = [] →
        D.concl ≠ ("A" ⋎ .neg "A")) := by
  have h : excludedMiddleProof.Valid Natural.check := by decide +kernel
  have ho : excludedMiddleProof.openHyps = [] := by decide +kernel
  have hc : excludedMiddleProof.concl = ("A" ⋎ .neg "A") := by decide +kernel
  refine ⟨rfl, rfl, h, ho, hc, fun B _ a => ?_, fun D hD => Natural.not_excludedMiddle hD⟩
  have := Natural.value_eq_top_classical h ho fun _ => a
  rwa [hc, Formula.value_or, Formula.value_neg] at this

figure_links excludedMiddleFigure excludedMiddleFigure_spec

end PILeanMathlib.Examples
