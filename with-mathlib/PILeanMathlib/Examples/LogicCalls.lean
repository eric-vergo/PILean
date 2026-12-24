/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import PILeanMathlib.Automaton
import PILeanMathlib.Grammar
import PILeanMathlib.LinearSystem
import PILeanMathlib.MatrixTable
import PILeanMathlib.NaturalDeduction
import PILeanMathlib.SortingNetwork

/-!
# The calls that draw automata, matrices, networks and proofs of Mathlib

The one-line calls of the documentation, each in a section with the `open` lines that the
documentation shows and no other ones. This module is a check that they need no more.

## Main results

* `letterNames_epsilon`: a letter with the name `ε` gets another one, so its arrow does not look
  like a transition that reads nothing.
* `eraseEmpty_marked`: the path of a word is marked only when the word is given.
-/

namespace PILeanMathlib.Examples.LogicCalls

/-! ### Automata -/

section Automata

open PILean PILean.Logic

/-- The binary numbers that three divides. -/
abbrev div3 : DFA (Fin 2) (Fin 3) where
  step r b := 2 * r + b.castLE (by decide)
  start := 0
  accept := {0}

example : Picture Rat := (Automaton.ofDFA div3).picture
example : Picture Rat := (Automaton.ofDFA div3).picture (word := ["1", "1", "0"])
example : Picture Rat := (Automaton.ofDFA div3).picture (.places [(0, 0), (2, 0), (1, 2)])
example : Picture Rat := (Automaton.ofDFA (div3.inter div3)).picture
example : Picture Rat := (Automaton.ofNFA div3.toNFA).picture
example : Picture Rat := (Automaton.ofεNFA div3.toNFA.toεNFA).picture

/-- The two letters of a type of its own. -/
inductive Letter
  /-- The letter `a`. -/
  | a
  /-- The letter `b`. -/
  | b
  deriving FinEnum, PILean.Diagram.PicName

/-- The words with an even number of the letter `a`. -/
abbrev evenA : DFA Letter Bool where
  step
    | even, .a => !even
    | even, .b => even
  start := true
  accept := {true}

example : Picture Rat := (Automaton.ofDFA evenA).picture

/-- A letter with the name `ε` gets another name, since `ε` is a transition that reads nothing. -/
theorem letterNames_epsilon :
    List.ofFn (letterNames !["ε", "b"]) = ["a_{0}", "a_{1}"] := by
  decide +kernel

/-- An automaton whose two states have a transition that reads nothing between them. -/
abbrev eraseEmpty : εNFA (Fin 1) (Fin 2) where
  step s a := {t | s = 0 ∧ a = none ∧ t = 1}
  start := {0}
  accept := {1}

/-- The path of the empty word is marked in the picture only when the word is given. -/
theorem eraseEmpty_marked :
    ((Automaton.ofεNFA eraseEmpty).elems : List (Picture.Elem Rat)) ≠
      (Automaton.ofεNFA eraseEmpty).elems (word := some []) := by
  decide +kernel

end Automata

/-! ### Matrices and linear systems -/

section Matrices

open PILean PILean.Logic

example : Picture Rat := (Table.ofMatrix (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)).picture
example : Picture Rat := (Table.ofMatrix (CartanMatrix.E 8)).picture
example : Picture Rat := (Table.ofIndexed (1 : Matrix Bool Bool ℤ)).picture
example (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) : Picture Rat := (Table.ofBlocks A).picture

noncomputable example (x : ℝ) : Picture Rat :=
  (Table.ofMatrix !![x, 0; 0, x] (entry := fun y => if y = 0 then .num 0 else .tex "x")).picture

example (A : Matrix (Fin 3) (Fin 3) ℚ) (b : Fin 3 → ℚ) : Picture Rat :=
  (Elimination.ofSystem A b).picture
example (A : Matrix (Fin 3) (Fin 4) ℚ) : Picture Rat := (Elimination.ofMatrix A).picture
example (A : Matrix (Fin 3) (Fin 4) ℤ) : Picture Rat :=
  (Elimination.ofMatrix (A.map (↑))).picture

end Matrices

/-! ### Sorting networks -/

section Sorting

open PILean PILean.Logic

example (f : Fin 8 → ℤ) : Picture Rat := (SortingNetwork.batcher 3).picture (List.ofFn f)

end Sorting

/-! ### Parse trees -/

section Trees

open PILean PILean.Logic

/-- Brackets. -/
inductive Paren
  /-- The opening bracket. -/
  | l
  /-- The closing bracket. -/
  | r
  deriving DecidableEq, FinEnum

instance : PILean.Diagram.PicName Paren := ⟨fun | .l => "(" | .r => ")"⟩

/-- The words of matching brackets: the rules `S → ( S ) S` and `S → ε`. -/
abbrev brackets : ContextFreeGrammar Paren where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal .l, .nonterminal (), .terminal .r, .nonterminal ()]⟩, ⟨(), []⟩}

/-- A parse tree of `()`. -/
def pair : ParseTree Paren Unit := .node () [.leaf .l, .node () [], .leaf .r, .node () []]

example : Picture Rat := (pair.toSyntaxTree (nonterminal := fun _ => "$S$")).picture
example : [.l, .r] ∈ brackets.language := (show pair.Parses brackets _ by decide).mem_language
example (t : ParseTree (Fin 2) Bool) : Picture Rat := t.toSyntaxTree.picture

end Trees

/-! ### Natural deduction -/

section Deduction

open PILean PILean.Logic PILean.Logic.Natural
open scoped PILean.Logic.Formula

/-- `A ∧ B → B ∧ A`. -/
def swap : Derivation Formula :=
  impI "1" ("A" ⋏ "B") (andI (andR (hyp ("A" ⋏ "B") "1")) (andL (hyp ("A" ⋏ "B") "1")))

example : Picture Rat := swap.picture

example {H : Type*} [HeytingAlgebra H] (a b : H) : a ⊓ b ⇨ b ⊓ a = ⊤ :=
  Natural.value_eq_top (D := swap) (by decide) (by decide) fun s => if s = "A" then a else b

end Deduction

/-! ### Full names, without an `open` line -/

example : PILean.Picture Rat := (PILean.Logic.Automaton.ofDFA div3).picture
example : PILean.Picture Rat :=
  (PILean.Logic.Table.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ)).picture
example (t : PILean.Logic.ParseTree (Fin 2) Bool) : PILean.Picture Rat := t.toSyntaxTree.picture

end PILeanMathlib.Examples.LogicCalls
