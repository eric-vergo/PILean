/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic
import PILean.Trust.Attr

/-!
# Automata, matrices, networks and proofs of Mathlib: the figures

The figures, built from plain data with PILean only (this module imports nothing from Mathlib, so
the program that draws them does not contain it). `PILeanMathlib.Examples.Logic` proves that each
draws a Mathlib object, and that the call with this object gives the same picture: a `DFA`, an `NFA`
and an `εNFA`, a linear system `A *ᵥ x = b`, the rank of a `Matrix`, the Cartan matrix of `E₈`, a
matrix over a type of three elements and a block matrix, the sort of a tuple, a word of a
`ContextFreeGrammar`, an inequality of Heyting algebras, and an equation of Boolean algebras.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Logic
open PILean.Logic.Natural (hyp andI impI impE orL orR raa)
open scoped PILean.Logic.Formula

/-! ### Automata -/

/-- The automaton of the binary numbers that are divisible by three. A state is the remainder of the
number that is read so far. -/
def div3Automaton : Automaton where
  states := ["0", "1", "2"]
  transitions := [("0", "0", "0"), ("0", "1", "1"), ("1", "0", "2"), ("1", "1", "0"),
    ("2", "0", "1"), ("2", "1", "2")]
  initial := ["0"]
  accepting := ["0"]

/-- The state diagram for divisibility by three. -/
@[figure]
def div3Figure : Picture Rat :=
  div3Automaton.picture (title := "The binary numbers that are divisible by three")
    (description := "A state diagram with the states 0, 1 and 2 in a row. State 0 is the start \
      and the only accepting state. The digit d leads from state r to the remainder of 2r + d by \
      3.")

/-- An automaton with a choice: in state 0 it guesses that the 1 that it reads is the third letter
from the end. -/
def thirdLastAutomaton : Automaton where
  states := ["0", "1", "2", "3"]
  transitions := [("0", "0", "0"), ("0", "1", "0"), ("0", "1", "1"), ("1", "0", "2"),
    ("1", "1", "2"), ("2", "0", "3"), ("2", "1", "3")]
  initial := ["0"]
  accepting := ["3"]

/-- The state diagram of the automaton with a choice, with a path of the word 0110 marked. -/
@[figure]
def thirdLastFigure : Picture Rat :=
  thirdLastAutomaton.picture .row ["0", "1", "1", "0"]
    (title := "The words whose third letter from the end is 1")
    (description := "A state diagram with the states 0 to 3 in a row. State 0 has a loop with the \
      letters 0 and 1, and an arrow with the letter 1 to state 1. From there both letters lead to \
      state 2 and then to state 3, which accepts. The path of the word 0110 is orange.")

/-- An automaton with silent moves: state `i` reads the `i`-th letter of a, b, c, and can go on to
the next state without a letter. -/
def sortedAutomaton : Automaton where
  states := ["0", "1", "2"]
  transitions := [("0", "", "1"), ("0", "a", "0"), ("1", "", "2"), ("1", "b", "1"),
    ("2", "c", "2")]
  initial := ["0"]
  accepting := ["2"]

/-- The state diagram of the automaton with silent moves, with the path of the word acc marked. -/
@[figure]
def sortedFigure : Picture Rat :=
  sortedAutomaton.picture .row ["a", "c", "c"]
    (title := "The words in a, b and c whose letters are in order")
    (description := "A state diagram with the states 0, 1 and 2 in a row. They have loops with \
      the letters a, b and c, and a transition without a letter goes from each to the next one. \
      State 0 is the start, and state 2 accepts. The path of the word acc is orange.")

/-! ### Matrices -/

/-- The elimination for the system `x + y + z = 6`, `x + 2y + 3z = 14`, `x + 2y + 4z = 17`. -/
def systemElimination : Elimination :=
  { Elimination.gauss [[1, 1, 1, 6], [1, 2, 3, 14], [1, 2, 4, 17]] 3 with bar := some 3 }

/-- The system, step by step. -/
@[figure]
def systemFigure : Picture Rat :=
  systemElimination.picture (title := "A linear system, solved by elimination")
    (description := "The augmented matrix of three equations with three unknowns, and the \
      matrices after each step of the elimination of Gauss and Jordan, with the row operations \
      over the arrows. The last one has the identity matrix on the left and 1, 2, 3 on the \
      right.")

/-- The elimination for a matrix whose third row is the sum of the other two. -/
def rankElimination : Elimination :=
  Elimination.gauss [[1, 2, 0, 3], [2, 4, 1, 5], [3, 6, 1, 8]] 4

/-- The reduced row echelon form, step by step. -/
@[figure]
def rankFigure : Picture Rat :=
  rankElimination.picture (title := "A matrix of rank two")
    (description := "A matrix with three rows and four columns, and the matrices after each step \
      of the elimination. The last one has two rows with a leading 1 and a row of zeros.")

/-- The Cartan matrix of `E₈` in the numbering of Bourbaki. -/
def cartanE8 : Table :=
  matrix
    [[2, 0, -1, 0, 0, 0, 0, 0],
      [0, 2, 0, -1, 0, 0, 0, 0],
      [-1, 0, 2, -1, 0, 0, 0, 0],
      [0, -1, -1, 2, -1, 0, 0, 0],
      [0, 0, 0, -1, 2, -1, 0, 0],
      [0, 0, 0, 0, -1, 2, -1, 0],
      [0, 0, 0, 0, 0, -1, 2, -1],
      [0, 0, 0, 0, 0, 0, -1, 2]]

/-- The Cartan matrix of `E₈`. -/
@[figure]
def cartanE8Figure : Picture Rat :=
  cartanE8.picture (title := "The Cartan matrix of E8")
    (description := "A matrix with eight rows and columns. The diagonal has the entry 2, and the \
      entry is -1 for two nodes of the Dynkin diagram with a line between them, and else 0.")

/-- What the row player wins in the game of rock, paper and scissors. -/
def gameTable : Table :=
  matrix [[0, -1, 1], [1, 0, -1], [-1, 1, 0]]
    |>.rowNames ["\\text{rock}", "\\text{paper}", "\\text{scissors}"]
    |>.colNames ["\\text{rock}", "\\text{paper}", "\\text{scissors}"]

/-- The matrix of a game, with names of its rows and columns. -/
@[figure]
def gameFigure : Picture Rat :=
  gameTable.picture (title := "The matrix of rock, paper, scissors")
    (description := "A matrix with three rows and columns, which have the names rock, paper and \
      scissors. The entry is 1 where the row wins, -1 where the column wins, and 0 for a draw.")

/-- A rotation and a translation of the plane as a matrix of blocks. -/
def motionTable : Table :=
  matrix [[0, -1, 3], [1, 0, 2], [0, 0, 1]] |>.partition [2] [2]

/-- The matrix of blocks. -/
@[figure]
def motionFigure : Picture Rat :=
  motionTable.picture (title := "A motion of the plane as a block matrix")
    (description := "A matrix with three rows and columns. Dashed lines divide it into a rotation \
      by a right angle, a column with the translation by 3 and 2, a row of zeros and the entry \
      1.")

/-! ### Sorting -/

/-- The network of Batcher for eight values. -/
def batcher8 : SortingNetwork := SortingNetwork.batcher 3

/-- The network with values at its two ends. -/
@[figure]
def batcherFigure : Picture Rat :=
  batcher8.picture [3, 1, 4, 1, 5, 9, 2, 6] (title := "The sorting network of Batcher")
    (description := "Eight wires with the values 3, 1, 4, 1, 5, 9, 2, 6 at the left end and 1, 1, \
      2, 3, 4, 5, 6, 9 at the right end, with 19 comparators between them. A comparator is a line \
      between two wires, and it puts the smaller value on the upper wire.")

/-! ### A parse tree -/

/-- The tree of the word `x*(x+x)`: a sum `E`, its terms `T` and their factors `F`. -/
def productTree : SyntaxTree :=
  .tree "$E$" [.tree "$T$"
    [.tree "$F$" [.tree "x" []], .tree "*" [], .tree "$T$" [.tree "$F$"
      [.tree "(" [],
        .tree "$E$" [.tree "$T$" [.tree "$F$" [.tree "x" []]], .tree "+" [],
          .tree "$E$" [.tree "$T$" [.tree "$F$" [.tree "x" []]]]],
        .tree ")" []]]]]

/-- The parse tree of a product with a sum in it. -/
@[figure]
def productFigure : Picture Rat :=
  productTree.picture (title := "A parse tree of x*(x+x)")
    (description := "A tree with the nonterminals E, T and F at its nodes and the letters x, *, \
      (, x, +, x and ) at its leaves from left to right. The root E has the product under it, and \
      the sum in the brackets has an E of its own.")

/-! ### Natural deduction -/

/-- A derivation of `A → (B → C)` from the hypothesis `A ∧ B → C`. -/
def curryProof : Derivation Formula :=
  impI "2" "A" (impI "1" "B" (impE (hyp ("A" ⋏ "B" ➝ "C")) (andI (hyp "A" "2") (hyp "B" "1"))))

/-- The derivation with an open hypothesis. -/
@[figure]
def curryFigure : Picture Rat :=
  curryProof.picture (title := "From A and B implies C to A implies B implies C")
    (description := "A derivation of natural deduction. Its hypothesis A and B implies C is open, \
      and the hypotheses A and B are in brackets, with the number of the rule that closes them.")

/-- A derivation of `A ∨ ¬A` without open hypotheses, with the rule RAA. -/
def excludedMiddleProof : Derivation Formula :=
  let no : Formula := .neg ("A" ⋎ .neg "A")
  raa "2" ("A" ⋎ .neg "A") (impE (hyp no "2")
    (orR "A" (impI "1" "A" (impE (hyp no "2") (orL (hyp "A" "1") (.neg "A"))))))

/-- The derivation of the excluded middle. -/
@[figure]
def excludedMiddleFigure : Picture Rat :=
  excludedMiddleProof.picture (title := "A or not A, by contradiction")
    (description := "A derivation of natural deduction. Every hypothesis is in brackets, with the \
      number of the rule that closes it. The last rule, RAA, closes the hypothesis not (A or not \
      A), which was used two times.")

/-- The pictures of this module with the names of their files. -/
def logicFigures : Array (String × Picture Rat) :=
  #[("dfa-multiples-of-three", div3Figure),
    ("nfa-third-letter-from-the-end", thirdLastFigure),
    ("epsilon-nfa-letters-in-order", sortedFigure),
    ("linear-system", systemFigure),
    ("matrix-rank", rankFigure),
    ("cartan-matrix-e8", cartanE8Figure),
    ("matrix-of-a-game", gameFigure),
    ("block-matrix", motionFigure),
    ("sorting-network", batcherFigure),
    ("parse-tree", productFigure),
    ("natural-deduction", curryFigure),
    ("excluded-middle", excludedMiddleFigure)]

end PILeanMathlib.Examples
