/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to the figures of automata, matrices, networks and proofs that must break their theorems

Changes to `PILeanMathlib/Examples/LogicFigures.lean`, and to the objects of Mathlib in
`PILeanMathlib/Examples/Logic.lean`, as `PILeanMathlibTest.Mutations` makes them on the joined file.
A changed figure differs from the figure that its theorem writes out. A changed object leaves the
figure as it is, and breaks the statement that the picture shows this object.

## Main definitions

* `logicMutations`: the changes.
* `logicGroups`: the group of these figures and their changes.
-/

namespace PILeanMathlibTest.Mutations

open PILeanTest.SpecMutations

/-- The changes that the theorems of automata, matrices, networks, grammars and proofs must catch: a
transition, a state, an entry, a comparator, a value, a leaf, a rule, and the objects of Mathlib. -/
def logicMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the digit 1 leads from state 1 to state 2",
      anchor := "def div3Automaton : Automaton",
      edits := [("(\"1\", \"1\", \"0\")", "(\"1\", \"1\", \"2\")")], spec := "div3Figure_spec" },
    { file := f, what := "state 1 accepts", anchor := "def div3Automaton : Automaton",
      edits := [("accepting := [\"0\"]", "accepting := [\"1\"]")], spec := "div3Figure_spec" },
    { file := f, what := "the title says five", anchor := "def div3Figure : Picture Rat",
      edits := [("divisible by three", "divisible by five")], spec := "div3Figure_spec" },
    { file := f, what := "the DFA accepts the remainder 1", anchor := "abbrev div3 : DFA",
      edits := [("accept := {0}", "accept := {1}")], spec := "div3Figure_spec" },
    { file := f, what := "the letter 1 has no loop at state 0",
      anchor := "def thirdLastAutomaton : Automaton",
      edits := [("(\"0\", \"1\", \"0\"), ", "")], spec := "thirdLastFigure_spec" },
    { file := f, what := "the word of the marked path is 100",
      anchor := "def thirdLastFigure : Picture Rat",
      edits := [("[\"0\", \"1\", \"1\", \"0\"]", "[\"1\", \"0\", \"0\"]")],
      spec := "thirdLastFigure_spec" },
    { file := f, what := "the NFA starts in state 1", anchor := "abbrev thirdLast : NFA",
      edits := [("start := {0}", "start := {1}")], spec := "thirdLastFigure_spec" },
    { file := f, what := "a silent move is missing", anchor := "def sortedAutomaton : Automaton",
      edits := [("(\"1\", \"\", \"2\"), ", "")], spec := "sortedFigure_spec" },
    { file := f, what := "the silent moves go back", anchor := "abbrev sortedWords : εNFA",
      edits := [("(t : ℕ) = s + 1", "(s : ℕ) = t + 1")], spec := "sortedFigure_spec" },
    { file := f, what := "a coefficient of the system is 2",
      anchor := "def systemElimination : Elimination",
      edits := [("[1, 2, 4, 17]", "[1, 2, 5, 17]")], spec := "systemFigure_spec" },
    { file := f, what := "the line is before the third unknown",
      anchor := "def systemElimination : Elimination",
      edits := [("bar := some 3", "bar := some 2")], spec := "systemFigure_spec" },
    { file := f, what := "the right side of the system is (6, 14, 18)",
      anchor := "def systemRight : Fin 3 → ℚ",
      edits := [("![6, 14, 17]", "![6, 14, 18]")], spec := "systemFigure_spec" },
    { file := f, what := "the third row is not the sum",
      anchor := "def rankElimination : Elimination",
      edits := [("[3, 6, 1, 8]", "[3, 6, 1, 9]")], spec := "rankFigure_spec" },
    { file := f, what := "the matrix has rank three", anchor := "def rankMatrix : Matrix",
      edits := [("3, 6, 1, 8", "3, 6, 1, 9")], spec := "rankFigure_spec" },
    { file := f, what := "two nodes of E₈ have no line", anchor := "def cartanE8 : Table",
      edits := [("[2, 0, -1, 0, 0, 0, 0, 0]", "[2, 0, 0, 0, 0, 0, 0, 0]")],
      spec := "cartanE8Figure_spec" },
    { file := f, what := "rock wins against paper", anchor := "def gameTable : Table",
      edits := [("[0, -1, 1]", "[0, 1, 1]")], spec := "gameFigure_spec" },
    { file := f, what := "two columns have each other's name", anchor := "def gameTable : Table",
      edits := [(".colNames [\"\\\\text{rock}\", \"\\\\text{paper}\"",
        ".colNames [\"\\\\text{paper}\", \"\\\\text{rock}\"")], spec := "gameFigure_spec" },
    { file := f, what := "paper loses against rock", anchor := "def game : Matrix Hand Hand ℤ",
      edits := [("| .paper, .rock", "| .rock, .paper")], spec := "gameFigure_spec" },
    { file := f, what := "the lines are after the first row and column",
      anchor := "def motionTable : Table",
      edits := [(".partition [2] [2]", ".partition [1] [1]")], spec := "motionFigure_spec" },
    { file := f, what := "the translation is by 2 and 3",
      anchor := "def translation : Matrix (Fin 2) (Fin 1) ℤ",
      edits := [("!![3; 2]", "!![2; 3]")], spec := "motionFigure_spec" },
    { file := f, what := "the network lacks a comparator",
      anchor := "def batcher8 : SortingNetwork :=",
      edits := [("SortingNetwork.batcher 3", "⟨8, (SortingNetwork.batcher 3).comparators.drop 1⟩")],
      spec := "batcherFigure_spec" },
    { file := f, what := "an input value is 7", anchor := "def batcherFigure : Picture Rat",
      edits := [("9, 2, 6]", "9, 2, 7]")], spec := "batcherFigure_spec" },
    { file := f, what := "the tuple starts with 2", anchor := "def batcherInput : Fin 8 → ℤ",
      edits := [("![3, 1", "![2, 1")], spec := "batcherFigure_spec" },
    { file := f, what := "a leaf is another letter", anchor := "def productTree : SyntaxTree",
      edits := [(".tree \"*\" []", ".tree \"+\" []")], spec := "productFigure_spec" },
    { file := f, what := "a nonterminal has another name", anchor := "def productTree : SyntaxTree",
      edits := [(".tree \"$T$\"", ".tree \"$F$\"")], spec := "productFigure_spec" },
    { file := f, what := "the grammar has no brackets",
      anchor := "abbrev terms : ContextFreeGrammar Sign",
      edits := [("    ⟨.factor, [.terminal .left, .nonterminal .sum, .terminal .right]⟩,\n", "")],
      spec := "productFigure_spec" },
    { file := f, what := "a hypothesis has another number",
      anchor := "def curryProof : Derivation Formula",
      edits := [("(hyp \"B\" \"1\")", "(hyp \"B\" \"2\")")], spec := "curryFigure_spec" },
    { file := f, what := "the open hypothesis is A ∧ B → A",
      anchor := "def curryProof : Derivation Formula",
      edits := [("\"B\" ➝ \"C\"", "\"B\" ➝ \"A\"")], spec := "curryFigure_spec" },
    { file := f, what := "a hypothesis of the excluded middle is open",
      anchor := "def excludedMiddleProof : Derivation Formula",
      edits := [("(hyp \"A\" \"1\")", "(hyp \"A\")")], spec := "excludedMiddleFigure_spec" },
    { file := f, what := "the last rule has another number",
      anchor := "def excludedMiddleProof : Derivation Formula",
      edits := [("raa \"2\"", "raa \"3\"")], spec := "excludedMiddleFigure_spec" }]

/-- The group of the figures of automata, matrices, networks, grammars and proofs. -/
def logicGroups : Array Group :=
  #[{ what := "logic",
      figuresFile := "PILeanMathlib" / "Examples" / "LogicFigures.lean",
      figuresModule := "PILeanMathlib.Examples.LogicFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Logic.lean",
      mutations := logicMutations }]

end PILeanMathlibTest.Mutations
