/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Matrices, Proofs and Machines" =>
%%%
tag := "logic-pictures"
%%%

```lean -show
namespace PILeanManual.LogicPicturesGuide
```

The modules `PILean.Logic.*` draw matrices and tables, eliminations, derivations, syntax trees,
finite automata, sorting networks, the Hasse diagram of an order and Venn diagrams.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture
open PILean.Exact PILean.Logic
```

The second import is for `@[figure]` and `figure_links`, which record a figure and the theorem
about it ({ref "trust"}[Trust and Proofs]). You do not need it for a picture alone.

You write the data, and the function `draw` gives an element of a picture
({ref "pictures"}[Pictures]). One unit of the picture is 28 points. The function `picture` gives a
picture of one object alone.

The parts of an object have names, and the documentation of its module lists them. Give the object
a name with the last argument of `draw`. Thus you can add an arrow, a frame or a label to each
part.

Data that does not fit together is a problem of the picture, and the object is not drawn.

With the package `pilean-mathlib`, you can draw a `Matrix`, a linear system or a `DFA` of
Mathlib ({ref "mathlib-objects-logic"}[Drawing Mathlib Objects]).

# Matrices and Tables
%%%
tag := "logic-matrices"
%%%

{name}`PILean.Logic.matrix` makes a matrix from its rows. An entry is a number or a formula. Rows
and columns are counted from 0.

```lean
/-- A matrix in Jordan form, with two blocks. -/
def jordanForm : Table :=
  matrix [["\\lambda", 1, 0], [0, "\\lambda", 0], [0, 0, "\\mu"]]

/-- A matrix of two rows and two columns. -/
def general : Table := matrix [["a", "b"], ["c", "d"]] .bracket

/-- Two matrices with marks. -/
@[figure]
def jordan : Picture Rat where
  title := "Two matrices"
  unit := some 28
  elems :=
    [ (jordanForm
        |>.highlight (0, 0) (1, 1)
        |>.highlight (2, 2)).draw "J",
      (general
        |>.rowNames ["$x$", "$y$"]
        |>.colNames ["$u$", "$v$"]
        |>.arrow (0, 0) (1, 1)).draw "M" |>.shift (6, 0) ]

/-- The figure is written out, with its matrices. The first matrix
with its marks has no problem. -/
theorem jordan_spec :
    jordan = {
      title := "Two matrices"
      unit := some 28
      elems :=
        [ (jordanForm
            |>.highlight (0, 0) (1, 1)
            |>.highlight (2, 2)).draw "J",
          (general
            |>.rowNames ["$x$", "$y$"]
            |>.colNames ["$u$", "$v$"]
            |>.arrow (0, 0) (1, 1)).draw "M" |>.shift (6, 0) ] } ∧
    jordanForm = matrix [["\\lambda", 1, 0],
      [0, "\\lambda", 0], [0, 0, "\\mu"]] ∧
    general = matrix [["a", "b"], ["c", "d"]] .bracket ∧
    (jordanForm
      |>.highlight (0, 0) (1, 1)
      |>.highlight (2, 2)).problems = [] := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide +kernel

figure_links jordan jordan_spec
```

:::figure PILeanManual.LogicPicturesGuide.jordan (alt := "On the left a matrix of three rows with lambda, lambda and mu on its diagonal and with its two blocks shaded. On the right a matrix of two rows in brackets with names of its rows and columns, and an arrow from the entry a to the entry d.")
:::

These functions change a matrix:

* {name}`PILean.Logic.Table.augmented` puts a line after some columns, and
  {name}`PILean.Logic.Table.partition` puts lines between blocks.
* {name}`PILean.Logic.Table.highlight`, {name}`PILean.Logic.Table.highlightRow` and
  {name}`PILean.Logic.Table.highlightCol` shade a block, and {name}`PILean.Logic.Table.boxed` draws
  a frame around it.
* {name}`PILean.Logic.Table.arrow` draws an arrow between two entries. It has a label and a bend.
  The label is in the middle of the arrow, or nearer to an end when another arrow crosses it there.
  The parameter `pos` moves the label: `pos := some (3 / 4)` puts it after three quarters of the
  way.
* {name}`PILean.Logic.Table.rowNames` and {name}`PILean.Logic.Table.colNames` write names at the
  sides.
* {name}`PILean.Logic.Table.delimited` changes the delimiters, and
  {name}`PILean.Logic.Table.aligned` the alignment of the columns.

{name}`PILean.Logic.blocks` puts a matrix together from blocks. The blocks of a row must have one
height and those of a column one width. {name}`PILean.Logic.table` makes a
table with a row of headings and three lines:

```lean
example :
    (blocks [[[[1, 2], [3, 4]], [[5], [6]]],
      [[[0, 0]], [[7]]]]).numbers? =
    some [[1, 2, 5], [3, 4, 6], [0, 0, 7]] := by
  decide +kernel

/-- Two functions and their derivatives. -/
def derivatives : Table :=
  table ["$f$", "$Df$"]
    [["x^n", "nx^{n - 1}"], ["\\sin x", "\\cos x"]]
```

* Exact: the entries with their rows and columns, the corners of the blocks and the ends of the
  arrows. An entry of a matrix of blocks is an entry of its block
  ({name}`PILean.Logic.entry_beside`, {name}`PILean.Logic.entry_above`).
* Illustration: the distances. They come from an estimate of the width of each text.

# Row Operations
%%%
tag := "logic-elimination"
%%%

{name}`PILean.Logic.Elimination.gauss` applies the algorithm of Gauss and Jordan. You can also give
the operations yourself with {name}`PILean.Logic.Elimination.of`: the picture computes the
matrices.

```lean
/-- The system `2y = 4`, `x + y = 3`: in each row the
coefficients and then the right side. -/
def rows : List (List Rat) := [[0, 2, 4], [1, 1, 3]]

/-- A system of two equations and its solution. -/
@[figure]
def system : Picture Rat where
  title := "A system of two equations"
  unit := some 28
  elems := [(Elimination.gauss rows 2).draw]

/-- The figure is written out, with its system. The vector (1, 2)
solves the system. -/
theorem system_spec :
    system = {
      title := "A system of two equations"
      unit := some 28
      elems := [(Elimination.gauss rows 2).draw] } ∧
    rows = [[0, 2, 4], [1, 1, 3]] ∧
    SolvesSystem [1, 2] rows ∧
    IsReduced 2 (Elimination.gauss rows 2).last := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide +kernel

figure_links system system_spec
```

:::figure PILeanManual.LogicPicturesGuide.system (alt := "Four augmented matrices with arrows between them. Over the arrows are an exchange of the two rows, a multiplication of the second row by one half, and the first row minus the second one. In the last matrix the two leading entries are shaded.")
:::

```lean
/-- An elimination with the operations written out. -/
def byHand : Elimination :=
  Elimination.of [[1, 2, 5], [3, 4, 6]]
    [[.add 1 0 (-3)], [.scale 1 (-1 / 2), .add 0 1 (-2)]]
    |>.augmented 2
```

{name}`PILean.Logic.Table.withRowOps` draws operations at the right side of one matrix.

* Exact: each matrix is computed from the one before it.
* Proved: an operation that can be undone does not change the solutions
  ({name}`PILean.Logic.RowOp.solves_apply`, {name}`PILean.Logic.Elimination.solvesSystem_last`).
* Decidable: that a matrix is reduced ({name}`PILean.Logic.IsReduced`), and that a vector solves the
  system of an augmented matrix ({name}`PILean.Logic.SolvesSystem`). The vector must have one
  coordinate for each unknown.

The more general {name}`PILean.Logic.Solves` says that a vector is orthogonal to each row. The
vector `x` followed by `-1` is orthogonal to the row `(a, b)` exactly when `a ⬝ x = b`
({name}`PILean.Logic.rowDot_append`), so `Solves [1, 2, -1]` is the same statement about the system
above. `Solves` does not compare the lengths.

# Derivations
%%%
tag := "logic-derivations"
%%%

A {name}`PILean.Logic.Derivation` is a tree of rules. Its judgements are strings, or a type of your
own with an instance of {name}`PILean.Logic.Judgement`. The module `PILean.Logic.Natural` has the
rules of natural deduction, and they compute the conclusions:

```lean
open scoped PILean.Logic.Formula
open PILean.Logic.Natural

/-- A derivation of `A ∧ B → B ∧ A`. -/
def swapped : Derivation Formula :=
  impI "1" ("A" ⋏ "B")
    (andI (andR (hyp ("A" ⋏ "B") "1"))
      (andL (hyp ("A" ⋏ "B") "1")))

/-- A proof that a conjunction can be exchanged. -/
@[figure]
def proof : Picture Rat where
  title := "A derivation"
  unit := some 28
  elems := [swapped.draw]

/-- The figure is written out. The rules are right, and no
hypothesis is open. -/
theorem proof_spec :
    proof = {
      title := "A derivation"
      unit := some 28
      elems := [swapped.draw] } ∧
    swapped = impI "1" ("A" ⋏ "B")
      (andI (andR (hyp ("A" ⋏ "B") "1"))
        (andL (hyp ("A" ⋏ "B") "1"))) ∧
    swapped.Valid Natural.check ∧
    swapped.openHyps = [] := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide +kernel

figure_links proof proof_spec
```

:::figure PILeanManual.LogicPicturesGuide.proof (alt := "A derivation tree. Two hypotheses, A and B in brackets with the mark 1, give B and A by the two rules for the elimination of a conjunction. The next bar gives B and A, and the last one gives that A and B implies B and A, with the mark 1 at its rule.")
:::

A checker of your own is a function from the name of a rule, its premises and its conclusion to a
truth value. Each premise has the hypotheses that the rule closes:

```lean
/-- The rules that make the even numbers. -/
def evenRules : Checker Nat := fun rule premises n =>
  match rule, premises with
  | "0", [] => n = 0
  | "2", [⟨m, []⟩] => n = m + 2
  | _, _ => false

instance : Judgement Nat :=
  ⟨fun n => s!"{n} \\in E"⟩

/-- A derivation that 2 is even. -/
def two : Derivation Nat :=
  .infer "2" [.infer "0" [] 0] 2

example : two.Valid evenRules := by decide +kernel
```

* Exact: the judgements, the premises of each rule and the names of the rules.
* Decidable: that each rule is applied as the checker permits
  ({name}`PILean.Logic.Derivation.Valid`). A picture without this statement can show a wrong
  derivation.
* Proved: what the rules keep holds of the conclusion ({name}`PILean.Logic.Derivation.sound`). For
  natural deduction, a valid derivation without open hypotheses proves a tautology
  ({name}`PILean.Logic.Natural.tautology`).
* Illustration: the places.

A judgement and the name of a rule are formulas. A string with dollar signs is words with formulas
between the dollar signs, such as `"all $M$ are $P$"`.

{name}`PILean.Logic.Derivation.omitted` draws dots for a part that you leave out. A derivation with
such a part is not valid.

# Syntax Trees
%%%
tag := "logic-syntax"
%%%

A string is a leaf of a {name}`PILean.Logic.SyntaxTree`. A roof stands over words whose structure
is left out. The leaf {name}`PILean.Logic.SyntaxTree.empty` is the empty word: it stands alone below
a label, for a rule with an empty right side, and it is drawn as `ε`.

```lean
open PILean.Logic.SyntaxTree (tree roof empty)

/-- The sentence "every proof has a last line". -/
def sentence : SyntaxTree :=
  tree "S" [tree "NP" [tree "D" ["every"], tree "N" ["proof"]],
    tree "VP" [tree "V" ["has"], roof "NP" "a last line"]]

/-- The term `2 × x + 1`. -/
def term : SyntaxTree :=
  tree "$+$" [tree "$\\times$" ["$2$", "$x$"], "$1$"]

/-- A grammar with the term. -/
def sums : Grammar where
  start := "$+$"
  rules := [("$+$", ["$\\times$", "$1$"]),
    ("$\\times$", ["$2$", "$x$"])]

/-- The tree of a sentence and the tree of a term. -/
@[figure]
def trees : Picture Rat where
  title := "Two syntax trees"
  unit := some 28
  elems :=
    [ sentence.draw (name := "sentence"),
      term.draw (name := "term") |>.shift (6, 0) ]

/-- The figure is written out, with its trees. The term follows
the grammar. -/
theorem trees_spec :
    trees = {
      title := "Two syntax trees"
      unit := some 28
      elems :=
        [ sentence.draw (name := "sentence"),
          term.draw (name := "term") |>.shift (6, 0) ] } ∧
    sentence =
      tree "S" [tree "NP" [tree "D" ["every"], tree "N" ["proof"]],
        tree "VP" [tree "V" ["has"], roof "NP" "a last line"]] ∧
    term =
      tree "$+$" [tree "$\\times$" ["$2$", "$x$"], "$1$"] ∧
    term.Follows sums := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide +kernel

figure_links trees trees_spec

/-- The words `ab`, `aabb`, … and the empty word. -/
def balanced : Grammar where
  start := "S"
  rules := [("S", ["a", "S", "b"]), ("S", [])]

example : balanced.Generates ["a", "b"] :=
  SyntaxTree.generates
    (t := tree "S" ["a", tree "S" [empty], "b"])
    (by decide +kernel) rfl
```

:::figure PILeanManual.LogicPicturesGuide.trees (alt := "On the left the syntax tree of the sentence, every proof has a last line, with a triangle over the last three words. On the right the tree of the term 2 times x plus 1.")
:::

* Exact: the labels and the branches.
* Decidable: that each branch is a rule of a grammar ({name}`PILean.Logic.SyntaxTree.Follows`).
  Then the grammar derives the words of the tree ({name}`PILean.Logic.SyntaxTree.derives`).
* Illustration: the places. With `level := true` all leaves are on one line.

# Finite Automata
%%%
tag := "logic-automata"
%%%

An {name}`PILean.Logic.Automaton` is the list of its transitions, with the initial and the
accepting states. The parameter `word` colors a path of a word. When the automaton accepts the word,
the path ends in an accepting state, also when the automaton is not deterministic or has transitions
that read nothing. If not, the path goes as far as the word can be read.

```lean
/-- The automaton of the binary numbers that 3 divides. A state is
a remainder. -/
def thirds : Automaton where
  initial := ["r_0"]
  accepting := ["r_0"]
  transitions :=
    [("r_0", "0", "r_0"), ("r_0", "1", "r_1"),
      ("r_1", "0", "r_2"), ("r_1", "1", "r_0"),
      ("r_2", "0", "r_1"), ("r_2", "1", "r_2")]

/-- The path of the word 110. -/
@[figure]
def automaton : Picture Rat where
  title := "Binary numbers that 3 divides"
  unit := some 28
  elems := [thirds.draw (word := ["1", "1", "0"])]

/-- The figure is written out, with its automaton. It accepts 6 and
not 5. -/
theorem automaton_spec :
    automaton = {
      title := "Binary numbers that 3 divides"
      unit := some 28
      elems := [thirds.draw (word := ["1", "1", "0"])] } ∧
    thirds = {
      initial := ["r_0"]
      accepting := ["r_0"]
      transitions :=
        [("r_0", "0", "r_0"), ("r_0", "1", "r_1"),
          ("r_1", "0", "r_2"), ("r_1", "1", "r_0"),
          ("r_2", "0", "r_1"), ("r_2", "1", "r_2")] } ∧
    thirds.Deterministic ∧
    thirds.Accepts ["1", "1", "0"] ∧
    ¬ thirds.Accepts ["1", "0", "1"] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links automaton automaton_spec
```

:::figure PILeanManual.LogicPicturesGuide.automaton (alt := "Three circles in a row with the names r0, r1 and r2. A short arrow goes to r0, which has a double circle. Arrows with the letters 0 and 1 go between the circles, with a loop at r0 and one at r2. The arrows of the word 110 are orange.")
:::

A transition with the empty string reads nothing, and its label is `ε`.
{name}`PILean.Logic.Automaton.ofFun` makes the automaton of a transition function. The states are
in a row, in columns, on a circle, or at the places that you give
({name}`PILean.Logic.Automaton.Arrange`).

* Exact: the letters at the arrows are the transitions ({name}`PILean.Logic.Automaton.mem_edges`).
* Decidable: that a word is accepted, also for an automaton that is not deterministic
  ({name}`PILean.Logic.Automaton.accepts_iff`), and that the automaton is deterministic.
* Proved: for a word that is accepted, the colored path goes along transitions from an initial state
  to an accepting one and reads the word ({name}`PILean.Logic.Automaton.trace_of_accepts`). There
  can be other such paths.
* Illustration: the places, the bends and the sides of the loops. Arrows of an automaton with many
  transitions can cross.

# Sorting Networks
%%%
tag := "logic-sorting"
%%%

The comparator `(i, j)` puts the lesser value on wire `i` and the greater one on wire `j`. The wires
are counted from 0, from the top. A comparator with `i < j` is a line with two dots. A comparator
with `j < i`, as in a bitonic network, is an arrow to the upper wire, which gets the greater value.

```lean
/-- A network with four wires and five comparators. -/
def four : SortingNetwork where
  wires := 4
  comparators := [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]

/-- A network with the values 3, 1, 4 and 2. -/
@[figure]
def sorter : Picture Rat where
  title := "A sorting network"
  unit := some 28
  elems := [four.draw [3, 1, 4, 2] (steps := true)]

/-- The figure is written out, and the network sorts. -/
theorem sorter_spec :
    sorter = {
      title := "A sorting network"
      unit := some 28
      elems := [four.draw [3, 1, 4, 2] (steps := true)] } ∧
    four =
      ⟨4, [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]⟩ ∧
    four.Sorts := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

figure_links sorter sorter_spec
```

:::figure PILeanManual.LogicPicturesGuide.sorter (alt := "Four horizontal lines with five vertical lines between them that end in dots. The values 3, 1, 4 and 2 are at the left, the values after each step are over the lines, and 1, 2, 3 and 4 are at the right.")
:::

The networks {name}`PILean.Logic.SortingNetwork.bubble`,
{name}`PILean.Logic.SortingNetwork.oddEven` and {name}`PILean.Logic.SortingNetwork.batcher` are in
the library.

* Exact: the wires, the comparators with their directions, and the values.
* Decidable: that the network sorts all lists of truth values
  ({name}`PILean.Logic.SortingNetwork.Sorts`).
* Proved: then it sorts all lists, for each total and transitive order
  ({name}`PILean.Logic.SortingNetwork.sorts_all`).

# Orders and Sets
%%%
tag := "logic-sets"
%%%

{name}`PILean.Logic.hasse` draws the Hasse diagram of a relation on a list, with the names as
nodes. A line is drawn exactly when one member covers the other one
({name}`PILean.Logic.mem_covers_hasse`). When the relation is not a partial order on the list, or a
member is in the list twice, the picture has a problem ({name}`PILean.Logic.fault_hasse`).

```lean
/-- The divisors of 12. A line goes up to a multiple. -/
def divisorsOfTwelve : Picture Rat where
  unit := some 34
  elems :=
    [(hasse [1, 2, 3, 4, 6, 12] fun a b => b % a = 0).draw
      (degrees := false)]

example : (finPoset [1, 2, 3, 4, 6, 12]
    (fun a b => b % a = 0) toString).IsPartialOrder := by
  decide +kernel
```

{name}`PILean.Logic.venn` shades the set of an expression in a diagram of one, two or three sets,
which are counted from 0. Its coordinates are in ℚ(√3).

```lean
open scoped PILean.Logic.SetExpr

/-- `A ∩ (B ∪ C)`: the points of `A` that are in `B` or in `C`. -/
def meetUnion : SetExpr := .set 0 ⊓ (.set 1 ⊔ .set 2)

/-- `(A ∩ B) ∪ (A ∩ C)`. -/
def unionOfMeets : SetExpr :=
  (.set 0 ⊓ .set 1) ⊔ (.set 0 ⊓ .set 2)

/-- The set `A ∩ (B ∪ C)`, with a number in each region of `A`. -/
@[figure]
def distributive : Picture (QSqrt 3) where
  title := "A Venn diagram"
  unit := some 28
  elems :=
    [venn ["A", "B", "C"] meetUnion
      [([0], "11"), ([0, 1], "4"), ([0, 2], "3"),
        ([0, 1, 2], "1")]]

/-- The figure is written out, with its set. The two sides of the
distributive law shade the same regions. -/
theorem distributive_spec :
    distributive = {
      title := "A Venn diagram"
      unit := some 28
      elems :=
        [venn ["A", "B", "C"] meetUnion
          [([0], "11"), ([0, 1], "4"), ([0, 2], "3"),
            ([0, 1, 2], "1")]] } ∧
    meetUnion = .set 0 ⊓ (.set 1 ⊔ .set 2) ∧
    unionOfMeets = (.set 0 ⊓ .set 1) ⊔ (.set 0 ⊓ .set 2) ∧
    meetUnion.regions 3 = unionOfMeets.regions 3 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide +kernel

figure_links distributive distributive_spec
```

:::figure PILeanManual.LogicPicturesGuide.distributive (alt := "Three circles A, B and C that meet. The regions of A that are in B or in C are shaded, and the four regions of A have the numbers 11, 4, 3 and 1.")
:::

* Exact: the circles, their points of intersection and the arcs around the shaded region.
* Proved: two expressions shade the same regions exactly when they are the same set for all choices
  of the sets ({name}`PILean.Logic.SetExpr.regions_eq_iff`). Thus the kernel proves an identity of
  at most three sets from its diagrams.
* Not checked: the texts in the regions.

```lean -show
end PILeanManual.LogicPicturesGuide
```
