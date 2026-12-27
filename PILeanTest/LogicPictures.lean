/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic
import PILean.Picture
import PILean.Trust.Attr

/-!
# The gallery of matrices, proofs and machines

Pictures for each kind of `PILean.Logic`. The golden files are in `examples/`
(`picture-logic-*`), and `PILeanTest.LogicKinds` has the checks.

## Main definitions

* `evenRules`: the rules that the derivation of `4 ∈ E` follows.
* `matrices`, `blockMatrix`, `elimination`, `naturalDeduction`, `sequents`, `syntaxTrees`,
  `machines`, `silentMoves`, `sorting`, `divisors`, `vennThree`, `vennTwo`.
* `pictures`, `irrationalPictures`: the pictures over ℚ and over ℚ(√3), with the names of their
  files.
-/

namespace PILeanTest.LogicPictures

open PILean PILean.Picture PILean.Exact PILean.Logic
open PILean.Logic.Natural (hyp impI orE orL orR andI andL andR)
open PILean.Logic.SyntaxTree (tree roof empty)
open scoped PILean.Logic.Formula PILean.Logic.SetExpr

/-- Matrices with marked parts, and a table. -/
@[figure illustration]
def matrices : Picture Rat where
  title := "Matrices and a table"
  description := "A Jordan matrix with its blocks shaded, a matrix with names of its rows and columns \
    and a framed part, a matrix with arrows between its entries, and a table of four functions."
  unit := some 28
  elems :=
    [ (matrix [["\\lambda", 1, 0], [0, "\\lambda", 0], [0, 0, "\\mu"]]
        |>.highlight (0, 0) (1, 1) |>.highlight (2, 2)).draw "jordan",
      (matrix [[0, 1, 1], [1, 0, 0], [1, 0, 0]] .bracket |>.rowNames ["$u$", "$v$", "$w$"]
        |>.colNames ["$u$", "$v$", "$w$"] |>.boxed (1, 1) (2, 2)).draw "adjacency" |>.shift (5, 0),
      (matrix [["a", "b"], ["c", "d"]] |>.arrow (0, 0) (1, 1) "+" |>.arrow (1, 0) (0, 1) "-").draw
        "det" |>.shift (0, -7 / 2),
      (table ["$f$", "$Df$"] [["x^n", "nx^{n - 1}"], ["\\sin x", "\\cos x"], ["e^x", "e^x"]]).draw
        "derivatives" |>.shift (5, -7 / 2) ]

/-- A matrix of blocks, and the matrix that it stands for. -/
@[figure illustration]
def blockMatrix : Picture Rat where
  title := "A block matrix"
  description := "On the left a matrix of the blocks A, B, 0 and C, and on the right the matrix of \
    numbers with lines between the blocks."
  unit := some 28
  elems :=
    [ (matrix [["A", "B"], ["0", "C"]] |>.partition [1] [1]).draw "symbols",
      node "" "$=$" |>.pos at(9 / 4, -1 / 3),
      (blocks [[[[1, 2], [3, 4]], [[5], [6]]], [[[0, 0]], [[7]]]]).draw "numbers"
        |>.shift (7 / 2, 1 / 3) ]

/-- The elimination of Gauss and Jordan, and row operations at the side of a matrix. -/
@[figure illustration]
def elimination : Picture Rat where
  title := "Row operations"
  description := "A system of two equations as an augmented matrix, solved by an exchange, a \
    multiplication and a subtraction of rows. Below it, a matrix with two operations at its side."
  unit := some 28
  elems :=
    [ (Elimination.gauss [[0, 2, 4], [1, 1, 3]] 2).draw "gauss",
      (matrix [[1, 2, 5], [3, 4, 6], [7, 8, 8]] |>.augmented 2).withRowOps
        [.add 1 0 (-3), .add 2 0 (-7)] "side" |>.shift (1 / 2, -3),
      (Elimination.of [[1, 2, 5], [3, 4, 6]] [[.add 1 0 (-3)], [.scale 1 (-1 / 2), .add 0 1 (-2)]]
        |>.augmented 2).draw "steps" |>.shift (6, -3) ]

/-- Two derivations of natural deduction. -/
@[figure illustration]
def naturalDeduction : Picture Rat where
  title := "Natural deduction"
  description := "Derivations of A and B implies B and A, and of one direction of the distributive \
    law. The hypotheses are in brackets, with the number of the rule that closes them."
  unit := some 28
  elems :=
    [ (impI "1" ("A" ⋏ "B") (andI (andR (hyp ("A" ⋏ "B") "1")) (andL (hyp ("A" ⋏ "B") "1")))).draw
        "swap",
      (impI "2" ("A" ⋏ ("B" ⋎ "C")) (orE "1" (andR (hyp ("A" ⋏ ("B" ⋎ "C")) "2"))
        (orL (andI (andL (hyp ("A" ⋏ ("B" ⋎ "C")) "2")) (hyp "B" "1")) ("A" ⋏ "C"))
        (orR ("A" ⋏ "B") (andI (andL (hyp ("A" ⋏ ("B" ⋎ "C")) "2")) (hyp "C" "1"))))).draw
        "distribute" |>.shift (10, 0) ]

/-- The rules of the even numbers, for judgements that are formulas: `0 ∈ E`, and `n + 2 ∈ E` from
`n ∈ E`, for `n` up to 9. -/
def evenRules : Checker String := fun rule premises c =>
  match rule, premises with
  | "\\mathrm{E}_0", [] => c = "0 \\in E"
  | "\\mathrm{E}_2", [⟨p, []⟩] =>
    (List.range 10).any fun n => p = s!"{n} \\in E" && c = s!"{n + 2} \\in E"
  | _, _ => false

/-- Derivations whose judgements are formulas of LaTeX. -/
@[figure illustration]
def sequents : Picture Rat where
  title := "Derivations of sequents"
  description := "On the left a cut of a derivation that is left out and a derivation from an axiom, \
    and on the right a derivation that 4 is even."
  unit := some 28
  elems :=
    [ (Derivation.infer "\\mathrm{cut}"
        [.omitted "\\mathcal{D}" "\\Gamma \\Rightarrow A",
          .infer "{\\to}\\mathrm{R}" [.infer "\\mathrm{ax}" [] "A, B \\Rightarrow B"]
            "A \\Rightarrow B \\to B"]
        "\\Gamma \\Rightarrow B \\to B").draw "cut",
      (Derivation.infer "\\mathrm{E}_2"
        [.infer "\\mathrm{E}_2" [.infer "\\mathrm{E}_0" [] "0 \\in E"] "2 \\in E"] "4 \\in E").draw
        "even" |>.shift (6, 0) ]

/-- The syntax trees of a sentence, of a term and of a word. -/
@[figure illustration]
def syntaxTrees : Picture Rat where
  title := "Syntax trees"
  description := "The tree of the sentence, every even number is a sum, with a roof over the last \
    words, the tree of the term 2 times x plus 1, and the tree of the word a a b b, whose lowest \
    branch is the empty word."
  unit := some 28
  elems :=
    [ (tree "S" [tree "NP" [tree "D" ["every"], tree "A" ["even"], tree "N" ["number"]],
        tree "VP" [tree "V" ["is"], roof "NP" "a sum"]]).draw (name := "sentence"),
      (tree "$+$" [tree "$\\times$" ["$2$", "$x$"], "$1$"]).draw (name := "term")
        |>.shift (6, 0),
      (tree "$S$" ["$a$", tree "$S$" ["$a$", tree "$S$" [empty], "$b$"], "$b$"]).draw
        (name := "word") |>.shift (9, 0) ]

/-- Two deterministic automata. -/
@[figure illustration]
def machines : Picture Rat where
  title := "Two finite automata"
  description := "The automaton with the states r0, r1 and r2 accepts the binary numbers that 3 \
    divides, and its path of the word 110 is orange. The other one accepts the words with an even \
    number of the letter a."
  unit := some 28
  elems :=
    [ ({ transitions := [("r_0", "0", "r_0"), ("r_0", "1", "r_1"), ("r_1", "0", "r_2"),
            ("r_1", "1", "r_0"), ("r_2", "0", "r_1"), ("r_2", "1", "r_2")]
         initial := ["r_0"], accepting := ["r_0"] } : Automaton).draw
        (word := ["1", "1", "0"]) (name := "thirds"),
      (Automaton.ofFun [true, false] ["a", "b"] (fun even => if even then "e" else "o")
        (fun even x => if x = "a" then !even else even) true id).draw (name := "parity")
        |>.shift (8, 0) ]

/-- An automaton that is not deterministic, with silent transitions. -/
@[figure illustration]
def silentMoves : Picture Rat where
  title := "An automaton with silent transitions"
  description := "From the state s, two transitions with the letter epsilon go to two cycles, and \
    from each cycle a transition goes to the accepting state c. The path of the word 00 is orange."
  unit := some 28
  elems :=
    [ ({ transitions := [("s", "", "a_1"), ("s", "", "b_1"), ("a_1", "0", "a_2"),
            ("a_2", "1", "a_1"), ("a_2", "0", "c"), ("b_1", "1", "b_2"), ("b_2", "0", "b_1"),
            ("b_2", "1", "c"), ("c", "0", "c"), ("c", "1", "c")]
         initial := ["s"], accepting := ["b_2", "c"] } : Automaton).draw
        (word := ["0", "0"]) ]

/-- Three sorting networks. -/
@[figure illustration]
def sorting : Picture Rat where
  title := "Sorting networks"
  description := "A network of five comparators on four wires with the values 3, 1, 4 and 2 at its \
    start, the values after each step and the sorted values at its end, the network of Batcher on \
    eight wires, and a bitonic network on four wires, where an arrow puts the greater value on the \
    upper wire."
  unit := some 28
  elems :=
    [ (SortingNetwork.mk 4 [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]).draw [3, 1, 4, 2] true
        (name := "four"),
      (SortingNetwork.batcher 3).draw (name := "batcher") |>.shift (7, 1),
      (SortingNetwork.mk 4 [(0, 1), (3, 2), (0, 2), (1, 3), (0, 1), (2, 3)]).draw
        (name := "bitonic") |>.shift (14, 0) ]

/-- The divisors of 60, ordered by divisibility. -/
@[figure illustration]
def divisors : Picture Rat where
  title := "The divisors of 60"
  description := "The Hasse diagram of the twelve divisors of 60, from 1 at the bottom to 60 at the \
    top. A line goes from a divisor up to its multiple by a prime number."
  unit := some 34
  elems := [(hasse [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] fun a b => b % a = 0).draw
    (degrees := false)]

/-- The points of `A` that are in `B` or in `C`. -/
@[figure illustration]
def vennThree : Picture (QSqrt 3) where
  title := "A Venn diagram of three sets"
  description := "Three circles A, B and C in a rectangle, with a number in each of the eight \
    regions. The points of A that are in B or in C are shaded."
  unit := some 28
  elems := vennElems ["A", "B", "C"] (.set 0 ⊓ (.set 1 ⊔ .set 2))
    [([0], "11"), ([1], "7"), ([2], "9"), ([0, 1], "4"), ([0, 2], "3"), ([1, 2], "2"),
      ([0, 1, 2], "1"), ([], "13")] (frame := true)

/-- The complement of the intersection of two sets. -/
@[figure illustration]
def vennTwo : Picture (QSqrt 3) where
  title := "A law of De Morgan"
  description := "Two circles A and B in a rectangle. All is shaded but the points of both circles."
  unit := some 28
  elems := vennElems ["A", "B"] (.compl (.set 0 ⊓ .set 1))

/-- The pictures over ℚ with the names of their files in `examples/`. -/
def pictures : List (String × Picture Rat) :=
  [("logic-matrices", matrices), ("logic-block-matrix", blockMatrix),
    ("logic-elimination", elimination), ("logic-natural-deduction", naturalDeduction),
    ("logic-sequents", sequents), ("logic-syntax-trees", syntaxTrees),
    ("logic-machines", machines), ("logic-silent-moves", silentMoves),
    ("logic-sorting", sorting), ("logic-divisors", divisors)]

/-- The pictures over ℚ(√3) with the names of their files in `examples/`. -/
def irrationalPictures : List (String × Picture (QSqrt 3)) :=
  [("logic-venn-three", vennThree), ("logic-venn-two", vennTwo)]

end PILeanTest.LogicPictures
