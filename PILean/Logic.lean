/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Automaton
import PILean.Logic.Basic
import PILean.Logic.Derivation
import PILean.Logic.Natural
import PILean.Logic.Order
import PILean.Logic.RowOp
import PILean.Logic.Sorting
import PILean.Logic.SyntaxTree
import PILean.Logic.Table
import PILean.Logic.Venn

/-!
# Pictures of matrices, of proofs and of machines

Matrices with blocks, arrows and row operations, derivations and natural deduction, syntax trees,
finite automata, sorting networks, Hasse diagrams with names, and Venn diagrams of set expressions.
Each is data with a `draw` function that gives an element of a picture, so it goes into a picture
with everything else that a picture can hold. Functions on the data answer questions about them:
if a word is accepted, if a network sorts, if the rules of a derivation are applied correctly.
-/
