/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.Galois

/-!
# The Galois correspondence of a cubic: the figure

The splitting field of `X³ - 2` over `ℚ` has the symmetric group of its three roots as its Galois
group. The figure shows the subgroups of this group and the fields between `ℚ` and the splitting
field. `PILeanMathlib.Examples.Galois` proves that it does.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Diagram PILean.Algebra

/-- The subgroups of the permutations of the three roots, which are numbered
0, 1, 2. -/
def rootSubgroups : IndexLattice :=
  (FinMagma.of (Equiv.Perm (Fin 3))).subgroupLattice "S_3"

/-- The names of the fixed fields of these subgroups, in the same order. -/
def cubicFieldNames : List String :=
  ["\\mathbb{Q}(\\sqrt[3]{2},\\omega)", "\\mathbb{Q}(\\sqrt[3]{2})",
    "\\mathbb{Q}(\\omega^2\\sqrt[3]{2})",
    "\\mathbb{Q}(\\omega\\sqrt[3]{2})",
    "\\mathbb{Q}(\\omega)", "\\mathbb{Q}"]

/-- The fields between `ℚ` and the splitting field of `X³ - 2`. -/
def cubicFields : IndexLattice :=
  FinMagma.fieldLattice (Equiv.Perm (Fin 3)) (names := cubicFieldNames)

/-- The subgroups on the left and the fields on the right. -/
@[figure]
def galoisFigure : Picture Rat where
  title := "The Galois correspondence of the splitting field of X³ - 2"
  description := "On the left, the six subgroups of the symmetric group of \
    the letters 0, 1, 2, with the indices at the lines. A permutation is \
    written by the images of 0, 1 and 2, so 021 exchanges 1 and 2. On the \
    right, the six fields between the rational numbers and the splitting \
    field, with the degrees at the lines: the fixed fields of the \
    subgroups, in the same order, with the field of the whole group at the \
    bottom. Normal subgroups and normal fields are in color, and a dashed \
    frame holds a class of conjugates."
  width := 760
  elems := [rootSubgroups.draw (name := "groups"),
    cubicFields.draw (name := "fields") |>.shift (15 / 2, 0)]

/-- The pictures of this module with the names of their files. -/
def galoisPictures : Array (String × Picture Rat) := #[("galois-cubic", galoisFigure)]

end PILeanMathlib.Examples
