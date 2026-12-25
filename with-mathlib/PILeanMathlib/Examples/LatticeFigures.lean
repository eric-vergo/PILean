/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.FiniteOrder
import PILeanMathlib.SubgroupLattice

/-!
# Lattices of Mathlib: the figures

Each figure has the object of Mathlib first and its picture after it. The objects are the divisors
of a number, the subsets of a finite set and the subgroups of a group (`Subgroup`).
`PILeanMathlib.Examples.Lattice` proves that each picture draws its object.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Diagram PILean.Algebra

/-! ### Orders -/

/-- The divisors of 360, with the prime quotient as the number of each line.
-/
def divisorLattice : IndexLattice := .divisors 360

/-- The Hasse diagram of the divisors of 360. -/
@[figure]
def divisorLatticeFigure : Picture Rat where
  title := "The divisors of 360"
  description := "Twenty-four numbers in seven rows, from 1 at the bottom \
    to 360 at the top. A line joins two numbers when the upper one is a \
    prime number times the lower one, and has this prime number, 2, 3 or \
    5, beside it."
  width := 250
  elems := [divisorLattice.draw (rise := 6 / 5)]

/-- The subsets of a set of four elements, those with two elements in color. -/
def subsetLattice : IndexLattice := .ofOrder (Finset (Fin 4)) (marked := (·.card = 2))

/-- The Hasse diagram of the subsets. -/
@[figure]
def subsetLatticeFigure : Picture Rat where
  title := "The subsets of a set of four elements"
  description := "Sixteen sets in five rows, by the number of their elements. A line joins two \
    sets when the upper one has one element more. The six sets of two elements are in color."
  elems := [subsetLattice.draw (degrees := false)]

/-! ### Subgroups -/

/-- The subgroups of the symmetry group of a hexagon. -/
def hexagonSubgroups : IndexLattice :=
  (FinMagma.of (DihedralGroup 6)).subgroupLattice "D_6"

/-- The lattice of the subgroups. -/
@[figure]
def hexagonSubgroupsFigure : Picture Rat where
  title := "The subgroups of the symmetry group of a hexagon"
  description := "Sixteen subgroups in four rows, named by generators. A \
    line joins a subgroup with a next larger one and has the index beside \
    it. The seven normal subgroups are in color, and a dashed frame holds \
    a class of conjugate subgroups."
  width := 520
  elems := [hexagonSubgroups.draw (rise := 2)]

/-- The pictures by file stem. -/
def latticePictures : Array (String × Picture Rat) :=
  #[("divisors-360", divisorLatticeFigure), ("subsets-4", subsetLatticeFigure),
    ("subgroups-d6", hexagonSubgroupsFigure)]

end PILeanMathlib.Examples
