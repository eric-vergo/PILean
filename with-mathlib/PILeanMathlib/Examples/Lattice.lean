/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.LatticeFigures

/-!
# Lattices of Mathlib: the theorems

Each figure of `PILeanMathlib.Examples.LatticeFigures` is linked by `figure_links` to a theorem that
says, in Mathlib's terms, which object it draws. Each theorem begins with the figure and the
definitions that it is built from, so that it determines the whole figure.

## Main results

* `divisorLatticeFigure_spec`, `subsetLatticeFigure_spec`: a line joins two elements exactly when
  the upper one covers the lower one.
* `hexagonSubgroupsFigure_spec`: the members are the elements of `Subgroup (DihedralGroup 6)`, with
  the covers, the indices, the normal subgroups and the classes of conjugate subgroups.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Diagram PILean.Algebra

/-! ### Orders -/

/-- Each line of the picture of the divisors has its number. -/
theorem omittedDegrees_divisorLattice : divisorLattice.omittedDegrees (rise := 6 / 5) = [] := by
  decide +kernel

/-- The divisors of 360: a line with the number `p` joins two divisors exactly when `p` is prime and
the upper one is `p` times the lower one. The drawing leaves out no number. There are 24 divisors,
and no fault. -/
theorem divisorLatticeFigure_spec :
    divisorLatticeFigure = {
      title := "The divisors of 360"
      description := "Twenty-four numbers in seven rows, from 1 at the bottom to 360 at the top. \
        A line joins two numbers when the upper one is a prime number times the lower one, and has \
        this prime number, 2, 3 or 5, beside it."
      width := 250
      elems := [divisorLattice.draw (rise := 6 / 5)] } ∧
    figure_pins% divisorLatticeFigure trusting Mathlib ∧
    (∀ (i j : Fin (FinEnum.card (Divisor 360))) (p : ℕ),
      ((i : ℕ), (j : ℕ), p) ∈ divisorLattice.covers ↔
        p.Prime ∧ (nth (Divisor 360) j).1 = (nth (Divisor 360) i).1 * p) ∧
    (∀ i : Fin (FinEnum.card (Divisor 360)),
      divisorLattice.names[(i : ℕ)]? = some (formulaName (picName (nth (Divisor 360) i)))) ∧
    divisorLattice.omittedDegrees (rise := 6 / 5) = [] ∧
    divisorLattice.size = 24 ∧ divisorLattice.problems = [] := by
  refine ⟨rfl, by figure_pins, fun i j p => ?_, fun i => ?_, omittedDegrees_divisorLattice,
    by decide +kernel, by decide +kernel⟩
  · exact IndexLattice.mem_covers_divisors 360 _ i j p
  · exact IndexLattice.names_ofOrder _ _ _ i

set_option maxHeartbeats 1000000 in
-- the link checks the definitions of the numbering and of the lattice one by one
figure_links divisorLatticeFigure divisorLatticeFigure_spec trusting Mathlib

/-- The subsets of `Fin 4`: a line joins two sets exactly when the upper one covers the lower one,
and the sets of two elements are in color. There are 16 sets, and no fault. -/
theorem subsetLatticeFigure_spec :
    subsetLatticeFigure = {
      title := "The subsets of a set of four elements"
      description := "Sixteen sets in five rows, by the number of their elements. A line joins two \
        sets when the upper one has one element more. The six sets of two elements are in color."
      elems := [subsetLattice.draw (degrees := false)] } ∧
    figure_pins% subsetLatticeFigure trusting Mathlib ∧
    subsetLattice.Presents (nth (Finset (Fin 4))) (fun _ _ => 1) ∧
    (∀ i : Fin (FinEnum.card (Finset (Fin 4))),
      subsetLattice.names[(i : ℕ)]? = some (formulaName (picName (nth (Finset (Fin 4)) i)))) ∧
    (∀ i : Fin (FinEnum.card (Finset (Fin 4))),
      (i : ℕ) ∈ subsetLattice.marked ↔ (nth (Finset (Fin 4)) i).card = 2) ∧
    subsetLattice.size = 16 ∧ subsetLattice.problems = [] :=
  ⟨rfl, by figure_pins, IndexLattice.presents_ofOrder _ _ _, IndexLattice.names_ofOrder _ _ _,
    IndexLattice.mem_marked_ofOrder _ _ _, by decide +kernel, by decide +kernel⟩

figure_links subsetLatticeFigure subsetLatticeFigure_spec trusting Mathlib

/-! ### Subgroups -/

/-- Each line of the picture of the subgroups has its index. -/
theorem omittedDegrees_hexagonSubgroups : hexagonSubgroups.omittedDegrees (rise := 2) = [] := by
  decide +kernel

/-- The subgroups of the dihedral group of order 12: the members are all of them, each once, a line
is a cover `⋖` and its number is the index, a member is in color exactly when it is normal, two
members are in one frame exactly when they are conjugate and not normal, and a name lists
generators. The drawing leaves out no index. There are 16 subgroups, 7 of them normal, and no
fault. -/
theorem hexagonSubgroupsFigure_spec :
    hexagonSubgroupsFigure = {
      title := "The subgroups of the symmetry group of a hexagon"
      description := "Sixteen subgroups in four rows, named by generators. A line joins a \
        subgroup with a next larger one and has the index beside it. The seven normal subgroups \
        are in color, and a dashed frame holds a class of conjugate subgroups."
      width := 520
      elems := [hexagonSubgroups.draw (rise := 2)] } ∧
    figure_pins% hexagonSubgroupsFigure trusting Mathlib ∧
    hexagonSubgroups.Presents (FinMagma.nthSubgroup (DihedralGroup 6)) Subgroup.relIndex ∧
    (∀ i : Fin (FinMagma.of (DihedralGroup 6)).subgroups.length,
      (i : ℕ) ∈ hexagonSubgroups.marked ↔ (FinMagma.nthSubgroup (DihedralGroup 6) i).Normal) ∧
    (∀ i j : Fin (FinMagma.of (DihedralGroup 6)).subgroups.length,
      (∃ d ∈ hexagonSubgroups.classes, (i : ℕ) ∈ d ∧ (j : ℕ) ∈ d) ↔
      ¬ (FinMagma.nthSubgroup (DihedralGroup 6) i).Normal ∧
        ∃ g : DihedralGroup 6, (FinMagma.nthSubgroup (DihedralGroup 6) i).map (MulAut.conj g) =
          FinMagma.nthSubgroup (DihedralGroup 6) j) ∧
    (∀ i : Fin (FinMagma.of (DihedralGroup 6)).subgroups.length,
      (i : ℕ) + 1 ≠ (FinMagma.of (DihedralGroup 6)).subgroups.length →
      ∃ gens : List (DihedralGroup 6),
        hexagonSubgroups.names[(i : ℕ)]? = some (FinMagma.generatorsTex gens) ∧
          Subgroup.closure {g | g ∈ gens} = FinMagma.nthSubgroup (DihedralGroup 6) i) ∧
    hexagonSubgroups.omittedDegrees (rise := 2) = [] ∧
    hexagonSubgroups.size = 16 ∧ hexagonSubgroups.marked.length = 7 ∧
    hexagonSubgroups.problems = [] :=
  ⟨rfl, by figure_pins, FinMagma.presents_subgroupLattice _ _ (.inl rfl),
    FinMagma.mem_marked_subgroupLattice _ _, FinMagma.mem_classes_subgroupLattice _ _,
    FinMagma.names_subgroupLattice _, omittedDegrees_hexagonSubgroups, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 1000000 in
-- the link checks the definitions of the numbering and of the lattice one by one
figure_links hexagonSubgroupsFigure hexagonSubgroupsFigure_spec trusting Mathlib

end PILeanMathlib.Examples
