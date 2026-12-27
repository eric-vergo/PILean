/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import PILeanMathlib

/-!
# The data that the calls for objects of Mathlib give

Tests by evaluation, on some objects. Many figures of the gallery are built from plain data. Here an
object of Mathlib is given to the call for its kind, and the data is compared with that of the
figure.
-/

-- the checks are commands that run when this file is built
set_option linter.hashCommand false

namespace PILeanMathlibTest.Converters

open PILean PILean.Diagram PILean.Logic PILean.Picture PILean.Topology PILean.Algebra
open PILeanMathlib.Examples

/-! ### Combinatorics -/

/-- True if two orders have the same size, relation and covers. -/
def sameOrder (P Q : FinPoset) : Bool :=
  if h : P.n = Q.n then
    P.coverPairs == Q.coverPairs &&
      (List.finRange P.n).all fun i => (List.finRange P.n).all fun j =>
        P.le i j == Q.le (i.cast h) (j.cast h)
  else false

#guard sameOrder divisorOrder (.of (Divisor 60))
#guard sameOrder subsetOrder (.of (Finset (Fin 3)))
#guard !sameOrder subsetOrder (.of (Fin 8))

/-- Element `i` of the Kneser graph as a set of two numbers. -/
def pair (i : Fin 10) : Finset (Fin 5) :=
  let p := pairs5.getD i (0, 0)
  Finset.univ.filter fun k => k.val = p.1 ∨ k.val = p.2

/-- The Petersen graph: two sets are adjacent when they are disjoint. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj i j := i ≠ j ∧ Disjoint (pair i) (pair j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel petersenGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ Disjoint (pair i) (pair j)))

/-- The lines of a graph, as pairs of numbers. -/
def lines (G : FinGraph) : List (Nat × Nat) := G.edgePairs

#guard lines (.ofSimpleGraph petersenGraph #[]) == lines kneserGraph
#guard lines (.ofGraph petersenGraph) == lines kneserGraph
#guard (lines kneserGraph).length == 15

#guard (YoungShape.ofYoungDiagram (.ofRowLens [5, 3, 3, 1] (by decide))).rows == [5, 3, 3, 1]
#guard (Tableau.ofSSYT (.highestWeight (.ofRowLens [4, 3, 1] (by decide)))).entries ==
  [[0, 0, 0, 0], [1, 1, 1], [2]]
#guard (FinPerm.ofPerm (Equiv.swap 0 3 * Equiv.swap 2 4 : Equiv.Perm (Fin 5))).values ==
  sigma.values

/-- The Dyck word of the gallery. -/
def dyckWord : DyckWord where
  toList := [.U, .U, .D, .U, .U, .D, .D, .D, .U, .D]
  count_U_eq_count_D := by decide
  count_D_le_count_U i := by
    rcases lt_or_ge i 10 with h | h
    · interval_cases i <;> decide
    · rw [List.take_of_length_le (by simpa using h)]
      decide

#guard (LatticePath.ofDyckWord dyckWord).steps == (LatticePath.ofDyck dyckBitsUUDUUDDDUD).steps

/-- The numbers from 1 to 12 that `m` divides, as elements of `Fin 12`. -/
def multiplesOf (m : ℕ) : Finset (Fin 12) := Finset.univ.filter fun x => m ∣ x.val + 1

#guard (SetSystem.ofFinsets [multiplesOf 2, multiplesOf 3, multiplesOf 5]).sets == multiples.sets

/-! ### Groups -/

/-- The products of a table, as numbers. -/
def products (M : FinMagma) : List (List Nat) :=
  (List.finRange M.n).map fun a => (List.finRange M.n).map fun b => (M.mul a b).val

#guard products (.of (DihedralGroup 4)) == products d4Table
#guard (FinMagma.of (DihedralGroup 4)).names == d4Table.names
#guard ((FinMagma.of (DihedralGroup 4)).subgroupLattice).names.length == 10
#guard (FinMagma.fieldLattice (Equiv.Perm (Fin 3))).names.length == 6

/-! ### Automata and matrices -/

/-- The words whose third letter from the end is 1. -/
abbrev thirdLast : NFA (Fin 2) (Fin 4) where
  step s d := {t | (s = 0 ∧ (t = 0 ∨ t = 1 ∧ d = 1)) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 3)}
  start := {0}
  accept := {3}

#guard decide (thirdLastAutomaton = .ofNFA thirdLast)
#guard (Automaton.ofDFA div3).accepts ["1", "1", "0"]
#guard !(Automaton.ofDFA div3).accepts ["1", "0", "0"]

#guard decide (rankElimination = .ofMatrix !![1, 2, 0, 3; 2, 4, 1, 5; 3, 6, 1, 8])
#guard decide (cartanE8 = .ofMatrix (CartanMatrix.E 8))
#guard decide (motionTable =
  .ofBlocks (.fromBlocks !![0, -1; 1, 0] !![3; 2] 0 1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℤ))

/-! ### Topology -/

#guard decide (threeSheets = .ofPerms ![finRotate 3, Equiv.swap 0 1])
#guard decide ({ sixSheets with points := [] } =
  RoseCover.ofGroup (![.r 1, .sr 0] : Fin 2 → DihedralGroup 3))
#guard decide (kleinWord = .ofFreeGroup (.of "a" * .of "b" * (.of "a")⁻¹ * .of "b"))
#guard decide (cubeWord = .ofFreeGroup (.of "a" ^ 3))

-- the colors of the trefoil obey the law of the quandle, and two equal ones do not
#guard decide (trefoil.IsColoring (LinkDiagram.dihedral 3 trefoilColors))
#guard !decide (trefoil.IsColoring (LinkDiagram.dihedral 3 [0, 1, 1]))
#guard decide (figureEight.IsColoring (LinkDiagram.dihedral 5 eightColors))

/-! ### Categories -/

section Categories

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

/-- Page `r` on the first quadrant is the page that Mathlib's grading gives. -/
def samePage (r : ℕ) : Bool :=
  (quadrantPage r).arrows == (SpectralPage.cohomological r quadrant).arrows

#guard samePage 2
#guard samePage 3

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A product, and then the comultiplication. -/
def mulComulHom (H : C) [BimonObj H] : H ⊗ H ⟶ H ⊗ H := μ[H] ≫ Δ[H]

/-- The comultiplication of two factors, and then the products of the parts. -/
def comulMulHom (H : C) [BimonObj H] : H ⊗ H ⟶ H ⊗ H :=
  (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (μ[H] ⊗ₘ μ[H])

/-- The antipode on the left strand between the comultiplication and the multiplication. -/
def antipodeLeftHom (H : C) [HopfObj H] : H ⟶ H := Δ[H] ≫ 𝒮[H] ▷ H ≫ μ[H]

/-- The antipode on the right strand. -/
def antipodeRightHom (H : C) [HopfObj H] : H ⟶ H := Δ[H] ≫ H ◁ 𝒮[H] ≫ μ[H]

/-- The counit, and then the unit. -/
def counitUnitHom (H : C) [HopfObj H] : H ⟶ H := ε[H] ≫ η[H]

/-- The wire of `X` goes down, up as the wire of its right dual, and down again. -/
def zigzagHom {C : Type*} [Category* C] [MonoidalCategory C] (X : C) [HasRightDual X] :
    𝟙_ C ⊗ X ⟶ X ⊗ 𝟙_ C :=
  η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ

/-- Three objects are braided, the first two first. -/
def braidLeftHom (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ Y ⊗ X :=
  (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫
    (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom

/-- Three objects are braided, the last two first. -/
def braidRightHom (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ Y ⊗ X :=
  (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
    Z ◁ (β_ X Y).hom

-- the diagrams that are read from morphisms have the pieces of the diagrams of the gallery
#guard (string_diagram% mulComulHom).rows == mulComul.rows
#guard (string_diagram% comulMulHom).rows == comulMul.rows
#guard (string_diagram% antipodeLeftHom).rows == antipodeLeft.rows
#guard (string_diagram% antipodeRightHom).rows == antipodeRight.rows
#guard (string_diagram% counitUnitHom).rows == counitUnit.rows
#guard (string_diagram% zigzagHom).rows == zigzag.rows
#guard (string_diagram% braidLeftHom).rows == braidLeft.rows
#guard (string_diagram% braidRightHom).rows == braidRight.rows
#guard (string_diagram% braidRightHom).rows != braidLeft.rows

end Categories

/-! ### The images under a Möbius map -/

open PILean.Hyperbolic in
/-- Each call draws good data without a problem, and has a problem for a matrix with the determinant
`-1` or `0` and for a point on the axis or below it. -/
def refuses (call : Mob ℚ → ℚ × ℚ → Elem ℚ) : Bool :=
  let ok : Mob ℚ := ⟨2, 1, 1, 1⟩
  let good (e : Elem ℚ) : Bool := ({ elems := [e] } : Picture ℚ).problems.isEmpty
  good (call ok (0, 1)) && !good (call ⟨1, 2, 1, 1⟩ (0, 1)) && !good (call ⟨1, 1, 1, 1⟩ (0, 1)) &&
    !good (call ok (0, 0)) && !good (call ok (0, -1))

#guard refuses fun m p => m.segment p (1, 2)
#guard refuses fun m p => m.circle (1, 2) p
#guard refuses fun m p => m.bisector p (-1 / 2, 1 / 2)
#guard refuses fun m p => m.polygon [(1, 2), p, (-1, 2)]

end PILeanMathlibTest.Converters
