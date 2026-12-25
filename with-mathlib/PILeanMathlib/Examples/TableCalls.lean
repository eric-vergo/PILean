/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.Automaton
import PILeanMathlib.Braid
import PILeanMathlib.Category
import PILeanMathlib.CartanMatrix
import PILeanMathlib.Coloring
import PILeanMathlib.Combinatorics
import PILeanMathlib.Covering
import PILeanMathlib.Coxeter
import PILeanMathlib.Farey
import PILeanMathlib.Galois
import PILeanMathlib.Graph
import PILeanMathlib.MoebiusMap
import PILeanMathlib.Quiver
import PILeanMathlib.RootSystem
import PILeanMathlib.SpectralGrading
import PILeanMathlib.StringDiagramRead
import PILeanMathlib.Trees
import PILeanMathlib.Triangle
import PILeanMathlib.Voronoi

/-!
# The calls in the table of the manual

The manual has a table of the objects of Mathlib that this package draws, each with its call. This
module has these calls, so a call that changes breaks the build. `PILeanMathlib.Examples.LogicCalls`
and `PILeanMathlib.Examples.GeometryCalls` have the calls for automata, matrices, proofs,
polynomials and complexes.
-/

namespace PILeanMathlib.Examples.TableCalls

open PILean PILean.Picture PILean.Diagram PILean.Algebra PILean.Logic
  PILean.Exact PILean.Topology PILean.Hyperbolic
open CategoryTheory MonoidalCategory
open scoped MatrixGroups

/-! ### Lie theory -/

example (A : Matrix (Fin 4) (Fin 4) ℤ) : Elem ℚ := A.dynkin
example (M : CoxeterMatrix (Fin 4)) : Elem ℚ := M.diagram
example (A : Matrix (Fin 2) (Fin 2) ℤ) : Elem (QSqrt 3) := A.drawRoots
example (A : Matrix (Fin 2) (Fin 2) ℤ) : Elem (QSqrt 3) := A.drawOrbit 2 1

/-! ### Graphs, orders and combinatorics -/

section Combinatorics

variable {V : Type} [FinEnum V] [PicName V]

example (G : SimpleGraph V) [DecidableRel G.Adj] : Diagram := (FinGraph.ofGraph G).figure
example (n : ℕ) : Diagram := (FinGraph.ofGraph (.hypercube n)).figure
example (G : Digraph (Fin 4)) [DecidableRel G.Adj] : Diagram := (FinGraph.ofDigraph G).figure
example [Quiver V] [∀ a b : V, FinEnum (a ⟶ b)] [∀ a b : V, PicName (a ⟶ b)] : Diagram :=
  (FinQuiver.ofQuiver V).figure
example (t : BinaryTree ℕ) : Diagram := (BinTree.ofBinaryTree t).figure
example (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Diagram := (Forest.ofTree G r).figure
example [PartialOrder V] [DecidableLE V] : Diagram := (FinPoset.of V).figure
example [PartialOrder V] [DecidableLE V] : Elem ℚ := (IndexLattice.ofOrder V).draw
example : Elem ℚ := (IndexLattice.divisors 60).draw
example (μ : YoungDiagram) : Diagram := (YoungShape.ofYoungDiagram μ).figure
example (p : Nat.Partition 7) : Diagram := (YoungShape.ofPartition p).figure
example {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : Diagram := (Tableau.ofSSYT T).figure
example (σ : Equiv.Perm (Fin 5)) : Diagram := (FinPerm.ofPerm σ).figure FinPerm.cycles
example (σ : Equiv.Perm (Fin 5)) : Diagram := (FinPerm.ofPerm σ).figure FinPerm.wiring
example (w : DyckWord) : Diagram := (LatticePath.ofDyckWord w).figure
example (s : List (Finset (Fin 9))) : Diagram := (SetSystem.ofFinsets s).vennFigure

end Combinatorics

/-! ### Groups and fields -/

section Groups

variable (G : Type) [Group G] [FinEnum G] [PicName G]

example : Diagram := (FinMagma.of G).tableFigure
example (gens : List (Fin (FinMagma.of G).n)) (places : Array Picture.QPoint) : Diagram :=
  (FinMagma.of G).cayleyFigure gens places
example : Elem ℚ := ((FinMagma.of G).subgroupLattice "G").draw
example : Elem ℚ := (FinMagma.fieldLattice G).draw

end Groups

/-! ### Plane geometry -/

example (T : Affine.Triangle ℚ (ℚ × ℚ)) : List (Elem ℚ) :=
  [T.draw, T.toTri.incircle.draw, T.toTri.circumcircle.draw]
example (s t : Finset (ℚ × ℚ)) : List (Elem ℚ) :=
  [s.drawHull, s.drawMinkowski t, s.drawVoronoi (0, 0) (8, 7), s.drawDelaunay,
    s.drawEmptyCircles]

/-! ### The hyperbolic plane and number theory -/

example (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] : List (Elem (QSqrt 3)) :=
  [Modular.drawDomain Γ, Modular.drawDomainDisk Γ]
example (g h : SL(2, ℤ)) : Elem (QSqrt 3) := Modular.drawTileImage g h
example (g : SL(2, ℤ)) (p q : ℚ × ℚ) : List (Elem ℚ) :=
  [(Mob.ofSL g).segment p q, (Mob.ofSL g).circle p q]
example (p q : ℚ × ℚ) : List (Elem ℚ) := [UHP.segment p q, UHP.circle p q]
example (m : Mob ℚ) (p q : ℚ × ℚ) : Elem ℚ := m.bisector p q
example (m : Mob ℚ) (ps : List (ℚ × ℚ)) : Elem ℚ := m.polygon ps
example (q : ℚ) : List (Elem ℚ) := [Modular.drawFarey 7, Modular.drawConvergents q]

/-! ### Categories and topology -/

example {C : Type} [Category C] [MonoidalCategory C] (M : C) [MonObj M] : Picture ℚ where
  elems := [(string_diagram% (MonObj.mul (X := M))).draw]
example (objects arrows : Array String) : Diagram := (CommDiagram.square objects arrows).figure
example (p : List (ℤ × ℤ)) : Elem ℚ := (SpectralPage.cohomological 2 p).draw
example (σ : Fin 2 → Equiv.Perm (Fin 3)) : Elem ℚ := (RoseCover.ofPerms σ).draw
example (g : Fin 2 → DihedralGroup 3) : Elem ℚ := (RoseCover.ofGroup g).draw
example (w : FreeGroup (Fin 3)) : Elem ℚ := (BraidWord.ofFreeGroup (n := 4) w).draw
example (r : FreeGroup String) : Elem ℚ := (EdgeWord.ofFreeGroup r).draw
example {Q : Type} (d : LinkDiagram) (ink : Q → Picture.Ink) (f : ℕ → Q) : Elem ℚ :=
  d.drawColoring ink f

/-! ### Plots -/

example (n : ℕ) : Elem (PolygonField n) := drawRootsOfUnity n
example (n : ℕ) : Elem ℚ := drawCantor n
example (n : ℕ) (p : ℚ) : Elem ℚ := drawBinomial n p
example (n k : ℕ) : List Plot.Series := [chebyshevSeries n, bernsteinSeries n k]
example : Diagram := (pascalMod 32 2).figure

end PILeanMathlib.Examples.TableCalls
