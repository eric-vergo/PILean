/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILeanMathlib

/-!
# The calls of the chapter "Drawing Mathlib Objects"

The file starts with the lines that the chapter of the manual gives for its code. After them are
the calls of the chapter's table, each with its type. There is no namespace, so a call finds nothing
that these lines do not open. A test of the manual compares the lines and the calls with the
chapter. `lake test` compiles the examples of the chapter after the same lines
(`PILeanMathlibTest.chapterChecks`).
-/

open PILean PILean.Picture PILean.Diagram PILean.Algebra PILean.Logic
  PILean.Exact PILean.Topology PILean.Hyperbolic PILean.CompGeom
  PILeanMathlib
open PILean.Picture.Geo PILean.Logic.Natural
open PILean.Algebra.StringDiagram (equation)
open CategoryTheory MonoidalCategory MonObj CongruenceSubgroup SimpleGraph
open scoped Matrix MatrixGroups PILean.Logic.Formula

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Lie theory -/

section Lie

example (A : Matrix (Fin 4) (Fin 4) ℤ) : Elem ℚ := A.dynkin
example (M : CoxeterMatrix (Fin 4)) : Elem ℚ := M.diagram
example (A : Matrix (Fin 2) (Fin 2) ℤ) : Elem (QSqrt 3) := A.drawRoots
example (A : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℕ) : Elem (QSqrt 3) := A.drawOrbit x y

end Lie

/-! ### Graphs, orders and combinatorics -/

section Combinatorics

variable {V α : Type} [FinEnum V] [PicName V] [FinEnum α] [PicName α]

example (G : SimpleGraph V) [DecidableRel G.Adj] : Diagram := (FinGraph.ofGraph G).figure
example (n : ℕ) : Diagram := (FinGraph.ofGraph (.hypercube n)).figure
example (G : Digraph (Fin 4)) [DecidableRel G.Adj] : Diagram := (FinGraph.ofDigraph G).figure
example [Quiver V] [∀ a b : V, FinEnum (a ⟶ b)] [∀ a b : V, PicName (a ⟶ b)] : Diagram :=
  (FinQuiver.ofQuiver V).figure
example (t : BinaryTree ℕ) : Diagram := (BinTree.ofBinaryTree t).figure
example (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : Diagram := (Forest.ofTree G r).figure
example [PartialOrder α] [DecidableLE α] : Diagram := (FinPoset.of α).figure
example [PartialOrder α] [DecidableLE α] : Elem ℚ := (IndexLattice.ofOrder α).draw
example : Elem ℚ := (IndexLattice.divisors 60).draw
example (Y : YoungDiagram) : Diagram := (YoungShape.ofYoungDiagram Y).figure
example (p : Nat.Partition 7) : Diagram := (YoungShape.ofPartition p).figure
example {Y : YoungDiagram} (T : SemistandardYoungTableau Y) : Diagram := (Tableau.ofSSYT T).figure
example (σ : Equiv.Perm (Fin 5)) : Diagram := (FinPerm.ofPerm σ).figure FinPerm.cycles
example (σ : Equiv.Perm (Fin 5)) : Diagram := (FinPerm.ofPerm σ).figure FinPerm.wiring
example (w : DyckWord) : Diagram := (LatticePath.ofDyckWord w).figure
example (sets : List (Finset (Fin 9))) : Diagram := (SetSystem.ofFinsets sets).vennFigure

end Combinatorics

/-! ### Groups and fields -/

section Groups

variable (G : Type) [Group G] [FinEnum G] [PicName G]

example : Diagram := (FinMagma.of G).tableFigure
example (gens : List (Fin (FinMagma.of G).n)) (places : Array (ℚ × ℚ)) : Diagram :=
  (FinMagma.of G).cayleyFigure gens places
example : Elem ℚ := ((FinMagma.of G).subgroupLattice "G").draw
example : Elem ℚ := (FinMagma.fieldLattice G).draw

/-- The generators of a Cayley graph are numbers of elements. -/
example : Diagram :=
  (FinMagma.of (DihedralGroup 3)).cayleyFigure [⟨1, by decide⟩, ⟨3, by decide⟩]
    (FinMagma.circlePositions 6)

end Groups

/-! ### Automata, matrices and derivations -/

section Logic

variable {α σ : Type} [FinEnum α] [FinEnum σ] [PicName α] [PicName σ]

example (M : DFA α σ) [DecidablePred (· ∈ M.accept)] : Picture ℚ := (Automaton.ofDFA M).picture
example (M : NFA α σ) [∀ s a t, Decidable (t ∈ M.step s a)] [DecidablePred (· ∈ M.start)]
    [DecidablePred (· ∈ M.accept)] : Picture ℚ :=
  (Automaton.ofNFA M).picture
example (M : εNFA α σ) [∀ s a t, Decidable (t ∈ M.step s a)] [DecidablePred (· ∈ M.start)]
    [DecidablePred (· ∈ M.accept)] : Picture ℚ :=
  (Automaton.ofεNFA M).picture
example (t : ParseTree (Fin 2) Bool) : Picture ℚ := t.toSyntaxTree.picture
example (derivation : Derivation Formula) : Picture ℚ := derivation.picture
example (A : Matrix (Fin 3) (Fin 4) ℚ) : Picture ℚ := (Table.ofMatrix A).picture
example (A : Matrix α σ ℤ) : Picture ℚ := (Table.ofIndexed A).picture
example (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) : Picture ℚ := (Table.ofBlocks A).picture
example (A : Matrix (Fin 3) (Fin 3) ℚ) (b : Fin 3 → ℚ) : Picture ℚ :=
  (Elimination.ofSystem A b).picture
example (A : Matrix (Fin 3) (Fin 4) ℚ) : Picture ℚ := (Elimination.ofMatrix A).picture
example (f : Fin 8 → ℤ) : Picture ℚ := (SortingNetwork.batcher 3).picture (List.ofFn f)

end Logic

/-! ### Plane geometry -/

section Plane

variable (T : Affine.Triangle ℚ (ℚ × ℚ)) (s t : Finset (ℚ × ℚ)) (lo hi : ℚ × ℚ)

example : Elem ℚ := T.draw
example : Elem ℚ := T.toTri.incircle.draw
example : Elem ℚ := s.drawHull
example : Elem ℚ := s.drawMinkowski t
example : Elem ℚ := s.drawVoronoi lo hi
example : Elem ℚ := s.drawDelaunay
example : Elem ℚ := s.drawEmptyCircles
example {P : Polynomial ℚ} (coeffs : CoeffList P) (p : ℕ) : Elem ℚ := coeffs.drawNewtonPolygon p
example {P : MvPolynomial (Fin 2) ℚ} (terms : TermList P) : Elem ℚ := terms.drawNewtonPolytope
example {α : Type} [FinEnum α] (K : PreAbstractSimplicialComplex α) [DecidablePred (· ∈ K.faces)]
    (position : α → ℚ × ℚ) : Elem ℚ :=
  K.draw position
example (K : SimplicialComplex) : Elem ℚ := K.draw
noncomputable example (K : SimplicialComplex) (h : K.IsGeometric) :
    Geometry.SimplicialComplex ℝ (ℝ × ℝ) :=
  K.toGeometry h

end Plane

/-! ### The hyperbolic plane and number theory -/

section Hyperbolic

variable (p q o : ℚ × ℚ) (m : Mob ℚ) (ps : List (ℚ × ℚ))

example : Elem ℚ := UHP.segment p q
example : Elem ℚ := UHP.circle o p
example : Elem ℚ := m.segment p q
example : Elem ℚ := m.circle o p
example : Elem ℚ := m.bisector p q
example : Elem ℚ := m.polygon ps
example (g : SL(2, ℤ)) : Mob ℚ := Mob.ofSL g
example (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] : Elem (QSqrt 3) := Modular.drawDomain Γ
example (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] : Elem (QSqrt 3) :=
  Modular.drawDomainDisk Γ
example (g h : SL(2, ℤ)) : Elem (QSqrt 3) := Modular.drawTileImage g h
example (q : ℚ) : Elem ℚ := Modular.drawConvergents q
example (n : ℕ) : Elem ℚ := Modular.drawFarey n

end Hyperbolic

/-! ### Categories and topology -/

section Categories

/-- The morphism `f` can be a term with the variables of this file. -/
example (M : C) [MonObj M] : Elem ℚ := (string_diagram% (MonObj.mul (X := M))).draw
example (objects arrows : Array String) : Diagram := (CommDiagram.square objects arrows).figure
example (r : ℕ) (places : List (ℤ × ℤ)) : Elem ℚ := (SpectralPage.cohomological r places).draw
example (σ : Fin 2 → Equiv.Perm (Fin 3)) : Elem ℚ := (RoseCover.ofPerms σ).draw
example (g : Fin 2 → DihedralGroup 3) : Elem ℚ := (RoseCover.ofGroup g).draw
example (w : FreeGroup (Fin 3)) : Elem ℚ := (BraidWord.ofFreeGroup (n := 4) w).draw
example (r : FreeGroup String) : Elem ℚ := (EdgeWord.ofFreeGroup r).draw
example {Q : Type} (d : LinkDiagram) (ink : Q → Picture.Ink) (f : ℕ → Q) : Elem ℚ :=
  d.drawColoring ink f

end Categories

/-! ### Plots -/

section Plots

variable (n k m rows stages : ℕ)

example : Elem (PolygonField n) := drawRootsOfUnity n
example : Elem ℚ := drawCantor stages
example : Diagram := (pascalMod rows m).figure
example (p : ℚ) : Elem ℚ := drawBinomial n p
example : Plot.Series := chebyshevSeries n
example : Plot.Series := bernsteinSeries n k
example (plot : RationalPlot) : Diagram := plot.figure
example (lattice : PlaneLattice) : Diagram := lattice.figure
example (plot : SeqPlot) : Diagram := plot.figure
example (plot : CellPlot) : Diagram := plot.figure
example (plot : ApproximantPlot) : Plot.Figure := plot.figure

end Plots

/-! ### Calls inside a picture -/

/-- The bars of a distribution, over axes. -/
example (axes : Axes ℚ) : Picture ℚ := (axes.plot [drawBinomial 12 (1 / 3)]).picture

/-- The line of a polynomial, over axes. -/
example : Plot.Figure where
  panels := #[{ series := #[chebyshevSeries 3] }]
