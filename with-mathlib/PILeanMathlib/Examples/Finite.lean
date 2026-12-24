/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.FiniteFigures

/-!
# Finite structures of Mathlib: the theorems

Each figure of `PILeanMathlib.Examples.FiniteFigures` is linked by `figure_links` to a theorem that
says, in Mathlib's terms, which object it draws. Each theorem begins with the figure and the
definitions that it is built from, so that it determines the whole figure.

## Main results

* `tesseractFigure_spec`, `permutohedronFigure_spec`, `paleyFigure_spec`, `turanFigure_spec`: a line
  joins two vertices exactly when they are adjacent in the `SimpleGraph`.
* `divisorLatticeFigure_spec`, `subsetLatticeFigure_spec`: a line joins two elements exactly when the
  upper one covers the lower one.
* `hexagonSubgroupsFigure_spec`: the members are the elements of `Subgroup (DihedralGroup 6)`, with
  the covers, the indices, the normal subgroups and the classes of conjugate subgroups.
* `mckayFigure_spec`: the arrows are those of the `Quiver`.
* `binaryTreeFigure_spec`, `collatzFigure_spec`: the lines are the links of the `BinaryTree` and the
  edges of a graph that is a tree.
-/

open PILean PILean.Diagram PILean.Algebra SimpleGraph

namespace PILeanMathlib.Examples

/-! ### Graphs -/

/-- The tesseract: a line joins two words of four digits exactly when they differ in one digit, and
there are 32 lines, as many as the graph has edges. Vertex `a` has the digits as its name. -/
theorem tesseractFigure_spec :
    tesseractFigure = { (FinGraph.ofGraph tesseract (name := digits)).draw
      (.place fun w : Fin 4 → Fin 2 => project axes (w ·)) with
      title := "The graph of the cube of dimension 4", width := 460 } ∧
    figure_pins% tesseractFigure trusting Mathlib ∧
    (∀ a b : Fin (FinEnum.card (Fin 4 → Fin 2)), ((a : ℕ), (b : ℕ)) ∈ tesseractFigure.edges ↔
      a < b ∧ ∃! i, nth (Fin 4 → Fin 2) a i ≠ nth (Fin 4 → Fin 2) b i) ∧
    tesseractFigure.edges.length = tesseract.edgeFinset.card ∧
    tesseractFigure.edges.length = 32 := by
  refine ⟨rfl, by figure_pins, fun a b => ?_, ?_, ?_⟩
  · exact (FinGraph.ofGraph_mem_edges _ _ _ _ a b).trans
      (and_congr_right fun _ => hypercube_adj _ _)
  · exact FinGraph.length_edges_ofGraph _ _ _ _
  · decide +kernel

figure_links tesseractFigure tesseractFigure_spec trusting Mathlib

/-- The permutohedron: a line joins two permutations exactly when one of them is the other one times
a swap of neighbors, and the dot of a permutation is in color exactly when it is even. There are 36
lines. -/
theorem permutohedronFigure_spec :
    permutohedronFigure = { (FinGraph.ofGraph swapGraph
      (marked := fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).draw
      (.place fun σ : Equiv.Perm (Fin 4) => project corners fun i => (σ⁻¹ i : ℕ)) with
      title := "The permutations of four numbers, joined by the swaps of neighbors",
      width := 480 } ∧
    figure_pins% permutohedronFigure trusting Mathlib ∧
    (∀ a b : Fin (FinEnum.card (Equiv.Perm (Fin 4))),
      ((a : ℕ), (b : ℕ)) ∈ permutohedronFigure.edges ↔ a < b ∧
        ∃ s ∈ ({.swap 0 1, .swap 1 2, .swap 2 3} : Finset (Equiv.Perm (Fin 4))),
          nth _ a * s = nth _ b ∨ nth _ b * s = nth _ a) ∧
    (∀ a : Fin (FinEnum.card (Equiv.Perm (Fin 4))),
      (FinGraph.ofGraph swapGraph
        (marked := fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).marked.getD a false = true
        ↔ Equiv.Perm.sign (nth (Equiv.Perm (Fin 4)) a) = 1) ∧
    permutohedronFigure.edges.length = 36 := by
  refine ⟨rfl, by figure_pins, fun a b => ?_, fun a => ?_, ?_⟩
  · refine (FinGraph.ofGraph_mem_edges _ _ _ _ a b).trans (and_congr_right fun h => ?_)
    rw [mulCayley_adj']
    have hne : nth (Equiv.Perm (Fin 4)) a ≠ nth _ b := (nth _).injective.ne h.ne
    simp [hne, eq_comm]
  · exact FinGraph.ofGraph_marked _ _ _ a
  · decide +kernel

figure_links permutohedronFigure permutohedronFigure_spec trusting Mathlib

/-- The Paley graph: a line joins two integers modulo 13 exactly when their difference is a square.
There are 39 lines. -/
theorem paleyFigure_spec :
    paleyFigure = { (FinGraph.ofGraph paley).figure with
      title := "The Paley graph of 13", width := 400 } ∧
    figure_pins% paleyFigure trusting Mathlib ∧
    (∀ a b : Fin (FinEnum.card (ZMod 13)), ((a : ℕ), (b : ℕ)) ∈ paleyFigure.edges ↔
      a < b ∧ IsSquare (nth (ZMod 13) a - nth (ZMod 13) b)) ∧
    paleyFigure.edges.length = 39 := by
  refine ⟨rfl, by figure_pins, fun a b => ?_, by decide +kernel⟩
  have h : paleyFigure.edges = (FinGraph.ofGraph paley).edgePairs :=
    ((FinGraph.ofGraph paley).builder_faithful (by decide +kernel)).1
  rw [h]
  refine (FinGraph.ofGraph_mem_edgePairs _ _ _ a b).trans (and_congr_right fun hab => ?_)
  have hne : nth (ZMod 13) a ≠ nth _ b := (nth _).injective.ne hab.ne
  have key : ∀ x y : ZMod 13, x ≠ y → (paley.Adj x y ↔ ∃ r, x - y = r * r) := by
    decide +kernel
  exact key _ _ hne

figure_links paleyFigure paleyFigure_spec trusting Mathlib

/-- The Turán graph: a line joins two of the numbers below 9 exactly when they differ modulo 3, and
the multiples of 3 are in color. Of all graphs on nine vertices without a complete graph on four, it
has the most edges (`SimpleGraph.IsTuranMaximal`). -/
theorem turanFigure_spec :
    turanFigure = { (FinGraph.ofGraph turan (marked := fun v : Fin 9 => v.val % 3 = 0)).draw
      (.place fun v : Fin 9 => (Layout.circular 9).pos (3 * (v.val % 3) + v.val / 3)) with
      title := "The Turán graph on nine vertices without a complete graph on four",
      width := 380 } ∧
    figure_pins% turanFigure trusting Mathlib ∧
    (∀ a b : Fin (FinEnum.card (Fin 9)), ((a : ℕ), (b : ℕ)) ∈ turanFigure.edges ↔
      a < b ∧ (a : ℕ) % 3 ≠ b % 3) ∧
    (∀ a : Fin (FinEnum.card (Fin 9)),
      (FinGraph.ofGraph turan (marked := fun v : Fin 9 => v.val % 3 = 0)).marked.getD a false = true
        ↔ (a : ℕ) % 3 = 0) ∧
    turan.IsTuranMaximal 3 := by
  refine ⟨rfl, by figure_pins, fun a b => ?_, fun a => ?_, isTuranMaximal_turanGraph (by simp)⟩
  · refine (FinGraph.ofGraph_mem_edges _ _ _ _ a b).trans (and_congr_right fun _ => ?_)
    change (nth (Fin 9) a : ℕ) % 3 ≠ (nth (Fin 9) b : ℕ) % 3 ↔ _
    rw [val_nth_fin, val_nth_fin]
  · exact (FinGraph.ofGraph_marked _ _ _ a).trans (by rw [val_nth_fin])

figure_links turanFigure turanFigure_spec trusting Mathlib

/-! ### Orders -/

/-- The divisors of 360: a line with the number `p` joins two divisors exactly when `p` is prime and
the upper one is `p` times the lower one. There are 24 divisors, and no fault. -/
theorem divisorLatticeFigure_spec :
    divisorLatticeFigure = {
      title := "The divisors of 360"
      description := "Twenty-four numbers in seven rows, from 1 at the bottom to 360 at the top. \
        A line joins two numbers when the upper one is a prime number times the lower one, and has \
        this prime number, 2, 3 or 5, beside it."
      elems := [divisorLattice.draw (rise := 11 / 10)] } ∧
    figure_pins% divisorLatticeFigure trusting Mathlib ∧
    (∀ (i j : Fin (FinEnum.card (Divisor 360))) (p : ℕ),
      ((i : ℕ), (j : ℕ), p) ∈ divisorLattice.covers ↔
        p.Prime ∧ (nth (Divisor 360) j).1 = (nth (Divisor 360) i).1 * p) ∧
    (∀ i : Fin (FinEnum.card (Divisor 360)),
      divisorLattice.names[(i : ℕ)]? = some (formulaName (picName (nth (Divisor 360) i)))) ∧
    divisorLattice.size = 24 ∧ divisorLattice.problems = [] := by
  refine ⟨rfl, by figure_pins, fun i j p => ?_, fun i => ?_, by decide +kernel, by decide +kernel⟩
  · exact IndexLattice.mem_covers_divisors 360 _ i j p
  · exact IndexLattice.names_ofOrder _ _ _ i

-- the link checks the definitions of the numbering and of the lattice one by one
set_option maxHeartbeats 1000000 in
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

/-- The subgroups of the dihedral group of order 12: the members are all of them, each once, a line
is a cover `⋖` with the index, a member is in color exactly when it is normal, two members are in one
frame exactly when they are conjugate and not normal, and a name lists generators. There are 16
subgroups, 7 of them normal, and no fault. -/
theorem hexagonSubgroupsFigure_spec :
    hexagonSubgroupsFigure = {
      title := "The subgroups of the symmetry group of a hexagon"
      description := "Sixteen subgroups in four rows, named by generators. A line joins a \
        subgroup with a next larger one and has the index beside it. The seven normal subgroups \
        are in color, and a dashed frame holds a class of conjugate subgroups."
      elems := [hexagonSubgroups.draw] } ∧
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
    hexagonSubgroups.size = 16 ∧ hexagonSubgroups.marked.length = 7 ∧
    hexagonSubgroups.problems = [] :=
  ⟨rfl, by figure_pins, FinMagma.presents_subgroupLattice _ _ (.inl rfl),
    FinMagma.mem_marked_subgroupLattice _ _, FinMagma.mem_classes_subgroupLattice _ _,
    FinMagma.names_subgroupLattice _, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- the link checks the definitions of the numbering and of the lattice one by one
set_option maxHeartbeats 1000000 in
figure_links hexagonSubgroupsFigure hexagonSubgroupsFigure_spec trusting Mathlib

/-! ### A quiver -/

/-- The McKay quiver: from each residue to each residue modulo 5 there are as many arrows as in the
quiver, an arrow goes from `a` to `b` exactly when `b = a + 1`, with the name `x`, or `b = a - 1`,
with the name `y`, and the diagram has exactly these arrows. -/
theorem mckayFigure_spec :
    mckayFigure = { (FinQuiver.ofQuiver McKay).figure with
      title := "The McKay quiver of the cyclic group of order 5" } ∧
    figure_pins% mckayFigure trusting Mathlib ∧
    (FinQuiver.ofQuiver McKay).Faithful (FinQuiver.ofQuiver McKay).layout
      (FinQuiver.ofQuiver McKay).figure ∧
    (∀ i j : Fin (FinEnum.card McKay),
      (FinQuiver.ofQuiver McKay).arrows.countP (fun a => a.1 = i.val ∧ a.2.1 = j.val) =
        Nat.card (nth McKay i ⟶ nth McKay j)) ∧
    ∀ (i j : Fin (FinEnum.card McKay)) (s : String),
      ((i : ℕ), (j : ℕ), s) ∈ (FinQuiver.ofQuiver McKay).arrows ↔
        (nth McKay j = nth McKay i + 1 ∧ s = "x") ∨ (nth McKay j = nth McKay i - 1 ∧ s = "y") := by
  refine ⟨rfl, by figure_pins, FinQuiver.builder_faithful _ (by decide +kernel),
    FinQuiver.ofQuiver_count _ _ _, fun i j s => ?_⟩
  refine (FinQuiver.ofQuiver_mem_arrows _ _ _ i j s).trans ?_
  constructor
  · rintro ⟨⟨_ | _, h⟩, rfl⟩
    · exact .inr ⟨by simpa [sub_eq_add_neg] using h, rfl⟩
    · exact .inl ⟨by simpa using h, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨⟨true, by simpa using h⟩, rfl⟩
    · exact ⟨⟨false, by simpa [sub_eq_add_neg] using h⟩, rfl⟩

figure_links mckayFigure mckayFigure_spec trusting Mathlib

/-! ### Trees -/

/-- The binary tree: the data at vertex 0 is the tree, with its numbers, its left and its right
children, and the lines of the picture are exactly those from a node to its children. -/
theorem binaryTreeFigure_spec :
    binaryTreeFigure = { (BinTree.ofBinaryTree numberTree).figure with
      title := "A binary tree of numbers", width := 420 } ∧
    figure_pins% binaryTreeFigure trusting Mathlib ∧
    (BinTree.ofBinaryTree numberTree).At picName numberTree (some 0) ∧
    ∀ p c : ℕ, (p, c) ∈ binaryTreeFigure.edges ↔
      (BinTree.ofBinaryTree numberTree).left p = some c ∨
        (BinTree.ofBinaryTree numberTree).right p = some c := by
  refine ⟨rfl, by figure_pins, BinTree.ofBinaryTree_at numberTree picName, fun p c => ?_⟩
  have h : binaryTreeFigure.edges = (BinTree.ofBinaryTree numberTree).toForest.toFinGraph.edgePairs :=
    ((BinTree.ofBinaryTree numberTree).builder_faithful (by decide +kernel)).1
  rw [h, ← ((BinTree.ofBinaryTree numberTree).toForest.draw_faithful (.circular 9)).1]
  exact BinTree.ofBinaryTree_mem_edges numberTree picName _ p c

figure_links binaryTreeFigure binaryTreeFigure_spec trusting Mathlib

/-- The number 1. -/
abbrev one : early := ⟨1, by decide +kernel⟩

/-- The graph of the steps is a tree. -/
theorem collatzGraph_isTree : collatzGraph.IsTree := by
  have hstep : ∀ a : early, a.1 ≠ 1 → collatz a ∈ early := by decide +kernel
  have hiter : ∀ a : early, ∃ k ∈ List.range 9, collatz^[k] a = 1 := by decide +kernel
  have hreach : ∀ (k : ℕ) (a : early), collatz^[k] a = 1 → collatzGraph.Reachable a one := by
    intro k
    induction k with
    | zero =>
      intro a h
      obtain rfl : a = one := Subtype.ext h
      exact .rfl
    | succ k ih =>
      intro a h
      by_cases h1 : a.1 = 1
      · obtain rfl : a = one := Subtype.ext h1
        exact .rfl
      · have hadj : collatzGraph.Adj a ⟨collatz a, hstep a h1⟩ := by
          refine (fromRel_adj _ _ _).2 ⟨fun e => ?_, .inl ⟨h1, rfl⟩⟩
          have : ∀ a : early, collatz a ≠ a := by decide +kernel
          exact this a (congrArg Subtype.val e).symm
        exact hadj.reachable.trans (ih _ h)
  rw [isTree_iff_connected_and_card]
  have : Nonempty early := ⟨one⟩
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · obtain ⟨k, -, h⟩ := hiter a
    obtain ⟨l, -, h'⟩ := hiter b
    exact (hreach k a h).trans (hreach l b h').symm
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    decide +kernel

/-- The tree of Collatz: a line goes down from `u` to `v` exactly when a step takes one of the two
numbers to the other, but for the step from 1 to 4, and `v` is one step farther from 1. The graph of
the steps is a tree, and each edge of it is drawn. -/
theorem collatzFigure_spec :
    collatzFigure = { (Forest.ofTree collatzGraph ⟨1, by decide +kernel⟩).figure with
      title := "The numbers that come to 1 in at most eight steps of Collatz", width := 460 } ∧
    figure_pins% collatzFigure trusting Mathlib ∧
    collatzGraph.IsTree ∧
    (∀ u v : Fin (FinEnum.card early), ((u : ℕ), (v : ℕ)) ∈ collatzFigure.edges ↔
      collatzGraph.Adj (nth early u) (nth early v) ∧
        collatzGraph.dist one (nth early u) + 1 = collatzGraph.dist one (nth early v)) ∧
    ∀ u v : Fin (FinEnum.card early), collatzGraph.Adj (nth early u) (nth early v) ↔
      ((u : ℕ), (v : ℕ)) ∈ collatzFigure.edges ∨ ((v : ℕ), (u : ℕ)) ∈ collatzFigure.edges := by
  have h : collatzFigure.edges = (Forest.ofTree collatzGraph one).toFinGraph.edgePairs :=
    ((Forest.ofTree collatzGraph one).builder_faithful (by decide +kernel)).1
  rw [← ((Forest.ofTree collatzGraph one).draw_faithful (.circular 9)).1] at h
  refine ⟨rfl, by figure_pins, collatzGraph_isTree, fun u v => ?_, fun u v => ?_⟩
  · rw [h]
    exact Forest.ofTree_mem_edges one picName collatzGraph_isTree _ u v
  · rw [h]
    exact Forest.ofTree_adj_iff one picName collatzGraph_isTree _ u v

figure_links collatzFigure collatzFigure_spec trusting Mathlib

end PILeanMathlib.Examples
