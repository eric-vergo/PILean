/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.FiniteFigures

/-!
# Graphs, a quiver and trees of Mathlib: the theorems

Each figure of `PILeanMathlib.Examples.FiniteFigures` is linked by `figure_links` to a theorem that
says, in Mathlib's terms, which object it draws. Each theorem begins with the figure and the
definitions that it is built from, so that it determines the whole figure.

## Main results

* `tesseractFigure_spec`, `permutohedronFigure_spec`, `paleyFigure_spec`, `turanFigure_spec`,
  `prismFigure_spec`: a line joins two vertices exactly when they are adjacent in the `SimpleGraph`.
* `mckayFigure_spec`: the arrows are those of the `Quiver`.
* `binaryTreeFigure_spec`, `collatzFigure_spec`: the lines are the links of the `BinaryTree` and the
  edges of a graph that is a tree.
-/

open PILean PILean.Diagram SimpleGraph

namespace PILeanMathlib.Examples

/-! ### Graphs -/

/-- The tesseract: a line joins two words of four digits exactly when they differ in one digit, and
there are 32 lines, as many as the graph has edges. Vertex `a` has the
digits as its name, and is at the sum of the axes of its digits 1. -/
theorem tesseractFigure_spec :
    tesseractFigure = { (FinGraph.ofGraph tesseract (name := digits)).draw
      (.place fun w : Fin 4 → Fin 2 => project axes (w ·)) with
      title := "The graph of the cube of dimension 4", width := 460 } ∧
    figure_pins% tesseractFigure trusting Mathlib ∧
    (∀ a b : Fin (FinEnum.card (Fin 4 → Fin 2)), ((a : ℕ), (b : ℕ)) ∈ tesseractFigure.edges ↔
      a < b ∧ ∃! i, nth (Fin 4 → Fin 2) a i ≠ nth (Fin 4 → Fin 2) b i) ∧
    tesseractFigure.edges.length = tesseract.edgeFinset.card ∧
    tesseractFigure.edges.length = 32 ∧
    (∀ w, digits w = s!"{w 0}{w 1}{w 2}{w 3}") ∧
    axes = ![(1, 0), (71 / 100, 71 / 100), (0, 1), (-71 / 100, 71 / 100)] ∧
    ∀ v c, project v c = (∑ i, c i * (v i).1, ∑ i, c i * (v i).2) := by
  refine ⟨rfl, by figure_pins, fun a b => ?_, ?_, ?_, by decide +kernel, rfl, fun _ _ => rfl⟩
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
    permutohedronFigure.edges.length = 36 ∧
    corners = ![(71 / 100, 46 / 100), (-71 / 100, 46 / 100), (0, -74 / 100), (0, -18 / 100)] := by
  refine ⟨rfl, by figure_pins, fun a b => ?_, fun a => ?_, ?_, rfl⟩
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
  refine (FinGraph.ofGraph_mem_edges_figure _ _ _ (by decide +kernel) a b).trans
    (and_congr_right fun hab => ?_)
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

/-- The prism: a line joins two pairs exactly when their second entries are equal and their first
ones are next to each other modulo 5, or the first entries are equal and the second ones are not.
There are 15 lines. The dot of a pair is in color exactly when its second entry is 1. -/
theorem prismFigure_spec :
    prismFigure = { (FinGraph.ofGraph prism (marked := (·.2 = 1))
        (name := fun v => s!"{v.1}{v.2}")).draw
        (.place fun v : Fin 5 × Fin 2 =>
          let p := (Layout.circular 5).pos v.1
          if v.2 = 0 then p else (p.1 * (1 / 2), p.2 * (1 / 2))) with
      title := "The product of a cycle on five vertices and an edge", width := 340 } ∧
    figure_pins% prismFigure trusting Mathlib ∧
    (∀ a b : Fin (FinEnum.card (Fin 5 × Fin 2)), ((a : ℕ), (b : ℕ)) ∈ prismFigure.edges ↔
      a < b ∧ prism.Adj (nth _ a) (nth _ b)) ∧
    (∀ v w : Fin 5 × Fin 2, prism.Adj v w ↔
      ((v.1 = w.1 + 1 ∨ w.1 = v.1 + 1) ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ v.2 ≠ w.2)) ∧
    (∀ a : Fin (FinEnum.card (Fin 5 × Fin 2)),
      (FinGraph.ofGraph prism (marked := (·.2 = 1))
        (name := fun v => s!"{v.1}{v.2}")).marked.getD a false = true ↔
        (nth (Fin 5 × Fin 2) a).2 = 1) ∧
    prismFigure.edges.length = 15 :=
  ⟨rfl, by figure_pins, FinGraph.ofGraph_mem_edges _ _ _ _, by decide +kernel,
    FinGraph.ofGraph_marked _ _ _, by decide +kernel⟩

figure_links prismFigure prismFigure_spec trusting Mathlib

/-! ### A quiver -/

/-- The `Quiver` on `ZMod 5` that `McKay` defines: from each residue to each residue there are as
many arrows as in the quiver, an arrow goes from `a` to `b` exactly when `b = a + 1`, with the name
`x`, or `b = a + 2`, with the name `y`, and the diagram has exactly these arrows. The theorem does
not say that this is the McKay quiver of a representation. -/
theorem mckayFigure_spec :
    mckayFigure = { (FinQuiver.ofQuiver McKay).figure with
      title := "The McKay quiver of the cyclic group of order 5 for the weights 1 and 2" } ∧
    figure_pins% mckayFigure trusting Mathlib ∧
    (FinQuiver.ofQuiver McKay).Faithful (FinQuiver.ofQuiver McKay).layout
      (FinQuiver.ofQuiver McKay).figure ∧
    (∀ i j : Fin (FinEnum.card McKay),
      (FinQuiver.ofQuiver McKay).arrows.countP (fun a => a.1 = i.val ∧ a.2.1 = j.val) =
        Nat.card (nth McKay i ⟶ nth McKay j)) ∧
    ∀ (i j : Fin (FinEnum.card McKay)) (s : String),
      ((i : ℕ), (j : ℕ), s) ∈ (FinQuiver.ofQuiver McKay).arrows ↔
        (nth McKay j = nth McKay i + 1 ∧ s = "x") ∨ (nth McKay j = nth McKay i + 2 ∧ s = "y") := by
  refine ⟨rfl, by figure_pins, FinQuiver.builder_faithful _ (by decide +kernel),
    FinQuiver.ofQuiver_count _ _ _, fun i j s => ?_⟩
  refine (FinQuiver.ofQuiver_mem_arrows _ _ _ i j s).trans ?_
  constructor
  · rintro ⟨⟨_ | _, h⟩, rfl⟩
    · exact .inr ⟨by simpa using h, rfl⟩
    · exact .inl ⟨by simpa using h, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨⟨true, by simpa using h⟩, rfl⟩
    · exact ⟨⟨false, by simpa using h⟩, rfl⟩

figure_links mckayFigure mckayFigure_spec trusting Mathlib

/-! ### Trees -/

/-- The binary tree: the data at vertex 0 is the tree, with its numbers, its left and its right
children, and the lines of the picture are exactly those from a node to its children. Each left
child is to the left of its parent, and each right child to the right. -/
theorem binaryTreeFigure_spec :
    binaryTreeFigure = { (BinTree.ofBinaryTree numberTree).figure with
      title := "A binary tree of numbers", width := 420 } ∧
    figure_pins% binaryTreeFigure trusting Mathlib ∧
    numberTree = .node 8
      (.node 3 (.node 1 .nil .nil) (.node 6 (.node 4 .nil .nil) (.node 7 .nil .nil)))
      (.node 10 .nil (.node 14 (.node 13 .nil .nil) .nil)) ∧
    (BinTree.ofBinaryTree numberTree).At picName numberTree (some 0) ∧
    (∀ p c : ℕ, (p, c) ∈ binaryTreeFigure.edges ↔
      (BinTree.ofBinaryTree numberTree).left p = some c ∨
        (BinTree.ofBinaryTree numberTree).right p = some c) ∧
    (∀ p < 9, ∀ c < 9, (BinTree.ofBinaryTree numberTree).left p = some c →
      ((BinTree.ofBinaryTree numberTree).layout.pos c).1 <
        ((BinTree.ofBinaryTree numberTree).layout.pos p).1) ∧
    (BinTree.ofBinaryTree numberTree).n = 9 ∧
    ∀ p < 9, ∀ c < 9, (BinTree.ofBinaryTree numberTree).right p = some c →
      ((BinTree.ofBinaryTree numberTree).layout.pos p).1 <
        ((BinTree.ofBinaryTree numberTree).layout.pos c).1 :=
  ⟨rfl, by figure_pins, rfl, BinTree.ofBinaryTree_at numberTree picName,
    BinTree.ofBinaryTree_mem_edges_figure numberTree picName (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

figure_links binaryTreeFigure binaryTreeFigure_spec trusting Mathlib

/-- The number 1. -/
abbrev one : early := ⟨1, by decide +kernel⟩

/-- A step at most halves a number. -/
theorem le_two_mul_collatz (n : ℕ) : n ≤ 2 * collatz n := by
  unfold collatz
  split_ifs <;> omega

/-- The numbers of the picture are exactly those that come to 1 in at most eight steps. -/
theorem mem_early (n : ℕ) : n ∈ early ↔ 0 < n ∧ ∃ k ≤ 8, collatz^[k] n = 1 := by
  have h : ∀ (k n : ℕ), n ≤ 2 ^ k * collatz^[k] n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n
      calc n ≤ 2 * collatz n := le_two_mul_collatz n
        _ ≤ 2 * (2 ^ k * collatz^[k] (collatz n)) := by gcongr; exact ih _
        _ = 2 ^ (k + 1) * collatz^[k + 1] n := by rw [Function.iterate_succ_apply]; ring
  simp only [early, Finset.mem_filter, Finset.mem_Icc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, k, hk, hn⟩
    exact ⟨h1, k, by omega, hn⟩
  · rintro ⟨h1, k, hk, hn⟩
    refine ⟨⟨h1, ?_⟩, k, by omega, hn⟩
    calc n ≤ 2 ^ k * collatz^[k] n := h k n
      _ = 2 ^ k := by rw [hn, mul_one]
      _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hk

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

/-- The tree of Collatz: a line goes to the right from `u` to `v` exactly when a step takes one of
the two numbers to the other, but for the step from 1 to 4, and `v` is one step farther from 1.
The graph of the steps is a tree, and each edge of it is drawn. The numbers are all those that come
to 1 in at most eight steps, where a step halves an even number `n` and takes an odd one to
`3 * n + 1`. -/
theorem collatzFigure_spec :
    collatzFigure = { collatzTree.draw
        { pos i := (-(collatzTree.layout.pos i).2, (collatzTree.layout.pos i).1) } with
      title := "The numbers that come to 1 in at most eight steps of Collatz", width := 560 } ∧
    figure_pins% collatzFigure trusting Mathlib ∧
    collatzGraph.IsTree ∧
    (∀ n, n ∈ early ↔ 0 < n ∧ ∃ k ≤ 8, collatz^[k] n = 1) ∧
    (∀ n, collatz n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
    (∀ u v : Fin (FinEnum.card early), ((u : ℕ), (v : ℕ)) ∈ collatzFigure.edges ↔
      collatzGraph.Adj (nth early u) (nth early v) ∧
        collatzGraph.dist one (nth early u) + 1 = collatzGraph.dist one (nth early v)) ∧
    ∀ u v : Fin (FinEnum.card early), collatzGraph.Adj (nth early u) (nth early v) ↔
      ((u : ℕ), (v : ℕ)) ∈ collatzFigure.edges ∨ ((v : ℕ), (u : ℕ)) ∈ collatzFigure.edges := by
  refine ⟨rfl, by figure_pins, collatzGraph_isTree, mem_early, fun _ => rfl,
    fun u v => ?_, fun u v => ?_⟩
  · exact Forest.ofTree_mem_edges collatzGraph one picName collatzGraph_isTree _ u v
  · exact Forest.ofTree_adj_iff collatzGraph one picName collatzGraph_isTree _ u v

figure_links collatzFigure collatzFigure_spec trusting Mathlib

end PILeanMathlib.Examples
