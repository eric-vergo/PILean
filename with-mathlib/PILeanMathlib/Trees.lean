/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Tree.Basic
import PILean.Diagram.Tree
import PILeanMathlib.Enumeration

/-!
# Trees

Mathlib has trees of two kinds, and both are drawn by one call.

* `BinTree.ofBinaryTree t` draws `t : BinaryTree α`: each node by its value, with the left child to
  the left and the right child to the right. The theorems below are about the values, the left and
  the right children in the data, and the lines; for one tree, a computation shows the places.
* `Forest.ofTree G r` draws a graph `G : SimpleGraph V` that is a tree (`SimpleGraph.IsTree`), hung
  from the vertex `r`.

```
/-- A search tree. -/
def search : BinaryTree ℕ := .node 5 (.node 3 .nil (.node 4 .nil .nil)) (.node 8 .nil .nil)

/-- Its picture. -/
def searchFigure : Diagram := (BinTree.ofBinaryTree search).figure
```

## Main definitions

* `BinTree.ofBinaryTree`, `Forest.ofTree`: the picture data.
* `BinTree.At B name t v`: the data at the vertex `v` of the picture is the tree `t`.

## Main results

* `BinTree.ofBinaryTree_at`: the data at the first vertex is the tree, with its values, its left and
  its right children.
* `BinTree.ofBinaryTree_mem_edges_figure`: the lines of the picture
  `(BinTree.ofBinaryTree t).figure` are exactly those from a node to its children.
  `BinTree.ofBinaryTree_mem_edges` says this for each layout.
* `Forest.ofTree_adj_iff`: when `G` is a tree, two vertices are adjacent exactly when a line joins
  them.
* `Forest.ofTree_mem_edges`: when `G` is a tree, a line goes down from `u` to `v` exactly when they
  are adjacent and `v` is one step farther from the root.
* `Forest.ofTree_isForest`: the picture has no vertex in a cycle.
-/

namespace PILean.Diagram

/-! ### Binary trees -/

namespace BinTree

variable {α : Type*}

/-- The nodes of a tree in the order node, left part, right part: each with its value and the
numbers of its children, when the first node has the number `k`. -/
def records : BinaryTree α → ℕ → List (α × Option ℕ × Option ℕ)
  | .nil, _ => []
  | .node a l r, k =>
    (a, if l.numNodes = 0 then none else some (k + 1),
      if r.numNodes = 0 then none else some (k + 1 + l.numNodes)) ::
      (records l (k + 1) ++ records r (k + 1 + l.numNodes))

@[simp] theorem length_records (t : BinaryTree α) (k : ℕ) : (records t k).length = t.numNodes := by
  induction t generalizing k with
  | nil => rfl
  | node a l r hl hr => simp [records, hl, hr, BinaryTree.numNodes]

/-- The picture data of a binary tree: its nodes, each with its name (`picName` of its value) and
its left and right child. -/
def ofBinaryTree [PicName α] (t : BinaryTree α) (name : α → String := picName) : BinTree :=
  let rs := (records t 0).toArray
  ⟨rs.size, fun v => rs[v]?.bind (·.2.1), fun v => rs[v]?.bind (·.2.2), rs.map (name ·.1)⟩

/-- The data at the vertex `v` is the tree `t`: for the empty tree there is no vertex, and for a
node there is a vertex with the name of its value, whose left and right child are those of the
node. -/
def At (B : BinTree) (name : α → String) : BinaryTree α → Option ℕ → Prop
  | .nil, v => v = none
  | .node a l r, v => ∃ i, v = some i ∧ i < B.n ∧ B.names[i]? = some (name a) ∧
      At B name l (B.left i) ∧ At B name r (B.right i)

theorem at_of_records (B : BinTree) (name : α → String) (t : BinaryTree α) (k : ℕ)
    (h : ∀ j (hj : j < (records t k).length), k + j < B.n ∧
      B.names[k + j]? = some (name (records t k)[j].1) ∧
      B.left (k + j) = (records t k)[j].2.1 ∧ B.right (k + j) = (records t k)[j].2.2) :
    At B name t (if t.numNodes = 0 then none else some k) := by
  induction t generalizing k with
  | nil => rfl
  | node a l r hl hr =>
    have h0 := h 0 (by simp [records])
    simp only [records, Nat.add_zero, List.getElem_cons_zero] at h0
    refine ⟨k, by simp [BinaryTree.numNodes], h0.1, h0.2.1, ?_, ?_⟩
    · rw [h0.2.2.1]
      refine hl (k + 1) fun j hj => ?_
      have := h (j + 1) (by simp [records] at hj ⊢; omega)
      simp only [records, List.getElem_cons_succ, List.getElem_append_left hj] at this
      rwa [show k + (j + 1) = k + 1 + j by omega] at this
    · rw [h0.2.2.2]
      refine hr (k + 1 + l.numNodes) fun j hj => ?_
      have := h (l.numNodes + j + 1) (by simp [records] at hj ⊢; omega)
      simp only [records, List.getElem_cons_succ] at this
      rw [List.getElem_append_right (by simp)] at this
      simp only [length_records, Nat.add_sub_cancel_left] at this
      rwa [show k + (l.numNodes + j + 1) = k + 1 + l.numNodes + j by omega] at this

variable [PicName α] (t : BinaryTree α) (name : α → String)

/-- **The data is the tree**: from the vertex 0 on, names, left children and right children are
those of `t`. -/
theorem ofBinaryTree_at :
    (ofBinaryTree t name).At name t (if t.numNodes = 0 then none else some 0) := by
  refine at_of_records _ name t 0 fun j hj => ?_
  simp only [Nat.zero_add]
  have hj' : j < t.numNodes := by simpa using hj
  simp [ofBinaryTree, hj']

/-- The picture has one vertex for each node. -/
@[simp] theorem ofBinaryTree_n : (ofBinaryTree t name).n = t.numNodes := by
  simp [ofBinaryTree]

/-- The numbers of the children of a node. -/
def childNumbers (r : α × Option ℕ × Option ℕ) : List ℕ := r.2.1.toList ++ r.2.2.toList

omit [PicName α] in
/-- No node is a child twice, and the numbers of the children are those after the first node. -/
theorem childNumbers_records (t : BinaryTree α) (k : ℕ) :
    ((records t k).flatMap childNumbers).Nodup ∧
      ∀ c ∈ (records t k).flatMap childNumbers, k < c ∧ c < k + t.numNodes := by
  induction t generalizing k with
  | nil => simp [records]
  | node a l r hl hr =>
    obtain ⟨hl1, hl2⟩ := hl (k + 1)
    obtain ⟨hr1, hr2⟩ := hr (k + 1 + l.numNodes)
    rw [records, List.flatMap_cons, List.flatMap_append]
    have h0 : ∀ c ∈ childNumbers (a, if l.numNodes = 0 then none else some (k + 1),
        if r.numNodes = 0 then none else some (k + 1 + l.numNodes)),
        (l.numNodes ≠ 0 ∧ c = k + 1) ∨ (r.numNodes ≠ 0 ∧ c = k + 1 + l.numNodes) := by
      intro c hc
      simp only [childNumbers, List.mem_append, Option.mem_toList] at hc
      split_ifs at hc <;> simp_all
      omega
    constructor
    · refine List.nodup_append.2 ⟨?_, List.nodup_append.2 ⟨hl1, hr1, ?_⟩, ?_⟩
      · simp only [childNumbers]
        split_ifs <;> simp_all
      · rintro c hc _ hc' rfl
        have := hl2 c hc
        have := hr2 c hc'
        omega
      · rintro c hc _ hc' rfl
        have := h0 c hc
        rcases List.mem_append.1 hc' with h | h
        · have := hl2 c h
          omega
        · have := hr2 c h
          omega
    · intro c hc
      rw [BinaryTree.numNodes]
      rcases List.mem_append.1 hc with h | h
      · have := h0 c h
        omega
      · rcases List.mem_append.1 h with h | h
        · have := hl2 c h
          omega
        · have := hr2 c h
          omega

/-- **The lines of the picture are the links of the tree**: at each layout, a line goes down from
the vertex `p` to the vertex `c` exactly when `c` is the left or the right child of `p`. -/
theorem ofBinaryTree_mem_edges (L : Layout) (p c : ℕ) :
    (p, c) ∈ ((ofBinaryTree t name).toForest.draw L).edges ↔
      (ofBinaryTree t name).left p = some c ∨ (ofBinaryTree t name).right p = some c := by
  obtain ⟨hn, hb⟩ := childNumbers_records t 0
  set B := ofBinaryTree t name with hB
  have hBn : B.n = t.numNodes := ofBinaryTree_n t name
  have hkid : ∀ v x, (B.left v = some x ∨ B.right v = some x) ↔
      ∃ h : v < (records t 0).length, x ∈ childNumbers (records t 0)[v] := by
    intro v x
    simp only [hB, ofBinaryTree, childNumbers, List.mem_append, Option.mem_toList]
    by_cases h : v < (records t 0).length
    · simp [length_records t 0 ▸ h]
    · simp [length_records t 0 ▸ h]
  have hlt : ∀ v x, (B.left v = some x ∨ B.right v = some x) → v < B.n ∧ x < B.n := by
    intro v x h
    obtain ⟨hv, hx⟩ := (hkid v x).1 h
    have := hb x (List.mem_flatMap.2 ⟨_, List.getElem_mem hv, hx⟩)
    rw [length_records] at hv
    omega
  have hplaces : ∀ v x, (B.places v).contains (some x) = true ↔
      B.left v = some x ∨ B.right v = some x := by
    intro v x
    rw [List.contains_iff_mem, places]
    constructor
    · intro h
      split_ifs at h
      · simp at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact .inl (Option.filter_eq_some_iff.1 h.symm).1
        · exact .inr (Option.filter_eq_some_iff.1 h.symm).1
    · intro h
      have hx := (hlt v x h).2
      rcases h with h | h <;> simp [h, Option.filter_some, hx]
  rw [Forest.mem_edges]
  change p < B.n ∧ c < B.n ∧ (B.parent c).filter (· < B.n) = some p ↔ _
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨-, -, h, -⟩
    exact (hplaces p c).1 (List.find?_some (p := fun v => (B.places v).contains (some c)) h)
  · intro h
    obtain ⟨hp, hc⟩ := hlt p c h
    refine ⟨hp, hc, ?_, by simpa using hp⟩
    cases hf : B.parent c with
    | none =>
      rw [parent, List.find?_eq_none] at hf
      exact absurd ((hplaces p c).2 h) (hf p (List.mem_range.2 hp))
    | some q =>
      have hq := (hplaces q c).1 (List.find?_some (p := fun v => (B.places v).contains (some c)) hf)
      obtain ⟨hp', hpc⟩ := (hkid p c).1 h
      obtain ⟨hq', hqc⟩ := (hkid q c).1 hq
      by_contra hne
      have hne : q ≠ p := fun e => hne (congrArg some e)
      have hd := (List.nodup_flatMap.1 hn).2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact List.pairwise_iff_getElem.1 hd q p hq' hp' hlt hqc hpc
      · exact List.pairwise_iff_getElem.1 hd p q hp' hq' hlt hpc hqc

/-- **The lines of the picture `(BinTree.ofBinaryTree t).figure` are the links of the tree**, for at
most `Forest.maxVertices` nodes. -/
theorem ofBinaryTree_mem_edges_figure (h : t.numNodes ≤ Forest.maxVertices) (p c : ℕ) :
    (p, c) ∈ (ofBinaryTree t name).figure.edges ↔
      (ofBinaryTree t name).left p = some c ∨ (ofBinaryTree t name).right p = some c := by
  rw [((ofBinaryTree t name).builder_faithful (by simpa using h)).1,
    ← ((ofBinaryTree t name).toForest.draw_faithful (.circular 0)).1]
  exact ofBinaryTree_mem_edges t name _ p c

end BinTree

/-! ### Graphs that are trees -/

namespace Forest

variable {V : Type*} [FinEnum V] [PicName V]

/-- The vertices at a distance of at most `k` from `r`, by their numbers. The result is a table, so
that each round is computed once. -/
def ball (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ℕ → Vector Bool (FinEnum.card V)
  | 0 => .ofFn fun v => decide (nth V v = r)
  | k + 1 =>
    let b := ball G r k
    .ofFn fun v => b[v] ||
      (List.finRange (FinEnum.card V)).any fun u => b[u] && decide (G.Adj (nth V u) (nth V v))

/-- The number of steps from `r` to vertex `v`. -/
def depth (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Vector ℕ (FinEnum.card V) :=
  let balls : Vector (Vector Bool (FinEnum.card V)) (FinEnum.card V) := .ofFn fun k => ball G r k
  .ofFn fun v => (List.finRange (FinEnum.card V)).findIdx fun k => balls[k][v]

/-- The picture data of a graph that is a tree, hung from the vertex `r`: the parent of a vertex is
its neighbor that is one step nearer to `r`. -/
def ofTree (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (name : V → String := picName) :
    Forest :=
  let d := depth G r
  let v := Vector.ofFn (nth V)
  let parents := Vector.ofFn fun i => (List.finRange (FinEnum.card V)).find? fun u =>
    d[u] + 1 = d[i] && decide (G.Adj v[u] v[i])
  { n := FinEnum.card V
    parent := fun i => if h : i < FinEnum.card V then parents[i].map Fin.val else none
    names := Array.ofFn fun i : Fin (FinEnum.card V) => name v[i] }

variable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (name : V → String)

omit [PicName V] in
theorem ball_eq_true (k : ℕ) (v : Fin (FinEnum.card V)) :
    (ball G r k)[v] = true ↔ ∃ p : G.Walk r (nth V v), p.length ≤ k := by
  induction k generalizing v with
  | zero =>
    rw [ball, Fin.getElem_fin, Vector.getElem_ofFn, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨.copy .nil rfl h.symm, by simp⟩
    · rintro ⟨p, hp⟩
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)).symm
  | succ k ih =>
    rw [ball, Fin.getElem_fin, Vector.getElem_ofFn, Bool.or_eq_true, ih, List.any_eq_true]
    constructor
    · rintro (⟨p, hp⟩ | ⟨u, -, h⟩)
      · exact ⟨p, by omega⟩
      · rw [Bool.and_eq_true, ih, decide_eq_true_eq] at h
        obtain ⟨⟨p, hp⟩, hadj⟩ := h
        exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨p, hp⟩
      by_cases h0 : p.length ≤ k
      · exact .inl ⟨p, h0⟩
      · right
        have hnil : ¬ p.Nil := by
          rw [← SimpleGraph.Walk.length_eq_zero_iff]
          omega
        refine ⟨(nth V).symm p.penultimate, List.mem_finRange _, ?_⟩
        rw [Bool.and_eq_true, ih, decide_eq_true_eq, Equiv.apply_symm_apply]
        refine ⟨⟨p.dropLast, ?_⟩, p.adj_penultimate hnil⟩
        have := congrArg SimpleGraph.Walk.length (p.concat_dropLast (p.adj_penultimate hnil))
        rw [SimpleGraph.Walk.length_concat] at this
        omega

omit [PicName V] in
theorem card_eq : Nat.card V = FinEnum.card V :=
  (Nat.card_congr (nth V)).symm.trans (Nat.card_fin _)

variable {G}

omit [PicName V] in
/-- The number of steps is Mathlib's distance. -/
theorem depth_eq (hG : G.Connected) (v : Fin (FinEnum.card V)) :
    (depth G r)[v] = G.dist r (nth V v) := by
  classical
  have hlt : G.dist r (nth V v) < FinEnum.card V := by
    obtain ⟨p, hp, hl⟩ := hG.exists_path_of_dist r (nth V v)
    have : Finite V := .of_equiv _ (nth V)
    exact hl ▸ hp.length_lt_natCard.trans_eq card_eq
  have hball : ∀ k, (ball G r k)[v] = true ↔ G.dist r (nth V v) ≤ k := by
    intro k
    rw [ball_eq_true]
    refine ⟨fun ⟨p, hp⟩ => (SimpleGraph.dist_le p).trans hp, fun h => ?_⟩
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r (nth V v)
    exact ⟨p, hp ▸ h⟩
  simp only [depth, Fin.getElem_fin, Vector.getElem_ofFn]
  refine (List.findIdx_eq (by simpa using hlt)).2 ⟨?_, fun j hj => ?_⟩
  · simpa using (hball _).2 le_rfl
  · simpa using mt (hball j).1 (by omega)

/-- The parent of vertex `v` is vertex `u` exactly when they are adjacent and `v` is one step
farther from the root. -/
theorem ofTree_parentOf (hG : G.IsTree) (u v : Fin (FinEnum.card V)) :
    (ofTree G r name).parentOf v = some (u : ℕ) ↔
      G.Adj (nth V u) (nth V v) ∧ G.dist r (nth V u) + 1 = G.dist r (nth V v) := by
  have hd := depth_eq r hG.connected
  have huniq : ∀ u u' : Fin (FinEnum.card V),
      G.Adj (nth V u) (nth V v) → G.dist r (nth V u) + 1 = G.dist r (nth V v) →
      G.Adj (nth V u') (nth V v) → G.dist r (nth V u') + 1 = G.dist r (nth V v) → u = u' := by
    intro u u' h1 h2 h1' h2'
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist r (nth V u)
    obtain ⟨p', hp'⟩ := hG.connected.exists_walk_length_eq_dist r (nth V u')
    have hc := (p.concat h1).isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_concat, hp, h2])
    have hc' := (p'.concat h1').isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_concat, hp', h2'])
    have := congrArg (fun q : G.Path r (nth V v) => q.1.penultimate)
      ((hG.isAcyclic.subsingleton_path _ _).elim ⟨_, hc⟩ ⟨_, hc'⟩)
    simp only [SimpleGraph.Walk.penultimate_concat] at this
    exact (nth V).injective this
  have key : (ofTree G r name).parentOf v = ((List.finRange (FinEnum.card V)).find? fun u =>
      (depth G r)[u] + 1 = (depth G r)[v] && decide (G.Adj (nth V u) (nth V v))).map Fin.val := by
    simp only [ofTree, parentOf, Vector.getElem_ofFn, Fin.getElem_fin, Fin.is_lt, dite_true,
      Fin.eta]
    cases (List.finRange (FinEnum.card V)).find? _ with
    | none => rfl
    | some w => simp
  rw [key]
  constructor
  · intro h
    obtain ⟨w, hw, hwu⟩ := Option.map_eq_some_iff.1 h
    obtain rfl := Fin.ext hwu
    have := List.find?_some hw
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hd, hd] at this
    exact ⟨this.2, this.1⟩
  · rintro ⟨h1, h2⟩
    cases hf : (List.finRange (FinEnum.card V)).find? fun u =>
        (depth G r)[u] + 1 = (depth G r)[v] && decide (G.Adj (nth V u) (nth V v)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (hf u (List.mem_finRange _)) (by simp [hd, h1, h2])
    | some w =>
      have := List.find?_some hf
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hd, hd] at this
      rw [huniq w u this.2 this.1 h1 h2]
      rfl

variable (G)

/-- **A line goes down from `u` to `v`** exactly when the two are adjacent and `v` is one step
farther from the root. -/
theorem ofTree_mem_edges (hG : G.IsTree) (L : Layout) (u v : Fin (FinEnum.card V)) :
    ((u : ℕ), (v : ℕ)) ∈ ((ofTree G r name).draw L).edges ↔
      G.Adj (nth V u) (nth V v) ∧ G.dist r (nth V u) + 1 = G.dist r (nth V v) := by
  rw [mem_edges, ofTree_parentOf r name hG]
  exact ⟨fun h => h.2.2, fun h => ⟨u.2, v.2, h⟩⟩

/-- **The picture draws the tree**: two vertices are adjacent exactly when a line joins them. -/
theorem ofTree_adj_iff (hG : G.IsTree) (L : Layout) (u v : Fin (FinEnum.card V)) :
    G.Adj (nth V u) (nth V v) ↔
      ((u : ℕ), (v : ℕ)) ∈ ((ofTree G r name).draw L).edges ∨
        ((v : ℕ), (u : ℕ)) ∈ ((ofTree G r name).draw L).edges := by
  rw [ofTree_mem_edges G r name hG, ofTree_mem_edges G r name hG, G.adj_comm (nth V v)]
  refine ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
  rcases hG.dist_eq_dist_add_one_of_adj r h with h' | h'
  · exact .inr ⟨h, h'.symm⟩
  · exact .inl ⟨h, h'.symm⟩

/-- Vertex `v` is written as its name. -/
theorem ofTree_label (v : Fin (FinEnum.card V)) :
    (ofTree G r name).toFinGraph.label v = name (nth V v) := by
  simp [FinGraph.label, toFinGraph, ofTree, Array.getD_eq_getD_getElem?]

/-- The parent links have no cycle. -/
theorem ofTree_isForest (hG : G.IsTree) : (ofTree G r name).IsForest := by
  have hstep : ∀ (l : List ℕ) (c : Option ℕ),
      (∀ x, c = some x → ∃ h : x < FinEnum.card V, l.length ≤ FinEnum.card V ∧
        G.dist r (nth V ⟨x, h⟩) < l.length) →
      l.foldl (fun c _ => c.bind (ofTree G r name).parentOf) c = none := by
    intro l
    induction l with
    | nil =>
      intro c h
      cases c with
      | none => rfl
      | some x => simpa using (h x rfl).2.2
    | cons a l ih =>
      intro c h
      rw [List.foldl_cons]
      refine ih _ fun y hy => ?_
      obtain ⟨x, rfl, hx⟩ := Option.bind_eq_some_iff.1 hy
      obtain ⟨hxn, hl, hd⟩ := h x rfl
      have hyn : y < FinEnum.card V := by
        exact of_decide_eq_true (Option.filter_eq_some_iff.1 hx).2
      have := (ofTree_parentOf r name hG ⟨y, hyn⟩ ⟨x, hxn⟩).1 hx
      rw [List.length_cons] at hl hd
      exact ⟨hyn, by omega, by omega⟩
  rw [IsForest, List.all_eq_true]
  intro v hv
  have hv' : v < FinEnum.card V := List.mem_range.1 hv
  rw [Option.isNone_iff_eq_none]
  refine hstep _ _ fun x hx => ?_
  obtain rfl := Option.some.inj hx
  refine ⟨hv', by simp [ofTree], ?_⟩
  obtain ⟨p, hp, hl⟩ := hG.connected.exists_path_of_dist r (nth V ⟨v, hv'⟩)
  have : Finite V := .of_equiv _ (nth V)
  have := hp.length_lt_natCard
  rw [card_eq] at this
  rw [← hl, List.length_range]
  exact this

end Forest

end PILean.Diagram
