/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.InformationTheory.Hamming
import PILeanMathlib.Combinatorics
import PILeanMathlib.Enumeration

/-!
# Simple graphs with their own vertices

`FinGraph.ofGraph G` is the picture data of any `G : SimpleGraph V` of Mathlib whose vertices are
numbered (`FinEnum`) and named (`PicName`):

```
/-- The complete graph on five vertices. -/
abbrev complete : SimpleGraph (Fin 5) := ⊤

/-- Its picture. -/
def completeFigure : Diagram := (FinGraph.ofGraph complete).figure
```

The graphs that Mathlib has a name for are drawn in the same way: `⊤`, `cycleGraph n`,
`pathGraph n`, `turanGraph n r`, `starGraph v`, `completeBipartiteGraph V W`, `circulantGraph s`,
`mulCayley s`, `hasse α`, the product `G □ H`, the complement `Gᶜ` and so on. This module adds the
graph of a cube, `hypercube n`.

The vertices are on a circle in the picture `figure`. In a graph that is not made for a circle, such
as a product or a cube, a name can then lie on a line. To choose the places, give a function on the
vertices to `Layout.place`:

```
(FinGraph.ofGraph G).draw (.place fun v : V => …)
```

The adjacency must be decidable (`DecidableRel G.Adj`). A graph of your own that is an `abbrev` of a
graph of Mathlib has this from Mathlib. For `hasse α` the order must be decidable
(`DecidableLE α`).

A set of vertices is drawn in color with `ofGraph G (marked := s)`, and `ofGraph G (name := f)`
writes other names.

## Main definitions

* `FinGraph.ofGraph G`: the picture data of a simple graph.
* `Layout.place p`: vertex `v` at the point `p v`.
* `SimpleGraph.hypercube n`: the words of `n` binary digits, two of them adjacent when they differ
  in one digit.

## Main results

* `FinGraph.ofGraph_mem_edges_figure`: in the picture `(FinGraph.ofGraph G).figure`, a line joins
  vertices `a` and `b` exactly when `G.Adj a b`. `FinGraph.ofGraph_mem_edges` says this for each
  layout.
* `FinGraph.length_edges_ofGraph`: there are as many lines as `G` has edges.
* `FinGraph.ofGraph_label`, `FinGraph.ofGraph_marked`: the names and the colors.
-/

namespace SimpleGraph

/-- The graph of the cube of dimension `n`: the words of `n` binary digits, two of them adjacent
when they differ in exactly one digit. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Fin 2) where
  Adj a b := hammingDist a b = 1
  symm := ⟨fun a b h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun a h => by simp at h⟩

instance (n : ℕ) : DecidableRel (hypercube n).Adj := fun a b =>
  inferInstanceAs (Decidable (hammingDist a b = 1))

/-- Two words are adjacent exactly when they differ in one digit. -/
theorem hypercube_adj {n : ℕ} (a b : Fin n → Fin 2) : (hypercube n).Adj a b ↔ ∃! i, a i ≠ b i := by
  change hammingDist a b = 1 ↔ _
  rw [hammingDist, Finset.card_eq_one, Finset.singleton_iff_unique_mem]
  simp

instance {V W : Type*} : DecidableRel (completeBipartiteGraph V W).Adj := fun v w =>
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

instance {V W : Type*} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G □ H).Adj := fun _ _ =>
  decidable_of_iff _ boxProd_adj.symm

instance (priority := low) {α : Type*} [Preorder α] [Fintype α] [DecidableLE α] :
    DecidableRel (hasse α).Adj :=
  letI : DecidableLT α := decidableLTOfDecidableLE
  inferInstance

end SimpleGraph

namespace PILean.Diagram

variable {V : Type*} [FinEnum V]

/-- The layout with vertex `v` at the point `p v`. -/
def Layout.place (p : V → QPoint) : Layout := .given (Array.ofFn fun i => p (nth V i))

/-- The place of vertex `i`. -/
@[simp] theorem Layout.place_pos (p : V → QPoint) (i : Fin (FinEnum.card V)) :
    (Layout.place p).pos i = p (nth V i) := by
  simp [place, given, Array.getD_eq_getD_getElem?]

namespace FinGraph

variable [PicName V] (G : SimpleGraph V) [DecidableRel G.Adj] (marked : V → Prop)
  [DecidablePred marked] (name : V → String)

/-- The picture data of a simple graph: vertex `i` is `nth V i`, with its name (`picName`, or the
function `name`), and the vertices with the property `marked` have a dot in color. Each vertex is
computed once. -/
def ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] (marked : V → Prop := fun _ => False)
    [DecidablePred marked] (name : V → String := picName) : FinGraph :=
  let v := Vector.ofFn (nth V)
  { n := FinEnum.card V
    adj := fun i j => decide (G.Adj v[i] v[j])
    names := Array.ofFn fun i : Fin (FinEnum.card V) => name v[i]
    marked := enumMarks V marked }

/-- The data written out, without the table. -/
theorem ofGraph_eq : ofGraph G marked name =
    { n := FinEnum.card V, adj := fun i j => decide (G.Adj (nth V i) (nth V j)),
      names := Array.ofFn fun i => name (nth V i), marked := enumMarks V marked } := by
  simp [ofGraph]

theorem ofGraph_mem_edgePairs (a b : Fin (FinEnum.card V)) :
    ((a : ℕ), (b : ℕ)) ∈ (ofGraph G marked name).edgePairs ↔
      a < b ∧ G.Adj (nth V a) (nth V b) := by
  have h := ofSimpleGraph_mem_edgePairs (G.comap (nth V)) #[] a b
  rw [mem_edgePairs] at h ⊢
  rw [ofGraph_eq]
  exact h

/-- **The picture draws the graph**: at each layout, a line joins vertices `a` and `b` exactly when
they are adjacent. Each line is listed once, with the smaller number first. -/
theorem ofGraph_mem_edges (L : Layout) (a b : Fin (FinEnum.card V)) :
    ((a : ℕ), (b : ℕ)) ∈ ((ofGraph G marked name).draw L).edges ↔
      a < b ∧ G.Adj (nth V a) (nth V b) := by
  rw [((ofGraph G marked name).draw_faithful L).1]
  exact ofGraph_mem_edgePairs G marked name a b

/-- **The picture `(FinGraph.ofGraph G).figure` draws the graph**, for at most `maxVertices`
vertices: a line joins vertices `a` and `b` exactly when they are adjacent. -/
theorem ofGraph_mem_edges_figure (h : FinEnum.card V ≤ maxVertices)
    (a b : Fin (FinEnum.card V)) :
    ((a : ℕ), (b : ℕ)) ∈ (ofGraph G marked name).figure.edges ↔
      a < b ∧ G.Adj (nth V a) (nth V b) := by
  rw [((ofGraph G marked name).builder_faithful h).1]
  exact ofGraph_mem_edgePairs G marked name a b

/-- Vertex `a` is written as its name. -/
theorem ofGraph_label (a : Fin (FinEnum.card V)) :
    (ofGraph G marked name).label a = name (nth V a) := by
  simp [label, ofGraph, Array.getD_eq_getD_getElem?]

/-- The dot of vertex `a` is in color exactly when the vertex is marked. -/
theorem ofGraph_marked (a : Fin (FinEnum.card V)) :
    (ofGraph G marked name).marked.getD a false = true ↔ marked (nth V a) :=
  getD_enumMarks V marked a

/-- **There are as many lines as the graph has edges.** -/
theorem length_edges_ofGraph [Fintype G.edgeSet] (L : Layout) :
    ((ofGraph G marked name).draw L).edges.length = G.edgeFinset.card := by
  classical
  rw [((ofGraph G marked name).draw_faithful L).1,
    ← List.toFinset_card_of_nodup (edgePairs_nodup _)]
  have hb : ∀ p ∈ (ofGraph G marked name).edgePairs,
      p.1 < FinEnum.card V ∧ p.2 < FinEnum.card V := by
    rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, -⟩ := (mem_edgePairs _ _ _).1 h
    exact ⟨hi, hj⟩
  have hadj := ofGraph_mem_edgePairs G marked name
  refine Finset.card_bij (fun p hp => s(nth V ⟨p.1, (hb p (List.mem_toFinset.1 hp)).1⟩,
    nth V ⟨p.2, (hb p (List.mem_toFinset.1 hp)).2⟩)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have h' := List.mem_toFinset.1 h
    simpa using ((hadj ⟨i, (hb _ h').1⟩ ⟨j, (hb _ h').2⟩).1 h').2
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h₂ he
    have h' := List.mem_toFinset.1 h
    have h₂' := List.mem_toFinset.1 h₂
    have l := ((hadj ⟨i, (hb _ h').1⟩ ⟨j, (hb _ h').2⟩).1 h').1
    have l₂ := ((hadj ⟨i', (hb _ h₂').1⟩ ⟨j', (hb _ h₂').2⟩).1 h₂').1
    simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq, Fin.mk_lt_mk] at he l l₂
    ext <;> simp <;> omega
  · intro e he
    induction e with | _ x y
    have hxy : G.Adj x y := by simpa using he
    have hne : (nth V).symm x ≠ (nth V).symm y := by simpa using hxy.ne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(((nth V).symm x : ℕ), ((nth V).symm y : ℕ)), List.mem_toFinset.2
        ((hadj _ _).2 ⟨h, by simpa using hxy⟩), by simp⟩
    · exact ⟨(((nth V).symm y : ℕ), ((nth V).symm x : ℕ)), List.mem_toFinset.2
        ((hadj _ _).2 ⟨h, by simpa using hxy.symm⟩), by simp [Sym2.eq_swap]⟩

/-- The graph can be read off the picture: two graphs on `V` with the same lines are equal. -/
theorem ofGraph_injective {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : (ofGraph G).edgePairs = (ofGraph H).edgePairs) : G = H := by
  ext x y
  rcases lt_trichotomy ((nth V).symm x) ((nth V).symm y) with hlt | heq | hgt
  · have h1 := ofGraph_mem_edgePairs G (fun _ => False) (picName (α := V))
      ((nth V).symm x) ((nth V).symm y)
    have h2 := ofGraph_mem_edgePairs H (fun _ => False) (picName (α := V))
      ((nth V).symm x) ((nth V).symm y)
    rw [h, h2] at h1
    simpa [hlt] using h1.symm
  · obtain rfl := (nth V).symm.injective heq
    simp
  · have h1 := ofGraph_mem_edgePairs G (fun _ => False) (picName (α := V))
      ((nth V).symm y) ((nth V).symm x)
    have h2 := ofGraph_mem_edgePairs H (fun _ => False) (picName (α := V))
      ((nth V).symm y) ((nth V).symm x)
    rw [h, h2] at h1
    rw [G.adj_comm, H.adj_comm]
    simpa [hgt] using h1.symm

end FinGraph

end PILean.Diagram
