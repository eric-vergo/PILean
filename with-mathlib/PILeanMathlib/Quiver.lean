/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import PILean.Diagram.Graph
import PILean.Diagram.Quiver
import PILeanMathlib.Enumeration

/-!
# Quivers

`FinQuiver.ofQuiver V` is the picture data of a quiver of Mathlib: a type `V` of vertices with a
type `a ⟶ b` of arrows for each two vertices. The vertices and the arrows are numbered (`FinEnum`)
and named (`PicName`):

```
/-- The two vertices. -/
inductive Vertex | a | b
deriving DecidableEq, FinEnum, PicName

/-- Two arrows from the first vertex to the second one. -/
instance : Quiver Vertex where
  Hom v w := {_e : Fin 2 // v = .a ∧ w = .b}

instance (v w : Vertex) : FinEnum (v ⟶ w) := inferInstanceAs (FinEnum {_e : Fin 2 // _})
instance (v w : Vertex) : PicName (v ⟶ w) := ⟨fun e => picName e.1⟩

/-- The picture. -/
def kronecker : Diagram :=
  (FinQuiver.ofQuiver Vertex (pos := fun | .a => (0, 0) | .b => (1, 0))).figure
```

Without places, the vertices are on a circle.

## Main definitions

* `FinQuiver.ofQuiver`: the picture data of a quiver.

## Main results

* `FinQuiver.ofQuiver_mem_arrows`: an arrow with the name `s` is drawn from `a` to `b` exactly when
  the quiver has an arrow `f : a ⟶ b` with that name.
* `FinQuiver.ofQuiver_count`: from `a` to `b` there are as many arrows as in the quiver.
* `FinQuiver.ofQuiver_arrowTriples`: these are the arrows of the diagram.
-/

namespace PILean.Diagram.FinQuiver

variable (V : Type*) [FinEnum V] [Quiver V] [∀ a b : V, FinEnum (a ⟶ b)]

/-- The picture data of a quiver: vertex `i` is `nth V i`, at the place `pos` (on a circle by
default), and from each vertex to each vertex the arrows in the order of their numbers. -/
def ofQuiver [PicName V] [∀ a b : V, PicName (a ⟶ b)]
    (pos : V → QPoint := fun v => (Layout.circular (FinEnum.card V)).pos ((nth V).symm v))
    (name : V → String := picName)
    (arrowName : ∀ {a b : V}, (a ⟶ b) → String := fun f => picName f) : FinQuiver where
  vertices := Array.ofFn fun i => name (nth V i)
  pos := Array.ofFn fun i => pos (nth V i)
  arrows := (List.finRange (FinEnum.card V)).flatMap fun i =>
    (List.finRange (FinEnum.card V)).flatMap fun j =>
      (FinEnum.toList (nth V i ⟶ nth V j)).map fun f => (i.val, j.val, arrowName f)

variable {V} [PicName V] [∀ a b : V, PicName (a ⟶ b)] (pos : V → QPoint) (name : V → String)
  (arrowName : ∀ {a b : V}, (a ⟶ b) → String)

/-- **An arrow is drawn exactly for an arrow of the quiver**, with its name. -/
theorem ofQuiver_mem_arrows (i j : Fin (FinEnum.card V)) (s : String) :
    ((i : ℕ), (j : ℕ), s) ∈ (ofQuiver V pos name arrowName).arrows ↔
      ∃ f : nth V i ⟶ nth V j, arrowName f = s := by
  simp only [ofQuiver, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq,
    Fin.val_inj]
  constructor
  · rintro ⟨i', j', f, -, rfl, rfl, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨i, j, f, FinEnum.mem_toList f, rfl, rfl, rfl⟩

/-- Each arrow of the data is between two vertices. -/
theorem ofQuiver_lt {a : ℕ × ℕ × String} (h : a ∈ (ofQuiver V pos name arrowName).arrows) :
    a.1 < FinEnum.card V ∧ a.2.1 < FinEnum.card V := by
  simp only [ofQuiver, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, -, j, -, f, -, rfl⟩ := h
  exact ⟨i.2, j.2⟩

/-- **From each vertex to each vertex there are as many arrows as in the quiver.** -/
theorem ofQuiver_count (i j : Fin (FinEnum.card V)) :
    (ofQuiver V pos name arrowName).arrows.countP (fun a => a.1 = i.val ∧ a.2.1 = j.val) =
      Nat.card (nth V i ⟶ nth V j) := by
  rw [show Nat.card (nth V i ⟶ nth V j) = (FinEnum.toList (nth V i ⟶ nth V j)).length by
    rw [length_toList, ← Nat.card_congr (nth (nth V i ⟶ nth V j)), Nat.card_fin], ofQuiver]
  simp only [List.countP_flatMap, List.countP_map, Function.comp_def, Fin.val_inj]
  have h1 : ∀ i' j' : Fin (FinEnum.card V), (FinEnum.toList (nth V i' ⟶ nth V j')).countP
      (fun _ => decide (i' = i ∧ j' = j)) =
        if i' = i ∧ j' = j then (FinEnum.toList (nth V i' ⟶ nth V j')).length else 0 := by
    intro i' j'
    split_ifs with h <;> simp [h]
  simp only [h1, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [hb]) (by simp),
    Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
  simp

/-- Vertex `i` is written as its name. -/
theorem ofQuiver_vertexLabel (i : Fin (FinEnum.card V)) :
    (ofQuiver V pos name arrowName).vertexLabel i = name (nth V i) := by
  simp [vertexLabel, ofQuiver, Array.getD_eq_getD_getElem?]

/-- Vertex `i` is at its place. -/
theorem ofQuiver_pos (i : Fin (FinEnum.card V)) :
    (ofQuiver V pos name arrowName).pos[(i : ℕ)]? = some (pos (nth V i)) := by
  simp [ofQuiver]

/-- The arrows of the diagram are the arrows of the data, each with its number. -/
theorem ofQuiver_arrowTriples (k i j : ℕ) :
    (k, i, j) ∈ (ofQuiver V pos name arrowName).toCommDiagram.arrowTriples ↔
      ∃ s, (ofQuiver V pos name arrowName).arrows[k]? = some (i, j, s) := by
  rw [arrows_toCommDiagram, List.mem_map]
  constructor
  · rintro ⟨⟨⟨a, b, s⟩, l⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨s, List.mk_mem_zipIdx_iff_getElem?.1 h⟩
  · rintro ⟨s, h⟩
    exact ⟨((i, j, s), k), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl⟩

end PILean.Diagram.FinQuiver
