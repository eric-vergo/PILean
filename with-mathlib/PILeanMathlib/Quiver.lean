/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.Quiver.Basic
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

end PILean.Diagram.FinQuiver
