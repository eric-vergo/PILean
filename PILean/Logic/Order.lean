/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.IndexLattice
import PILean.Diagram.Hasse

/-!
# The Hasse diagram of an order, with names as nodes

`hasse xs le` is the Hasse diagram of the relation `le` on the members of a list, as an
`IndexLattice`: the names are the nodes, and the lines end at them.

```
hasse [1, 2, 3, 4, 6, 12] (· ∣ ·) |>.draw (degrees := false)
```

A line is drawn when one member covers the other one. The covers are those of
 `PILean.Diagram.FinPoset`, which draws the members as dots.

A relation that is not a partial order on the members, or a list with a member that is there twice,
is a problem of the picture. The relation is tested for this
(`(finPoset xs le name).IsPartialOrder`).
-/

namespace PILean.Logic

open PILean.Diagram PILean.Algebra

/-- The relation `le` on the members of `xs`, as an order on their numbers. -/
def finPoset {α : Type} (xs : List α) (le : α → α → Bool) (name : α → String) : FinPoset where
  n := xs.length
  le i j := le xs[i] xs[j]
  names := (xs.map name).toArray

instance (P : FinPoset) : Decidable P.IsPartialOrder :=
  decidable_of_iff ((∀ i, P.le i i = true) ∧ (∀ i j, P.le i j = true → P.le j i = true → i = j) ∧
      ∀ i j, P.le i j = true → ∀ k, P.le j k = true → P.le i k = true)
    ⟨fun ⟨r, a, t⟩ => ⟨r, a, fun i j k h => t i j h k⟩,
      fun ⟨r, a, t⟩ => ⟨r, a, fun i j h k => t i j k h⟩⟩

/-- The Hasse diagram of the relation `le` on the members of `xs`. `name` gives the formula of a
member. When the relation is not a partial order on the members, or a member is in the list twice,
the diagram has a fault, and its picture a problem. The lines have no degrees, so the diagram is
drawn with `degrees := false`. -/
def hasse {α : Type} (xs : List α) (le : α → α → Bool) (name : α → String := by exact toString) :
    IndexLattice where
  names := xs.map name
  covers := (finPoset xs le name).coverPairs.map fun (i, j) => (i, j, 1)
  fault := if (finPoset xs le name).IsPartialOrder then none
    else some "the relation is not a partial order on the members of the list"

end PILean.Logic
