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

A line is drawn exactly when one member covers the other one (`mem_covers_hasse`). The covers are
those of `PILean.Diagram.FinPoset`, which draws the members as dots.

## Main results

* `mem_covers_hasse`: the lines are the covers of the order.
-/

namespace PILean.Logic

open PILean.Diagram PILean.Algebra

/-- The relation `le` on the members of `xs`, as an order on their numbers. -/
def finPoset {α : Type} (xs : List α) (le : α → α → Bool) (name : α → String) : FinPoset where
  n := xs.length
  le i j := le xs[i] xs[j]
  names := (xs.map name).toArray

/-- The Hasse diagram of the relation `le` on the members of `xs`. `name` gives the formula of a
member. The lines have no degrees, so the diagram is drawn with `degrees := false`. -/
def hasse {α : Type} (xs : List α) (le : α → α → Bool) (name : α → String := by exact toString) :
    IndexLattice where
  names := xs.map name
  covers := (finPoset xs le name).coverPairs.map fun (i, j) => (i, j, 1)

/-- A line goes from member `i` up to member `j` exactly when `j` covers `i`: `i` is below `j`, and
no member is strictly between them. -/
theorem mem_covers_hasse {α : Type} (xs : List α) (le : α → α → Bool) (name : α → String)
    (i j d : Nat) : (i, j, d) ∈ (hasse xs le name).covers ↔
      d = 1 ∧ ∃ (hi : i < xs.length) (hj : j < xs.length),
        (finPoset xs le name).covers ⟨i, hi⟩ ⟨j, hj⟩ = true := by
  have := (finPoset xs le name).mem_coverPairs i j
  simp only [hasse, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, h, rfl, rfl, rfl⟩
    exact ⟨rfl, this.1 h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i, j, this.2 h, rfl, rfl, rfl⟩

end PILean.Logic
