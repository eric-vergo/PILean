/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import PILean.Topology.Covering
import PILeanMathlib.Enumeration

/-!
# Coverings of a wedge of circles, from permutations and from actions

A covering of a wedge of `k` circles with `n` sheets is a permutation of the sheets for each circle,
which says where the lifts of the circle end. The fundamental group of the wedge is the free group
on the circles, so the same data is an action of `FreeGroup (Fin k)` on the sheets. This module
draws both:

* `RoseCover.ofPerms σ` for `σ : Fin k → Equiv.Perm (Fin n)`;
* `RoseCover.ofAction k V` for an action of `FreeGroup (Fin k)` on a finite type `V`, whose elements
  `FinEnum V` numbers, and `RoseCover.ofNumbering k e` for a numbering `e : Fin n ≃ V` of your own;
* `RoseCover.ofGroup g` for elements `g` of a finite group: the sheets are the elements of the
  group, and circle `i` acts as the multiplication by `g i` on the left.

The group acts on the left, so in a word such as `of 0 * of 1` the last letter acts first: the lift
of circle 1 is followed first, and then that of circle 0. Many books of topology follow a word from
the left to the right.

`draw` draws the sheets as points without names. For names, give it `sheetNames`: for a covering of
a finite group `G` the names of the elements are `(enumNames G).toList`, in the order of the sheets:

```
(RoseCover.ofGroup g).draw (sheetNames := (enumNames G).toList)
```

-/

namespace PILean.Topology.RoseCover

open MulAction PILean.Diagram

variable {k n : ℕ}

/-! ### Permutations of the sheets -/

/-- The covering of the wedge of `k` circles with the monodromy `σ`. -/
def ofPerms (σ : Fin k → Equiv.Perm (Fin n)) : RoseCover :=
  ⟨n, (List.finRange k).map fun g => (List.finRange n).map fun x => (σ g x : ℕ), []⟩

/-! ### Actions of the free group -/

/-- The covering of an action of the free group on a type that `e` numbers. -/
def ofNumbering (k : ℕ) {V : Type*} [MulAction (FreeGroup (Fin k)) V] (e : Fin n ≃ V) :
    RoseCover :=
  ofPerms fun g : Fin k =>
    (e.trans (MulAction.toPerm (FreeGroup.of g : FreeGroup (Fin k)))).trans e.symm

/-- The covering of an action of the free group on a finite type. Sheet `i` is the element number
`i` (`PILean.Diagram.nth`), and the argument `sheetNames := (enumNames V).toList` of `draw` names
the sheets. -/
def ofAction (k : ℕ) (V : Type*) [MulAction (FreeGroup (Fin k)) V] [FinEnum V] : RoseCover :=
  ofNumbering k (nth V)

/-! ### Elements of a finite group -/

section Group

variable {G : Type*} [Group G] [FinEnum G]

/-- The permutations of the numbers of the elements of a finite group that the multiplications by
`g i` on the left give. -/
def groupPerms (g : Fin k → G) (i : Fin k) : Equiv.Perm (Fin (FinEnum.card G)) :=
  ((nth G).trans (Equiv.mulLeft (g i))).trans (nth G).symm

/-- The covering whose sheets are the elements of a finite group, where circle `i` takes a sheet
`x` to `g i * x`. The argument `sheetNames := (enumNames G).toList` of `draw` names the sheets. -/
def ofGroup (g : Fin k → G) : RoseCover := ofPerms (groupPerms g)

end Group

end PILean.Topology.RoseCover
