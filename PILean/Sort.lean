/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Sorting in `O(n log n)` comparisons whatever the input

`sortStable` is the sort that the library uses. `Array.qsort` uses a quadratic number of comparisons
on an array with many equal elements. The cause is its partition, which puts each element equal to
the pivot on one side. The arrays that the library sorts come from the data of its callers. These
are positions of nodes, neighbors of a node with many parallel edges, data values and colors. Thus
the work of the library stays bounded only with a sort whose work is independent of the order and
the repetitions of its input.

## Main definitions

* `PILean.sortStable`: a stable merge sort of an array.
-/

namespace PILean

/-- The elements of `a` sorted by the strict order `lt`, with equal elements in their original
order. It is a merge sort (`List.mergeSort`), with `O(n log n)` comparisons for all inputs. When
`lt` is a strict total order, the result is the result of all correct sorts. -/
def sortStable {α : Type} (a : Array α) (lt : α → α → Bool) : Array α :=
  (a.toList.mergeSort fun x y => !lt y x).toArray

end PILean

/-- `a.sortStable lt` is `PILean.sortStable a lt`. -/
def Array.sortStable {α : Type} (a : Array α) (lt : α → α → Bool) : Array α :=
  PILean.sortStable a lt
