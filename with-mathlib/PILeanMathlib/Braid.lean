/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import PILean.Topology.Braid
import PILean.Topology.Polygon

/-!
# Words of free groups, drawn as braids and as polygons

* `BraidWord.ofFreeGroup w` for `w : FreeGroup (Fin (n - 1))` is the braid on `n` strands with the
  letters of the reduced word of `w`, from the top to the bottom: `FreeGroup.of i` is the crossing
  of the strands at the places `i` and `i + 1` (which `PILean.Topology.σ` numbers from 1), and its
  inverse is the opposite crossing.
* `BraidWord.ofCoxeterWord ω` is the positive braid of a word in the generators of the Coxeter group
  of type `A`.
* `EdgeWord.ofFreeGroup r` for `r : FreeGroup String` is the polygon whose boundary reads `r`: the
  2-cell of a relation.

A generator has the strand that goes to the left over the other one, as `PILean.Topology.σ` has it.
The braiding `β_ X Y` in a string diagram (`PILeanMathlib.StringDiagramRead`) is the crossing of an
inverse generator.
-/

namespace PILean.Topology

namespace BraidWord
variable {n : ℕ}

/-- The braid word of an element of the free group: its reduced word. -/
def ofFreeGroup (w : FreeGroup (Fin (n - 1))) : BraidWord n :=
  ⟨w.toWord.map fun p => ⟨p.1, p.2, by omega⟩⟩

/-- The positive braid word of a word in the generators of the Coxeter group of type `A`. -/
def ofCoxeterWord (ω : List (Fin (n - 1))) : BraidWord n :=
  ⟨ω.map fun i : Fin (n - 1) => ⟨i, true, by have := i.2; omega⟩⟩

end BraidWord

/-! ### Polygons -/

namespace EdgeWord

/-- The polygon of a relator, its boundary the reduced word. -/
def ofFreeGroup (r : FreeGroup String) : EdgeWord := ⟨r.toWord⟩

end EdgeWord

end PILean.Topology
