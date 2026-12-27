/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Young.SemistandardTableau
import PILean.Diagram.Hasse
import PILean.Diagram.Path
import PILean.Diagram.Perm
import PILean.Diagram.SetSystem
import PILean.Diagram.Young

/-!
# Diagrams of Mathlib's combinatorial objects

For each kind of `PILean.Diagram` whose object Mathlib has, a function from Mathlib's object to the
kind's data:

* `FinGraph.ofSimpleGraph`: a simple graph on `Fin n`; `FinGraph.ofDigraph`: a digraph on `Fin n`.
* `FinPoset.ofOrder`: a partial order, for an enumeration `e : Fin n ≃ α` of its elements. The
  Hasse diagram has an edge for each cover.
* `YoungShape.ofYoungDiagram`: a Young diagram; `YoungShape.ofPartition`: the diagram of a partition
  of a number.
* `Tableau.ofSSYT`: a semistandard Young tableau.
* `FinPerm.ofPerm`: a permutation of `Fin n`, for its cycle diagram and its wiring diagram.
* `LatticePath.ofDyckWord`: a Dyck word.
* `SetSystem.ofFinsets`: finite sets, for a Venn diagram.
-/

namespace PILean.Diagram

/-! ### Graphs -/

namespace FinGraph

/-- The undirected graph of a simple graph on `Fin n` with decidable adjacency. -/
def ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (names : Array String := #[]) : FinGraph :=
  ⟨n, fun i j => decide (G.Adj i j), false, true, names, #[]⟩

/-- The directed graph of a digraph on `Fin n` with decidable adjacency. -/
def ofDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (names : Array String := #[]) :
    FinGraph :=
  ⟨n, fun i j => decide (G.Adj i j), true, true, names, #[]⟩

end FinGraph

/-! ### Orders -/

namespace FinPoset

variable {α : Type*} [PartialOrder α] [DecidableLE α] {n : ℕ}

/-- The finite order of a partial order enumerated by `e`: element `i` is `e i`. -/
def ofOrder (e : Fin n ≃ α) (names : Array String := #[]) : FinPoset :=
  ⟨n, fun i j => decide (e i ≤ e j), names, #[]⟩

end FinPoset

/-! ### Young diagrams and tableaux -/

namespace YoungShape

/-- The shape of a Young diagram: its row lengths. -/
def ofYoungDiagram (μ : YoungDiagram) (c : Convention := .english) : YoungShape :=
  ⟨μ.rowLens, c⟩

/-- The shape of a partition: its parts in decreasing order. -/
def ofPartition {m : ℕ} (p : Nat.Partition m) (c : Convention := .english) : YoungShape :=
  ⟨p.parts.sort (· ≥ ·), c⟩

end YoungShape

namespace Tableau

/-- The tableau of a semistandard Young tableau: row `i` holds `T i j` for the cells `(i, j)` of
the row. -/
def ofSSYT {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (c : Convention := .english) :
    Tableau :=
  ⟨(List.range μ.rowLens.length).map fun i => (List.range (μ.rowLens.getD i 0)).map fun j => T i j,
    c⟩

end Tableau

/-! ### Permutations -/

namespace FinPerm

variable {n : ℕ}

/-- A permutation of `Fin n` in one-line notation, written from 1. -/
def ofPerm (σ : Equiv.Perm (Fin n)) : FinPerm := ⟨(List.finRange n).map fun i => (σ i : ℕ), 1⟩

end FinPerm

/-! ### Dyck paths -/

namespace LatticePath

/-- The word of up (`true`) and down steps of a list of Dyck steps. -/
def dyckBits (l : List DyckStep) : List Bool := l.map (· = DyckStep.U)

/-- The path of a Dyck word: `U` an up step `(1, 1)`, `D` a down step `(1, -1)`. -/
def ofDyckWord (w : DyckWord) : LatticePath := ofDyck (dyckBits w.toList)

end LatticePath

/-! ### Set systems -/

namespace SetSystem

variable {n : ℕ}

/-- The set system of finsets of `Fin n`: set `s` is the list of the elements of `S s`. -/
def ofFinsets (sets : List (Finset (Fin n))) (names : Array String := #[])
    (setNames : Array String := #[]) : SetSystem :=
  ⟨n, sets.map fun s => ((List.finRange n).filter (· ∈ s)).map Fin.val, names, setNames⟩

end SetSystem

end PILean.Diagram
