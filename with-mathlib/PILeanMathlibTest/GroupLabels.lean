/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.SubgroupLattice

/-!
# The labels in the drawings of a group

The table and the Cayley graph of `FinMagma.of G` draw their labels as they are, so a label must
have no command of a formula. The names in the lattice of the subgroups are formulas.
-/

-- the kernel does not reduce the powers, so the labels are computed
set_option linter.hashCommand false

namespace PILeanMathlibTest.GroupLabels

open PILean PILean.Diagram

/-- All texts that a diagram draws. -/
def texts (d : Diagram) : List String :=
  d.marks.filterMap fun m => match m.shape with
    | .text s _ _ => some s
    | _ => none

/-- The Cayley graph with one generator, the element with the number 1. -/
def graph (M : FinMagma) : Diagram :=
  if h : 1 < M.n then M.cayleyFigure [⟨1, h⟩] (FinMagma.circlePositions M.n) else { marks := [] }

/-- The table and the graph have the texts `names` and no others. The table also has the dot of its
corner. -/
def labelsAre (M : FinMagma) (names : List String) : Bool :=
  let (table, graph) := ((texts M.tableFigure).filter (· != "·"), texts (graph M))
  [table, graph].all fun ts => names.all ts.contains && ts.all names.contains

#guard labelsAre (.of (DihedralGroup 3)) ["1", "r", "r²", "s", "sr", "sr²"]
#guard labelsAre (.of (QuaternionGroup 2)) ["1", "a", "a²", "a³", "x", "xa", "xa²", "xa³"]
#guard labelsAre (.of (Equiv.Perm (Fin 3))) ["012", "021", "102", "120", "210", "201"]
#guard labelsAre (.of (Multiplicative (ZMod 5))) ["0", "1", "2", "3", "4"]

-- the names of the subgroups are formulas
#guard ((FinMagma.of (DihedralGroup 3)).subgroupLattice "G").names ==
  ["1", "\\langle \\text{s}\\rangle", "\\langle \\text{sr}\\rangle",
    "\\langle \\text{sr}^{2}\\rangle", "\\langle \\text{r}\\rangle", "G"]

end PILeanMathlibTest.GroupLabels
