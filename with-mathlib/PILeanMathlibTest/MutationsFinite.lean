/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to the figures of finite structures that must break their theorems

The figures are those of `PILeanMathlib/Examples/FiniteFigures.lean`,
`PILeanMathlib/Examples/LatticeFigures.lean` and `PILeanMathlib/Examples/GaloisFigures.lean`. A
change is checked as in `PILeanMathlibTest.Mutations`: the figures and their theorems are joined to
one file, and the theorem of the changed figure must fail. A change to an object of Mathlib (a
graph with other edges, another group) must fail too, because the theorem states what the object is.

## Main definitions

* `finiteMutations`, `latticeMutations`, `galoisMutations`, `groups`, `ioChecks`.
-/

namespace PILeanMathlibTest.MutationsFinite

open PILeanTest.SpecMutations PILeanMathlibTest.Mutations

/-- The changes to the figures of graphs, a quiver and trees: an object, a mark, a name, a place. -/
def finiteMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the tesseract's words have the digits in the reverse order",
      anchor := "def digits (w : Fin 4 → Fin 2) : String",
      edits := [("(List.finRange 4).map", "(List.finRange 4).reverse.map")],
      spec := "tesseractFigure_spec" },
    { file := f, what := "the tesseract is the complement of the graph of the cube",
      anchor := "abbrev tesseract :", edits := [(":= hypercube 4", ":= (hypercube 4)ᶜ")],
      spec := "tesseractFigure_spec" },
    { file := f, what := "the second axis of the tesseract lies on the first one",
      anchor := "def axes :", edits := [("(71 / 100, 71 / 100)", "(1, 0)")],
      spec := "tesseractFigure_spec" },
    { file := f, what := "the coordinate 3 of the permutohedron is on the coordinate 2",
      anchor := "def corners :", edits := [("(0, -18 / 100)", "(0, -74 / 100)")],
      spec := "permutohedronFigure_spec" },
    { file := f, what := "the third swap exchanges the last number and the first one",
      anchor := "abbrev swapGraph :", edits := [(".swap 2 3}", ".swap 3 0}")],
      spec := "permutohedronFigure_spec" },
    { file := f, what := "the odd permutations are in color",
      anchor := "def permutohedronFigure : Diagram :=",
      edits := [("Equiv.Perm.sign σ = 1", "Equiv.Perm.sign σ = -1")],
      spec := "permutohedronFigure_spec" },
    { file := f, what := "the Paley graph joins the numbers whose difference is a cube",
      anchor := "abbrev paley :", edits := [("(· ^ 2)", "(· ^ 3)")], spec := "paleyFigure_spec" },
    { file := f, what := "the Turán graph has four classes", anchor := "abbrev turan :",
      edits := [("turanGraph 9 3", "turanGraph 9 4")], spec := "turanFigure_spec" },
    { file := f, what := "another class of the Turán graph is in color",
      anchor := "def turanFigure : Diagram :=",
      edits := [("v.val % 3 = 0)).draw", "v.val % 3 = 1)).draw")], spec := "turanFigure_spec" },
    { file := f, what := "the prism is the product of a path and an edge",
      anchor := "abbrev prism :", edits := [("cycleGraph 5 □", "pathGraph 5 □")],
      spec := "prismFigure_spec" },
    { file := f, what := "the outer pentagon of the prism is in color",
      anchor := "def prismFigure : Diagram :=", edits := [("(·.2 = 1)", "(·.2 = 0)")],
      spec := "prismFigure_spec" },
    { file := f, what := "the names of the arrows of the quiver are exchanged",
      anchor := "instance (a b : McKay) : PicName",
      edits := [("then \"x\" else \"y\"", "then \"y\" else \"x\"")], spec := "mckayFigure_spec" },
    { file := f, what := "the number 7 of the binary tree is 5", anchor := "def numberTree :",
      edits := [(".node 7", ".node 5")], spec := "binaryTreeFigure_spec" },
    { file := f, what := "the steps of Collatz take an odd number to three times itself less one",
      anchor := "def collatz (n : ℕ)", edits := [("3 * n + 1", "3 * n - 1")],
      spec := "collatzFigure_spec" },
    { file := f, what := "the numbers of the tree need at most seven steps",
      anchor := "def early : Finset ℕ :=", edits := [("List.range 9", "List.range 8")],
      spec := "collatzFigure_spec" },
    { file := f, what := "the tree of Collatz is the graph of the other pairs",
      anchor := "abbrev collatzGraph :", edits := [("collatz a = b", "collatz a ≠ b")],
      spec := "collatzFigure_spec" }]

/-- The changes to the figures of orders and subgroups: an object, a mark, the indices. -/
def latticeMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the lattice is that of the divisors of 180",
      anchor := "def divisorLattice :", edits := [(".divisors 360", ".divisors 180")],
      spec := "divisorLatticeFigure_spec" },
    { file := f, what := "the subsets of three elements are in color",
      anchor := "def subsetLattice :", edits := [("·.card = 2", "·.card = 3")],
      spec := "subsetLatticeFigure_spec" },
    { file := f, what := "the group is that of a pentagon", anchor := "def hexagonSubgroups :",
      edits := [("DihedralGroup 6", "DihedralGroup 5")], spec := "hexagonSubgroupsFigure_spec" },
    { file := f, what := "the subgroups' picture has no indices",
      anchor := "def hexagonSubgroupsFigure :",
      edits := [("(rise := 2)", "(rise := 2) (degrees := false)")],
      spec := "hexagonSubgroupsFigure_spec" },
    { file := f, what := "the rows of the subgroups are so near that two indices are left out",
      anchor := "def hexagonSubgroupsFigure :",
      edits := [("(rise := 2)", "(rise := 17 / 10)")],
      spec := "hexagonSubgroupsFigure_spec" }]

/-- The changes to the Galois correspondence: a name of a field, two names exchanged, a group. -/
def galoisMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the field of the third root has the name of the second root's field",
      anchor := "def cubicFieldNames :",
      edits := [("(\\\\omega^2\\\\sqrt", "(\\\\omega\\\\sqrt")], spec := "galoisFigure_spec" },
    { file := f, what := "the fields are those of a group that is not the Galois group",
      anchor := "def cubicFields :",
      edits := [("Equiv.Perm (Fin 3)", "DihedralGroup 3")], spec := "galoisFigure_spec" },
    { file := f, what := "the fields' picture has no degrees", anchor := "def galoisFigure :",
      edits := [("(name := \"fields\")", "(name := \"fields\") (degrees := false)")],
      spec := "galoisFigure_spec" }]

/-- The groups of figures and their changes. -/
def groups : Array Group :=
  #[{ what := "finite structures",
      figuresFile := "PILeanMathlib" / "Examples" / "FiniteFigures.lean",
      figuresModule := "PILeanMathlib.Examples.FiniteFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Finite.lean",
      mutations := finiteMutations },
    { what := "lattices",
      figuresFile := "PILeanMathlib" / "Examples" / "LatticeFigures.lean",
      figuresModule := "PILeanMathlib.Examples.LatticeFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Lattice.lean",
      mutations := latticeMutations },
    { what := "the Galois correspondence",
      figuresFile := "PILeanMathlib" / "Examples" / "GaloisFigures.lean",
      figuresModule := "PILeanMathlib.Examples.GaloisFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Galois.lean",
      mutations := galoisMutations }]

/-- The checks of every group; without `LEAN` in the environment the check fails instead of
running a `lean` of unknown origin. -/
def ioChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("the changes to the figures are checked (LEAN is not set)", false)]
  let scratch ← IO.FS.createTempDir
  let mut out := #[]
  for g in groups do
    out := out ++ (← groupChecks lean scratch g)
  IO.FS.removeDirAll scratch
  return out

end PILeanMathlibTest.MutationsFinite
