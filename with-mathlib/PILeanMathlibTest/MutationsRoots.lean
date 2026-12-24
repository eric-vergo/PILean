/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to the figures of Lie theory that must break their theorems

The figures are in `PILeanMathlib/Examples/LieTheoryFigures.lean` and their theorems in
`PILeanMathlib/Examples/LieTheory.lean`. A change is checked as in `PILeanMathlibTest.Mutations`.

## Main definitions

* `lieTheoryMutations`, `groups`, `ioChecks`.
-/

namespace PILeanMathlibTest.MutationsRoots

open PILeanTest.SpecMutations PILeanMathlibTest.Mutations

/-- The changes to the figures of Lie theory that their theorems must catch: another matrix, a
missing or a wrong diagram, a wrong name, another weight, and other labels. -/
def lieTheoryMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the matrix is that of type A₈", anchor := "def e8 : Matrix",
      edits := [("CartanMatrix.E 8", "CartanMatrix.A 8")], spec := "e8Figure_spec" },
    { file := f, what := "a vertex of the diagram of type E₈ is crossed",
      anchor := "def e8Figure : Picture ℚ where",
      edits := [("[e8.dynkin]", "[e8.dynkin (crossed := [0])]")], spec := "e8Figure_spec" },
    { file := f, what := "the diagram of type B₅ is that of C₅",
      anchor := "def cartanFigure : Picture ℚ where",
      edits := [("(CartanMatrix.B 5).dynkin", "(CartanMatrix.C 5).dynkin")],
      spec := "cartanFigure_spec" },
    { file := f, what := "the diagram of type F₄ has the name of G₂",
      anchor := "def cartanFigure : Picture ℚ where", edits := [("\"$F_4$\"", "\"$G_2$\"")],
      spec := "cartanFigure_spec" },
    { file := f, what := "the matrix of type G₂ is its transpose", anchor := "def g2 : Matrix",
      edits := [("CartanMatrix.G₂", "CartanMatrix.G₂ᵀ")], spec := "g2RootsFigure_spec" },
    { file := f, what := "the matrix is that of type B₂", anchor := "def g2 : Matrix",
      edits := [("CartanMatrix.G₂", "CartanMatrix.B 2")], spec := "g2OrbitFigure_spec" },
    { file := f, what := "all roots have labels",
      anchor := "def g2RootsFigure : Picture (QSqrt 3) where",
      edits := [("g2.drawRoots .positive", "g2.drawRoots .all")], spec := "g2RootsFigure_spec" },
    { file := f, what := "the orbit is that of the weight 2 ω₁ + ω₂",
      anchor := "def g2OrbitFigure : Picture (QSqrt 3) where",
      edits := [("g2.drawOrbit 1 1", "g2.drawOrbit 2 1")], spec := "g2OrbitFigure_spec" },
    { file := f, what := "the dual system is the system itself",
      anchor := "def dualRootsFigure : Picture (QSqrt 3) where",
      edits := [("b2ᵀ.drawRoots", "b2.drawRoots")], spec := "dualRootsFigure_spec" },
    { file := f, what := "the matrix is that of type F₄", anchor := "def h4 : CoxeterMatrix",
      edits := [("CoxeterMatrix.H₄", "CoxeterMatrix.F₄")], spec := "h4Figure_spec" },
    { file := f, what := "the generators have no names", anchor := "def h4Figure : Picture ℚ where",
      edits := [("h4.diagram .generators", "h4.diagram")], spec := "h4Figure_spec" },
    { file := f, what := "the diagram with the name I₂(5) has the number 7",
      anchor := "def coxeterFigure : Picture ℚ where",
      edits := [("(CoxeterMatrix.I 3).diagram", "(CoxeterMatrix.I 5).diagram")],
      spec := "coxeterFigure_spec" }]

/-- The group of the figures of Lie theory and their changes. -/
def groups : Array Group :=
  #[{ what := "Lie theory",
      figuresFile := "PILeanMathlib" / "Examples" / "LieTheoryFigures.lean",
      figuresModule := "PILeanMathlib.Examples.LieTheoryFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "LieTheory.lean",
      mutations := lieTheoryMutations }]

/-- The checks of `groups`; without `LEAN` in the environment the check fails instead of running a
`lean` of unknown origin. -/
def ioChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("the changes to the figures of Lie theory are checked (LEAN is not set)", false)]
  let scratch ← IO.FS.createTempDir
  let mut out := #[]
  for g in groups do
    out := out ++ (← groupChecks lean scratch g)
  IO.FS.removeDirAll scratch
  return out

end PILeanMathlibTest.MutationsRoots
