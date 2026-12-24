/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to the hyperbolic and analytic figures that must break their theorems

The changes to the figures of `PILeanMathlib.Examples.ModularFigures`, `HyperbolicFigures`,
`FareyFigures` and `AnalyticFigures`. Each is checked as `PILeanMathlibTest.Mutations` describes.

## Main definitions

* `hyperGroups`: the groups of figures and their changes.
* `hyperChecks`: the checks of these groups.
-/

namespace PILeanMathlibTest.Mutations

open PILeanTest.SpecMutations

/-- The changes to the figures of the fundamental domains of subgroups of the modular group that
their theorems must catch. -/
def modularMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the first subgroup is Γ(4)",
      anchor := "abbrev levelThree :",
      edits := [("Gamma 3", "Gamma 4")],
      spec := "levelThreeFigure_spec" },
    { file := f, what := "the first subgroup is Γ₁(3)",
      anchor := "abbrev levelThree :",
      edits := [("Gamma 3", "Gamma1 3")],
      spec := "levelThreeFigure_spec" },
    { file := f, what := "the first domain is searched to the depth 1",
      anchor := "def levelThreeFigure :",
      edits := [("drawDomainDisk levelThree,", "drawDomainDisk levelThree (depth := 1),")],
      spec := "levelThreeFigure_spec" },
    { file := f, what := "the unit circle is missing",
      anchor := "def levelThreeFigure :",
      edits := [(", Disk.boundary]", "]")],
      spec := "levelThreeFigure_spec" },
    { file := f, what := "the second subgroup is Γ₀(12)",
      anchor := "abbrev levelEleven :",
      edits := [("Gamma0 11", "Gamma0 12")],
      spec := "levelElevenFigure_spec" },
    { file := f, what := "the second domain ends at the height 2",
      anchor := "def levelElevenFigure :",
      edits := [("⟨3 / 2, 0⟩), UHP", "⟨2, 0⟩), UHP")],
      spec := "levelElevenFigure_spec" },
    { file := f, what := "the second title says Γ₀(13)",
      anchor := "def levelElevenFigure :",
      edits := [("Γ₀(11)", "Γ₀(13)")],
      spec := "levelElevenFigure_spec" }]

/-- The changes to the figures of the hyperbolic plane that their theorems must catch. -/
def hyperbolicMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the vertex C is not at the same distance",
      anchor := "def vertexC :",
      edits := [("(-1, 2)", "(-1, 3)")],
      spec := "equilateralFigure_spec" },
    { file := f, what := "the vertex B is at the height 3",
      anchor := "def vertexB :",
      edits := [("(1, 2)", "(1, 3)")],
      spec := "equilateralFigure_spec" },
    { file := f, what := "the first circle goes through C",
      anchor := "def equilateralFigure :",
      edits := [("UHP.circle vertexA vertexB", "UHP.circle vertexA vertexC")],
      spec := "equilateralFigure_spec" },
    { file := f, what := "the dashed line is the bisector of A and C",
      anchor := "def equilateralFigure :",
      edits := [(".bisector vertexA vertexB", ".bisector vertexA vertexC")],
      spec := "equilateralFigure_spec" },
    { file := f, what := "a side of the triangle is missing",
      anchor := "def equilateralFigure :",
      edits := [("    UHP.segment vertexC vertexA |>.thick,\n", "")],
      spec := "equilateralFigure_spec" }]

/-- The changes to the figures of continued fractions that their theorems must catch. -/
def fareyMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the ratio is 8/11",
      anchor := "def ratio :",
      edits := [("8 / 13", "8 / 11")],
      spec := "continuedFractionFigure_spec" },
    { file := f, what := "the denominators go up to 7",
      anchor := "def continuedFractionFigure :",
      edits := [("drawFarey 8", "drawFarey 7")],
      spec := "continuedFractionFigure_spec" },
    { file := f, what := "two steps of the continued fraction are drawn",
      anchor := "def continuedFractionFigure :",
      edits := [("drawConvergents ratio", "drawConvergents ratio 2")],
      spec := "continuedFractionFigure_spec" },
    { file := f, what := "the dot of 3/5 is at 4/7",
      anchor := "def continuedFractionFigure :",
      edits := [(".pt (3 / 5, 0)", ".pt (4 / 7, 0)")],
      spec := "continuedFractionFigure_spec" },
    { file := f, what := "the dot of 8/13 is labeled 5/8",
      anchor := "def continuedFractionFigure :",
      edits := [("$8/13$", "$5/8$")],
      spec := "continuedFractionFigure_spec" }]

/-- The changes to the figures of analysis and number patterns that their theorems must catch. -/
def analyticMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "all roots of unity have an accent",
      anchor := "def rootsFigure :",
      edits := [("drawRootsOfUnity 12",
        "drawRootsOfUnity 12 |>.accent 0")],
      spec := "rootsFigure_spec" },
    { file := f, what := "the labels of the roots are shifted",
      anchor := "def powerLabel",
      edits := [("(vertex 12 k)", "(vertex 12 (k + 1))")],
      spec := "rootsFigure_spec" },
    { file := f, what := "eleven labels are drawn",
      anchor := "def rootsFigure :",
      edits := [("List.range 12", "List.range 11")],
      spec := "rootsFigure_spec" },
    { file := f, what := "the triangle has 31 rows",
      anchor := "def pascalTwo :",
      edits := [("pascalMod 32 2", "pascalMod 31 2")],
      spec := "pascalFigure_spec" },
    { file := f, what := "the triangle is taken modulo 3",
      anchor := "def pascalTwo :",
      edits := [("pascalMod 32 2", "pascalMod 32 3")],
      spec := "pascalFigure_spec" },
    { file := f, what := "five stages of the Cantor set are drawn",
      anchor := "def cantorFigure :",
      edits := [("drawCantor 6", "drawCantor 5")],
      spec := "cantorFigure_spec" },
    { file := f, what := "the rows of the Cantor set are farther apart",
      anchor := "def cantorFigure :",
      edits := [("drawCantor 6", "drawCantor 6 (1 / 12)")],
      spec := "cantorFigure_spec" },
    { file := f, what := "the distribution has the probability 1/4",
      anchor := "def binomialFigure :",
      edits := [("drawBinomial 12 (1 / 3)", "drawBinomial 12 (1 / 4)")],
      spec := "binomialFigure_spec" },
    { file := f, what := "the distribution has eleven trials",
      anchor := "def binomialFigure :",
      edits := [("drawBinomial 12 (1 / 3)", "drawBinomial 11 (1 / 3)")],
      spec := "binomialFigure_spec" },
    { file := f, what := "the ticks of the distribution start at 1",
      anchor := "def binomialAxes :",
      edits := [("⟨(k : Rat), s!", "⟨(k + 1 : Rat), s!")],
      spec := "binomialFigure_spec" },
    { file := f, what := "the polynomial of degree 3 is drawn twice",
      anchor := "def chebyshevFigure :",
      edits := [("chebyshevSeries 4", "chebyshevSeries 3")],
      spec := "chebyshevFigure_spec" },
    { file := f, what := "the lines go through 65 points",
      anchor := "def chebyshevFigure :",
      edits := [("chebyshevSeries 5", "chebyshevSeries 5 64")],
      spec := "chebyshevFigure_spec" },
    { file := f, what := "a Bernstein polynomial has degree 5",
      anchor := "def bernsteinFigure :",
      edits := [("bernsteinSeries 4 2", "bernsteinSeries 5 2")],
      spec := "bernsteinFigure_spec" },
    { file := f, what := "the zero has the order 2",
      anchor := "def quotient :",
      edits := [("((0, 0), 3)", "((0, 0), 2)")],
      spec := "ordersFigure_spec" },
    { file := f, what := "a pole is missing",
      anchor := "def quotient :",
      edits := [("((1, 0), 2), ", "")],
      spec := "ordersFigure_spec" },
    { file := f, what := "the numerator is z^2",
      anchor := "def quotient :",
      edits := [("[0, 0, 0, 1]", "[0, 0, 1]")],
      spec := "ordersFigure_spec" },
    { file := f, what := "the second period is 1/4 + 3i/4",
      anchor := "def periods :",
      edits := [("w2 := (1 / 4, 1)", "w2 := (1 / 4, 3 / 4)")],
      spec := "periodFigure_spec" },
    { file := f, what := "the marked points have an odd sum of coefficients",
      anchor := "def periods :",
      edits := [("% 2 == 0", "% 2 == 1")],
      spec := "periodFigure_spec" },
    { file := f, what := "the window ends at the height 1",
      anchor := "def periods :",
      edits := [("hi := (3, 2)", "hi := (3, 1)")],
      spec := "periodFigure_spec" }]

/-- The groups of figures and their changes. -/
def hyperGroups : Array Group :=
  #[{ what := "modular",
      figuresFile := "PILeanMathlib" / "Examples" / "ModularFigures.lean",
      figuresModule := "PILeanMathlib.Examples.ModularFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Modular.lean",
      mutations := modularMutations },
    { what := "hyperbolic",
      figuresFile := "PILeanMathlib" / "Examples" / "HyperbolicFigures.lean",
      figuresModule := "PILeanMathlib.Examples.HyperbolicFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Hyperbolic.lean",
      mutations := hyperbolicMutations },
    { what := "farey",
      figuresFile := "PILeanMathlib" / "Examples" / "FareyFigures.lean",
      figuresModule := "PILeanMathlib.Examples.FareyFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Farey.lean",
      mutations := fareyMutations },
    { what := "analytic",
      figuresFile := "PILeanMathlib" / "Examples" / "AnalyticFigures.lean",
      figuresModule := "PILeanMathlib.Examples.AnalyticFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Analytic.lean",
      mutations := analyticMutations }]

/-- The checks of these groups; without `LEAN` in the environment the check fails. -/
def hyperChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("the changes to the figures are checked (LEAN is not set)", false)]
  let scratch ← IO.FS.createTempDir
  let mut out := #[]
  for g in hyperGroups do
    out := out ++ (← groupChecks lean scratch g)
  IO.FS.removeDirAll scratch
  return out

end PILeanMathlibTest.Mutations
