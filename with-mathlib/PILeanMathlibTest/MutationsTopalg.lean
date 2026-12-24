/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to the pictures of categories and of topology that must break their theorems

The changes to `PILeanMathlib/Examples/CategoryFigures.lean` and
`PILeanMathlib/Examples/TopologyFigures.lean`, in the form of `PILeanMathlibTest.Mutations`.
-/

namespace PILeanMathlibTest.Mutations

open PILeanTest.SpecMutations

/-- The changes to the string diagrams and to the pages that their theorems must catch: a piece in
another place, another kind or another name, a crossing that is missing or inverted, and arrows of
another page. -/
def categoryMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the first product of three factors multiplies the last two first",
      anchor := "def mulLeft : StringDiagram",
      edits := [("(mulPiece ⊗ .id [\"M\"])", "(.id [\"M\"] ⊗ mulPiece)")],
      spec := "monoidObject_spec" },
    { file := f, what := "the unit is drawn as a filled point", anchor := "def onePiece :",
      edits := [("[\"M\"] true", "[\"M\"] false")], spec := "monoidObject_spec" },
    { file := f, what := "the unit is on the wrong side", anchor := "def mulOne :",
      edits := [("(.id [\"M\"] ⊗ onePiece)", "(onePiece ⊗ .id [\"M\"])")],
      spec := "monoidObject_spec" },
    { file := f, what := "the bialgebra law has no crossing", anchor := "def comulMul :",
      edits := [("(braid \"H\" \"H\" ⊗ .id [\"H\"])", ".id [\"H\", \"H\", \"H\"]")],
      spec := "hopfObject_spec" },
    { file := f, what := "the crossing of the bialgebra law is the inverse braiding",
      anchor := "def comulMul :",
      edits := [("braid \"H\" \"H\"", ".piece ⟨.cross (some false), [\"H\", \"H\"], [\"H\", \"H\"]⟩")],
      spec := "hopfObject_spec" },
    { file := f, what := "the antipode is named T", anchor := "def antipode :",
      edits := [("mathcal{S}", "mathcal{T}")], spec := "hopfObject_spec" },
    { file := f, what := "the antipode on the right strand is on the left one",
      anchor := "def antipodeRight :",
      edits := [("(.id [\"H\"] ⊗ antipode)", "(antipode ⊗ .id [\"H\"])")],
      spec := "hopfObject_spec" },
    { file := f, what := "a crossing of the Yang–Baxter equation is inverted",
      anchor := "def braidRight :",
      edits := [("braid \"X\" \"Z\"", ".piece ⟨.cross (some false), [\"X\", \"Z\"], [\"Z\", \"X\"]⟩")],
      spec := "dualAndBraiding_spec" },
    { file := f, what := "the bent wire is a straight one", anchor := "def zigzag :",
      edits := [("(cap \"X\" ⊗ .id [\"X\"]) ≫ (.id [\"X\"] ⊗ cup ⟨\"X\", true⟩)", ".id [\"X\"]")],
      spec := "dualAndBraiding_spec" },
    { file := f, what := "the pages have the grading of homology", anchor := "def quadrantPage",
      edits := [("∈ quadrant)", "∈ quadrant) .homological")], spec := "spectralGrading_spec" },
    { file := f, what := "a place of the pages is missing", anchor := "def quadrant :",
      edits := [("(List.range 6)", "(List.range 5)")], spec := "spectralGrading_spec" },
    { file := f, what := "the second page is the page 4", anchor := "def spectralGrading :",
      edits := [("(quadrantPage 3)", "(quadrantPage 4)")], spec := "spectralGrading_spec" }]

/-- The changes to the pictures of topology that their theorems must catch: a permutation, a name, a
letter, an exponent and a color. -/
def topologyMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the circle b exchanges the sheets 1 and 2",
      anchor := "def threeSheets :", edits := [("[1, 0, 2]", "[0, 2, 1]")],
      spec := "groupCoverings_spec" },
    { file := f, what := "two sheets of the first covering have each other's names",
      anchor := "def threeNames :", edits := [("\"$0$\", \"$1$\"", "\"$1$\", \"$0$\"")],
      spec := "groupCoverings_spec" },
    { file := f, what := "the reflection acts on the sheets from the right",
      anchor := "def sixSheets :", edits := [("[3, 4, 5, 0, 1, 2]", "[3, 5, 4, 0, 2, 1]")],
      spec := "groupCoverings_spec" },
    { file := f, what := "two sheets have each other's names", anchor := "def sheetNames :",
      edits := [("sr^1", "sr^2"), ("|>.pos at(1 / 2, -4 / 5),\n    node \"\" \"$sr^2",
        "|>.pos at(1 / 2, -4 / 5),\n    node \"\" \"$sr^1")], spec := "groupCoverings_spec" },
    { file := f, what := "the last crossing of the braid relation is inverted",
      anchor := "def braidLHS :", edits := [("[1, 2, 1]", "[1, 2, -1]")],
      spec := "braidWords_spec" },
    { file := f, what := "a letter of the third braid has the wrong exponent",
      anchor := "def freeBraid :", edits := [("[1, -2, 3, -2, 1]", "[1, 2, 3, -2, 1]")],
      spec := "braidWords_spec" },
    { file := f, what := "the Klein bottle's square is that of the torus",
      anchor := "def kleinWord :",
      edits := [("(\"a\", false), (\"b\", true)", "(\"a\", false), (\"b\", false)")],
      spec := "relators_spec" },
    { file := f, what := "an edge of the triangle is reversed", anchor := "def cubeWord :",
      edits := [("(\"a\", true)]", "(\"a\", false)]")], spec := "relators_spec" },
    { file := f, what := "two edges of the octagon are exchanged", anchor := "def genusTwoWord :",
      edits := [("(\"c\", true), (\"d\", true)", "(\"d\", true), (\"c\", true)")],
      spec := "relators_spec" },
    { file := f, what := "two arcs of the trefoil have one color",
      anchor := "def trefoilColors :", edits := [("[0, 1, 2]", "[0, 1, 1]")],
      spec := "knotColorings_spec" },
    { file := f, what := "an arc of the figure-eight knot has the color 4",
      anchor := "def eightColors :", edits := [("[1, 3, 2, 0]", "[1, 3, 2, 4]")],
      spec := "knotColorings_spec" },
    { file := f, what := "all colors have one ink", anchor := "def colorInk",
      edits := [(".series c", ".series 0")], spec := "knotColorings_spec" }]

/-- The groups of the pictures of categories and of topology and their changes. -/
def topalgGroups : Array Group :=
  #[{ what := "categories",
      figuresFile := "PILeanMathlib" / "Examples" / "CategoryFigures.lean",
      figuresModule := "PILeanMathlib.Examples.CategoryFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Category.lean",
      mutations := categoryMutations },
    { what := "topology",
      figuresFile := "PILeanMathlib" / "Examples" / "TopologyFigures.lean",
      figuresModule := "PILeanMathlib.Examples.TopologyFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Topology.lean",
      mutations := topologyMutations }]

end PILeanMathlibTest.Mutations
