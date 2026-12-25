/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to an automaton, a system, a monoid object and braids that must break their theorems

The changes to `PILeanMathlib/Examples/ObjectFigures.lean`, in the form of
`PILeanMathlibTest.Mutations`. Each figure is drawn from an object of Mathlib, so a change to the
object changes the figure too, and the theorem must reject it.

## Main definitions

* `objectGroups`: the group of these figures and their changes.
-/

namespace PILeanMathlibTest.Mutations

open PILeanTest.SpecMutations

/-- The changes that the theorems must catch: a transition, a state, an entry of a matrix, a
morphism, a letter, an exponent and a label. -/
def objectMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the DFA reads the lowest digit first", anchor := "abbrev div3 : DFA",
      edits := [("2 * r + d", "r + 2 * d")], spec := "div3Figure_spec" },
    { file := f, what := "the DFA accepts the remainder 1", anchor := "abbrev div3 : DFA",
      edits := [("accept := {0}", "accept := {1}")], spec := "div3Figure_spec" },
    { file := f, what := "the title says five", anchor := "def div3Figure : Picture Rat",
      edits := [("divisible by three", "divisible by five")], spec := "div3Figure_spec" },
    { file := f, what := "a coefficient of the system is 5", anchor := "def systemMatrix : Matrix",
      edits := [("1, 2, 4]", "1, 2, 5]")], spec := "systemFigure_spec" },
    { file := f, what := "the right side of the system is (6, 14, 18)",
      anchor := "def systemRight : Fin 3 → ℚ",
      edits := [("![6, 14, 17]", "![6, 14, 18]")], spec := "systemFigure_spec" },
    { file := f, what := "the first product of three factors multiplies the last two first",
      anchor := "def mulLeftHom",
      edits := [(":= μ[M] ▷ M ≫ μ[M]", ":= (α_ M M M).hom ≫ M ◁ μ[M] ≫ μ[M]")],
      spec := "monoidObject_spec" },
    { file := f, what := "the unit is two times on the left", anchor := "def monoidObject :",
      edits := [("string_diagram% mulOneHom", "string_diagram% oneMulHom")],
      spec := "monoidObject_spec" },
    { file := f, what := "the last crossing of the braid relation is inverted",
      anchor := "def artinLeft :", edits := [(".of 1 * .of 0", ".of 1 * (.of 0)⁻¹")],
      spec := "braidWords_spec" },
    { file := f, what := "a letter of the third braid has the wrong exponent",
      anchor := "def threeGens :", edits := [(".of 0 * (.of 1)⁻¹ * .of 2", ".of 0 * .of 1 * .of 2")],
      spec := "braidWords_spec" },
    { file := f, what := "the label of the third braid has another exponent",
      anchor := "def braidWords :", edits := [("\\\\sigma_3\\\\sigma_2^{-1}", "\\\\sigma_3\\\\sigma_2")],
      spec := "braidWords_spec" }]

/-- The group of these figures and their changes. -/
def objectGroups : Array Group :=
  #[{ what := "objects",
      figuresFile := "PILeanMathlib" / "Examples" / "ObjectFigures.lean",
      figuresModule := "PILeanMathlib.Examples.ObjectFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Object.lean",
      mutations := objectMutations }]

end PILeanMathlibTest.Mutations
