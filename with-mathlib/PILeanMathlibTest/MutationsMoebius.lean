/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.MoebiusDrawings
import PILeanMathlibTest.Mutations

/-!
# Changes to the figure of a Möbius map that must break its theorem

The changes to the figure of `PILeanMathlib.Examples.MoebiusFigures`. Each is checked as
`PILeanMathlibTest.Mutations` describes. The calls of `PILeanMathlib.MoebiusDrawings` must also
refuse a matrix whose determinant is not positive and a point that is not above the axis.

## Main definitions

* `moebiusGroups`: the figure and its changes.
* `moebiusRefusals`: the checks of the data that the calls must refuse.
* `moebiusChecks`: the checks of this group and of the refused data.
-/

namespace PILeanMathlibTest.Mutations

open PILean PILean.Hyperbolic PILean.Picture PILeanTest.SpecMutations

/-- The changes to the figure of the powers of a map that its theorem must catch. -/
def moebiusMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the matrix has the first entry 12",
      anchor := "def slide :",
      edits := [("⟨13, 5, 5, 13⟩", "⟨12, 5, 5, 13⟩")],
      spec := "slideFigure_spec" },
    { file := f, what := "the matrix is that of the inverse map",
      anchor := "def slide :",
      edits := [("⟨13, 5, 5, 13⟩", "⟨13, -5, -5, 13⟩")],
      spec := "slideFigure_spec" },
    { file := f, what := "the center of the circle is 2 i",
      anchor := "def slideCenter :",
      edits := [("(0, 1)", "(0, 2)")],
      spec := "slideFigure_spec" },
    { file := f, what := "the circle has a smaller radius",
      anchor := "def slideRim :",
      edits := [("3 / 2)", "4 / 3)")],
      spec := "slideFigure_spec" },
    { file := f, what := "the segment ends at another point of the unit circle",
      anchor := "def slideEnd :",
      edits := [("(5 / 13, 12 / 13)", "(3 / 5, 4 / 5)")],
      spec := "slideFigure_spec" },
    { file := f, what := "a vertex of the quadrilateral is on the axis",
      anchor := "def slideTile :",
      edits := [("(25 / 101, 48 / 101)", "(25 / 101, 0)")],
      spec := "slideFigure_spec" },
    { file := f, what := "the circles are drawn for the negative powers",
      anchor := "def slideFigure :",
      edits := [("(slide.zpow k).circle", "(slide.zpow (-k)).circle")],
      spec := "slideFigure_spec" },
    { file := f, what := "all segments are the first one",
      anchor := "def slideFigure :",
      edits := [("(slide.zpow k).segment", "(slide.zpow 0).segment")],
      spec := "slideFigure_spec" },
    { file := f, what := "the label of the point 1 is at 2",
      anchor := "def slideFigure :",
      edits := [("(.pt (1, 0))", "(.pt (2, 0))")],
      spec := "slideFigure_spec" }]

/-- The figure of the powers of a map and its changes. -/
def moebiusGroups : Array Group :=
  #[{ what := "moebius",
      figuresFile := "PILeanMathlib" / "Examples" / "MoebiusFigures.lean",
      figuresModule := "PILeanMathlib.Examples.MoebiusFigures",
      theoremsFile := "PILeanMathlib" / "Examples" / "Moebius.lean",
      mutations := moebiusMutations }]

/-- Each call draws good data without a problem, and has a problem for a matrix with the determinant
`-1` or `0` and for a point on the axis or below it. -/
def moebiusRefusals : Array (String × Bool) :=
  let ok : Mob Rat := ⟨2, 1, 1, 1⟩
  let calls : List (String × (Mob Rat → Rat × Rat → Elem Rat)) := [
    ("segment", fun m p => m.segment p (1, 2)),
    ("circle", fun m p => m.circle (1, 2) p),
    ("bisector", fun m p => m.bisector p (-1 / 2, 1 / 2)),
    ("polygon", fun m p => m.polygon [(1, 2), p, (-1, 2)])]
  let good (e : Elem Rat) : Bool := ({ elems := [e] } : Picture Rat).problems.isEmpty
  (calls.map fun (name, call) =>
    (s!"the image of a {name} is drawn, and wrong data are refused",
      good (call ok (0, 1)) && !good (call ⟨1, 2, 1, 1⟩ (0, 1)) &&
        !good (call ⟨1, 1, 1, 1⟩ (0, 1)) && !good (call ok (0, 0)) && !good (call ok (0, -1)))).toArray

/-- The checks of this group and of the refused data; without `LEAN` in the environment the check fails. -/
def moebiusChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("the changes to the figure of a Möbius map are checked (LEAN is not set)", false)]
  let scratch ← IO.FS.createTempDir
  let mut out := moebiusRefusals
  for g in moebiusGroups do
    out := out ++ (← groupChecks lean scratch g)
  IO.FS.removeDirAll scratch
  return out

end PILeanMathlibTest.Mutations
