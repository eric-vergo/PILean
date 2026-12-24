/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.Mutations

/-!
# Changes to the figures of geometry that must break their theorems

The figures of triangles, of finite sets of points, of Newton polygons and of simplicial complexes
define an object of Mathlib and then its picture. The changes here are to the objects, to what is
drawn of them, and to the places and the texts. `PILeanMathlibTest.Mutations` says how a change is
checked.

## Main definitions

* `triangleMutations`, `pointSetMutations`, `newtonMutations`, `simplicialMutations`: the changes.
* `geometryGroups`: the four groups.
-/

namespace PILeanMathlibTest.Mutations

open PILeanTest.SpecMutations

/-- The changes to the figures of triangles: a vertex, a circle, a center or a name changed, and the
excircle of another side. -/
def triangleMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the triangle is reflected", anchor := "def scalene :",
      edits := [("(5, 12)", "(16, 12)")], spec := "centersFigure_spec" },
    { file := f, what := "the nine-point circle is drawn in place of the circumcircle",
      anchor := "def centersFigure :",
      edits := [("t.circumcircle.draw", "t.ninePointCircle.draw")], spec := "centersFigure_spec" },
    { file := f, what := "the centroid is drawn as the orthocenter",
      anchor := "def centersFigure :",
      edits := [("dot t.orthocenter", "dot t.centroid")], spec := "centersFigure_spec" },
    { file := f, what := "the incenter is named O", anchor := "def centersFigure :",
      edits := [("\"$I$\"", "\"$O$\"")], spec := "centersFigure_spec" },
    { file := f, what := "the triangle points down", anchor := "def equilateral :",
      edits := [("⟨0, 3⟩", "⟨0, -3⟩")], spec := "excirclesFigure_spec" },
    { file := f, what := "one excircle is drawn two times", anchor := "def excirclesFigure :",
      edits := [("(t.excircle 2)", "(t.excircle 1)")], spec := "excirclesFigure_spec" },
    { file := f, what := "two excenters change their names", anchor := "def excirclesFigure :",
      edits := [("dot (t.excenter 0)", "dot (t.excenter 1)")], spec := "excirclesFigure_spec" }]

/-- The changes to the figures of finite sets: a point moved or left out, another box, another
site, and another operation. -/
def pointSetMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "a corner of the hull moves", anchor := "def cloud :",
      edits := [("(9, 4)", "(9, 5)")], spec := "hullFigure_spec" },
    { file := f, what := "a point inside the hull is left out", anchor := "def cloud :",
      edits := [("(4, 4), ", "")], spec := "hullFigure_spec" },
    { file := f, what := "the sum is one of the triangle with itself", anchor := "def sumFigure :",
      edits := [("drawMinkowski squareCorners", "drawMinkowski triangleCorners")],
      spec := "sumFigure_spec" },
    { file := f, what := "the square is a rectangle", anchor := "def squareCorners :",
      edits := [("(12, 1), (10, 1)", "(12, 2), (10, 2)")], spec := "sumFigure_spec" },
    { file := f, what := "the box ends at 9", anchor := "def voronoiFigure :",
      edits := [("sites.drawVoronoi (-1, -1) (10, 7)", "sites.drawVoronoi (-1, -1) (9, 7)")],
      spec := "voronoiFigure_spec" },
    { file := f, what := "another cell is filled", anchor := "def voronoiFigure :",
      edits := [("(5, 5 / 2)", "(4, 6)")], spec := "voronoiFigure_spec" },
    { file := f, what := "a site is left out", anchor := "def sites :",
      edits := [("(5, 5 / 2), ", "")], spec := "emptyCirclesFigure_spec" }]

/-- The changes to the figures of Newton polygons: a coefficient, the prime, a term, and an
exponent. -/
def newtonMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "the polygon is that at the prime 3",
      anchor := "def newtonPolygonFigure :",
      edits := [("drawNewtonPolygon 2", "drawNewtonPolygon 3")],
      spec := "newtonPolygonFigure_spec" },
    { file := f, what := "the constant coefficient is 16, in the polynomial and in the list",
      anchor := "def sextic :",
      edits := [(".C 8", ".C 16"), ("coeffs := [8,", "coeffs := [16,")],
      spec := "newtonPolygonFigure_spec" },
    { file := f, what := "the vertical axis is named i", anchor := "def newtonPolygonFigure :",
      edits := [("\"$v_2(a_i)$\"", "\"$i$\"")], spec := "newtonPolygonFigure_spec" },
    { file := f, what := "a coefficient is 6, in the polynomial and in the list of terms",
      anchor := "def planeCurve :",
      edits := [(".C 5", ".C 6"), ("((4, 2), 5)", "((4, 2), 6)")],
      spec := "newtonPolytopeFigure_spec" },
    { file := f, what := "the grid has five rows", anchor := "def newtonPolytopeFigure :",
      edits := [("(5, 4) (5, 4)", "(5, 5) (5, 5)")], spec := "newtonPolytopeFigure_spec" }]

/-- The changes to the figures of simplicial complexes: a point moved, two names exchanged, a facet
left out, and a point that makes two triangles cross. -/
def simplicialMutations : Array SpecMutation :=
  let f : System.FilePath := "joined"
  #[{ file := f, what := "a corner moves", anchor := "def Pole.position :",
      edits := [("| south => (6, 3 / 2)", "| south => (6, 5 / 2)")],
      spec := "octahedronFigure_spec" },
    { file := f, what := "two corners change their names", anchor := "def poleNames :",
      edits := [("\"$x$\", \"$y$\"", "\"$y$\", \"$x$\"")], spec := "octahedronFigure_spec" },
    { file := f, what := "the pairs of opposite corners are faces too",
      anchor := "def octahedron :",
      edits := [("∀ a ∈ s, a.opposite ∉ s}", "∀ a ∈ s, a.opposite ∉ s ∨ s.card ≤ 2}"),
        ("fun a ha hb => hs a (hts ha) (hts hb)⟩⟩",
          "fun a ha => (hs a (hts ha)).imp (fun h hb => h (hts hb)) \
            (Finset.card_le_card hts).trans⟩⟩"),
        ("(s.Nonempty ∧ ∀ a ∈ s, a.opposite ∉ s))",
          "(s.Nonempty ∧ ∀ a ∈ s, a.opposite ∉ s ∨ s.card ≤ 2))")],
      spec := "octahedronFigure_spec" },
    { file := f, what := "a triangle is left out", anchor := "def band :",
      edits := [("[1, 6, 7], ", "")], spec := "bandFigure_spec" },
    { file := f, what := "the end of the tail is inside the ring", anchor := "def band :",
      edits := [("(15, -1)", "(5, 1)")], spec := "bandFigure_spec" }]

/-- The figures of geometry, with their theorems and the changes to them. -/
def geometryGroups : Array Group :=
  let g := fun (what name : String) (mutations : Array SpecMutation) =>
    { what, mutations
      figuresFile := s!"PILeanMathlib/Examples/{name}Figures.lean"
      figuresModule := s!"PILeanMathlib.Examples.{name}Figures"
      theoremsFile := s!"PILeanMathlib/Examples/{name}.lean" : Group }
  #[g "triangles" "Triangle" triangleMutations,
    g "finite sets of points" "PointSet" pointSetMutations,
    g "Newton polygons" "Newton" newtonMutations,
    g "simplicial complexes" "Simplicial" simplicialMutations]

end PILeanMathlibTest.Mutations
