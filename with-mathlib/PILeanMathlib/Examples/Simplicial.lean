/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.SimplicialFigures

/-!
# The figures of simplicial complexes draw Mathlib's complexes

For each figure of `PILeanMathlib.Examples.SimplicialFigures`, a theorem that determines the whole
figure and says that its faces are those of a complex of Mathlib.

## Main results

* `octahedronFigure_spec`: the faces drawn are those of the abstract complex `octahedron`.
* `bandFigure_spec`: the faces drawn are those of a `Geometry.SimplicialComplex`, and its space is
  the union of the triangles and segments drawn.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Diagram PILean.Picture PILean.Topology PILean.CompGeom

/-- **The figure draws the faces of the abstract complex `octahedron`.** The element draws a
complex whose faces are those of `octahedron`: a set of corners is one when it is not empty and has
no two opposite corners. Each face has at most three corners, so it is a vertex, an edge or a
triangle of the picture. The complex has 6 vertices, 12 edges and 8 triangles. The outer triangle of
the picture is one of them.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem octahedronFigure_spec :
    figure_pins% octahedronFigure trusting Mathlib ∧
    octahedronFigure = {
      title := "The border of the octahedron as an abstract simplicial complex"
      elems := [octahedron.draw Pole.position poleNames] } ∧
    poleNames = (["$x$", "$y$", "$z$", "$-x$", "$-y$", "$-z$"] : List String) ∧
    [Pole.east, .north, .top, .west, .south, .bottom].map Pole.position =
      [(12, 0), (6, 10), (0, 0), (9 / 2, 9 / 2), (6, 3 / 2), (15 / 2, 9 / 2)] ∧
    (∀ s, s ∈ octahedron.faces ↔ s.Nonempty ∧ ∀ a ∈ s, a.opposite ∉ s) ∧
    (∀ s, numbersOf s ∈ (octahedron.toComplex Pole.position poleNames).faces ↔
      s ∈ octahedron.faces) ∧
    (∀ a : Pole, (octahedron.toComplex Pole.position poleNames).points[numberOf a]? =
      some a.position) ∧
    octahedron.draw Pole.position poleNames =
      (octahedron.toComplex Pole.position poleNames).draw ∧
    (∀ s ∈ octahedron.faces, s.card ≤ 3) ∧
    (octahedron.toComplex Pole.position poleNames).fVector = [6, 12, 8] ∧
    octahedronFigure.problems = [] ∧ octahedronFigure.inexact = [] :=
  ⟨by figure_pins, rfl, rfl, rfl, fun _ => Iff.rfl, toComplex_faces octahedron _ _,
    toComplex_points octahedron _ _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

figure_links octahedronFigure octahedronFigure_spec trusting Mathlib

/-- **The figure draws a geometric simplicial complex of Mathlib.** The simplices of `band` meet in
common faces only, so they are a `Geometry.SimplicialComplex` in the real plane. Its faces are the
faces drawn, and its space is the union of the regions of the facets.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem bandFigure_spec :
    figure_pins% bandFigure trusting Mathlib ∧
    bandFigure = {
      title := "A geometric simplicial complex"
      elems := [band.draw] } ∧
    band.points = [(8, 0), (4, 7), (-4, 7), (-8, 0), (-4, -7), (4, -7),
      (7 / 2, 2), (0, 4), (-7 / 2, 2), (-7 / 2, -2), (0, -4), (7 / 2, -2), (12, 2), (15, -1)] ∧
    band.facets = [[0, 1, 6], [1, 2, 7], [2, 3, 8], [3, 4, 9], [4, 5, 10], [0, 5, 11],
      [1, 6, 7], [2, 7, 8], [3, 8, 9], [4, 9, 10], [5, 10, 11], [0, 6, 11], [0, 12], [12, 13]] ∧
    (∃ h : band.IsGeometric,
      (∀ s, s ∈ (band.toGeometry h).faces ↔
        ∃ l ∈ band.faces, (s : Set (ℝ × ℝ)) = SimplicialComplex.realSet (band.corners l)) ∧
      (band.toGeometry h).space = ⋃ f ∈ band.facets, region (band.corners f)) ∧
    bandFigure.problems = [] ∧ bandFigure.inexact = [] := by
  have h : band.IsGeometric := by decide +kernel
  exact ⟨by figure_pins, rfl, rfl, rfl, ⟨h, band.toGeometry_faces h, band.toGeometry_space h⟩,
    by decide +kernel⟩

figure_links bandFigure bandFigure_spec trusting Mathlib

end PILeanMathlib.Examples
