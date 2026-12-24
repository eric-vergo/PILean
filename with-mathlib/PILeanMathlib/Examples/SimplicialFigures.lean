/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Trust.Attr
import PILeanMathlib.SimplicialComplex

/-!
# Figures of simplicial complexes

`octahedron` is an abstract simplicial complex of Mathlib on a type with six elements, and
`octahedronFigure` draws it. `band` is a complex with exact points, and
`PILeanMathlib.Examples.Simplicial` proves that it is a geometric simplicial complex of Mathlib.

## Main definitions

* `Pole`, `octahedron`, `octahedronFigure`: the border of the octahedron.
* `band`, `bandFigure`: a ring of triangles with a tail.
* `simplicialFigures`: the pictures by the names of their files.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Diagram PILean.Picture PILean.Topology

/-- The six corners of the octahedron. -/
inductive Pole
  /-- The corner at `x = 1`. -/
  | east
  /-- The corner at `y = 1`. -/
  | north
  /-- The corner at `z = 1`. -/
  | top
  /-- The corner at `x = -1`. -/
  | west
  /-- The corner at `y = -1`. -/
  | south
  /-- The corner at `z = -1`. -/
  | bottom
  deriving DecidableEq, FinEnum

/-- The corner on the other side. -/
def Pole.opposite : Pole → Pole
  | east => west
  | west => east
  | north => south
  | south => north
  | top => bottom
  | bottom => top

/-- The border of the octahedron: a set of corners is a face when it is not empty and has no two
opposite corners. -/
def octahedron : PreAbstractSimplicialComplex Pole where
  faces := {s | s.Nonempty ∧ ∀ a ∈ s, a.opposite ∉ s}
  isRelLowerSet_faces := fun _ ⟨h, hs⟩ =>
    ⟨h, fun _ hts ht => ⟨ht, fun a ha hb => hs a (hts ha) (hts hb)⟩⟩

instance : DecidablePred (· ∈ octahedron.faces) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ ∀ a ∈ s, a.opposite ∉ s))

/-- The points of the picture: the octahedron seen from near one face, which is the outer
triangle. -/
def Pole.position : Pole → ℚ × ℚ
  | east => (12, 0)
  | north => (6, 10)
  | top => (0, 0)
  | west => (9 / 2, 9 / 2)
  | south => (6, 3 / 2)
  | bottom => (15 / 2, 9 / 2)

/-- The names of the corners, in the order of the type. -/
def poleNames : List String := ["$x$", "$y$", "$z$", "$-x$", "$-y$", "$-z$"]

/-- The border of the octahedron. The outer triangle is a face too. -/
@[figure] def octahedronFigure : Picture ℚ where
  title := "The border of the octahedron as an abstract simplicial complex"
  elems := [(octahedron.toComplex Pole.position poleNames).draw]

/-- A ring of twelve triangles between two hexagons, with a tail of two edges. The vertices `0` to
`5` are those of the outer hexagon, and `6` to `11` those of the inner one. -/
def band : SimplicialComplex where
  points := [(8, 0), (4, 7), (-4, 7), (-8, 0), (-4, -7), (4, -7),
    (7 / 2, 2), (0, 4), (-7 / 2, 2), (-7 / 2, -2), (0, -4), (7 / 2, -2), (12, 2), (15, -1)]
  facets := [[0, 1, 6], [1, 2, 7], [2, 3, 8], [3, 4, 9], [4, 5, 10], [0, 5, 11],
    [1, 6, 7], [2, 7, 8], [3, 8, 9], [4, 9, 10], [5, 10, 11], [0, 6, 11], [0, 12], [12, 13]]

/-- The ring as a picture. -/
@[figure] def bandFigure : Picture ℚ where
  title := "A geometric simplicial complex"
  elems := [band.draw]

/-- The pictures of simplicial complexes, by the names of their files. -/
def simplicialFigures : List (String × (Picture.DrawOptions → Picture.Drawing)) :=
  [("octahedron", (octahedronFigure.drawing ·)), ("geometric-complex", (bandFigure.drawing ·))]

end PILeanMathlib.Examples
