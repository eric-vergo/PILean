/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Topology
import PILean.Trust.Attr

/-!
# Pictures of topology and Mathlib's objects: the pictures

The pictures, built from plain data with PILean only: this module imports nothing from Mathlib, so
the program that draws them does not contain it. `PILeanMathlib.Examples.Topology` draws the same
pictures from Mathlib's permutations, groups, free groups and quandles, and proves what they show.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.Topology

/-! ### Coverings -/

/-- The covering with three sheets where `a` permutes the sheets in a cycle and `b` exchanges the
sheets 0 and 1. -/
def threeSheets : RoseCover := { sheets := 3, perms := [[1, 2, 0], [1, 0, 2]] }

/-- The names of its sheets. -/
def threeNames : List String := ["$0$", "$1$", "$2$"]

/-- The covering whose sheets are the six elements `r⁰, r¹, r², s, sr, sr²` of the dihedral group,
with `a` as `r` and `b` as `s`. The three rotations are on the outer triangle. -/
def sixSheets : RoseCover :=
  { sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]]
    points := [(0, 9 / 5), (8 / 5, -9 / 10), (-8 / 5, -9 / 10),
      (0, 4 / 5), (7 / 10, -2 / 5), (-7 / 10, -2 / 5)] }

/-- The names of the six sheets, with their places. -/
def sheetNames : List (Elem Rat) :=
  [ node "" "$r^0$" |>.pos at(0, 11 / 5),
    node "" "$r^1$" |>.pos at(2, -11 / 10),
    node "" "$r^2$" |>.pos at(-2, -11 / 10),
    node "" "$sr^0$" |>.pos at(2 / 5, 9 / 10),
    node "" "$sr^1$" |>.pos at(1 / 2, -4 / 5),
    node "" "$sr^2$" |>.pos at(-1 / 2, -4 / 5) ]

/-- Two coverings of a wedge of two circles, from permutations and from a group. -/
@[figure]
def groupCoverings : Picture Rat where
  title := "Coverings from permutations and from the dihedral group"
  description := "Two graphs with arrows in two colors, each above a wedge of two circles a and b. \
    The first graph has three vertices, 0, 1 and 2. The second one has six, on two triangles, with \
    the names of the elements of the dihedral group."
  elems :=
    [ threeSheets.draw (sheetNames := threeNames),
      sixSheets.draw (bend := 1 / 10) |>.shift (6, 0),
      (Elem.scope {} sheetNames).shift (6, 0) ]

/-! ### Braids -/

/-- The left side of the braid relation. -/
def braidLHS : BraidWord 3 := braid 3 [1, 2, 1]

/-- The right side of the braid relation. -/
def braidRHS : BraidWord 3 := braid 3 [2, 1, 2]

/-- A braid on four strands. -/
def freeBraid : BraidWord 4 := braid 4 [1, -2, 3, -2, 1]

/-- The two sides of the braid relation, which are equal in the braid group, and the braid of a
word. -/
@[figure]
def braidWords : Picture Rat where
  title := "Words of a free group as braids, and the braid relation"
  description := "Two braids on three strands in three colors with an equals sign between them: \
    they are equal in the braid group. And a braid on four strands with five crossings."
  elems :=
    [ braidLHS.draw (palette := strandInks),
      node "" "$=$" |>.pos at(3, -3 / 2),
      braidRHS.draw (palette := strandInks) |>.shift (4, 0),
      node "" "$\\sigma_1\\sigma_2\\sigma_1=\\sigma_2\\sigma_1\\sigma_2$" |>.pos at(3, -19 / 4),
      freeBraid.draw (palette := strandInks) |>.shift (8, 1),
      node "" "$\\sigma_1\\sigma_2^{-1}\\sigma_3\\sigma_2^{-1}\\sigma_1$"
        |>.pos at(19 / 2, -19 / 4) ]

/-! ### Relators -/

/-- The relator `a b a⁻¹ b`. -/
def kleinWord : EdgeWord := ⟨[("a", true), ("b", true), ("a", false), ("b", true)]⟩

/-- The relator `a³`. -/
def cubeWord : EdgeWord := ⟨[("a", true), ("a", true), ("a", true)]⟩

/-- The relator `[a, b] [c, d]`. -/
def genusTwoWord : EdgeWord :=
  ⟨[("a", true), ("b", true), ("a", false), ("b", false),
    ("c", true), ("d", true), ("c", false), ("d", false)]⟩

/-- Three words of a free group as the boundaries of polygons. -/
@[figure]
def relators : Picture Rat where
  title := "Relators as polygons"
  description := "A square, a triangle and an octagon with named arrows on their edges, which read \
    the words below them."
  width := 480
  elems :=
    [ kleinWord.draw,
      node "" "$aba^{-1}b$" |>.pos at(0, -2),
      cubeWord.draw |>.shift (4, 0),
      node "" "$a^3$" |>.pos at(4, -2),
      genusTwoWord.draw |>.shift (8, 0),
      node "" "$[a,b][c,d]$" |>.pos at(8, -2) ]

/-! ### Colorings -/

/-- The colors of the three arcs of the trefoil. -/
def trefoilColors : List Nat := [0, 1, 2]

/-- The colors of the four arcs of the figure-eight knot, modulo 5. -/
def eightColors : List Nat := [1, 3, 2, 0]

/-- The ink of a color. -/
def colorInk (c : Nat) : Ink := .series c

/-- The number of a color at a place beside its arc. -/
def colorName (c : Nat) (x y : Rat) : Elem Rat := node "" s!"${c}$" |>.pos at(x, y)

/-- The trefoil in three colors and the figure-eight knot in four of five colors. -/
@[figure]
def knotColorings : Picture Rat where
  title := "Colorings of two knots"
  description := "A trefoil whose three arcs have three colors, and a figure-eight knot whose four \
    arcs have four colors. The number of each color is beside its arc."
  elems :=
    [ trefoil.drawColored fun i => colorInk (trefoilColors.getD i 0),
      figureEight.drawColored (fun i => colorInk (eightColors.getD i 0)) |>.shift (5, 0),
      colorName 0 (9 / 4) (4 / 5), colorName 1 0 (-11 / 5), colorName 2 (-9 / 4) (4 / 5),
      colorName 1 (41 / 10) 1, colorName 3 (71 / 10) 1, colorName 2 (29 / 10) (9 / 10),
      colorName 0 5 (-47 / 20),
      node "" "$\\mathbb{Z}/3$" |>.pos at(0, -3), node "" "$\\mathbb{Z}/5$" |>.pos at(5, -3) ]

/-- The pictures of this module with the names of their files. -/
def topologyPictures : Array (String × Picture Rat) :=
  #[("group-coverings", groupCoverings), ("braid-words", braidWords), ("relators", relators),
    ("knot-colorings", knotColorings)]

end PILeanMathlib.Examples
