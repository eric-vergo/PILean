/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology
import PILean.Picture
import PILean.Trust.Attr

/-!
# The gallery of pictures of topology

A picture for each kind of `PILean.Topology`. The golden files are in
`examples/` (`picture-topology-*`), and `PILeanTest.Topology` has the checks.

## Main definitions

* `trefoilAndEight`, `knotTable`, `torusKnots`, `moves`, `braidAndClosure`, `polygons`, `surfaces`,
  `cobordisms`, `coverings`, `circleCovers`, `starAndLink`, `subdivision`.
* `pictures`: the pictures with the names of their files. `dataChecks`: the checks of the data.
-/

namespace PILeanTest.TopologyPictures

open PILean PILean.Picture PILean.Topology

/-- The two simplest knots. -/
@[figure illustration]
def trefoilAndEight : Picture Rat where
  title := "The trefoil and the figure-eight knot"
  description := "Two knot diagrams side by side. The trefoil has three crossings and the \
    figure-eight knot has four. At each crossing the strand below is cut."
  elems :=
    [ trefoil.draw,
      figureEight.draw |>.shift (5, 0),
      node "" "$3_1$" |>.pos at(0, -5 / 2),
      node "" "$4_1$" |>.pos at(5, -5 / 2) ]

/-- The table of knots and links. -/
@[figure illustration]
def knotTable : Picture Rat where
  title := "Knots and links with up to seven crossings"
  description := "A table of 32 diagrams in five rows: the fourteen prime knots with three to \
    seven crossings, and then eighteen links with two to seven crossings."
  width := 640
  elems := (List.range linkTable.length).flatMap fun k =>
    let ((c, n, i), d) := linkTable.getD k default
    let x : Rat := 5 * (k % 7 : Nat)
    let y : Rat := -6 * (k / 7 : Nat)
    let name := if n = 1 then s!"${c}_\{{i}}$" else s!"${c}^\{{n}}_\{{i}}$"
    [ d.draw (gap := 5 / 2) (palette := if n = 1 then [] else strandInks) |>.shift (x, y),
      node "" name |>.pos at(x, y - 13 / 5) ]

/-- Torus knots and a torus link. -/
@[figure illustration]
def torusKnots : Picture Rat where
  title := "Torus knots of the types (2, 5), (3, 4) and (3, 5), and the torus link (3, 3)"
  description := "Four diagrams of curves that wind round a center, seen from above the torus."
  width := 560
  elems :=
    [ (torusKnot 2 5).draw,
      (torusKnot 3 4).draw |>.shift (33 / 5, 0),
      (torusKnot 3 5).draw (arrows := true) |>.shift (14, 0),
      (torusKnot 3 3).draw (palette := strandInks) |>.shift (107 / 5, 0) ]

/-- The three Reidemeister moves. -/
@[figure illustration]
def moves : Picture Rat where
  title := "The Reidemeister moves"
  description := "Three pairs of diagrams with an arrow in both directions between them: a kink \
    and a strand without it, two strands that cross two times and two strands apart, and a strand \
    on the two sides of a crossing."
  width := 480
  elems :=
    [ reidemeister1.draw,
      reidemeister2.draw (palette := strandInks) |>.shift (7, 0),
      reidemeister3.draw (palette := strandInks) |>.shift (14, 0) ]

/-- A braid on three strands and its closure. -/
@[figure illustration]
def braidAndClosure : Picture Rat where
  title := "A braid and its closure"
  description := "On the left a braid on three strands with four crossings, in three colors. On \
    the right the same braid with arcs that join its bottom to its top, which is one closed curve."
  elems :=
    let w : BraidWord 3 := (σ 1 * (σ 2)⁻¹) ^ 2
    [ w.draw (palette := strandInks),
      node "" "$(\\sigma_1\\sigma_2^{-1})^2$" |>.pos at(1, -9 / 2),
      w.closure.draw |>.shift (9 / 2, 0) ]

/-- The torus, the Klein bottle, the projective plane and the surface of genus 2. -/
@[figure illustration]
def polygons : Picture Rat where
  title := "Polygons with identified edges"
  description := "Three squares and an octagon with arrows on their edges. Edges with one name and \
    one color are identified along their arrows: the torus, the Klein bottle, the projective \
    plane and the surface of genus 2."
  width := 560
  elems :=
    [ EdgeWord.torus.draw,
      EdgeWord.kleinBottle.draw |>.shift (15 / 4, 0),
      EdgeWord.projectivePlane.draw |>.shift (15 / 2, 0),
      (EdgeWord.orientableWord 2).draw |>.shift (23 / 2, 0) ]

/-- Closed surfaces. -/
@[figure illustration]
def surfaces : Picture Rat where
  title := "Closed surfaces"
  description := "Line drawings of the sphere, the torus with a meridian and a longitude, the \
    surface of genus 2, and a surface with one handle and one crosscap."
  width := 560
  elems :=
    [ (genus 2).draw (tint := some (.accent 0)) |>.shift (17 / 2, 0),
      sphere.draw,
      torusSurface.draw (curves := true) |>.shift (7 / 2, 0),
      (genus 1 + { handles := 0, crosscaps := 1 }).draw |>.shift (15, 0) ]

/-- The relation of Frobenius: three connected surfaces between two circles and two circles. -/
@[figure illustration]
def cobordisms : Picture Rat where
  title := "The Frobenius relation"
  description := "Three surfaces from two circles at the top to two circles at the bottom, with \
    signs of equality between them."
  width := 480
  elems :=
    [ ((split + cylinder) >>> (cylinder + merge)).draw (cuts := true),
      node "" "$=$" |>.pos at(3, -8 / 5),
      (merge >>> split).draw (cuts := true) |>.shift (26 / 5, 0),
      node "" "$=$" |>.pos at(37 / 5, -8 / 5),
      ((cylinder + split) >>> (merge + cylinder)).draw (cuts := true) |>.shift (52 / 5, 0) ]

/-- Two coverings of the figure eight: one that is regular and one that is not. -/
@[figure illustration]
def coverings : Picture Rat where
  title := "Two coverings of a wedge of two circles"
  description := "Two graphs with arrows in two colors, each above a wedge of two circles a and b. \
    The first graph has six vertices, the second one has three."
  elems :=
    [ ({ sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]],
         points := [(0, 9 / 5), (8 / 5, -9 / 10), (-8 / 5, -9 / 10),
           (0, 4 / 5), (7 / 10, -2 / 5), (-7 / 10, -2 / 5)] } : RoseCover).draw (bend := 1 / 10),
      ({ sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] } : RoseCover).draw |>.shift (5, 0) ]

/-- The coverings of the circle, and an evenly covered disk. -/
@[figure illustration]
def circleCovers : Picture Rat where
  title := "Coverings of the circle and an evenly covered disk"
  description := "On the left a closed curve that goes three times round above a circle, in the \
    middle a helix above a circle, on the right a stack of three disks above a disk."
  width := 520
  elems :=
    [ drawCircleCover 3,
      drawHelix 3 |>.shift (11 / 2, -2),
      drawEvenlyCovered 3 |>.shift (9, -2) ]

/-- The star and the link of a vertex. -/
@[figure illustration]
def starAndLink : Picture Rat where
  title := "The star and the link of a vertex"
  description := "Triangles in the plane round the vertex v, with a gray triangle and an edge on \
    the right. The triangles and edges at v are blue, and the edges opposite to v are orange."
  elems :=
    let K : SimplicialComplex :=
      { points := [(0, 0), (2, 0), (1, 7 / 4), (-1, 7 / 4), (-2, 0), (-1, -7 / 4), (1, -7 / 4),
          (3, 7 / 4), (4, 0)]
        facets := [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 6], [0, 1, 6], [1, 2, 7],
          [1, 8]]
        names := ["$v$"] }
    [ K.draw [(K.closedStar [0], .accent 0), (K.linkOf [0], .accent 1)] ]

/-- A complex and its barycentric subdivision. -/
@[figure illustration]
def subdivision : Picture Rat where
  title := "A complex and its barycentric subdivision"
  description := "Two triangles with a common edge, and the same region cut into twelve triangles."
  elems :=
    let K : SimplicialComplex :=
      { points := [(0, 0), (3, 0), (3 / 2, 5 / 2), (9 / 2, 5 / 2)]
        facets := [[0, 1, 2], [1, 2, 3]] }
    [ K.draw, K.barycentric.draw |>.shift (6, 0) ]

/-- The data of the pictures, computed. -/
def dataChecks : Array (String × Bool) :=
  #[("the data of `trefoilAndEight`",
      decide (trefoil.problems = [] ∧
        figureEight.problems = [] ∧
        trefoil.signs = [1, 1, 1] ∧
        figureEight.crossingNumber = 4 ∧
        figureEight.writhe = 0 ∧
        trefoil.alternating = true ∧
        figureEight.alternating = true ∧
        trefoil.jones.terms = [(2, 1), (6, 1), (8, -1)] ∧
        figureEight.jones.terms = [(-4, 1), (-2, -1), (0, 1), (2, -1), (4, 1)])),
    ("the data of `torusKnots`",
      decide ((torusKnot 2 5).signs = List.replicate 5 1 ∧
        (torusKnot 3 4).signs = List.replicate 8 1 ∧
        (torusKnot 3 5).signs = List.replicate 10 1 ∧
        (torusKnot 3 3).signs = List.replicate 6 1 ∧
        [torusKnot 2 5, torusKnot 3 4, torusKnot 3 5, torusKnot 3 3].map (·.strands.length) =
          [1, 1, 1, 3] ∧
        (torusKnot 3 3).linking 0 1 = 1 ∧
        (torusKnot 3 3).linking 1 2 = 1 ∧
        (torusKnot 3 3).linking 0 2 = 1)),
    ("the data of `moves`",
      decide (reidemeister1.SameEnds ∧
        reidemeister2.SameEnds ∧
        reidemeister3.SameEnds ∧
        reidemeister2.before.tangleBracket = reidemeister2.after.tangleBracket ∧
        reidemeister3.before.tangleBracket = reidemeister3.after.tangleBracket)),
    ("the data of `braidAndClosure`",
      decide ((braid 3 [1, -2, 1, -2]).HasCrossings (braid 3 [1, -2, 1, -2]).diagram ∧
        (braid 3 [1, -2, 1, -2]).HasCrossings (braid 3 [1, -2, 1, -2]).closure ∧
        (braid 3 [1, -2, 1, -2]).perm = [1, 2, 0] ∧
        (braid 3 [1, -2, 1, -2]).closure.strands.length = 1 ∧
        (braid 3 [1, -2, 1, -2]).closure.jones = figureEight.jones)),
    ("the data of `polygons`",
      decide (EdgeWord.torus.edges = [("a", true), ("b", true), ("a", false), ("b", false)] ∧
        EdgeWord.kleinBottle.edges = [("a", true), ("b", true), ("a", false), ("b", true)] ∧
        EdgeWord.projectivePlane.edges = [("a", true), ("b", true), ("a", true), ("b", true)] ∧
        [EdgeWord.torus, .kleinBottle, .projectivePlane, .orientableWord 2].map
          (fun w => (w.vertices, w.euler, w.orientable)) =
          [(1, 0, true), (1, 0, false), (2, 1, false), (1, -2, true)])),
    ("the data of `surfaces`",
      decide ([sphere, torusSurface, genus 2, genus 1 + { handles := 0, crosscaps := 1 }].map
          (fun s => (s.holes.length, s.marks.length, s.euler)) =
          [(0, 0, 2), (1, 0, 0), (2, 0, -2), (1, 1, -1)])),
    ("the data of `cobordisms`",
      decide (((split + cylinder) >>> (cylinder + merge)).genus? = some 0 ∧
        (merge >>> split).genus? = some 0 ∧
        ((cylinder + split) >>> (merge + cylinder)).genus? = some 0)),
    ("the data of `coverings`",
      decide (
        ({ sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]] } :
          RoseCover).IsCovering ∧
        ({ sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]] } : RoseCover).connected ∧
        ({ sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]] } :
          RoseCover).deck.length = 6 ∧
        ({ sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]] } : RoseCover).regular ∧
        ({ sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] } : RoseCover).IsCovering ∧
        ({ sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] } : RoseCover).connected ∧
        ({ sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] } : RoseCover).deck = [[0, 1, 2]])),
    ("the data of `starAndLink`",
      decide (
        let K : SimplicialComplex :=
          { points := [(0, 0), (2, 0), (1, 7 / 4), (-1, 7 / 4), (-2, 0), (-1, -7 / 4), (1, -7 / 4),
              (3, 7 / 4), (4, 0)]
            facets := [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 6], [0, 1, 6], [1, 2, 7],
              [1, 8]]
            names := ["$v$"] }
        K.problems = [] ∧
          K.overlaps = [] ∧
          (K.star [0]).length = 13 ∧
          K.linkOf [0] = [[1], [2], [3], [4], [5], [6],
            [1, 2], [1, 6], [2, 3], [3, 4], [4, 5], [5, 6]])),
    ("the data of `subdivision`",
      decide (
        let K : SimplicialComplex :=
          { points := [(0, 0), (3, 0), (3 / 2, 5 / 2), (9 / 2, 5 / 2)]
            facets := [[0, 1, 2], [1, 2, 3]] }
        K.problems = [] ∧
          K.barycentric.problems = [] ∧
          K.fVector = [4, 5, 2] ∧
          K.barycentric.fVector = [11, 22, 12] ∧
          K.euler = 1 ∧
          K.barycentric.euler = 1 ∧
          K.barycentric.overlaps = []))]

/-- The pictures with the names of their files in `examples/`. -/
def pictures : List (String × Picture Rat) :=
  [("topology-knots", trefoilAndEight), ("topology-knot-table", knotTable),
    ("topology-torus-knots", torusKnots), ("topology-moves", moves),
    ("topology-braid", braidAndClosure), ("topology-polygons", polygons),
    ("topology-surfaces", surfaces), ("topology-cobordisms", cobordisms),
    ("topology-coverings", coverings), ("topology-circle-covers", circleCovers),
    ("topology-star-link", starAndLink), ("topology-subdivision", subdivision)]

end PILeanTest.TopologyPictures
