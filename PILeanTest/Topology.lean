/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.TopologyPictures
import PILeanTest.PictureRender

/-!
# Checks of the pictures of topology

The checks of `PILean.Topology`. The knots and links of the table are compared with their known
Jones polynomials and determinants (`known`), which are typed here and not computed. The last
group plants a defect in each kind of data, and the check that names the defect must find it.

## Main definitions

* `known`: the Jones polynomials of the knots and the determinants of the links of the table.
* `checks`: the checks, by name. `goldenChecks`: the files of the gallery in `examples/`.

## Changes to the library that the checks catch

* `Crossing.sign` with the opposite sign: "each letter is a crossing at its place with
  its sign".
* `LinkDiagram.smoothCorner` with the two smoothings exchanged: "the first move
  multiplies the bracket by -A³ and adds the sign of the kink to the writhe".
* `Letter.place` without the exchange: "the closure and the ring have a component for each cycle,
  and one Jones polynomial".
* `EdgeWord.corners` that glues the end of an edge to the start of the other one, and
  `EdgeWord.orientable` with the opposite test: "the surfaces of the words with a name".
* The inverse of an `EdgeWord` that is the word: "the inverse of a word, and the inverse of the
  inverse".
* `EdgeWord.edgeCurve` that ignores the exponent: "the curve of an edge goes between its corners
  along its arrow".
* `ClosedSurface.euler` with one for each handle: "the normal form
  has the Euler characteristic and the orientability of the surface".
* The sum of two `ClosedSurface`s without the crosscaps of the first one: "the Euler characteristic
  of a connected sum is 2 less than the sum".
* `Cobordism.merged` that joins a circle to itself: "the data of `cobordisms`".
* `Cobordism.join` whose exchange does nothing: "the exchange decides which circles a merger joins".
* `SimplicialComplex.linkOf` with the vertices of the simplex: "the star and the link of an edge".
* `SimplicialComplex.chains` in the opposite order: "the subdivision keeps the Euler characteristic,
  and its triangles do not overlap".
* `SimplicialComplex.problems` that looks for a flat triangle only among the facets: "a flat
  triangle in a facet with four vertices is a problem".
* `SimplicialComplex.lastOnly` that keeps all faces: "a face with two inks has the last one".
* `helixTilt` of `3 / 20`: "the helix goes up everywhere, and not only a little".
* `RoseCover.liftCurve` that ends at another sheet: "the curve of a lift goes from its sheet to the
  next one".
* `RoseCover.bendFactor` with one absolute value for two circles: "lifts
  of different circles bend by different amounts", and "no lift of a covering covers another one".
* `RoseCover.baseTurn` that does not turn the wedge of four circles: "no name of a circle is on the
  arrow of the projection".
* `RoseCover.tipsEarly` that is always false: "the tips of the lifts of one circle are apart".
* `RoseCover.tipsApart` that compares two opposite lifts: "short lifts in opposite directions keep
  their tips side by side", and the golden files of the coverings.
* `RoseCover.autoBend` that is always `1 / 5`: "with everything automatic, no lift of a shift over
  3 to 12 sheets meets a third sheet".
* `RoseCover.circleNames` that stops after four names: "each circle of the wedge has a name of its
  own, from the fifth one on too".
* `EdgeWord.draw` without the dashes of the second round: "edges with different names look
  different, for eighteen names".
-/

namespace PILeanTest.Topology

open PILean PILean.Picture PILean.Topology

/-! ### Given diagrams -/

/-- Diagrams, braids and complexes that are given. -/
def givenChecks : Array (String × Bool) :=
  #[("the points of `circlePoint` are on the unit circle, exact at the quarter turns",
      (List.range 97).all (fun k =>
        let p := circlePoint ((k : Rat) / 48 - 1)
        p.1 * p.1 + p.2 * p.2 == 1) && circlePoint (1 / 4) == (0, 1)),
    ("the first move multiplies the bracket by -A³ and adds the sign of the kink to the writhe",
      reidemeister1.after.tangleBracket == [([(0, 1)], 1)] &&
        reidemeister1.before.tangleBracket == [([(0, 1)], .monomial 3 (-1))] &&
        reidemeister1.before.writhe == 1 &&
        reidemeister1.mirror.before.tangleBracket == [([(0, 1)], .monomial (-3) (-1))] &&
        reidemeister1.mirror.before.writhe == -1),
    ("the second and the third move keep the bracket and the writhe",
      [reidemeister2, reidemeister3].all fun m =>
        m.before.tangleBracket == m.after.tangleBracket && m.before.writhe == m.after.writhe),
    ("the coefficients of a sum of polynomials are the sums, and none of its terms is zero",
      let p : Laurent := ⟨[(-3, 2), (0, -1), (4, 5)]⟩
      let q : Laurent := ⟨[(-5, 1), (-3, -2), (0, 3), (1, 7), (4, -5), (6, 1)]⟩
      ((List.range 17).all fun k =>
        let e := (k : Int) - 8
        (p + q).coeff e == p.coeff e + q.coeff e) &&
        (p + q).terms == [(-5, 1), (0, 2), (1, 7), (6, 1)] && p + q == q + p),
    ("the mirror image of the mirror image is the diagram", trefoil.mirror.mirror == trefoil),
    ("the trefoil has one Jones polynomial in three drawings, and its mirror image another one",
      decide (trefoil.jones = (torusKnot 2 3).jones ∧
          trefoil.jones = (σ 1 ^ 3 : BraidWord 2).closure.jones ∧
          trefoil.mirror.jones ≠ trefoil.jones)),
    ("the two sides of a braid relation close to links with one bracket",
      decide ((σ 1 * σ 2 * σ 1 : BraidWord 3).diagram.tangleBracket =
          (σ 2 * σ 1 * σ 2 : BraidWord 3).diagram.tangleBracket)),
    ("a wrong closure does not have the crossings of the word",
      decide (
        let w : BraidWord 3 := braid 3 [1, -2, 1, -2]
        w.HasCrossings w.closure ∧ ¬ w.HasCrossings w.closure.mirror ∧
          ¬ w.HasCrossings (braid 3 [1, 1, -2, -2]).closure ∧
          ¬ w.HasCrossings (braid 3 [-2, 1, -2, 1]).closure ∧
          ¬ w.HasCrossings (braid 3 [2, -1, 2, -1]).diagram)),
    ("the Borromean rings are not linked in pairs, and have the determinant 16",
      decide (borromeanRings.linking 0 1 = 0 ∧ borromeanRings.linking 0 2 = 0 ∧
          borromeanRings.linking 1 2 = 0 ∧ borromeanRings.determinant = 16)),
    ("a tetrahedron and its subdivision have the Euler characteristic 2",
      decide (
        let K : SimplicialComplex :=
          { points := [(0, 0), (4, 0), (2, 3), (2, 1)],
            facets := [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] }
        K.fVector = [4, 6, 4] ∧ K.euler = 2 ∧ K.barycentric.fVector = [14, 36, 24] ∧
          K.barycentric.euler = 2 ∧ K.linkOf [0] = [[1], [2], [3], [1, 2], [1, 3], [2, 3]])),
    ("a face with two inks has the last one",
      SimplicialComplex.lastOnly [([[0], [0, 1]], .ink), ([[0], [2]], .accent 0)] ==
        [([[0, 1]], .ink), ([[0], [2]], .accent 0)]),
    ("lifts of different circles bend by different amounts",
      (List.range 40).all fun g => (List.range g).all fun h =>
        RoseCover.bendFactor g != RoseCover.bendFactor h &&
          RoseCover.bendFactor g != -RoseCover.bendFactor h)]

/-! ### The table -/

/-- The Jones polynomials of the knots of the table, as the least power of `t` and the coefficients
from there, for the mirror images that Rolfsen's table draws; then the determinants of the links. -/
def known : List ((Nat × Nat) × Int × List Int) × List ((Nat × Nat × Nat) × Nat) :=
  ([((3, 1), -4, [-1, 1, 0, 1]), ((4, 1), -2, [1, -1, 1, -1, 1]),
    ((5, 1), -7, [-1, 1, -1, 1, 0, 1]), ((5, 2), -6, [-1, 1, -1, 2, -1, 1]),
    ((6, 1), -4, [1, -1, 1, -2, 2, -1, 1]), ((6, 2), -5, [1, -2, 2, -2, 2, -1, 1]),
    ((6, 3), -3, [-1, 2, -2, 3, -2, 2, -1]), ((7, 1), -10, [-1, 1, -1, 1, -1, 1, 0, 1]),
    ((7, 2), -8, [-1, 1, -1, 2, -2, 2, -1, 1]), ((7, 3), 2, [1, -1, 2, -2, 3, -2, 1, -1]),
    ((7, 4), 1, [1, -2, 3, -2, 3, -2, 1, -1]), ((7, 5), -9, [-1, 2, -3, 3, -3, 3, -1, 1]),
    ((7, 6), -6, [-1, 2, -3, 4, -3, 3, -2, 1]), ((7, 7), -3, [-1, 3, -3, 4, -4, 3, -2, 1])],
    [((2, 2, 1), 2), ((4, 2, 1), 4), ((5, 2, 1), 8), ((6, 2, 1), 6), ((6, 2, 2), 10),
      ((6, 2, 3), 12), ((6, 3, 1), 12), ((6, 3, 2), 16), ((6, 3, 3), 4), ((7, 2, 1), 14),
      ((7, 2, 2), 18), ((7, 2, 3), 16), ((7, 2, 4), 16), ((7, 2, 5), 20), ((7, 2, 6), 24),
      ((7, 2, 7), 4), ((7, 2, 8), 8), ((7, 3, 1), 20)])

/-- The terms of a polynomial in `t` in the exponents of its square root. -/
def inRoot (low : Int) (cs : List Int) : List (Int × Int) :=
  ((List.range cs.length).map fun (k : Nat) => (2 * (low + (k : Nat)), cs.getD k 0)).filter
    (·.2 ≠ 0)

/-- The component number `i` of a link alone: its crossings with the others are no crossings. -/
def component (d : LinkDiagram) (i : Nat) : LinkDiagram :=
  let stops := (d.strands.getD i default).stops
  .ofLoop <| stops.map fun p =>
    if (stops.filter (·.at_ = p.at_)).length = 2 then p else { p with level := .plain }

/-- The checks of the table. -/
def tableChecks : Array (String × Bool) :=
  let ds := linkTable
  let (knots, links) := known
  #[("the table has the 14 prime knots and 18 links, with their names", ds.map (·.1) == linkNames &&
      linkNames.length == 32 && linkNames.eraseDups.length == 32),
    ("no diagram of the table has a problem", ds.all (·.2.problems.isEmpty)),
    ("each diagram has the crossings and the components of its name",
      ds.all fun ((c, n, _), d) => d.crossingNumber == c && d.strands.length == n),
    ("no strands of the table meet away from the crossings", ds.all (·.2.strayMeetings.isEmpty)),
    ("the diagrams alternate, except 6³₃, 7²₇ and 7²₈", ds.all fun (n, d) =>
      d.alternating == !([(6, 3, 3), (7, 2, 7), (7, 2, 8)].contains n)),
    ("the knots have the known Jones polynomials", knots.length == 14 &&
      knots.all fun ((c, k), low, cs) =>
        match ds.lookup (c, 1, k) with
        | some d => d.jones.terms == inRoot low cs
        | none => false),
    ("the links have the known determinants", links.length == 18 && links.all fun (n, m) =>
      (ds.lookup n).any (·.determinant == m)),
    -- the two have one determinant; 7²₃ is a link with two bridges, so its components are unknots
    ("7²₄ has a trefoil as a component, and 7²₃ has none", [((7, 2, 3), 0), ((7, 2, 4), 1)].all
      fun (n, k) => (ds.lookup n).any fun d =>
        ((List.range 2).map (component d)).countP (fun c => c.determinant == 3) == k &&
          ((List.range 2).map (component d)).countP (fun c => c.jones == 1) == 2 - k),
    ("the diagrams are in a square of the side 4 with its middle at 0", ds.all fun (_, d) =>
      d.strands.all fun s => s.stops.all fun p =>
        -2 ≤ p.at_.1 && p.at_.1 ≤ 2 && -2 ≤ p.at_.2 && p.at_.2 ≤ 2)]

/-! ### Braids -/

/-- Braid words for the checks. -/
def words : List ((n : Nat) × BraidWord n) :=
  [⟨2, 1⟩, ⟨2, σ 1⟩, ⟨2, (σ 1)⁻¹⟩, ⟨2, σ 1 ^ 5⟩, ⟨3, (σ 1 * (σ 2)⁻¹) ^ 2⟩,
    ⟨3, braid 3 [1, 1, 2, -1]⟩,
    ⟨4, braid 4 [1, -3, 2, 2, -1]⟩, ⟨4, torusWord 4 3⟩, ⟨5, braid 5 [1, 2, 3, 4]⟩,
    ⟨5, braid 5 [4, -3, 2, -1, 3]⟩]

/-- The checks of braids. -/
def braidChecks : Array (String × Bool) :=
  #[("each letter is a crossing at its place with its sign: the braid, the closure and the ring",
      words.all fun ⟨_, w⟩ => decide (w.HasCrossings w.diagram) &&
        decide (w.HasCrossings w.closure) &&
        decide (w.HasCrossingsAt (fun a k => w.ringAt a k) w.ring)),
    ("the mirror image and the diagram of another word do not have the crossings of a word",
      words.all fun ⟨n, w⟩ => w.letters.isEmpty ||
        !decide (w.HasCrossings w.closure.mirror) && !decide (w.HasCrossings (w⁻¹).diagram) &&
        !decide (w.HasCrossings (w * w).diagram) &&
        !decide (w.HasCrossings (1 : BraidWord n).diagram)),
    ("the strands of a braid meet at the letters alone", words.all fun ⟨_, w⟩ =>
      w.diagram.strayMeetings.isEmpty && w.closure.strayMeetings.isEmpty &&
        w.ring.strayMeetings.isEmpty),
    ("the strands end at the places of the permutation", words.all fun ⟨n, w⟩ =>
      w.diagram.strands.map (fun s => (s.stops.getLast?.map (·.at_.1)).getD (-1)) ==
        w.perm.map (fun (k : Nat) => (k : Rat)) && w.perm.length == n),
    ("the closure and the ring have a component for each cycle, and one Jones polynomial",
      words.all fun ⟨_, w⟩ => w.closure.strands.length == w.cycles.length &&
        w.ring.strands.length == w.cycles.length && w.closure.jones == w.ring.jones),
    ("the cycles have each strand one time", words.all fun ⟨n, w⟩ =>
      w.cycles.flatten.length == n && (List.range n).all w.cycles.flatten.contains),
    ("a word and its inverse are trivial", words.all fun ⟨n, w⟩ =>
      (w * w⁻¹).perm == List.range n && (w * w⁻¹).writhe == 0),
    ("the two sides of each relation have one permutation and one writhe",
      [((σ 1 * σ 3 : BraidWord 5), (σ 3 * σ 1 : BraidWord 5)), (σ 1 * σ 4, σ 4 * σ 1),
        (σ 2 * σ 4, σ 4 * σ 2), (σ 1 * σ 2 * σ 1, σ 2 * σ 1 * σ 2),
        (σ 2 * σ 3 * σ 2, σ 3 * σ 2 * σ 3), (σ 3 * σ 4 * σ 3, σ 4 * σ 3 * σ 4)].all fun (u, v) =>
          u.perm == v.perm && u.writhe == v.writhe),
    ("the strands of a product go through the first word and then through the second one",
      let u : BraidWord 5 := braid 5 [1, 2, 3, 4]
      let v : BraidWord 5 := braid 5 [4, -3, 2, -1, 3]
      (u * v).perm == u.perm.map v.place && (u * v).writhe == 5 && u⁻¹.writhe == -4 &&
        u⁻¹.letters == (braid 5 [-4, -3, -2, -1] : BraidWord 5).letters),
    ("torus knots: (p - 1) q positive crossings and gcd p q components",
      [(2, 1), (2, 2), (2, 3), (2, 4), (2, 7), (3, 2), (3, 4), (3, 5), (3, 6), (4, 3), (4, 6),
        (5, 3), (1, 1)].all fun (p, q) =>
          let d := torusKnot p q
          d.problems.isEmpty && d.signs == List.replicate ((p - 1) * q) 1 &&
            d.strands.length == Nat.gcd p q && d.strayMeetings.isEmpty),
    ("torus knots have the Jones polynomial of the closed torus word",
      [(2, 3), (2, 4), (3, 3), (3, 4), (4, 3)].all fun (p, q) =>
        (torusKnot p q).jones == (torusWord p q).closure.jones),
    ("the torus knot (3, 4) is the torus knot (4, 3)",
      (torusKnot 3 4).jones == (torusKnot 4 3).jones),
    ("the covering of the circle with n sheets is one curve with n - 1 crossings",
      [1, 2, 3, 4, 5].all fun n => let d := circleCover n
        d.problems.isEmpty && d.strands.length == 1 && d.crossingNumber == n - 1 &&
          d.strayMeetings.isEmpty && d.jones == 1),
    ("the moves have no other meetings", [reidemeister1, reidemeister2, reidemeister3].all fun m =>
      m.before.strayMeetings.isEmpty && m.after.strayMeetings.isEmpty)]

/-! ### Surfaces, polygons, cobordisms, coverings and complexes -/

/-- The checks of polygons, surfaces and cobordisms. -/
def surfaceChecks : Array (String × Bool) :=
  let edgeWords := [EdgeWord.sphere, .torus, .kleinBottle, .projectivePlane, .orientableWord 3,
    .nonorientableWord 1, .nonorientableWord 4, side "a" * side "b" * side "a" * (side "b")⁻¹,
    side "a" * side "b" * side "c" * (side "a")⁻¹ * (side "b")⁻¹ * (side "c")⁻¹]
  #[("the edges with one name are glued along their arrows", edgeWords.all fun w =>
      w.closed && decide w.Glued),
    ("the surface of a word has the Euler characteristic of the polygon", edgeWords.all fun w =>
      (w.surface?).any fun s => s.euler == w.euler && s.orientable == w.orientable),
    ("the surfaces of the words with a name",
      EdgeWord.sphere.surface? == some ⟨0, 0⟩ && EdgeWord.torus.surface? == some ⟨1, 0⟩ &&
        EdgeWord.kleinBottle.surface? == some ⟨0, 2⟩ &&
        EdgeWord.projectivePlane.surface? == some ⟨0, 1⟩ &&
        [1, 2, 3, 4, 5, 6].all fun n =>
          (EdgeWord.orientableWord n).surface? == some ⟨n, 0⟩ &&
            (EdgeWord.orientableWord n).vertices == 1 &&
            (EdgeWord.nonorientableWord n).surface? == some ⟨0, n⟩ &&
            (EdgeWord.nonorientableWord n).vertices == 1),
    ("the inverse of a word, and the inverse of the inverse",
      (EdgeWord.torus⁻¹).edges == [("b", true), ("a", true), ("b", false), ("a", false)] &&
        ((side "a" * side "b")⁻¹).edges == [("b", false), ("a", false)] &&
        edgeWords.all fun w => w⁻¹⁻¹ == w),
    ("the normal form has the Euler characteristic and the orientability of the surface",
      (List.range 5).all fun g => (List.range 5).all fun k =>
        let s : ClosedSurface := ⟨g, k⟩
        s.normal.euler == s.euler && s.normal.orientable == s.orientable),
    ("the Euler characteristic of a connected sum is 2 less than the sum",
      (List.range 5).all fun g => (List.range 5).all fun k =>
        let s : ClosedSurface := ⟨g, k⟩
        let t : ClosedSurface := ⟨k, g + 1⟩
        (s + t).euler == s.euler + t.euler - 2),
    ("the hexagon a b c a⁻¹ b⁻¹ c⁻¹ is a torus",
      (side "a" * side "b" * side "c" * (side "a")⁻¹ * (side "b")⁻¹ * (side "c")⁻¹).surface? ==
        some torusSurface),
    ("the sum of a torus and a projective plane is that of three projective planes",
      (torusSurface + ⟨0, 1⟩).normal == ⟨0, 3⟩),
    ("a torus with two boundary circles", (split >>> merge).genus? == some 1 &&
      (split >>> merge).components == 1 && (split >>> merge).euler == -2),
    ("a closed surface of genus 2 from pieces",
      (birth >>> split >>> merge >>> split >>> merge >>> death).genus? == some 2),
    ("two spheres have two components and no genus",
      ((birth + birth) >>> (death + death)).components == 2 &&
        ((birth + birth) >>> (death + death)).genus? == none),
    ("the exchange joins nothing", swap.components == 2 && (swap >>> merge).components == 1),
    ("the exchange decides which circles a merger joins",
      ((split + cylinder) >>> (cylinder + swap) >>> (merge + cylinder)).components == 1 &&
        ((split + cylinder) >>> (merge + cylinder)).components == 2),
    ("a birth after a merger is a component of its own",
      ((merge + cylinder) >>> (cylinder + cylinder + birth)).components == 3),
    ("rows of different lengths are filled with cylinders",
      ((split >>> merge) + cylinder).rows == [[.split, .cylinder], [.merge, .cylinder]]),
    ("cylinders are not connected to each other", (cylinders 4).components == 4 &&
      (cylinders 0).rows == [])]

/-- The complex of the checks: two triangles with a common edge, and an edge. -/
def complex : SimplicialComplex where
  points := [(0, 0), (2, 0), (1, 2), (3, 2), (4, 0)]
  facets := [[0, 1, 2], [1, 2, 3], [3, 4]]

/-- The checks of coverings and complexes. -/
def complexChecks : Array (String × Bool) :=
  let s3 : RoseCover := { sheets := 6, perms := [[1, 2, 0, 5, 3, 4], [3, 4, 5, 0, 1, 2]] }
  let three : RoseCover := { sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] }
  #[("the Cayley graph of the symmetric group is a regular covering", decide s3.IsCovering &&
      s3.regular && s3.deck.length == 6 && s3.rank == 7),
    ("a covering that is not regular", decide three.IsCovering && three.connected &&
      !three.regular && three.deck == [[0, 1, 2]] && three.rank == 4),
    ("a covering that is not connected",
      !({ sheets := 2, perms := [[0, 1], [0, 1]] } : RoseCover).connected),
    ("the faces of the complex", complex.problems.isEmpty && complex.overlaps.isEmpty &&
      complex.fVector == [5, 6, 2] && complex.euler == 1),
    ("the star and the link of an edge", complex.star [1, 2] == [[1, 2], [0, 1, 2], [1, 2, 3]] &&
      complex.linkOf [1, 2] == [[0], [3]]),
    ("the faces, the stars and the links are those of the definitions",
      let sets := (parts (List.range 5)).filter (· ≠ [])
      let face := fun (s : List Nat) => complex.facets.any (s.isSublist ·)
      let same := fun (xs : List (List Nat)) (p : List Nat → Bool) =>
        xs.Nodup && xs.length == sets.countP p && xs.all p
      sets.length == 31 && same complex.faces face && complex.faces.all fun s =>
        same (complex.star s) (fun t => face t && s.isSublist t) &&
          same (complex.closedStar s) (fun t => complex.facets.any fun f =>
            s.isSublist f && t.isSublist f) &&
          same (complex.linkOf s) (fun t => face t && t.all (!s.contains ·) &&
            complex.facets.any fun f => (s ++ t).all f.contains)),
    ("the closed star is the star with its faces", (complex.closedStar [3]).length == 9),
    ("the subdivision keeps the Euler characteristic, and its triangles do not overlap",
      complex.barycentric.fVector == [13, 24, 12] && complex.barycentric.euler == 1 &&
        complex.barycentric.problems.isEmpty && complex.barycentric.overlaps.isEmpty),
    ("the second subdivision has 6 times as many triangles",
      complex.barycentric.barycentric.fVector.getLast? == some 72),
    ("the barycenter of a triangle is exact", complex.barycenter [0, 1, 2] == (1, 2 / 3)),
    ("the skeleton of dimension 1 has no triangle", (complex.skeleton 1).fVector == [5, 6])]

/-! ### Planted defects -/

/-- Each defect is found by the check that names it. -/
def defectChecks : Array (String × Bool) :=
  let d := knot 5 2
  -- the first stop of the first strand changed
  let first := fun (f : Stop → Stop) (d : LinkDiagram) => (⟨d.strands.modify 0 fun s =>
    { s with stops := s.stops.modify 0 f }⟩ : LinkDiagram)
  let says := fun (part : String) (ps : List String) => ps.any fun p => (p.splitOn part).length > 1
  #[("a crossing with two strands over is a problem",
      says "does not cross" (first (fun p => { p with level := p.level.swap }) d).problems),
    ("a crossing that a strand misses is a problem",
      says "does not cross" (first (fun p => { p with at_ := (p.at_.1 + 1 / 100, p.at_.2) })
        d).problems),
    ("a strand without a level through a crossing is a problem",
      says "does not cross" (first (fun p => { p with level := .plain }) d).problems),
    ("two parallel strands at a crossing are a problem", says "parallel"
      (⟨[.arc [thru 0 0, over 1 0 (some (1, 0)), thru 2 0],
        .arc [thru 0 1 (some (1, -1)), under 1 0 (some (1, 0)), thru 2 1]]⟩ :
          LinkDiagram).problems),
    ("a loop of two stops is a problem", says "too few"
      (LinkDiagram.ofLoop [thru 0 0, thru 1 0]).problems),
    ("a direction of zero is a problem", says "no direction"
      (LinkDiagram.ofLoop [thru 0 0 (some (0, 0)), thru 1 0, thru 0 1]).problems),
    ("two circles that cross without a crossing are found", (⟨[
      .loop [thru 1 0, thru 0 1, thru (-1) 0, thru 0 (-1)],
      .loop [thru 2 0, thru 1 1, thru 0 0, thru 1 (-1)]]⟩ : LinkDiagram).strayMeetings.length ≥ 2),
    ("a crossing with over and under exchanged changes the Jones polynomial of 5₂",
      -- both stops at the first point
      let p := (d.strands.head?.bind (·.stops.head?)).map (·.at_)
      let change := fun (q : Stop) =>
        if p = some q.at_ then { q with level := q.level.swap } else q
      let e : LinkDiagram := ⟨d.strands.map fun s => { s with stops := s.stops.map change }⟩
      e.problems.isEmpty && e.jones != d.jones && !e.alternating),
    ("a word with a name one time is not closed",
      (side "a" * side "b" * side "a").surface? == none &&
      !(side "a" * side "b" * side "a").closed),
    ("a list that is not a permutation is no covering",
      !decide ({ sheets := 3, perms := [[1, 1, 0]] } : RoseCover).IsCovering &&
        !decide ({ sheets := 3, perms := [[1, 0]] } : RoseCover).IsCovering &&
        !decide ({ sheets := 0, perms := [] } : RoseCover).IsCovering),
    ("a triangle whose points are on one line is a problem",
      let K : SimplicialComplex := { points := [(0, 0), (1, 0), (2, 0)], facets := [[0, 1, 2]] }
      says "on one line" K.problems && K.overlaps == []),
    ("a flat triangle in a facet with four vertices is a problem",
      let K := fun (c : QPoint) =>
        ({ points := [(0, 0), (1, 0), c, (1, 1)], facets := [[0, 1, 2, 3]] } : SimplicialComplex)
      (K (2, 0)).problems == ["the points of the triangle [0, 1, 2] are on one line"] &&
        (K (2, 1)).problems == []),
    ("a facet that is in the list two times is a problem",
      let K : SimplicialComplex :=
        { points := [(0, 0), (1, 0), (0, 1)], facets := [[0, 1, 2], [0, 1, 2]] }
      says "in the list 2 times" K.problems),
    ("a face of a facet in the list is no problem",
      ({ points := [(0, 0), (1, 0), (0, 1)], facets := [[0, 1, 2], [0, 1]] } :
        SimplicialComplex).problems == []),
    ("two edges with different vertices at one point are a problem, which the overlaps do not find",
      let K : SimplicialComplex :=
        { points := [(0, 0), (1, 0), (1, 0), (2, 1)], facets := [[0, 1], [2, 3]] }
      says "another vertex" K.problems && K.overlaps == []),
    ("a facet out of order, a vertex without a point, and a point in no facet are problems",
      says "increasing" ({ points := [(0, 0), (1, 0)], facets := [[1, 0]] } :
        SimplicialComplex).problems &&
      says "without a point" ({ points := [(0, 0)], facets := [[0, 1]] } :
        SimplicialComplex).problems &&
      says "in no facet" ({ points := [(0, 0), (1, 0)], facets := [[0]] } :
        SimplicialComplex).problems &&
      says "another vertex" ({ points := [(0, 0), (0, 0)], facets := [[0, 1]] } :
        SimplicialComplex).problems),
    ("triangles that overlap are found",
      ({ points := [(0, 0), (2, 0), (1, 2), (1, -1), (0, 1)], facets := [[0, 1, 2], [1, 3, 4]] } :
        SimplicialComplex).overlaps == [(0, 1)]),
    ("a vertex on an edge of another facet is found",
      ({ points := [(0, 0), (2, 0), (1, 0), (1, 1)], facets := [[0, 1], [2, 3]] } :
        SimplicialComplex).overlaps == [(0, 1)]),
    ("two edges on one line that share a part are found",
      ({ points := [(0, 0), (2, 0), (1, 0), (3, 0)], facets := [[0, 1], [2, 3]] } :
        SimplicialComplex).overlaps == [(0, 1)]),
    ("two edges on one line with a common end do not overlap",
      ({ points := [(0, 0), (1, 0), (2, 0)], facets := [[0, 1], [1, 2]] } :
        SimplicialComplex).overlaps == [])]

/-! ### The drawing -/

/-- The covering of a wedge of `n` circles with two sheets, where each circle exchanges the
sheets. -/
def twoSheets (n : Nat) : RoseCover := { sheets := 2, perms := List.replicate n [1, 0] }

/-- The covering of a wedge of `n` circles where each lift ends where it starts. -/
def loopsOnly (sheets n : Nat) : RoseCover :=
  { sheets, perms := List.replicate n (List.range sheets) }

/-- True if no two lifts of the covering are drawn as one curve, in one direction or in opposite
ones. -/
def liftsDistinct (c : RoseCover) : Bool :=
  let zs := c.lifts.map fun (g, x, _) => c.liftCurve g x
  (List.range zs.length).all fun i => (List.range i).all fun j =>
    match zs[i]?, zs[j]? with
    | some y, some z => y != z && y != z.reverse
    | _, _ => false

/-- The distance in points from the end of the arrow of the projection to the nearest name of a
circle, in the drawing of the covering of a wedge of `n` circles with one sheet. -/
def nameToArrow (n : Nat) : Float :=
  let items := (({ elems := [(loopsOnly 1 n).draw] } : Picture Rat).drawing {}).items
  -- the marks: a line and a tip for each lift, the sheet, the arrow and its name, and then a line,
  -- a tip and a name for each circle, and the point
  let ends := (items[2 * n + 1]?.map fun i => i.outline.cmds.toList.flatMap (·.points)).getD []
  let low : Point := ends.foldl (fun m p => if p.y < m.y then p else m) ⟨0, 1e9⟩
  (List.range n).foldl (init := 1e9) fun m g =>
    match items[2 * n + 3 + 3 * g + 2]?.bind (·.center) with
    | some p => min m (Float.sqrt ((p.x - low.x) ^ 2 + (p.y - low.y) ^ 2))
    | none => 0

/-- The least distance in points between the tips of two lifts of one circle, in the drawing of the
covering with a unit of 28 points. -/
def tipGap (c : RoseCover) : Float :=
  let items := (({ unit := some 28, elems := [c.drawCover] } : Picture Rat).drawing {}).items
  -- the marks: a line and a tip for each lift, one circle after the other
  let tips := (List.range c.lifts.length).map fun i =>
    let ps := ((items[2 * i + 1]?.map fun i => i.outline.cmds.toList.flatMap (·.points)).getD [])
    let n := ps.length.toFloat
    ((ps.foldl (· + ·.x) 0) / n, (ps.foldl (· + ·.y) 0) / n)
  (List.range tips.length).foldl (init := 1e9) fun m i =>
    (List.range i).foldl (init := m) fun m j => match tips[i]?, tips[j]? with
    | some p, some q => if i / c.sheets == j / c.sheets then
        min m (Float.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) else m
    | _, _ => m

/-- The covering of a wedge of `n` circles where each circle moves the sheet `x` to `x + k`. -/
def rotations (sheets k n : Nat) : RoseCover :=
  { sheets, perms := List.replicate n ((List.range sheets).map fun x => (x + k) % sheets) }

/-- What tells the edges and the corners of the polygon of a word apart in its picture: the ink and
the dashes of each edge, and the ink and the outline of the mark of each corner. -/
def polygonMarks (w : EdgeWord) :
    List (Option Ink × Option Dash) × List (Option Ink × Option NodeShape) :=
  let marks := ({ elems := [w.draw] } : Picture Rat).plan.marks
  ((marks.take w.size).map fun m => (m.style.stroke, m.style.dash),
    (marks.drop (3 * w.size)).map fun m => (m.style.stroke, match m.shape with
      | .node _ _ s .. => some s
      | _ => none))

/-- True if two members of `xs` are equal exactly when the members of `ys` at the same places are,
for lists of one length. -/
def samePartition {α β : Type} [BEq α] [BEq β] (xs : List α) (ys : List β) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => (xs.zip ys).all fun (x', y') =>
    (x == x') == (y == y')

/-- The checks of the drawing: what the elements put in a picture. -/
def drawChecks : Array (String × Bool) :=
  let P := fun (e : Elem Rat) => ({ elems := [e] } : Picture Rat)
  let all := TopologyPictures.pictures
  #[("no picture of the gallery has a problem or an error", all.all fun (_, p) =>
      p.problems.isEmpty && (p.drawing {}).errors.isEmpty &&
        (p.drawing { theme := .dark }).errors.isEmpty),
    ("a diagram has a line for each arc", linkTable.all fun (_, d) =>
      (P d.draw).plan.marks.length == d.arcs.length),
    ("an alternating diagram has as many arcs as crossings", (knot 7 4).arcs.length == 7),
    ("a diagram that is moved, turned and in a color has no problem",
      let p := P (trefoil.draw |>.rotate (1 / 4) |>.shift (1, 2) |>.accent 1 |>.width 2)
      p.problems.isEmpty && (p.drawing {}).errors.isEmpty),
    ("an element stands beside elements of other kinds",
      let p : Picture Rat := { elems := [EdgeWord.torus.draw, node "S" "$S$" |>.pos at(4, 0),
        coord "T" at(2, 0), arrow "T" "S"] }
      p.problems.isEmpty && (p.drawing {}).errors.isEmpty),
    ("a polygon has a line, an arrow, a name and a corner for each edge",
      (P EdgeWord.torus.draw).plan.marks.length == 16),
    ("the curve of an edge goes between its corners along its arrow",
      [EdgeWord.sphere, .torus, .kleinBottle, .projectivePlane, .orientableWord 2].all fun w =>
        (List.range w.size).all fun k =>
          (w.edgeCurve k).head?.map (·.a) == some (w.cornerPoint (w.arrow k).1) &&
            (w.edgeCurve k).getLast?.map (·.b) == some (w.cornerPoint (w.arrow k).2)),
    ("the curve of a lift goes from its sheet to the next one",
      let c : RoseCover := { sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] }
      c.lifts.all fun (g, x, y) => (c.liftCurve g x).a == c.placeOf x &&
        (c.liftCurve g x).b == c.placeOf y),
    ("no lift of a covering covers another one",
      ([2, 3, 4, 5, 6, 7, 8].all fun n => liftsDistinct (twoSheets n)) &&
        ([1, 2, 3].all fun s => liftsDistinct (loopsOnly s 7)) &&
        liftsDistinct { sheets := 3, perms := [[1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 0, 1]] }),
    ("no name of a circle is on the arrow of the projection",
      [1, 2, 3, 4, 5, 6, 7, 8].all fun n => nameToArrow n > 14),
    ("each circle of the wedge has a name of its own, from the fifth one on too",
      (loopsOnly 1 6).circleNames == ["a", "b", "c", "d", "e", "f"] &&
        (loopsOnly 1 60).circleNames.Nodup && (loopsOnly 1 60).circleNames.length == 60 &&
        (P (loopsOnly 1 6).drawBase) == (P ((loopsOnly 1 6).drawBase
          (names := ["a", "b", "c", "d", "e", "f"])))),
    ("the tips of the lifts of one circle are apart",
      [3, 4, 5, 6, 7, 8].all fun s => (List.range (s - 1)).all fun k =>
        tipGap (rotations s (k + 1) 8) > 7),
    ("the tips are at the middle of the lifts where they are apart there",
      !(rotations 3 1 4).tipsEarly 0 && !(rotations 3 1 4).tipsEarly 1 &&
        !(rotations 3 1 4).tipsEarly 2 && (rotations 3 1 4).tipsEarly 3 &&
        !(rotations 40 1 1).tipsEarly 0),
    ("with everything automatic, no lift of a shift over 3 to 12 sheets meets a third sheet",
      (List.range' 3 10).all fun s => (List.range s).all fun k =>
        let c := rotations s k 1
        c.isClear c.autoBend && (!c.isClear (1 / 5) || c.autoBend == 1 / 5)),
    ("the shift by 2 over 8 sheets has another bend than the first one that is tried",
      let c := rotations 8 2 1
      !c.isClear (1 / 5) && c.autoBend == 2 / 5 && P c.draw == P (c.draw (bend := 2 / 5)) &&
        P c.draw != P (c.draw (bend := 1 / 5))),
    ("a covering that is clear at 1 / 5 is drawn with it, and a bend that is given is kept",
      P (rotations 8 1 1).draw == P ((rotations 8 1 1).draw (bend := 1 / 5)) &&
        P ((rotations 8 1 1).draw (bend := 3 / 10)) != P (rotations 8 1 1).draw),
    ("data without a clear bend is drawn, and the condition tells it",
      let c := rotations 7 4 8
      !c.isClear c.autoBend && ({ elems := [c.draw] } : Picture Rat).problems.isEmpty),
    ("short lifts in opposite directions keep their tips side by side",
      !({ sheets := 2, perms := [[1, 0]], points := [(0, 0), (1, 0)] } : RoseCover).tipsEarly 0),
    ("the inks of a word with many names are the series colors of the theme",
      [Style.light, Style.dark].all fun s =>
        s.palette.size == (EdgeWord.orientableWord 2).inks.length),
    ("edges with different names look different, for eighteen names",
      [EdgeWord.torus, .orientableWord 2, .orientableWord 5, .orientableWord 9,
        .nonorientableWord 7].all fun w =>
          samePartition (polygonMarks w).1 (w.edges.map (·.1))),
    ("an index with two digits is a group in LaTeX",
      ((EdgeWord.nonorientableWord 10).names.drop 8) == ["a_9", "a_{10}"]),
    ("corners that are not identified look different, for ten classes",
      let word := fun (n : Nat) => EdgeWord.product
        ((List.range n).map fun i => side (EdgeWord.indexed "a" (i + 1)))
      [EdgeWord.torus, .projectivePlane, word 6, word 10].all fun w =>
        samePartition (polygonMarks w).2 w.corners),
    ("a palette of one ink has no dashes",
      ({ elems := [EdgeWord.torus.draw (palette := [.ink])] } : Picture Rat).plan.marks.all
        (·.style.dash.isNone)),
    ("a complex has a region, and a mark for each edge and vertex",
      (P complex.draw).plan.marks.length == 1 + 6 + 5),
    ("a complex without its vertices", (P (complex.draw (vertices := false))).plan.marks.length ==
      1 + 6),
    ("a marked complex has each face one time",
      (P (complex.draw [(complex.closedStar [1], .accent 0), (complex.linkOf [1], .accent 1)])
        |>.plan.marks.length) == 1 + 6 + 5),
    ("the triangles in no family have a region of their own",
      (P (complex.draw [(complex.closedStar [0], .accent 0)]) |>.plan.marks.length) == 2 + 6 + 5),
    ("the helix goes up everywhere, and not only a little", (List.range 12).all fun k =>
      let z := helixQuarter k
      let least : Rat := 1 / 50
      least < z.c.2 - z.a.2 && least < z.d.2 - z.c.2 && least < z.b.2 - z.d.2),
    ("a covering has two marks for each lift and one for each sheet",
      (P ({ sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] } : RoseCover).drawCover).plan.marks.length
        == 2 * 6 + 3),
    ("a covering has a name for each of its sheets, and none without `sheetNames`",
      let c : RoseCover := { sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] }
      let marks := fun (names : List String) => (P (c.draw (sheetNames := names))).plan.marks.length
      marks ["0", "1", "2"] == marks [] + 3 && marks ["0", "1", "2", "3"] == marks [] + 3 &&
        marks ["0"] == marks [] + 1)]

/-- The checks, by name. -/
def checks : Array (String × Bool) :=
  (TopologyPictures.dataChecks ++ givenChecks ++ tableChecks ++ braidChecks ++ surfaceChecks ++
    complexChecks ++ defectChecks ++ drawChecks).map fun (n, b) => ("topology: " ++ n, b)

/-- The golden files of the gallery of topology (`PictureRender.goldenChecks`). -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) :=
  PictureRender.goldenChecks update TopologyPictures.pictures

end PILeanTest.Topology
