/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.AlgebraPictures
import PILeanTest.PictureRender

/-!
# Checks of the pictures of algebra

The checks of `PILean.Algebra`. The tables at the start (`knownMarks`, `knownWeights`,
`knownSubgroups`) are typed here and not computed. The last group plants a defect in each kind of
data, and the check that names the defect must find it.

## Main definitions

* `checks`: the checks, by name. `goldenChecks`: the files of the gallery in `examples/`.

## Changes to the library that the checks catch

* `BondSign.ofEntries` with the arrow in the opposite direction: "the
  entries of a matrix are found again from the sign of a bond".
* `finiteLinks` with the numbers of the double bond of Bₙ exchanged: "the matrices of B₃, C₃, F₄ and
  G₂".
* The affine vertex of E₈ at another vertex: "the marks of the affine diagrams are the known ones".
* `DynkinType.cartan` with the arrow of E₆⁽²⁾ in the opposite direction: "the matrices of the affine
  types have the marks and the comarks of the second table".
* `DynkinType.affineTypes` that is empty: the same check, and "the transposed matrices of the
  twisted types do not have the marks and the comarks".
* `Rank2.coeffs` without the doubles of the short roots: "BC₂, and G₂ with its simple roots in the
  opposite order, are root systems".
* `Rank2.coeffs` with two rounds of reflections: "G₂ has 12 roots and a group of order 12".
* `Rank2.weylStep₁` with the other number of the matrix: "G₂ has 12 roots and a group of order 12".
* `Rank2.weights` that leaves out the nearest weight of each string: "the multiplicities of the
  weight 0 and the dimensions of A₂".
* `StringDiagram.pad` that adds no straight wires below: "the wires between two rows agree".
* `StringDiagram.nameGap` that is always one unit: "two wires with long names are farther apart than
  their names are wide, and others are not".
* A cup that ends where it starts: "the two sides of a zig-zag identity are one strand".
* `IndexLattice.dual` that keeps the direction of the covers: "the dual lattice is upside down".
* `IndexLattice.Tower.prod` with a sum in place of the product: "two towers with the same ends have
  the same product of degrees".
* `IndexLattice.problems` without the degrees: "a tower with a wrong degree is found".
* `FinMagma.subgroups` with one generator at most: "the list has all the subgroups of the
  quaternion group".
* `Grading.shift` with the signs of the other convention: "a differential changes the total
  degree by 1 or by -1".
* `kernelGen` without the greatest common divisor: "the order of a kernel divides the numbers that
  go to zero, for small numbers".
* `SpectralSequence.next` without it in the image: "the page after an isomorphism has neither of its
  groups".
* `SpectralSequence.problemsOf` without the bidegree: "a differential of a wrong bidegree is found".
* `SpectralSequence.film` whose pauses do not name the page: "the scene has a pause for each page
  and for its differentials, and no problem".
* `SpectralPage.arrowMarks` without the first arrow: "a page has an arrow for each differential, and
  one name".
* `finiteLinks` that joins the two roots of D₂, or the links of the affine B₂ in a row: "the types
  of low rank".
* `Coxeter.numberPlace`, `Cartan.pairPlace` or `Cartan.besideBond` with the middle of the line for
  each number, and `Coxeter.diagramPlaces` without the enlargement: "the numbers of lines that cross
  or that meet at one vertex are nearest to their own lines".
* `Rank2.signed` or `Rank2.factor` without parentheses: "the names of roots whose simple roots are
  sums".
* `Cartan.draw` or `DynkinType.draw` without the refusal: "a matrix that is not a Cartan matrix and
  a name without a type are problems of the picture".
* `rootLabels` that takes the first place of each label: "no two labels of a root system overlap,
  and none is on an arrow".
* `Rank2.weightMarks` that is always `.rings`: "circles that would meet are numbers".
* `Rank2.nameBox` at a fixed distance from the dot: "the label of the highest weight is outside the
  hull".
* `IndexLattice.routes` with straight lines only: "no line of a lattice goes through a name".
* `IndexLattice.degreePlaces` that takes the first place: "no index is on a line, a frame, a name or
  another index".
* `multipleTex` without parentheses: "the generator of a kernel has parentheses where it needs
  them".
* `SpectralPage.windowOf` with one distance for all names: "the names of the classes at one place do
  not overlap".
* `Cartan.solid` with a third circle on the edge of a narrower second one, or `Rank2.draw` with
  each arrow from the origin: "each mark of a diagram with filled vertices and of BC₂ is seen".
* A title with `E_∞` on each last page: "only a sequence that converged has the title E_∞".
* `SpectralPage.of` that drops an arrow without a word: "an arrow that a page cannot have is a
  problem of the picture". -/

namespace PILeanTest.AlgebraKinds

open PILean PILean.Picture PILean.Exact PILean.Algebra
open scoped PILean.Algebra.StringDiagram
open PILean.Algebra.StringDiagram (box spider cap cup braid braidInv swap)
open PILean.Diagram

/-! ### Dynkin diagrams -/

/-- The types with the marks of the null root of their affine diagram: the affine vertex first, and
then the order of Bourbaki, or for G₂ that of Mathlib. -/
def knownMarks : List (DynkinType × List Nat) :=
  [(Dynkin.A 1, [1, 1]), (Dynkin.A 4, [1, 1, 1, 1, 1]), (Dynkin.B 4, [1, 1, 2, 2, 2]),
    (Dynkin.C 4, [1, 2, 2, 2, 1]), (Dynkin.D 5, [1, 1, 2, 2, 1, 1]),
    (Dynkin.E 6, [1, 1, 2, 2, 3, 2, 1]), (Dynkin.E 7, [1, 2, 2, 3, 4, 3, 2, 1]),
    (Dynkin.E 8, [1, 2, 3, 4, 6, 5, 4, 3, 2]), (Dynkin.F, [1, 2, 3, 4, 2]), (Dynkin.G, [1, 2, 3])]

/-- True if one of the texts has the part `part`. -/
def says (part : String) (xs : List String) : Bool := xs.any fun x => (x.splitOn part).length > 1

/-- True if the picture of the element `e` has a problem with the part `part`, and cannot be
written. -/
def refuses (part : String) (e : Elem Rat) : Bool :=
  let p : Picture Rat := { elems := [e] }
  says part (p.problems.map (·.text)) && !(p.drawing {}).errors.isEmpty

/-- The matrix `M` with the vertices in the opposite order. -/
def backwards (M : Cartan) : Cartan :=
  .ofFn M.size fun i j => M.entry (M.size - 1 - i) (M.size - 1 - j)

/-- The checks of Cartan matrices and their diagrams. -/
def dynkinChecks : Array (String × Bool) :=
  let sizes := (List.range 9).map (· + 1)
  #[("the matrices of B₃, C₃, F₄ and G₂",
      (Dynkin.B 3).cartan.rows == [[2, -1, 0], [-1, 2, -2], [0, -1, 2]] &&
        (Dynkin.C 3).cartan.rows == [[2, -1, 0], [-1, 2, -1], [0, -2, 2]] &&
        Dynkin.F.cartan.rows == [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]] &&
        Dynkin.G.cartan.rows == [[2, -3], [-1, 2]]),
    ("the marks of the affine diagrams are the known ones", knownMarks.all fun (t, m) =>
      t.affine.cartan.marks? == some m),
    ("the matrices of the affine types have the marks and the comarks of the second table",
      (DynkinType.affineTypes 16).length == 94 && (DynkinType.affineTypes 16).all fun t =>
        decide (t.cartan.IsNull t.marks t.comarks) && t.cartan.marks? == some t.marks),
    ("the transposed matrices of the twisted types do not have the marks and the comarks",
      let twisted := (DynkinType.affineTypes 16).filter (·.twist != 1)
      (Dynkin.E 6).twisted.cartan.transpose == Dynkin.F.affine.cartan && twisted.length == 30 &&
        twisted.all fun t =>
          !decide (t.cartan.transpose.IsNull t.marks t.comarks)),
    ("the marks are 1 at the affine vertex, and a finite type has none",
      knownMarks.all fun (t, m) =>
      m.head? == some 1 && t.cartan.marks? == none),
    ("each type of at most nine vertices is a Cartan matrix that its bonds give again",
      sizes.all fun n => (DynkinType.withSize n).all fun t => decide t.cartan.IsCartan &&
        t.cartan.size == n && Cartan.ofBonds n t.cartan.bonds == t.cartan),
    ("the entries of a matrix are found again from the sign of a bond",
      (List.range 6).all fun a => (List.range 6).all fun b =>
        (BondSign.ofEntries (-a - 1) (-b - 1)).entries == (-(a : Int) - 1, -(b : Int) - 1)),
    ("the type is found from the matrix, also with the vertices in another order",
      sizes.all fun n => (DynkinType.withSize n).all fun t =>
        (t.cartan.type?.map (·.1)) == some t &&
          ((backwards t.cartan).type?.any fun (t', σ) =>
            decide ((backwards t.cartan).Matches t'.cartan σ))),
    ("the transpose exchanges B₄ and C₄",
      (Dynkin.B 4).cartan.transpose.type?.map (·.1) == some (Dynkin.C 4)),
    ("the types of low rank",
      (Dynkin.D 2).cartan.rows == [[2, 0], [0, 2]] && (Dynkin.D 2).cartan.bonds.isEmpty &&
        (Dynkin.D 3).cartan.type?.map (·.1) == some (Dynkin.A 3) &&
        (Dynkin.B 2).affine.cartan.rows == [[2, 0, -2], [0, 2, -2], [-1, -1, 2]] &&
        (Dynkin.B 2).affine.cartan.marks? == some [1, 1, 2] &&
        (Dynkin.C 2).affine.cartan.marks? == some [1, 2, 1] &&
        decide (Dynkin.B 2).affine.cartan.IsCartan),
    ("a matrix that is not a Cartan matrix and a name without a type are problems of the picture",
      (⟨[[2, -1], [0, 2]]⟩ : Cartan).problems ==
          ["the entry (2, 1) is 0, and the entry (1, 2) is not"] &&
        Dynkin.F.cartan.problems.isEmpty &&
        refuses "not a Cartan matrix" (Cartan.draw ⟨[[2, -1], [0, 2]]⟩) &&
        [(Dynkin.E 9).affine, Dynkin.D 1, Dynkin.B 0, Dynkin.E 2, (Dynkin.E 5).affine].all
          fun t => !t.valid && refuses "not the name of a type" t.draw),
    ("a sum of two types has two components",
      (⟨[[2, -1, 0], [-1, 2, 0], [0, 0, 2]]⟩ : Cartan).components == [[0, 1], [2]])]

/-! ### The numbers beside the lines -/

/-- The texts of the picture of an element with their places, in order. -/
def drawnTexts (e : Elem Rat) : List (String × Picture.QPoint) :=
  ({ elems := [e] } : Picture Rat).plan.marks.filterMap fun m => match m.shape with
    | .node p _ _ text _ => (SLoc.world? p).map (text, ·)
    | _ => none

/-- True if each place `(i, j, x)` of the number of the line between the vertices `i` and `j` is
nearer to this line than to each other one of the `lines` between the vertices at `ps`. -/
def nearestToOwn (ps : List Picture.QPoint) (lines : List (Nat × Nat))
    (places : List (Nat × Nat × Picture.QPoint)) : Bool :=
  let far := fun ((i, j) : Nat × Nat) (x : Picture.QPoint) =>
    Cartan.bondDistSq (ps.getD i (0, 0)) (ps.getD j (0, 0)) x
  places.all fun (i, j, x) => lines.all fun l => l == (i, j) || far (i, j) x < far l x

/-- A Coxeter matrix in which no two generators commute. The lines of the numbers 4 and 5 cross. -/
def completeFour : Coxeter := ⟨[[1, 3, 4, 3], [3, 1, 3, 5], [4, 3, 1, 3], [3, 5, 3, 1]]⟩

/-- A vertex with five neighbors, and a number on each line but one. -/
def fan : Coxeter := ⟨[[1, 3, 4, 5, 6, 0], [3, 1, 2, 2, 2, 2], [4, 2, 1, 2, 2, 2],
  [5, 2, 2, 1, 2, 2], [6, 2, 2, 2, 1, 2], [0, 2, 2, 2, 2, 1]]⟩

/-- A Cartan matrix with two numbers on each of two bonds that cross. -/
def crossed : Cartan := ⟨[[2, -1, -2, -1], [-1, 2, -1, -5], [-3, -1, 2, -1], [-1, -2, -1, 2]]⟩

/-- The checks of the numbers beside the lines. The lines and the texts are typed here, and the
places are those of the picture. -/
def numberChecks : Array (String × Bool) :=
  let six := (List.range 4).flatMap fun i => ((List.range 4).filter (i < ·)).map (i, ·)
  let drawn := fun (e : Elem Rat) (texts : List (String × Nat × Nat)) =>
    (texts.filterMap fun (s, i, j) => ((drawnTexts e).lookup s).map (i, j, ·))
  let good := fun (e : Elem Rat) (ps : List Picture.QPoint) (lines : List (Nat × Nat))
      (texts : List (String × Nat × Nat)) =>
    (drawnTexts e).length == texts.length && (drawn e texts).length == texts.length &&
      nearestToOwn ps lines (drawn e texts)
  let middle := fun (ps : List Picture.QPoint) (i j : Nat) =>
    Topology.midpoint (ps.getD i (0, 0)) (ps.getD j (0, 0))
  #[("the numbers of lines that cross or that meet at one vertex are nearest to their own lines",
      good (completeFour.draw .none) completeFour.diagramPlaces six
          [("$4$", 0, 2), ("$5$", 1, 3)] &&
        good (fan.draw .none) fan.diagramPlaces ((List.range 5).map fun i => (0, i + 1))
          [("$4$", 0, 2), ("$5$", 0, 3), ("$6$", 0, 4), ("$\\infty$", 0, 5)] &&
        good (crossed.draw .none) crossed.diagramPlaces six
          [("$(2, 3)$", 0, 2), ("$(5, 2)$", 1, 3)]),
    ("a number at the middle of two lines that cross is not nearest to its own line",
      let ps := completeFour.diagramPlaces
      !nearestToOwn ps six [(0, 2, middle ps 0 2)] &&
        !nearestToOwn ps six [(1, 3, middle ps 1 3)]),
    ("a diagram whose numbers have room at the middle keeps its places and its size",
      [⟨[[1, 5, 2], [5, 1, 3], [2, 3, 1]]⟩, .triangle 4 7 0, .H 4,
        ⟨[[1, 4, 2, 2, 2, 4], [4, 1, 4, 2, 2, 2], [2, 4, 1, 4, 2, 2], [2, 2, 4, 1, 4, 2],
          [2, 2, 2, 4, 1, 4], [4, 2, 2, 2, 4, 1]]⟩].all fun (M : Coxeter) =>
        M.diagramPlaces == M.skeleton.places && M.edges.all fun ((i, j), m) =>
          M.numberPlace M.diagramPlaces i j == Vec.vadd (middle M.diagramPlaces i j)
            (Coxeter.numberOffset (M.center M.diagramPlaces) (Coxeter.numberText m)
              (M.diagramPlaces.getD i (0, 0)) (M.diagramPlaces.getD j (0, 0))))]

/-! ### Root systems and weights -/

/-- The checks of a root system: its number of roots and the order of its Weyl group, the sizes of
the orbits, the length of the orbits of roots, and the sums of the multiplicities. -/
def rootCheck {K : Type} [Scalar K] [DecidableEq K] (R : Rank2 K) (roots order : Nat) : Bool :=
  R.coeffs.length == roots && R.order == order && decide R.IsRootSystem &&
    (R.orbit (1, 1)).length == order && (R.orbit (1, 1)).Nodup &&
    (R.orbit (1, 0)).eraseDups.length == order / 2 &&
    (R.orbit (0, 1)).eraseDups.length == order / 2 &&
    decide (R.cartan.IsCartan) &&
    [(0, 0), (1, 0), (0, 1), (2, 1), (1, 3)].all fun (x, y) => decide (R.Consistent x y)

/-- The dimensions of representations and the multiplicities of the weight 0, by type and weight. -/
def knownWeights : List ((Nat × Nat) × (Nat × Nat)) × List ((Nat × Nat) × (Nat × Nat)) ×
    List ((Nat × Nat) × (Nat × Nat)) :=
  ([((1, 0), (3, 0)), ((1, 1), (8, 2)), ((3, 0), (10, 1)), ((2, 2), (27, 3)), ((3, 3), (64, 4))],
    [((1, 0), (5, 1)), ((0, 1), (4, 0)), ((0, 2), (10, 2)), ((2, 0), (14, 2)), ((1, 1), (16, 0))],
    [((0, 1), (7, 1)), ((1, 0), (14, 2)), ((0, 2), (27, 3)), ((1, 1), (64, 4))])

/-- True if the representations of `R` have the known dimensions and multiplicities of 0. -/
def weightCheck {K : Type} [Scalar K] (R : Rank2 K) (ws : List ((Nat × Nat) × (Nat × Nat))) :
    Bool :=
  ws.all fun ((x, y), d, m) => R.dimension x y == d &&
    Rank2.multiplicity (R.weights x y) (0, 0) == m

/-- True if no two labels of the drawing of `R` overlap, and no label is on an arrow, on the dot of
a fundamental weight, on a dashed line or on the edge of the chamber, and if the label of each root
is nearer to its own arrow than to the others, for each choice of the labels. -/
def labelCheck {K : Type} [Scalar K] [DecidableEq K] (R : Rank2 K) : Bool :=
  [Rank2.RootLabels.simple, .positive, .all].all fun which => [true, false].all fun weights =>
    [("\\alpha_1", "\\alpha_2"), ("\\alpha", "\\beta")].all fun names =>
      let corners := R.chamber R.reach
      let ls := R.rootLabels which weights names (R.walls R.reach) corners
      let parts := (R.walls R.reach).flatMap (R.wallParts ls)
      let (ω₁, ω₂) := R.fundamental
      ls.length == (R.labelled which).length + (if weights then 2 else 0) &&
        (ls.zipIdx.all fun (a, i) => (ls.drop (i + 1)).all fun b => !a.box.meets b.box) &&
        (ls.all fun l => !(R.roots.any fun r => l.box.onSegment Vec.origin r) &&
          !(parts.any fun (p, q) => l.box.onSegment p q) &&
          !((corners.zip (corners.drop 1 ++ corners.take 1)).any fun (p, q) =>
            l.box.onSegment p q) &&
          !(weights && [ω₁, ω₂].any fun w => l.box.onSegment w w (1 / 20))) &&
        ((R.labelled which).all fun r => ls.any fun l => !l.weight &&
          l.text == Rank2.rootName names.1 names.2 r && R.isNearest (R.ofRoot r) l.box.center)

/-- True if the label of the highest weight `x ω₁ + y ω₂` is off the hull: the sides of the hull and
the dots of the weights. -/
def nameCheck {K : Type} [Scalar K] [DecidableEq K] (R : Rank2 K) (x y : Nat) : Bool :=
  let box := R.nameBox x y "3\\omega_1 + 3\\omega_2"
  let corners := (R.orbit (x, y)).map fun w => R.ofWeight ((w.1 : Rat), (w.2 : Rat))
  let dots := (R.weights x y).map fun (w, _) => R.ofWeight ((w.1 : Rat), (w.2 : Rat))
  (corners.zip (corners.drop 1 ++ corners.take 1)).all (fun (p, q) => !box.onSegment p q) &&
    dots.all fun p => !box.onSegment p p (1 / 20)

/-- The checks of root systems and weights. -/
def rootChecks : Array (String × Bool) :=
  let B2 : Rank2 Rat := Rank2.B2
  #[("A₁ × A₁ has 4 roots and a group of order 4", rootCheck (Rank2.A1A1 : Rank2 Rat) 4 4),
    ("A₂ has 6 roots and a group of order 6", rootCheck Rank2.A2 6 6),
    ("B₂ and C₂ have 8 roots and a group of order 8", rootCheck B2 8 8 &&
      rootCheck (Rank2.C2 : Rank2 Rat) 8 8),
    ("G₂ has 12 roots and a group of order 12", rootCheck Rank2.G2 12 12),
    ("BC₂, and G₂ with its simple roots in the opposite order, are root systems",
      decide (Rank2.BC2 : Rank2 Rat).IsRootSystem &&
        (Rank2.BC2 : Rank2 Rat).coeffs.length == 12 && rootCheck Rank2.G2.swap 12 12),
    ("the matrices are those of the Dynkin diagrams",
      Rank2.A2.cartan.type?.map (·.1) == some (Dynkin.A 2) &&
        B2.cartan.type?.map (·.1) == some (Dynkin.B 2) &&
        Rank2.G2.cartan.type?.map (·.1) == some Dynkin.G),
    ("the multiplicities of the weight 0 and the dimensions of A₂",
      weightCheck Rank2.A2 knownWeights.1),
    ("the multiplicities of the weight 0 and the dimensions of B₂",
      weightCheck B2 knownWeights.2.1),
    ("the multiplicities of the weight 0 and the dimensions of G₂", 
      weightCheck Rank2.G2 knownWeights.2.2),
    ("the simple roots are combinations of the fundamental weights with the entries of the matrix",
      Rank2.G2.ofWeight (2, Rank2.G2.a₁₂) == Rank2.G2.α₁ &&
        Rank2.G2.ofWeight (Rank2.G2.a₂₁, 2) == Rank2.G2.α₂),
    ("the labels of a root system are apart, off the arrows and lines, and next to their own arrow",
      labelCheck Rank2.A2 && labelCheck Rank2.G2 && labelCheck Rank2.G2.swap &&
        [Rank2.A1A1, Rank2.B2, Rank2.C2, Rank2.BC2].all fun (R : Rank2 Rat) => labelCheck R),
    ("the names of roots whose simple roots are sums",
      let (a, b) := ("\\varepsilon_1 - \\varepsilon_2", "2\\varepsilon_2")
      (Rank2.C2 : Rank2 Rat).positive.map (Rank2.rootName a b) ==
          [a, b, "\\varepsilon_1 - \\varepsilon_2 + 2\\varepsilon_2",
            "2(\\varepsilon_1 - \\varepsilon_2) + 2\\varepsilon_2"] &&
        B2.positive.map (Rank2.rootName a "\\varepsilon_2") ==
          [a, "\\varepsilon_2", "\\varepsilon_1 - \\varepsilon_2 + 2\\varepsilon_2",
            "\\varepsilon_1 - \\varepsilon_2 + \\varepsilon_2"] &&
        Rank2.rootName a b (-1, -1) ==
          "-(\\varepsilon_1 - \\varepsilon_2) - 2\\varepsilon_2" &&
        Rank2.rootName b a (1, -1) == "2\\varepsilon_2 - (\\varepsilon_1 - \\varepsilon_2)" &&
        Rank2.rootName a b (0, 2) == "2(2\\varepsilon_2)" &&
        Rank2.rootName "\\alpha^{+}" "\\beta_-" (2, 3) == "2\\alpha^{+} + 3\\beta_-"),
    ("circles that would meet are numbers",
      Rank2.A2.weightMarks (Rank2.A2.weights 3 3) == .rings &&
        Rank2.G2.weightMarks (Rank2.G2.weights 1 1) == .rings &&
        Rank2.G2.weightMarks (Rank2.G2.weights 3 1) == .numbers &&
        Rank2.A2.weightDiagram 9 9 == Rank2.A2.weightDiagram 9 9 (mult := .numbers)),
    ("the label of the highest weight is outside the hull",
      [(0, 0), (1, 0), (0, 1), (1, 1), (3, 3), (4, 0), (0, 3)].all fun (x, y) =>
        nameCheck Rank2.A2 x y && nameCheck Rank2.G2 x y && nameCheck B2 x y)]

/-! ### Coxeter diagrams -/

/-- The checks of Coxeter diagrams. -/
def coxeterChecks : Array (String × Bool) :=
  let finds := fun (part : String) (rows : List (List Nat)) => says part (Coxeter.mk rows).problems
  #[("the named matrices are Coxeter matrices, and their lines give them back",
      ([.I 0, .I 2, .I 5, .H 0, .H 1, .H 2, .H 3, .H 4, .H 5, .triangle 2 3 7, .triangle 0 0 0] ++
        [Dynkin.A 1, Dynkin.A 6, Dynkin.B 4, Dynkin.C 4, Dynkin.D 5, Dynkin.E 8, Dynkin.F,
          Dynkin.G].flatMap fun t => [t.cartan.coxeter, t.affine.cartan.coxeter]
          : List Coxeter).all fun M =>
        decide M.IsCoxeter && M.problems.isEmpty && Coxeter.ofEdges M.size M.edges == M),
    ("the Weyl groups of B₄ and C₄ have the same diagram, with one 4",
      (Dynkin.B 4).cartan.coxeter == (Dynkin.C 4).cartan.coxeter &&
        (Dynkin.B 4).cartan.coxeter.edges == [((0, 1), 3), ((1, 2), 3), ((2, 3), 4)]),
    ("the Weyl groups of G₂ and of the affine A₁ have the numbers 6 and ∞",
      Dynkin.G.cartan.coxeter == .I 6 && (Dynkin.A 1).affine.cartan.coxeter == .I 0),
    ("3 is not written, and 0 is ∞", Coxeter.lineText 3 == none &&
      Coxeter.lineText 0 == some "\\infty" && Coxeter.lineText 12 == some "12"),
    ("a matrix that is not a Coxeter matrix is a problem of the picture",
      finds "it must be 1" [[2]] && finds "only the diagonal has 1" [[1, 1], [1, 1]] &&
        finds "and the entry (2, 1) is 4" [[1, 3], [4, 1]] && finds "not square" [[1, 2], [2]] &&
        refuses "it must be 1" (Coxeter.mk [[2]]).draw)]

/-! ### String diagrams -/

/-- True if the wires above the first row of the diagram are its wires above, those below a row are
those above the next one, and those below the last row are its wires below. -/
def rowsFit {A B : List Wire} (f : StringDiagram A B) : Bool :=
  let ends := f.rows.map fun r => (r.flatMap (·.dom), r.flatMap (·.cod))
  A :: ends.map (·.2) == ends.map (·.1) ++ [B]

/-- The checks of string diagrams. -/
def stringChecks : Array (String × Bool) :=
  let f : StringDiagram ["A"] ["A"] := box "f" ["A"] ["A"]
  let g : StringDiagram ["A"] ["A"] := box "g" ["A"] ["A"]
  let circle : StringDiagram [] [] :=
    cap "A" ≫ cup "A"
  #[("the two sides of a zig-zag identity are one strand",
      ((cap "A" ⊗ .id ["A"]) ≫ (.id ["A"] ⊗ cup ⟨"A", true⟩)).wiring == [(.top 0, .bottom 0)] &&
        ((.id ["A"] ⊗ cap ⟨"A", true⟩) ≫ (cup "A" ⊗ .id ["A"])).wiring ==
          [(.top 0, .bottom 0)] &&
        (StringDiagram.id ["A"]).wiring == [(.top 0, .bottom 0)]),
    ("two wires with long names are farther apart than their names are wide, and others are not",
      let gap := fun (v w : Wire) =>
        match (StringDiagram.layout [v, w] (StringDiagram.spider [v, w] ["A"]).rows).2.1 with
        | x :: y :: _ => y - x
        | _ => 0
      let long := "\\mathrm{F.obj}\\ A"
      gap "A" "B" == 1 && gap "A" ⟨"B", true⟩ == 1 &&
        gap long long > (PILean.Algebra.nameWidth long : Rat) / 8),
    ("a composite has a row for each factor, and a product has the rows of the longer factor",
      (f ≫ g).rows.length == 2 && ((f ≫ g) ⊗ f).rows.length == 2),
    ("the wires between two rows agree", rowsFit (f ≫ g) && rowsFit ((f ≫ g) ⊗ f) &&
      rowsFit (f ⊗ (f ≫ g))),
    ("the strands of a composite go through the boxes in the order of the formula",
      (f ≫ g).wiring ==
        [(.top 0, .input 0 0), (.output 0 0, .input 1 0), (.bottom 0, .output 1 0)]),
    ("the two factors of a product are not joined", (f ⊗ g).wiring.length == 4),
    ("a crossing exchanges its wires, over or under",
      [braid "A" "B", braidInv "A" "B", swap "A" "B"].all fun c =>
        c.wiring == [(.top 0, .bottom 1), (.top 1, .bottom 0)]),
    ("two crossings bring the wires back",
      (braid "A" "B" ≫ braidInv "B" "A").wiring == [(.top 0, .bottom 0), (.top 1, .bottom 1)]),
    ("a closed wire is a loop and not a strand", circle.loops == 1 && circle.wiring.isEmpty),
    ("the zig-zag has one strand and no loop",
      let z : StringDiagram ["V"] ["V"] := (cap "V" ⊗ .id ["V"]) ≫ (.id ["V"] ⊗ cup ⟨"V", true⟩)
      z.wiring == [(.top 0, .bottom 0)] && z.loops == 0),
    ("the ends of a strand meet: no jump in the curves",
      let t : StringDiagram ["A", "A", "A"] ["A"] :=
        (spider ["A", "A"] ["A"] ⊗ .id ["A"]) ≫ spider ["A", "A"] ["A"]
      t.strands.all fun s => s.curves.all fun zs =>
        (zs.zip (zs.drop 1)).all fun (a, b) => a.b == b.a),
    ("the sides of an equation and the signs are clear of each other, also beside a wide box",
      let wide : StringDiagram ["A"] ["A"] :=
        box "(\\varepsilon \\otimes \\mathrm{id}_A) \\circ (\\mathrm{id}_A \\otimes \\eta)"
          ["A"] ["A"]
      [[f, wide], [wide, f], [f, wide, g]].all fun sides =>
        let p : Picture Rat := StringDiagram.equationPicture sides
        -- the sides and the signs in their order, as intervals on the page
        let parts := (List.range (2 * sides.length - 1)).map fun k =>
          let bs := (p.drawing {}).markInk.toList.filterMap fun (id, _, b?) =>
            if id.startsWith s!"#0.#{k}" then b? else none
          (bs.foldl (min · ·.x0) 1000000, bs.foldl (max · ·.x1) (-1000000))
        p.problems.isEmpty && parts.all (fun (x, y) => x < y) &&
          (parts.zip (parts.drop 1)).all fun (a, b) => a.2 + 4 < b.1)]

/-! ### Lattices -/

/-- True if no line of the drawing of `L` goes through a name of a third member. -/
def routesClear (L : IndexLattice) : Bool :=
  let ps := L.allPlaces none (3 / 2)
  let boxes := L.nameBoxes ps
  (L.covers.zip (L.routes ps)).all fun ((a, b, _), r) => (r.zip (r.drop 1)).all fun (p, q) =>
    boxes.all fun (v, box) => v == a || v == b || !box.onSegment p q

/-- True if no index of the drawing of `L` is on a line, on the border of a frame, on a name or on
another index. -/
def degreesClear (L : IndexLattice) : Bool :=
  let ps := L.allPlaces none (3 / 2)
  let rs := L.routes ps
  let lines := (rs.flatMap fun r => r.zip (r.drop 1)) ++ L.frameSides ps
  let boxes := (L.degreePlaces ps rs).filterMap id
  (boxes.all fun c => !(lines.any fun (p, q) => c.onSegment p q) &&
      !((L.nameBoxes ps).any fun (_, b) => b.meets c)) &&
    boxes.zipIdx.all fun (c, i) => !((boxes.drop (i + 1)).any (·.meets c))

/-- The checks of lattices of subgroups. -/
def latticeChecks : Array (String × Bool) :=
  let known : List (FinMagma × Nat × Nat × Nat) :=
    -- the order, the number of subgroups, and the number of classes of conjugate subgroups
    [(cyclicGroup 12, 12, 6, 6), (dihedralGroup 4, 8, 10, 8), (dihedralGroup 6, 12, 16, 10),
      (quaternionGroup, 8, 6, 6), (symmetricGroup 3, 6, 6, 4), (alternatingGroup 4, 12, 10, 5),
      (symmetricGroup 4, 24, 30, 11)]
  #[("the groups have the known numbers of subgroups and of classes", known.all fun (G, n, k, c) =>
      G.n == n && G.subgroups.length == k && G.subgroupClasses.length == c),
    ("the lattices of the subgroups have no problems", known.all fun (G, _, _, _) =>
      (G.subgroupLattice).problems.isEmpty),
    ("every set of the list is a subgroup, generated by the generators of its name",
      known.all fun (G, _, _, _) => G.subgroups.all fun s => decide (G.IsSubgroup s) &&
        G.generated (G.generators s) == s),
    ("the list has all the subgroups of the quaternion group",
      let G := quaternionGroup
      (List.range (2 ^ G.n)).all fun s => decide (G.IsSubgroup s) == G.subgroups.contains s),
    ("the products that are looked up are those of the group", known.all fun (G, _, _, _) =>
      G.withTable fun H => H.n == G.n && H.rows == G.rows && H.names == G.names),
    ("the degrees from the bottom to the top multiply to the order of the group",
      known.all fun (G, n, _, _) => (G.subgroupLattice).sizes.foldl max 0 == (n : Rat)),
    ("the dual lattice is upside down",
      let L := (dihedralGroup 4).subgroupLattice
      (List.range L.size).all fun a => (List.range L.size).all fun b => L.dual.le a b == L.le b a),
    ("the dual of the dual is the lattice", known.all fun (G, _, _, _) =>
      let L := G.subgroupLattice
      (L.dual (L.names.map ("K_" ++ ·))).dual L.names == L),
    ("two towers with the same ends have the same product of degrees",
      let L : IndexLattice := ⟨["F", "K", "M", "L"], [(0, 1, 3), (0, 2, 2), (1, 3, 4), (2, 3, 6)],
        [], [], none⟩
      let s : L.Tower 0 3 := .cons (b := 1) (d := 3) (by decide) <|
        .cons (d := 4) (by decide) (.nil 3)
      let t : L.Tower 0 3 := .cons (b := 2) (d := 2) (by decide) <|
        .cons (d := 6) (by decide) (.nil 3)
      decide L.TowerLaw && s.prod == 12 && t.prod == 12),
    ("a list that grows by reduced entries is the list that grows without the reduction",
      let step := fun (done : List Nat) (x : Nat) =>
        if done.contains (x % 7) then none else some (x % 7)
      let xs := (List.range 20).map (· * 3)
      growReduced step [5] xs == xs.foldl (fun ys x => (step ys x).toList ++ ys) [5]),
    ("no two names of a row overlap", known.all fun (G, _, _, _) =>
      let ps := (G.subgroupLattice).places none (3 / 2)
      ps.Nodup && ps.length == G.subgroups.length &&
        let boxes := ((G.subgroupLattice).nameBoxes ps).map (·.2)
        boxes.zipIdx.all fun (b, i) => !((boxes.drop (i + 1)).any (·.meets b))),
    ("no line of a lattice goes through a name", known.all fun (G, _, _, _) =>
      routesClear G.subgroupLattice),
    ("no index is on a line, a frame, a name or another index", known.all fun (G, _, _, _) =>
      degreesClear G.subgroupLattice),
    ("the indices without a place are known, and the lattice of the classes has all of them",
      let S4 := symmetricGroup 4
      S4.subgroupLattice.omittedDegrees.length == 19 &&
        S4.subgroupClassLattice.omittedDegrees.isEmpty &&
        [cyclicGroup 12, dihedralGroup 4, quaternionGroup, alternatingGroup 4].all fun G =>
          G.subgroupLattice.omittedDegrees.isEmpty)]

/-! ### Spectral sequences -/

/-- A row of pages with two classes at one place, whose text `22f, g` is wide. -/
def wideRow : SpectralSequence where
  classes := [("1", (0, 0)), ("22f", (0, 2)), ("g", (0, 2)), ("x", (2, 1)), ("y", (3, 0))]
  differentials := [⟨2, "22f", "x", 1⟩, ⟨3, "g", "y", 1⟩]

/-- The boxes on the page that hold the ink of the marks whose names `which` selects. -/
def inks (p : Picture Rat) (which : String → Bool) : List Box :=
  (p.drawing {}).markInk.toList.filterMap fun (id, _, box) => if which id then box else none

/-- True if no two of the boxes meet. -/
def disjoint (bs : List Box) : Bool :=
  bs.zipIdx.all fun (a, i) => (bs.drop (i + 1)).all fun b =>
    a.x1 < b.x0 || b.x1 < a.x0 || a.y1 < b.y0 || b.y1 < a.y0

/-- The checks that the `picture` of a kind gives its texts their room. An element alone in a
picture without a unit is as wide as the page, so there the same texts meet. -/
def roomChecks : Array (String × Bool) :=
  let L := (symmetricGroup 4).subgroupLattice
  let names := fun (p : Picture Rat) => inks p (·.startsWith "lattice.n")
  -- the text of a place, and the width of its column in points
  let width := (SpectralPage.windowOf (wideRow.pages "\\mathbb{Z}") .generators).width
  let fits := fun (p : Picture Rat) => (inks p (· == "page2.p0q2")).all fun b =>
    b.x1 - b.x0 < Exact.toFloat width * (p.drawing {}).layout.unit
  #[("the names of the 30 subgroups of S₄ are off each other", (names L.picture).length == 30 &&
      disjoint (names L.picture) && !disjoint (names { elems := [L.draw] })),
    ("the texts of a row of pages are in their columns", fits (wideRow.rowPicture .generators) &&
      fits (wideRow.picture 2 .generators) &&
        !fits { elems := wideRow.row .generators })]

/-- The spectral sequence of the bundle of the 5-sphere over the complex projective plane. -/
def hopf : SpectralSequence where
  classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)), ("e", (0, 1)), ("ex", (2, 1)),
    ("ex^2", (4, 1))]
  differentials := [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]

/-- A homological spectral sequence with one differential, the multiplication by 6 to a group of
order 4. -/
def torsion : SpectralSequence where
  grading := .homological
  classes := [("a", (2, 0)), ("b", (0, 1))]
  orders := [("b", 4)]
  differentials := [⟨2, "a", "b", 6⟩]

/-- Classes of order 2 with long names at one place, and one class at the place on its right. -/
def crowd (n : Nat) : SpectralSequence where
  classes := ((List.range n).map fun i => (s!"h_{i}^2h_{i + 3}", ((0, 0) : Int × Int))) ++
    [("c_0", (1, 0))]

/-- True if the names beside the dots of the first page of `E` overlap neither each other nor a
dot. -/
def namesClear (E : SpectralSequence) : Bool :=
  let P := E.page 2
  let w := SpectralPage.windowOf [P] .dots true
  let boxes := P.nameBoxes w
  let dots := (List.range P.classes.length).map (P.dotAt w)
  boxes.length == P.classes.length &&
    (boxes.zipIdx.all fun (b, i) => !((boxes.drop (i + 1)).any (·.meets b))) &&
    boxes.all fun b => !(dots.any fun d => b.onSegment d d (1 / 20))

/-- The checks of spectral sequences. -/
def spectralChecks : Array (String × Bool) :=
  let groups := fun (E : SpectralSequence) (r : Nat) => (E.page r).classes.map (·.group)
  #[("the examples have no problems", hopf.problems.isEmpty && torsion.problems.isEmpty),
    ("the bidegrees of the differentials", [Grading.cohomological, .homological, .adams].map
      (fun (g : Grading) => (g.shift 2, g.shift 3)) ==
        [((2, -1), (3, -2)), ((-2, 1), (-3, 2)), ((-1, 2), (-1, 3))]),
    ("a differential changes the total degree by 1 or by -1",
      [(Grading.cohomological, (1 : Int)), (.homological, -1), (.adams, -1)].all fun (g, k) =>
        (List.range 6).all fun r => [((0, 0) : Int × Int), (3, 5), (-2, 7)].all fun p =>
          g.total (p.1 + (g.shift r).1, p.2 + (g.shift r).2) == g.total p + k),
    ("the page after an isomorphism has neither of its groups",
      (hopf.page 3).classes.map (·.place) == [(0, 0), (4, 1)]),
    ("the kernel and the cokernel of the multiplication by 6 from ℤ to ℤ/4",
      groups torsion 2 == ["\\mathbb{Z}", "\\mathbb{Z}/4"] &&
        groups torsion 3 == ["\\mathbb{Z}", "\\mathbb{Z}/2"] &&
        (torsion.state 3 "a").gen == 2),
    ("the pages are those with a change, and the last page is stable",
      (hopf.pages).map (·.number) == [2, 3] && hopf.lastPage == 3 &&
        (hopf.page 7).classes == (hopf.page 3).classes),
    ("the order of a kernel divides the numbers that go to zero, for small numbers",
      (List.range 12).all fun n => (List.range 12).all fun c => (List.range 24).all fun t =>
        (n ∣ t * c : Bool) == (kernelGen n c ∣ t : Bool)),
    ("the scene has a pause for each page and for its differentials, and no problem",
      let f : Scene Rat := hopf.film
      f.problems.isEmpty && f.pauses.map (·.1) == ["E2", "d2", "E3"]),
    ("the frame of the scene has room for the names of the axes",
      let f : Scene Rat := ({ hopf with grading := .adams, differentials := [] }).film
      let g : Scene Rat := ({ hopf with grading := .cohomological, differentials := [] }).film
      g.frame.box.2.1 < f.frame.box.2.1),
    ("the scene ends with the entries of the last page only",
      let f : Scene Rat := AlgebraPictures.pathFilm
      f.problems.isEmpty && f.pauses.map (·.1) == ["E3", "d3", "E5", "d5", "E6"]),
    ("only a sequence that converged has the title E_∞",
      let title := fun (E : SpectralSequence) (r : Nat) => (E.page r).titleTex
      let done := { hopf with converged := true }
      title hopf 3 == "E_{3}^{p,q}" && title done 3 == "E_{3}^{p,q} = E_{\\infty}^{p,q}" &&
        title done 2 == "E_{2}^{p,q}" &&
        title { done with grading := .adams, differentials := [] } 2 ==
          "E_{2}^{s,t} = E_{\\infty}^{s,t}"),
    ("the generator of a kernel has parentheses where it needs them",
      [(2, "x+y"), (1, "x+y"), (2, "x"), (3, "2x"), (2, "-x"), (2, "x^{a+b}"), (2, "(x+y)z")].map
          (fun (k, x) => multipleTex k x) ==
        ["2(x+y)", "x+y", "2x", "3(2x)", "2(-x)", "2x^{a+b}", "2(x+y)z"]),
    ("the names of the classes at one place do not overlap",
      [1, 2, 3, 4].all fun n => namesClear (crowd n))]

/-! ### Planted defects -/

/-- True if one of the problems of the spectral sequence has the part `part`. -/
def wrong (part : String) (E : SpectralSequence) : Bool := says part E.problems

/-- The checks that a defect of the data is found. -/
def defectChecks : Array (String × Bool) :=
  let L : IndexLattice := .of [("L", 2, "K"), ("L", 3, "M"), ("K", 3, "F"), ("M", 2, "F")]
  #[("a positive entry, a missing zero and a wrong diagonal are not a Cartan matrix",
      [([[2, 1], [1, 2]] : List (List Int)), [[2, -1], [0, 2]], [[1, -1], [-1, 2]], [[2, -1], [-1]]]
        |>.all fun rows => !decide (⟨rows⟩ : Cartan).IsCartan),
    ("a wrong length of a root is found", !decide ({ (Rank2.B2 : Rank2 Rat) with α₂ := (0, 2) } :
      Rank2 Rat).IsRootSystem),
    ("a system with a wrong length of a root is not drawn", refuses "the axioms of a root system"
      (({ (Rank2.B2 : Rank2 Rat) with α₂ := (0, 2) } : Rank2 Rat).draw .positive)),
    ("a wrong number of the matrix is found",
      !decide ({ Rank2.A2 with a₁₂ := -2 } : Rank2 (QSqrt 3)).IsRootSystem),
    ("a tower with a wrong degree is found", L.problems.isEmpty &&
      says "do not multiply" ({ L with covers := L.covers.map fun (a, b, d) =>
        (a, b, if d = 3 ∧ a = L.names.idxOf "F" then 4 else d) }).problems),
    ("a line between members that are not neighbors is found",
      says "not the covers"
        (IndexLattice.of [("L", 2, "K"), ("K", 3, "F"), ("L", 6, "F")]).problems),
    ("an order without a least upper bound is found",
      says "no join" (IndexLattice.of [("1", 2, "a"), ("1", 2, "b"), ("a", 2, "c"), ("a", 2, "d"),
        ("b", 2, "c"), ("b", 2, "d"), ("c", 2, "0"), ("d", 2, "0")]).problems),
    ("a set that is not closed is not a subgroup", !decide ((cyclicGroup 6).IsSubgroup 0b11)),
    ("a differential of a wrong bidegree is found",
      wrong "the bidegree is (4, -1), and it must be (2, -1)"
        { hopf with differentials := [⟨2, "e", "x^2", 1⟩] }),
    ("a differential of the other convention is found",
      wrong "bidegree" { hopf with grading := .homological }),
    ("a differential from a class that is gone is found",
      wrong "not there" { hopf with
        differentials := hopf.differentials ++ [⟨3, "e", "x", 1⟩] }),
    ("two differentials with a composite that is not zero are found",
      wrong "composite"
        { classes := [("a", (0, 2)), ("b", (2, 1)), ("c", (4, 0))]
          differentials := [⟨2, "a", "b", 1⟩, ⟨2, "b", "c", 1⟩] }),
    ("a map from a finite group to ℤ is found",
      wrong "does not go to zero" { hopf with orders := [("e", 2)] }),
    ("a differential before the first page is found",
      wrong "before the first page" { hopf with first := 3 }),
    ("a name that is not there is found",
      wrong "no class" { hopf with differentials := [⟨2, "e", "z", 1⟩] }),
    ("an extension between two total degrees is found",
      wrong "wrong degree" { hopf with lines := [⟨"1", "x", none⟩] }),
    ("a line of a wrong degree is found",
      wrong "wrong degree" { hopf with lines := [⟨"1", "x", some (1, 0)⟩] }),
    ("an extension of a class that is gone is found",
      wrong "a is not there on the last page"
          { classes := [("a", (0, 1)), ("b", (2, 0)), ("c", (1, 0))]
            differentials := [⟨2, "a", "b", 1⟩]
            lines := [⟨"a", "c", none⟩] }),
    ("an arrow that a page cannot have is a problem of the picture",
      let P := fun (ds : List (Int × Int)) =>
        SpectralPage.of 2 [((0, 1), "A"), ((2, 0), "B"), ((3, 0), "C")] ds
      (P [(0, 1)]).problems.isEmpty && (P [(0, 1)]).arrows == [(0, 1)] &&
        (P [(3, 0)]).problems ==
          ["the differential from (3, 0): there is no group at (5, -1)"] &&
        refuses "there is no group at (5, -1)" (P [(3, 0)]).draw &&
        refuses "there is no group at (0, 0)" (P [(0, 0)]).draw)]

/-! ### The drawings -/

/-- The checks of the drawings. -/
def drawChecks : Array (String × Bool) :=
  let P := fun (e : Elem Rat) => ({ elems := [e] } : Picture Rat)
  let marks := fun (e : Elem Rat) => (P e).plan.marks.length
  let fine := fun {K : Type} [Scalar K] [Approx K] [DecidableEq K] (p : Picture K) =>
    p.problems.isEmpty && p.inexact.isEmpty && p.hidden.isEmpty &&
      [Theme.light, .dark].all fun theme => (p.drawing { theme }).errors.isEmpty
  #[("no picture of the gallery has a problem, a hidden part or an error",
      (AlgebraPictures.pictures.all fun (_, p) => fine p) &&
        AlgebraPictures.irrationalPictures.all fun (_, p) => fine p),
    ("a page has an arrow for each differential, and one name",
      marks (hopf.draw 2) == marks ({ hopf with differentials := [] }.draw 2) + 3),
    ("an extension is a line of its own on the last page",
      let E : SpectralSequence :=
        { classes := [("a", (0, 1)), ("b", (1, 0))], lines := [⟨"a", "b", none⟩] }
      E.problems.isEmpty && marks (E.draw 2) == marks ({ E with lines := [] }.draw 2) + 1),
    ("the picture of a type has a bond for each bond of the matrix",
      marks ((Dynkin.A 4).draw .none) - marks ((Dynkin.A 3).draw .none) ==
        marks ((Dynkin.A 3).draw .none) - marks ((Dynkin.A 2).draw .none)),
    ("each mark of a diagram with filled vertices and of BC₂ is seen",
      AlgebraPictures.otherDiagrams.visibility.isEmpty &&
        (P (Rank2.BC2 : Rank2 Rat).draw).visibility.isEmpty),
    ("elements of all kinds stand beside each other",
      fine ({ elems := [Dynkin.G.draw, (Rank2.B2 : Rank2 Rat).draw |>.shift (6, 0),
        (box "f" ["A"] ["B"]).draw |>.shift (12, 0),
        (cyclicGroup 6).subgroupLattice.draw |>.shift (16, 0), hopf.draw 2 |>.shift (20, 0)] } :
        Picture Rat))]

/-- The checks, by name. -/
def checks : Array (String × Bool) :=
  (AlgebraPictures.dataChecks ++ dynkinChecks ++ numberChecks ++ rootChecks ++ coxeterChecks ++
    stringChecks ++ latticeChecks ++ spectralChecks ++ roomChecks ++ defectChecks ++ drawChecks).map
      fun (n, b) => ("algebra: " ++ n, b)

/-- The golden files of the gallery over ℚ(√3), as `PictureRender.goldenChecks` does it over ℚ. -/
def irrationalChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r := #[]
  for (name, pic) in AlgebraPictures.irrationalPictures do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      let d := pic.drawing { theme }
      let stem := s!"picture-{name}{suffix}"
      let files : List (String × ByteArray) := 
        [(s!"{stem}.svg", d.svg.toUTF8), (s!"{stem}.pdf", d.pdf),
          (s!"{stem}.png", (d.toPng 2).toOption.getD .empty)]
      for (file, bytes) in files do
        let path : System.FilePath := "examples" / file
        if update then
          IO.FS.writeBinFile path bytes
          IO.println s!"wrote {path}"
        else
          let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
          r := r.push (s!"picture golden {path}: same", !bytes.isEmpty && old.data == bytes.data)
  return r

/-- The golden files of the gallery of algebra. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  return (← PictureRender.goldenChecks update AlgebraPictures.pictures) ++
    (← irrationalChecks update)

end PILeanTest.AlgebraKinds
