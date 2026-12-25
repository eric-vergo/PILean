/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Roots, Strings and Spectral Sequences" =>
%%%
tag := "algebra-pictures"
%%%

```lean -show
namespace PILeanManual.AlgebraPicturesGuide
```

The modules `PILean.Algebra.*` draw the objects of algebra and of category theory: Dynkin diagrams,
Coxeter diagrams, root systems of rank 2, weight diagrams, string diagrams, lattices of subgroups and of fields, and
the pages of a spectral sequence.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture PILean.Exact PILean.Algebra
```

The second import is for `@[figure]` and `figure_links`, which record a figure and the theorem
about it ({ref "trust"}[Trust and Proofs]). You do not need it for a picture alone.

Each object is algebraic data. The function `draw` of the object gives an element of a picture
({ref "pictures"}[Pictures]). Thus you can put it beside each other element of a picture, and move
it or change its style.

The data is exact, and the kernel decides statements about it. Each section tells you which part of
the picture is the data and which part is an illustration.

With the package `pilean-mathlib`, you can draw a `CartanMatrix`, a `CoxeterMatrix`, the
subgroups of a finite group or a morphism of a monoidal category of Mathlib
({ref "mathlib-objects"}[Drawing Mathlib Objects]).

# Dynkin Diagrams
%%%
tag := "algebra-dynkin"
%%%

{name}`PILean.Algebra.Dynkin.A` to {name}`PILean.Algebra.Dynkin.G` are the finite types.
{name}`PILean.Algebra.DynkinType.affine` gives the affine type, and
{name}`PILean.Algebra.DynkinType.twisted` gives a twisted affine type.

```lean
/-- The type E₆. -/
def e6 : DynkinType := Dynkin.E 6

/-- The type F₄. -/
def f4 : DynkinType := Dynkin.F

/-- The affine type of B₄. -/
def affineB4 : DynkinType := (Dynkin.B 4).affine

/-- Three Dynkin diagrams. -/
@[figure]
def dynkin : Picture Rat where
  title := "Three Dynkin diagrams"
  unit := some 32
  elems :=
    [ e6.draw,
      f4.draw .roots |>.shift (6, 0),
      affineB4.draw .marks |>.shift (11, 0) ]

/-- The figure is written out, with its three types. The three
matrices are read back from their bonds. -/
theorem dynkin_spec :
    dynkin = {
      title := "Three Dynkin diagrams"
      unit := some 32
      elems :=
        [ e6.draw,
          f4.draw .roots |>.shift (6, 0),
          affineB4.draw .marks |>.shift (11, 0) ] } ∧
    e6 = Dynkin.E 6 ∧ f4 = Dynkin.F ∧
    affineB4 = (Dynkin.B 4).affine ∧
    ∀ t ∈ [e6, f4, affineB4],
      Cartan.ofBonds t.size t.cartan.bonds = t.cartan := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide +kernel

figure_links dynkin dynkin_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.dynkin (alt := "Three diagrams of circles with lines. The type E6 is a row of five circles with one circle above the middle, the type F4 is a row of four circles with a double line and an arrow in the middle, and the affine type B4 has a fork at its left end, with a blue circle and with the numbers 1, 1, 2, 2 and 2.")
:::

A Dynkin diagram is a Cartan matrix. You can write the matrix, and its diagram is drawn:

```lean
/-- A Cartan matrix that is not the matrix of a type. -/
def hyperbolic : Cartan := ⟨[[2, -1, 0], [-1, 2, -2], [0, -2, 2]]⟩

example : hyperbolic.IsCartan ∧ hyperbolic.type? = none := by
  decide +kernel

example : Dynkin.G.cartan.type? = some (Dynkin.G, [0, 1]) := by
  decide +kernel
```

{name}`PILean.Algebra.Cartan.draw` draws the matrix. The parameter `filled` fills some of the
circles, and `crossed` puts a cross in them. The labels are the numbers of the roots, their names,
the marks of the null root, or your own formulas ({name}`PILean.Algebra.DynkinLabels`).

Data that is not a diagram is a problem of the picture, and the picture is not drawn. This is so for
a matrix that is not a Cartan matrix ({name}`PILean.Algebra.Cartan.problems` lists what is wrong)
and for a name that is not the name of a type ({name}`PILean.Algebra.DynkinType.valid`), such as the
affine type of `E₉`:

```lean
example : (Dynkin.E 9).valid ∧ ¬ (Dynkin.E 9).affine.valid := by
  decide +kernel

example : (⟨[[2, -1], [0, 2]]⟩ : Cartan).problems =
    ["the entry (2, 1) is 0, and the entry (1, 2) is not"] := by
  decide +kernel
```

A name of low rank has the diagram of its matrix. Thus `D₂` has two circles without a line, and `B₁`
is one circle.

* Exact: the lines and the arrows. The diagram draws the bonds
  ({name}`PILean.Algebra.Cartan.bonds`), and the matrix is read back from them
  ({name}`PILean.Algebra.Cartan.ofBonds_bonds`). An arrow points to the shorter root.
* Decidable: that the matrix is a Cartan matrix, and that a given matrix is the matrix of a type
  ({name}`PILean.Algebra.Cartan.type?_sound`). The marks are orthogonal to all simple roots
  ({name}`PILean.Algebra.Cartan.marks?_sound`).
* Illustration: the places of the circles.

The simple roots have the order of Bourbaki. In the type G₂ the first root is the long one, as in
Mathlib.

# Coxeter Diagrams
%%%
tag := "algebra-coxeter"
%%%

A Coxeter group has generators and a number for each two of them. A
{name}`PILean.Algebra.Coxeter` is the matrix of these numbers: the entry `m` in row `i` and column
`j` is the power in the relation `(sᵢ sⱼ) ^ m = 1`. The number 0 stands for `∞`.

```lean
/-- The symmetry group of the 120-cell. -/
def h4 : Coxeter := Coxeter.H 4

/-- The triangle group with the numbers 3, 7 and 2. -/
def triangle372 : Coxeter := Coxeter.triangle 3 7 2

/-- The Weyl group of the type F₄. -/
def weylF4 : Coxeter := Dynkin.F.cartan.coxeter

/-- Three Coxeter diagrams. -/
@[figure]
def coxeter : Picture Rat where
  title := "Three Coxeter diagrams"
  unit := some 32
  elems :=
    [ h4.draw,
      triangle372.draw (labels := .generators) |>.shift (5, 0),
      weylF4.draw |>.shift (9, 0) ]

/-- The figure is written out, with its three matrices. The matrices
are read back from the lines. -/
theorem coxeter_spec :
    coxeter = {
      title := "Three Coxeter diagrams"
      unit := some 32
      elems :=
        [ h4.draw,
          triangle372.draw (labels := .generators) |>.shift (5, 0),
          weylF4.draw |>.shift (9, 0) ] } ∧
    h4 = Coxeter.H 4 ∧ triangle372 = Coxeter.triangle 3 7 2 ∧
    weylF4 = Dynkin.F.cartan.coxeter ∧
    ∀ M ∈ [h4, triangle372, weylF4],
      Coxeter.ofEdges M.size M.edges = M := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide +kernel

figure_links coxeter coxeter_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.coxeter (alt := "Three rows of circles with lines. The type H4 has four circles and the number 5 at its first line. The triangle group has three circles and the number 7 at one of its two lines. The type F4 has four circles and the number 4 at the line in the middle.")
:::

Two generators without a line commute: their number is 2. A line without a number has the number 3.

* Exact: the lines and their numbers. The matrix is read back from them
  ({name}`PILean.Algebra.Coxeter.ofEdges_edges`).
* Decidable: that the matrix is a Coxeter matrix ({name}`PILean.Algebra.Coxeter.IsCoxeter`). Another
  matrix is a problem of the picture.
* Illustration: the places of the circles.

{name}`PILean.Algebra.Cartan.coxeter` applies the usual rule to a Cartan matrix. PILean does not
prove that the result belongs to the Weyl group.

# Root Systems of Rank 2
%%%
tag := "algebra-roots"
%%%

The values {name}`PILean.Algebra.Rank2.A1A1`, {name}`PILean.Algebra.Rank2.A2`,
{name}`PILean.Algebra.Rank2.B2`, {name}`PILean.Algebra.Rank2.C2`,
{name}`PILean.Algebra.Rank2.BC2` and {name}`PILean.Algebra.Rank2.G2` are the root systems. The
systems A₂ and G₂ have coordinates in ℚ(√3).

```lean
/-- The root systems A₂ and G₂. -/
@[figure]
def roots : Picture (QSqrt 3) where
  title := "The root systems A₂ and G₂"
  unit := some 40
  elems :=
    [ Rank2.A2.draw (weights := true),
      Rank2.G2.draw .positive |>.shift (5, 0) ]

/-- The figure is written out, and its arrows are the roots
of two root systems. -/
theorem roots_spec :
    roots = {
      title := "The root systems A₂ and G₂"
      unit := some 40
      elems :=
        [ Rank2.A2.draw (weights := true),
          Rank2.G2.draw .positive |>.shift (5, 0) ] } ∧
    Rank2.A2.IsRootSystem ∧ Rank2.G2.IsRootSystem :=
  ⟨rfl, Rank2.isRootSystem_A2, Rank2.isRootSystem_G2⟩

figure_links roots roots_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.roots (alt := "Two systems of arrows from a point. The system A2 has six arrows of one length and two orange points, the fundamental weights. The system G2 has six short and six long arrows. In each system the dominant chamber is blue and the lines of the reflections are dashed.")
:::

* Exact: each root, each fundamental weight and the edges of the dominant chamber.
* Proved: the six systems satisfy the axioms of a root system, with the two simple roots as a base
  ({name}`PILean.Algebra.Rank2.IsRootSystem`).
* Illustration: the size of the chamber on the page, and the places of the labels. A label goes to a
  place where it is off the arrows and off the other labels. The line of a reflection has a gap
  where a label stands on it.

# Weight Diagrams
%%%
tag := "algebra-weights"
%%%

{name}`PILean.Algebra.Rank2.weightDiagram` draws the weights of the irreducible representation with
the highest weight `x ω₁ + y ω₂`. A weight has a circle round its dot for each multiplicity more
than 1. When the circles of two weights would meet, the weights have numbers. The parameter `mult`
chooses one of the two for each size ({name}`PILean.Algebra.WeightMarks`). The label `name` of the
highest weight is outside the hull.

```lean
/-- Two weight diagrams of A₂. -/
@[figure]
def weights : Picture (QSqrt 3) where
  title := "Two weight diagrams of A₂"
  unit := some 32
  elems :=
    [ Rank2.A2.weightDiagram 1 1,
      Rank2.A2.weightDiagram 2 2 (mult := .numbers)
        |>.shift (5, 0) ]

/-- The figure is written out. The multiplicities add up to
the dimensions 8 and 27. -/
theorem weights_spec :
    weights = {
      title := "Two weight diagrams of A₂"
      unit := some 32
      elems :=
        [ Rank2.A2.weightDiagram 1 1,
          Rank2.A2.weightDiagram 2 2 (mult := .numbers)
            |>.shift (5, 0) ] } ∧
    Rank2.A2.dimension 1 1 = 8 ∧
    Rank2.A2.Consistent 1 1 ∧
    Rank2.A2.dimension 2 2 = 27 ∧
    Rank2.A2.Consistent 2 2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links weights weights_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.weights (alt := "Two hexagons of dots. The small one has six dots and a dot with a circle in the middle. The large one has nineteen dots, with the number 2 at the six dots of the inner hexagon and the number 3 in the middle.")
:::

* Exact: the places of the weights. The multiplicities are computed with Freudenthal's formula.
* Decidable: that the multiplicities add up to the dimension of Weyl's formula, and that they are
  equal on the orbits of the Weyl group ({name}`PILean.Algebra.Rank2.Consistent`).
* Not proved: that the two formulas are correct for each representation. PILean does not define the
  representation.

# String Diagrams
%%%
tag := "algebra-strings"
%%%

A string diagram is a formula. `f ≫ g` is `f` and then `g` below it, and `f ⊗ g` is `f` with `g` on
its right. You read a diagram from the top down.

```lean
open scoped PILean.Algebra.StringDiagram
open PILean.Algebra.StringDiagram (cap cup equation)

/-- A multiplication: two wires that join. -/
def mult : StringDiagram ["A", "A"] ["A"] :=
  .spider ["A", "A"] ["A"]

/-- The product of three factors, the first two first. -/
def leftFirst : StringDiagram ["A", "A", "A"] ["A"] :=
  (mult ⊗ .id ["A"]) ≫ mult

/-- The product of three factors, the last two first. -/
def rightFirst : StringDiagram ["A", "A", "A"] ["A"] :=
  (.id ["A"] ⊗ mult) ≫ mult

/-- A wire that is bent up and down. -/
def bent : StringDiagram ["V"] ["V"] :=
  (cap "V" ⊗ .id ["V"]) ≫ (.id ["V"] ⊗ cup ⟨"V", true⟩)

/-- An associative law and a zig-zag identity. -/
@[figure]
def strings : Picture Rat where
  title := "Two laws as string diagrams"
  unit := some 34
  elems :=
    [ equation [leftFirst, rightFirst],
      equation (directed := true) [bent, .id ["V"]]
        |>.shift (8, 0) ]

/-- The figure is written out, with its diagrams. The bent wire
joins the top with the bottom, as the straight wire does. -/
theorem strings_spec :
    strings = {
      title := "Two laws as string diagrams"
      unit := some 34
      elems :=
        [ equation [leftFirst, rightFirst],
          equation (directed := true) [bent, .id ["V"]]
            |>.shift (8, 0) ] } ∧
    mult = .spider ["A", "A"] ["A"] ∧
    leftFirst = (mult ⊗ .id ["A"]) ≫ mult ∧
    rightFirst = (.id ["A"] ⊗ mult) ≫ mult ∧
    bent = (cap "V" ⊗ .id ["V"]) ≫
      (.id ["V"] ⊗ cup ⟨"V", true⟩) ∧
    bent.wiring = [(.top 0, .bottom 0)] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide +kernel

figure_links strings strings_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.strings (alt := "Two equations of string diagrams. In the first one two points with three wires each are on the left side and on the right side. In the second one a wire that is bent up and down equals a straight wire, with arrows.")
:::

The pieces are {name}`PILean.Algebra.StringDiagram.box`,
{name}`PILean.Algebra.StringDiagram.spider`, {name}`PILean.Algebra.StringDiagram.cup`,
{name}`PILean.Algebra.StringDiagram.cap`, {name}`PILean.Algebra.StringDiagram.braid`,
{name}`PILean.Algebra.StringDiagram.braidInv` and {name}`PILean.Algebra.StringDiagram.swap`. A
string such as `"A"` is a wire, and `⟨"A", true⟩` is its dual. The type of a diagram has its wires.
Thus a formula whose wires do not fit is an error when you compile the file.

* Exact: the wiring. {name}`PILean.Algebra.StringDiagram.wiring` tells which ends each strand joins,
  and it is computed from the strands that are drawn. The rows of the diagram fit
  ({name}`PILean.Algebra.StringDiagram.rows_fit`).
* Not claimed: that two diagrams are isotopic, or that an equation is true. That is a theorem about
  a category, and the picture does not prove it.
* Illustration: the places of the pieces and the shape of the curves.

The regions between the wires have no color.

# Lattices of Subgroups and Fields
%%%
tag := "algebra-lattices"
%%%

{name}`PILean.Diagram.FinMagma.subgroupLattice` finds all subgroups of a finite group and gives
their lattice. The numbers at the lines are the indices. The normal subgroups are blue, and
conjugate subgroups have one dashed frame. Name the subgroups yourself with the parameter `names`.

A line goes round a name that is in its way. An index is drawn when it has a place beside its line
where it is off the names and the other lines, and else it is left out:
{name}`PILean.Algebra.IndexLattice.omittedDegrees` lists the lines without their index. In the
lattice of the 30 subgroups of S₄ there are 19 of them, of 66. For a group with many subgroups, draw the
classes of conjugate subgroups
({name}`PILean.Diagram.FinMagma.subgroupClassLattice`), or draw the lattice without indices, with
`(degrees := false)`.

You write a lattice of fields with its towers. `("L", 2, "K")` is a cover: `L` has the degree 2
over `K`.

```lean
/-- The symmetric group of three letters. -/
def s3 : Diagram.FinMagma := symmetricGroup 3

/-- The subgroups of S₃. -/
def subgroupsS3 : IndexLattice := s3.subgroupLattice "S_3"

/-- The field `ℚ(√2, √3)` and its subfields. -/
def biquadratic : IndexLattice := .of
  [("\\mathbb{Q}(\\sqrt{2}, \\sqrt{3})", 2,
      "\\mathbb{Q}(\\sqrt{2})"),
    ("\\mathbb{Q}(\\sqrt{2}, \\sqrt{3})", 2,
      "\\mathbb{Q}(\\sqrt{6})"),
    ("\\mathbb{Q}(\\sqrt{2}, \\sqrt{3})", 2,
      "\\mathbb{Q}(\\sqrt{3})"),
    ("\\mathbb{Q}(\\sqrt{2})", 2, "\\mathbb{Q}"),
    ("\\mathbb{Q}(\\sqrt{6})", 2, "\\mathbb{Q}"),
    ("\\mathbb{Q}(\\sqrt{3})", 2, "\\mathbb{Q}")]

/-- The subgroups of S₃, and a tower of fields. -/
@[figure]
def lattices : Picture Rat where
  title := "Subgroups and fields"
  unit := some 34
  elems :=
    [ subgroupsS3.draw (name := "groups"),
      biquadratic.draw (name := "fields")
        |>.shift (8, 0) ]

/-- The figure is written out, with its two lattices. The group S₃
has six subgroups, and the degrees multiply along the towers. -/
theorem lattices_spec :
    lattices = {
      title := "Subgroups and fields"
      unit := some 34
      elems :=
        [ subgroupsS3.draw (name := "groups"),
          biquadratic.draw (name := "fields")
            |>.shift (8, 0) ] } ∧
    s3 = symmetricGroup 3 ∧
    subgroupsS3 = s3.subgroupLattice "S_3" ∧
    biquadratic = .of
      [("\\mathbb{Q}(\\sqrt{2}, \\sqrt{3})", 2,
          "\\mathbb{Q}(\\sqrt{2})"),
        ("\\mathbb{Q}(\\sqrt{2}, \\sqrt{3})", 2,
          "\\mathbb{Q}(\\sqrt{6})"),
        ("\\mathbb{Q}(\\sqrt{2}, \\sqrt{3})", 2,
          "\\mathbb{Q}(\\sqrt{3})"),
        ("\\mathbb{Q}(\\sqrt{2})", 2, "\\mathbb{Q}"),
        ("\\mathbb{Q}(\\sqrt{6})", 2, "\\mathbb{Q}"),
        ("\\mathbb{Q}(\\sqrt{3})", 2, "\\mathbb{Q}")] ∧
    s3.subgroups.length = 6 ∧
    subgroupsS3.problems = [] ∧ biquadratic.problems = [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links lattices lattices_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.lattices (alt := "On the left the lattice of the six subgroups of the symmetric group of three letters, with the three subgroups of order 2 in a dashed frame. On the right the field of the rational numbers with the square roots of 2 and 3, its three quadratic subfields and the rational numbers. The lines have the numbers 2 and 3.")
:::

{name}`PILean.Algebra.IndexLattice.dual` turns a lattice upside down and gives new names to its
members. Thus the fields of a Galois extension come from the subgroups of its group.

* Decidable: that each set is a subgroup, that the lines are the covers of a lattice, and that the
  degrees multiply along the towers ({name}`PILean.Algebra.IndexLattice.problems`). Then two towers
  with the same ends have one product ({name}`PILean.Algebra.IndexLattice.TowerLaw.prod_eq`).
* Not checked: the names. PILean does not know that a formula names a field, or that a field is the
  fixed field of a subgroup. The package `pilean-mathlib` proves it for an extension
  ({ref "mathlib-objects-groups"}[Groups and Fields]).
* Illustration: the places of the members.

# Spectral Sequences
%%%
tag := "algebra-spectral"
%%%

A spectral sequence is the list of its generators with their places, and the list of its
differentials. Each generator generates a cyclic group: ℤ, or ℤ/n when you give the order. PILean
computes the pages.

```lean
/-- The spectral sequence of a bundle of circles. -/
def circleBundle : SpectralSequence where
  classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)),
    ("e", (0, 1)), ("ex", (2, 1)), ("ex^2", (4, 1))]
  differentials :=
    [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]
  converged := true

/-- The pages for the bundle of the 5-sphere over the
complex projective plane. -/
@[figure]
def pages : Picture Rat where
  title := "Two pages of a spectral sequence"
  unit := some 34
  elems := circleBundle.row

/-- The figure is written out, with its data. The differentials have
the bidegree (2, -1), and two classes are left. -/
theorem pages_spec :
    pages = {
      title := "Two pages of a spectral sequence"
      unit := some 34
      elems := circleBundle.row } ∧
    circleBundle = {
      classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)),
        ("e", (0, 1)), ("ex", (2, 1)), ("ex^2", (4, 1))]
      differentials :=
        [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]
      converged := true } ∧
    circleBundle.problems = [] ∧
    (circleBundle.page 2).Graded ∧
    (circleBundle.page 3).classes.map (·.place) =
      [(0, 0), (4, 1)] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links pages pages_spec
```

:::figure PILeanManual.AlgebraPicturesGuide.pages (alt := "Two grids with axes p and q. The page E2 has the group ℤ at six places and two blue arrows, each two steps to the right and one step down. The page E3 is the last one and has the group ℤ at the places (0, 0) and (4, 1).")
:::

{name}`PILean.Algebra.SpectralSequence.draw` draws one page, and
{name}`PILean.Algebra.SpectralSequence.row` draws all pages with a change. The entries are the
groups, the generators or dots ({name}`PILean.Algebra.PageEntries`).

The last page with a change has the title `E_r`. Set the field `converged` to `true` to say that no
differential follows, also none that the list does not have. Then the title is `E_r = E_∞`. PILean
does not check this statement: it knows only the differentials of the list. In the same way, an
empty place shows that the list has no class there. When your list is a part of a page, say so in
the picture.

The field `grading` sets the convention ({name}`PILean.Algebra.Grading`):

* `.cohomological`: the differential of the page `r` has the bidegree `(r, 1 - r)`.
* `.homological`: it has the bidegree `(-r, r - 1)`.
* `.adams`: the axes are `t - s` and `s`, and the differential goes one step to the left and `r`
  steps up.

The field `lines` has products and extensions. `⟨"h_1", "h_1^2", some (1, 1)⟩` is a product of the
degree `(1, 1)`, a solid line. `⟨"c", "g", none⟩` is an extension, a dashed line on the last page
between two places of one total degree.

{name}`PILean.Algebra.SpectralSequence.problems` finds the errors:

```lean (name := spectralProblems)
#eval { circleBundle with
  differentials := [⟨2, "e", "x^2", 1⟩] }.problems
```

```leanResult spectralProblems
```

It also finds a differential from a class that is gone, a composite of two differentials that is not
zero, a map that does not respect the orders, a line of a wrong degree, and an extension of a class
that is not there on the last page.

* Decidable: the bidegrees, and `d ∘ d = 0`.
* Computed: the next page. Its kernels and images are those of the multiplication by a number
  ({name}`PILean.Algebra.kernelGen_spec`,
  {name}`PILean.Algebra.image_spec`). A page without a differential is equal to the
  next one ({name}`PILean.Algebra.SpectralSequence.page_stable`).
* Not claimed: that the data is the spectral sequence of a given space or complex, that the list of
  classes is complete, and that the last page is `E_∞`. These are statements of the author.

A differential maps one generator to a multiple of one generator. To draw a page with other maps,
write the page with {name}`PILean.Algebra.SpectralPage.of`. The page has the arrows between two
groups of the list that have the correct bidegree. Each other arrow is in the field
{name}`PILean.Algebra.SpectralPage.problems`, and then the picture has a problem and is not drawn.
PILean does not compute the page after it.

## Stepping Through the Pages
%%%
tag := "algebra-spectral-film"
%%%

{name}`PILean.Algebra.SpectralSequence.film` is a scene ({ref "scenes"}[Scenes]). On each page the
differentials are drawn, and then the entries change. The scene has a pause at each page and at its
differentials. It plays one time and stops at the last page.

```lean (name := spectralFilm)
/-- The pages of the spectral sequence, one after the other. -/
def film : Scene Rat := circleBundle.film

#eval film.pauses.map (·.1)
```

```leanResult spectralFilm
```

```lean -show
end PILeanManual.AlgebraPicturesGuide
```
