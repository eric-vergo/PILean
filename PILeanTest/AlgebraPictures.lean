/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra
import PILean.Picture
import PILean.Trust.Attr

/-!
# The gallery of pictures of algebra

Pictures for each kind of `PILean.Algebra`, with theorems that write the pictures out and state what
their data is. The golden files are in `examples/` (`picture-algebra-*`), and
`PILeanTest.AlgebraKinds` has the checks.

## Main definitions

* `finiteTypes`, `affineTypes`, `otherDiagrams`, `coxeterDiagrams`, `rootSystems`,
  `moreRootSystems`, `weightDiagrams`, `monoidLaws`, `dualsAndBraids`, `galoisCorrespondence`,
  `subgroupLattices`, `symmetricGroupClasses`, `circleBundle`, `pathFibration`, `gradings`.
* `pictures`, `irrationalPictures`: the pictures over ℚ and over ℚ(√3), with the names of
  their files.
* `pathFilm`: the pages of `pathFibration` as a scene.
-/

namespace PILeanTest.AlgebraPictures

open PILean PILean.Picture PILean.Exact PILean.Algebra
open scoped PILean.Algebra.StringDiagram
open PILean.Algebra.StringDiagram (equation cap cup box braid)
open PILean.Diagram

/-- The Dynkin diagrams of the finite types. -/
@[figure]
def finiteTypes : Picture Rat where
  title := "The Dynkin diagrams of the finite types"
  description := "Nine diagrams in rows: A5, B5, C5, D6, E6, E7, E8, F4 and G2, with the \
    simple roots numbered. Arrows point to the shorter roots."
  unit := some 30
  elems :=
    [ (Dynkin.A 5).draw,
      (Dynkin.B 5).draw |>.shift (8, 0),
      (Dynkin.C 5).draw |>.shift (0, -2),
      (Dynkin.D 6).draw |>.shift (8, -2),
      (Dynkin.E 6).draw |>.shift (0, -9 / 2),
      (Dynkin.E 7).draw |>.shift (8, -9 / 2),
      (Dynkin.E 8).draw |>.shift (0, -7),
      Dynkin.F.draw |>.shift (8, -7),
      Dynkin.G.draw |>.shift (13, -7),
      node "" "$A_5$" |>.pos at(-1, 0),
      node "" "$B_5$" |>.pos at(7, 0),
      node "" "$C_5$" |>.pos at(-1, -2),
      node "" "$D_6$" |>.pos at(7, -2),
      node "" "$E_6$" |>.pos at(-1, -9 / 2),
      node "" "$E_7$" |>.pos at(7, -9 / 2),
      node "" "$E_8$" |>.pos at(-1, -7),
      node "" "$F_4$" |>.pos at(7, -7),
      node "" "$G_2$" |>.pos at(25 / 2 - 1 / 4, -7) ]

/-- The matrices are Cartan matrices, each is found again from its bonds, which are what the diagram
draws, and `Cartan.type?` gives each its type. The matrices of F₄ and G₂ are written out. -/
theorem finiteTypes_spec :
    finiteTypes = {
      title := "The Dynkin diagrams of the finite types"
      description := "Nine diagrams in rows: A5, B5, C5, D6, E6, E7, E8, F4 and G2, with the \
        simple roots numbered. Arrows point to the shorter roots."
      unit := some 30
      elems :=
        [ (Dynkin.A 5).draw,
          (Dynkin.B 5).draw |>.shift (8, 0),
          (Dynkin.C 5).draw |>.shift (0, -2),
          (Dynkin.D 6).draw |>.shift (8, -2),
          (Dynkin.E 6).draw |>.shift (0, -9 / 2),
          (Dynkin.E 7).draw |>.shift (8, -9 / 2),
          (Dynkin.E 8).draw |>.shift (0, -7),
          Dynkin.F.draw |>.shift (8, -7),
          Dynkin.G.draw |>.shift (13, -7),
          node "" "$A_5$" |>.pos at(-1, 0),
          node "" "$B_5$" |>.pos at(7, 0),
          node "" "$C_5$" |>.pos at(-1, -2),
          node "" "$D_6$" |>.pos at(7, -2),
          node "" "$E_6$" |>.pos at(-1, -9 / 2),
          node "" "$E_7$" |>.pos at(7, -9 / 2),
          node "" "$E_8$" |>.pos at(-1, -7),
          node "" "$F_4$" |>.pos at(7, -7),
          node "" "$G_2$" |>.pos at(25 / 2 - 1 / 4, -7) ] } ∧
      (∀ t ∈ [Dynkin.A 5, Dynkin.B 5, Dynkin.C 5, Dynkin.D 6, Dynkin.E 6, Dynkin.E 7, Dynkin.E 8,
          Dynkin.F, Dynkin.G], t.cartan.IsCartan ∧ t.cartan.type? = some (t, List.range t.size) ∧
          Cartan.ofBonds t.size t.cartan.bonds = t.cartan) ∧
      (Dynkin.F).cartan = ⟨[[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]]⟩ ∧
      (Dynkin.G).cartan = ⟨[[2, -3], [-1, 2]]⟩ ∧
      figure_pins% finiteTypes := by
  refine ⟨rfl, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links finiteTypes finiteTypes_spec

/-- The affine Dynkin diagrams with the marks of the null root. -/
@[figure]
def affineTypes : Picture Rat where
  title := "Affine Dynkin diagrams with their marks"
  description := "Ten diagrams in rows. The affine vertex is blue, and each vertex has the \
    coefficient of its simple root in the null root."
  unit := some 30
  elems :=
    [ (Dynkin.A 1).affine.draw .marks,
      (Dynkin.A 5).affine.draw .marks |>.shift (3, 0),
      (Dynkin.B 5).affine.draw .marks |>.shift (10, 1 / 2),
      (Dynkin.C 5).affine.draw .marks |>.shift (0, -5 / 2),
      (Dynkin.D 6).affine.draw .marks |>.shift (10, -5 / 2),
      (Dynkin.E 6).affine.draw .marks |>.shift (0, -6),
      (Dynkin.E 7).affine.draw .marks |>.shift (8, -6),
      (Dynkin.E 8).affine.draw .marks |>.shift (0, -17 / 2),
      Dynkin.F.affine.draw .marks |>.shift (10, -17 / 2),
      Dynkin.G.affine.draw .marks |>.shift (5, -5) ]

/-- The matrices are Cartan matrices that are found again from their bonds. The marks of the types
of E₈ and F₄ are written out; by `Cartan.marks?_sound` they are orthogonal to all simple roots. -/
theorem affineTypes_spec :
    affineTypes = {
      title := "Affine Dynkin diagrams with their marks"
      description := "Ten diagrams in rows. The affine vertex is blue, and each vertex has the \
        coefficient of its simple root in the null root."
      unit := some 30
      elems :=
        [ (Dynkin.A 1).affine.draw .marks,
          (Dynkin.A 5).affine.draw .marks |>.shift (3, 0),
          (Dynkin.B 5).affine.draw .marks |>.shift (10, 1 / 2),
          (Dynkin.C 5).affine.draw .marks |>.shift (0, -5 / 2),
          (Dynkin.D 6).affine.draw .marks |>.shift (10, -5 / 2),
          (Dynkin.E 6).affine.draw .marks |>.shift (0, -6),
          (Dynkin.E 7).affine.draw .marks |>.shift (8, -6),
          (Dynkin.E 8).affine.draw .marks |>.shift (0, -17 / 2),
          Dynkin.F.affine.draw .marks |>.shift (10, -17 / 2),
          Dynkin.G.affine.draw .marks |>.shift (5, -5) ] } ∧
      (∀ t ∈ [Dynkin.A 1, Dynkin.A 5, Dynkin.B 5, Dynkin.C 5, Dynkin.D 6, Dynkin.E 6, Dynkin.E 7,
          Dynkin.E 8, Dynkin.F, Dynkin.G], t.affine.cartan.IsCartan ∧
          Cartan.ofBonds t.affine.size t.affine.cartan.bonds = t.affine.cartan) ∧
      (Dynkin.E 8).affine.cartan.marks? = some [1, 2, 3, 4, 6, 5, 4, 3, 2] ∧
      Dynkin.F.affine.cartan.marks? = some [1, 2, 3, 4, 2] ∧
      figure_pins% affineTypes := by
  refine ⟨rfl, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links affineTypes affineTypes_spec

/-- Diagrams of other matrices. -/
@[figure]
def otherDiagrams : Picture Rat where
  title := "Dynkin diagrams of other matrices"
  description := "A twisted affine type with the names of its roots, a matrix whose bond \
    has the numbers 3 and 2, a triangle, the type E10, and two diagrams with \
    crossed and with filled vertices."
  unit := some 34
  elems :=
    [ (Dynkin.D 4).twisted 3 |>.draw .roots,
      Cartan.draw ⟨[[2, -3], [-2, 2]]⟩ |>.shift (4, 0),
      Cartan.draw ⟨[[2, -1, -1], [-1, 2, -2], [-1, -1, 2]]⟩ |>.shift (7, 0),
      (Dynkin.E 10).draw |>.shift (0, -5 / 2),
      (Dynkin.A 4).draw (crossed := [1]) |>.shift (0, -4),
      (Dynkin.A 5).draw (filled := [0, 2, 4]) |>.shift (9 / 2, -4) ]

/-- The matrix of the twisted type, the bond of the second matrix, which has no type here, and the
type E₁₀, which has no null root. -/
theorem otherDiagrams_spec :
    otherDiagrams = {
      title := "Dynkin diagrams of other matrices"
      description := "A twisted affine type with the names of its roots, a matrix whose bond \
        has the numbers 3 and 2, a triangle, the type E10, and two diagrams with \
        crossed and with filled vertices."
      unit := some 34
      elems :=
        [ (Dynkin.D 4).twisted 3 |>.draw .roots,
          Cartan.draw ⟨[[2, -3], [-2, 2]]⟩ |>.shift (4, 0),
          Cartan.draw ⟨[[2, -1, -1], [-1, 2, -2], [-1, -1, 2]]⟩ |>.shift (7, 0),
          (Dynkin.E 10).draw |>.shift (0, -5 / 2),
          (Dynkin.A 4).draw (crossed := [1]) |>.shift (0, -4),
          (Dynkin.A 5).draw (filled := [0, 2, 4]) |>.shift (9 / 2, -4) ] } ∧
      ((Dynkin.D 4).twisted 3).cartan = ⟨[[2, -1, 0], [-1, 2, -1], [0, -3, 2]]⟩ ∧
      (⟨[[2, -3], [-2, 2]]⟩ : Cartan).type? = none ∧
      (⟨[[2, -3], [-2, 2]]⟩ : Cartan).bonds = [((0, 1), .pair 3 2)] ∧
      (Dynkin.E 10).cartan.marks? = none ∧
      figure_pins% otherDiagrams := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links otherDiagrams otherDiagrams_spec

/-- The Coxeter diagram of the symmetries of the regular pentagon. -/
def pentagonGroup : Coxeter := .I 5

/-- The Coxeter diagram of the symmetries of the icosahedron. -/
def icosahedronGroup : Coxeter := .H 3

/-- The Coxeter diagram of the symmetries of the 600-cell. -/
def cellGroup : Coxeter := .H 4

/-- The Coxeter diagram of the Weyl group of type D₅. -/
def weylGroup : Coxeter := (Dynkin.D 5).cartan.coxeter

/-- The group of the reflections in the sides of a hyperbolic triangle with the angles `π / 3`,
`π / 7` and 0. -/
def triangleGroup : Coxeter := .triangle 3 7 0

/-- Coxeter diagrams of finite groups and of a triangle group. -/
@[figure]
def coxeterDiagrams : Picture Rat where
  title := "Coxeter diagrams"
  description := "Five diagrams with the symbols of their groups: a line with the number 5, two \
    paths whose first line has the number 5, a path with a fork at its end, and a triangle whose \
    sides have the numbers 3, which is not written, 7 and infinity."
  unit := some 34
  elems :=
    [ pentagonGroup.draw .generators,
      icosahedronGroup.draw .generators |>.shift (4, 0),
      cellGroup.draw .generators |>.shift (9, 0),
      weylGroup.draw .generators |>.shift (0, -3),
      triangleGroup.draw .generators |>.shift (9, -3),
      node "" "$I_2(5)$" |>.pos at(-6 / 5, 0),
      node "" "$H_3$" |>.pos at(3, 0),
      node "" "$H_4$" |>.pos at(8, 0),
      node "" "$D_5$" |>.pos at(-6 / 5, -3),
      node "" "$\\Delta(3, 7, \\infty)$" |>.pos at(7, -3) ]

/-- The matrices are Coxeter matrices, each is found again from its lines, and the lines are these
ones. -/
theorem coxeterDiagrams_spec :
    coxeterDiagrams = {
      title := "Coxeter diagrams"
      description := "Five diagrams with the symbols of their groups: a line with the number 5, \
        two paths whose first line has the number 5, a path with a fork at its end, and a \
        triangle whose sides have the numbers 3, which is not written, 7 and infinity."
      unit := some 34
      elems :=
        [ pentagonGroup.draw .generators,
          icosahedronGroup.draw .generators |>.shift (4, 0),
          cellGroup.draw .generators |>.shift (9, 0),
          weylGroup.draw .generators |>.shift (0, -3),
          triangleGroup.draw .generators |>.shift (9, -3),
          node "" "$I_2(5)$" |>.pos at(-6 / 5, 0),
          node "" "$H_3$" |>.pos at(3, 0),
          node "" "$H_4$" |>.pos at(8, 0),
          node "" "$D_5$" |>.pos at(-6 / 5, -3),
          node "" "$\\Delta(3, 7, \\infty)$" |>.pos at(7, -3) ] } ∧
      (∀ M ∈ [pentagonGroup, icosahedronGroup, cellGroup, weylGroup, triangleGroup],
        M.IsCoxeter ∧ .ofEdges M.size M.edges = M) ∧
      pentagonGroup.edges = [((0, 1), 5)] ∧
      icosahedronGroup.edges = [((0, 1), 5), ((1, 2), 3)] ∧
      cellGroup.edges = [((0, 1), 5), ((1, 2), 3), ((2, 3), 3)] ∧
      weylGroup.edges = [((0, 1), 3), ((1, 2), 3), ((2, 3), 3), ((2, 4), 3)] ∧
      triangleGroup.edges = [((0, 1), 3), ((0, 2), 0), ((1, 2), 7)] ∧
      figure_pins% coxeterDiagrams := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links coxeterDiagrams coxeterDiagrams_spec

/-- The root systems of rank 2 with their dominant chambers. -/
@[figure]
def rootSystems : Picture (QSqrt 3) where
  title := "Root systems of rank 2"
  description := "Three systems of arrows from a point: A2 with six roots, B2 with eight \
    and G2 with twelve. The dominant chamber is blue, and the lines of the \
    reflections are dashed."
  unit := some 38
  elems :=
    [ Rank2.A2.draw .positive,
      Rank2.B2.draw .positive |>.shift (5, 0),
      Rank2.G2.draw .positive |>.shift (23 / 2, 0),
      node "" "$A_2$" |>.pos at(0, -3),
      node "" "$B_2$" |>.pos at(5, -3),
      node "" "$G_2$" |>.pos at(23 / 2, -3) ]

/-- The vectors satisfy the axioms of a root system with the two simple roots as a base, and there
are 6, 8 and 12 of them. -/
theorem rootSystems_spec :
    rootSystems = {
      title := "Root systems of rank 2"
      description := "Three systems of arrows from a point: A2 with six roots, B2 with eight \
        and G2 with twelve. The dominant chamber is blue, and the lines of the \
        reflections are dashed."
      unit := some 38
      elems :=
        [ Rank2.A2.draw .positive,
          Rank2.B2.draw .positive |>.shift (5, 0),
          Rank2.G2.draw .positive |>.shift (23 / 2, 0),
          node "" "$A_2$" |>.pos at(0, -3),
          node "" "$B_2$" |>.pos at(5, -3),
          node "" "$G_2$" |>.pos at(23 / 2, -3) ] } ∧
      Rank2.A2.IsRootSystem ∧
      (Rank2.B2 : Rank2 (QSqrt 3)).IsRootSystem ∧
      Rank2.G2.IsRootSystem ∧
      (Rank2.A2.coeffs.length = 6 ∧ (Rank2.B2 : Rank2 (QSqrt 3)).coeffs.length = 8 ∧
          Rank2.G2.coeffs.length = 12) ∧
      figure_pins% rootSystems := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links rootSystems rootSystems_spec

/-- The product of two systems of rank 1, C₂ and BC₂. -/
@[figure]
def moreRootSystems : Picture Rat where
  title := "The root systems of the types A1 times A1, C2 and BC2"
  description := "Three systems of arrows from a point. In the last one a shorter and a \
    longer arrow have the same direction four times."
  unit := some 34
  elems :=
    [ Rank2.A1A1.draw (weights := true),
      Rank2.C2.draw |>.shift (11 / 2, 0),
      Rank2.BC2.draw |>.shift (12, 0) ]

/-- The vectors satisfy the axioms of a root system; BC₂ has twelve roots and is not reduced. -/
theorem moreRootSystems_spec :
    moreRootSystems = {
      title := "The root systems of the types A1 times A1, C2 and BC2"
      description := "Three systems of arrows from a point. In the last one a shorter and a \
        longer arrow have the same direction four times."
      unit := some 34
      elems :=
        [ Rank2.A1A1.draw (weights := true),
          Rank2.C2.draw |>.shift (11 / 2, 0),
          Rank2.BC2.draw |>.shift (12, 0) ] } ∧
      (Rank2.A1A1 : Rank2 Rat).IsRootSystem ∧
      (Rank2.C2 : Rank2 Rat).IsRootSystem ∧
      (Rank2.BC2 : Rank2 Rat).IsRootSystem ∧
      (Rank2.BC2 : Rank2 Rat).coeffs.length = 12 ∧
      figure_pins% moreRootSystems := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links moreRootSystems moreRootSystems_spec

/-- Weight diagrams of A₂ and G₂. -/
@[figure]
def weightDiagrams : Picture (QSqrt 3) where
  title := "Weight diagrams of the types A2 and G2"
  description := "A hexagon with one circle round its middle dot, a larger hexagon with \
    sides of two lengths and the dominant chamber, and a figure with twelve \
    sides whose inner dots have numbers."
  unit := some 30
  elems :=
    [ Rank2.A2.weightDiagram 1 1,
      Rank2.A2.weightDiagram 3 1 (walls := true) (chamber := true) |>.shift (5, 0),
      Rank2.G2.weightDiagram 1 1 (mult := .numbers) |>.shift (11, 0) ]

/-- The multiplicities add up to the dimensions 8, 24 and 64 of Weyl's formula, and they are equal
on the orbits of the Weyl group. -/
theorem weightDiagrams_spec :
    weightDiagrams = {
      title := "Weight diagrams of the types A2 and G2"
      description := "A hexagon with one circle round its middle dot, a larger hexagon with \
        sides of two lengths and the dominant chamber, and a figure with twelve \
        sides whose inner dots have numbers."
      unit := some 30
      elems :=
        [ Rank2.A2.weightDiagram 1 1,
          Rank2.A2.weightDiagram 3 1 (walls := true) (chamber := true) |>.shift (5, 0),
          Rank2.G2.weightDiagram 1 1 (mult := .numbers) |>.shift (11, 0) ] } ∧
      (Rank2.A2.Consistent 1 1 ∧ Rank2.A2.dimension 1 1 = 8) ∧
      (Rank2.A2.Consistent 3 1 ∧ Rank2.A2.dimension 3 1 = 24) ∧
      (Rank2.G2.Consistent 1 1 ∧ Rank2.G2.dimension 1 1 = 64) ∧
      figure_pins% weightDiagrams := by
  refine ⟨rfl, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links weightDiagrams weightDiagrams_spec

/-- The laws of a monoid as string diagrams. -/
@[figure]
def monoidLaws : Picture Rat where
  title := "The laws of a monoid"
  description := "Two equations of string diagrams that are read from the top down: \
    associativity, and the law of the unit, which is a small circle."
  unit := some 34
  elems :=
    let m : StringDiagram ["A", "A"] ["A"] := .spider ["A", "A"] ["A"]
    let u : StringDiagram [] ["A"] := .spider [] ["A"] true
    [ equation [(m ⊗ .id ["A"]) ≫ m, (.id ["A"] ⊗ m) ≫ m],
      equation [(u ⊗ .id ["A"]) ≫ m, .id ["A"], (.id ["A"] ⊗ u) ≫ m] |>.shift (15 / 2, 0) ]

/-- What the strands of the two sides of associativity join. The two sides have different wirings:
the equation is a law, and the picture does not prove it. -/
theorem monoidLaws_spec :
    monoidLaws = {
      title := "The laws of a monoid"
      description := "Two equations of string diagrams that are read from the top down: \
        associativity, and the law of the unit, which is a small circle."
      unit := some 34
      elems :=
        let m : StringDiagram ["A", "A"] ["A"] := .spider ["A", "A"] ["A"]
        let u : StringDiagram [] ["A"] := .spider [] ["A"] true
        [ equation [(m ⊗ .id ["A"]) ≫ m, (.id ["A"] ⊗ m) ≫ m],
          equation [(u ⊗ .id ["A"]) ≫ m, .id ["A"], (.id ["A"] ⊗ u) ≫ m] |>.shift (15 / 2, 0) ] } ∧
      (let m : StringDiagram ["A", "A"] ["A"] := .spider ["A", "A"] ["A"];
        ((m ⊗ .id ["A"]) ≫ m).wiring =
          [(.top 0, .input 0 0), (.top 1, .input 0 1), (.output 0 0, .input 1 0),
            (.top 2, .input 1 1), (.bottom 0, .output 1 0)] ∧
          ((.id ["A"] ⊗ m) ≫ m).wiring =
            [(.top 0, .input 1 0), (.top 1, .input 0 0), (.top 2, .input 0 1),
              (.output 0 0, .input 1 1), (.bottom 0, .output 1 0)]) ∧
      figure_pins% monoidLaws := by
  refine ⟨rfl, ?_, by figure_pins⟩ <;> decide +kernel

figure_links monoidLaws monoidLaws_spec

/-- A zig-zag identity, a trace and the Yang–Baxter equation. -/
@[figure]
def dualsAndBraids : Picture Rat where
  title := "Duals, a trace and the Yang–Baxter equation"
  description := "A bent wire equal to a straight one, a box with its wire closed round \
    it, and two braidings of three colored wires that are equal."
  unit := some 34
  elems :=
    [ equation [(cap "V" ⊗ .id ["V"]) ≫ (.id ["V"] ⊗ cup ⟨"V", true⟩), .id ["V"]]
        (directed := true),
      (cap "V" ≫ (box "f" ["V"] ["V"] ⊗ .id [⟨"V", true⟩]) ≫ cup "V").draw (directed := true)
        |>.shift (6, 1 / 2),
      equation (accents := [("A", 0), ("B", 1), ("C", 2)])
        [(braid "A" "B" ⊗ .id ["C"]) ≫ (.id ["B"] ⊗ braid "A" "C") ≫
            (braid "B" "C" ⊗ .id ["A"]),
          (.id ["A"] ⊗ braid "B" "C") ≫ (braid "A" "C" ⊗ .id ["B"]) ≫
            (.id ["C"] ⊗ braid "A" "B")]
        |>.shift (17 / 2, 1 / 2) ]

/-- The bent wire joins the top with the bottom, and the two braidings join the same ends. -/
theorem dualsAndBraids_spec :
    dualsAndBraids = {
      title := "Duals, a trace and the Yang–Baxter equation"
      description := "A bent wire equal to a straight one, a box with its wire closed round \
        it, and two braidings of three colored wires that are equal."
      unit := some 34
      elems :=
        [ equation [(cap "V" ⊗ .id ["V"]) ≫ (.id ["V"] ⊗ cup ⟨"V", true⟩), .id ["V"]]
            (directed := true),
          (cap "V" ≫ (box "f" ["V"] ["V"] ⊗ .id [⟨"V", true⟩]) ≫ cup "V").draw (directed := true)
            |>.shift (6, 1 / 2),
          equation (accents := [("A", 0), ("B", 1), ("C", 2)])
            [(braid "A" "B" ⊗ .id ["C"]) ≫ (.id ["B"] ⊗ braid "A" "C") ≫
                (braid "B" "C" ⊗ .id ["A"]),
              (.id ["A"] ⊗ braid "B" "C") ≫ (braid "A" "C" ⊗ .id ["B"]) ≫
                (.id ["C"] ⊗ braid "A" "B")]
            |>.shift (17 / 2, 1 / 2) ] } ∧
      ((cap "V" ⊗ .id ["V"]) ≫ (.id ["V"] ⊗ cup ⟨"V", true⟩)).wiring = [(.top 0, .bottom 0)] ∧
      ((braid "A" "B" ⊗ .id ["C"]) ≫ (.id ["B"] ⊗ braid "A" "C") ≫
          (braid "B" "C" ⊗ .id ["A"])).wiring =
        ((.id ["A"] ⊗ braid "B" "C") ≫ (braid "A" "C" ⊗ .id ["B"]) ≫
          (.id ["C"] ⊗ braid "A" "B")).wiring ∧
      figure_pins% dualsAndBraids := by
  refine ⟨rfl, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links dualsAndBraids dualsAndBraids_spec

/-- The subgroups of the dihedral group of order 8, and the fields of the polynomial `X⁴ - 2`. -/
@[figure]
def galoisCorrespondence : Picture Rat where
  title := "The Galois correspondence of the polynomial X^4 - 2"
  description := "The lattice of the ten subgroups of the dihedral group of order 8, and \
    below it the lattice of the ten fields between the rational numbers and \
    the splitting field, which is the same lattice upside down. Here alpha \
    is the real fourth root of 2."
  unit := some 34
  elems :=
    let L := (dihedralGroup 4).subgroupLattice "D_4"
    [ L.draw (degrees := false) (name := "groups"),
      (L.dual ["\\mathbb{Q}(\\alpha, i)", "\\mathbb{Q}(\\sqrt{2}, i)", "\\mathbb{Q}(\\alpha)",
          "\\mathbb{Q}((1+i)\\alpha)", "\\mathbb{Q}(i\\alpha)", "\\mathbb{Q}((1-i)\\alpha)",
          "\\mathbb{Q}(i)", "\\mathbb{Q}(\\sqrt{2})", "\\mathbb{Q}(\\sqrt{-2})",
          "\\mathbb{Q}"]).draw
          (degrees := false) (name := "fields")
        |>.shift (0, -6) ]

/-- The ten sets are subgroups, the picture has a lattice with multiplicative indices, and the six
normal subgroups are marked. That the names of the fields are those of the fixed fields is not
checked. -/
theorem galoisCorrespondence_spec :
    galoisCorrespondence = {
      title := "The Galois correspondence of the polynomial X^4 - 2"
      description := "The lattice of the ten subgroups of the dihedral group of order 8, and \
        below it the lattice of the ten fields between the rational numbers and \
        the splitting field, which is the same lattice upside down. Here alpha \
        is the real fourth root of 2."
      unit := some 34
      elems :=
        let L := (dihedralGroup 4).subgroupLattice "D_4"
        [ L.draw (degrees := false) (name := "groups"),
          (L.dual ["\\mathbb{Q}(\\alpha, i)", "\\mathbb{Q}(\\sqrt{2}, i)", "\\mathbb{Q}(\\alpha)",
              "\\mathbb{Q}((1+i)\\alpha)", "\\mathbb{Q}(i\\alpha)", "\\mathbb{Q}((1-i)\\alpha)",
              "\\mathbb{Q}(i)", "\\mathbb{Q}(\\sqrt{2})", "\\mathbb{Q}(\\sqrt{-2})",
              "\\mathbb{Q}"]).draw
              (degrees := false) (name := "fields")
            |>.shift (0, -6) ] } ∧
      (dihedralGroup 4).subgroups.length = 10 ∧
      (∀ s ∈ (dihedralGroup 4).subgroups, (dihedralGroup 4).IsSubgroup s) ∧
      ((dihedralGroup 4).subgroupLattice "D_4").problems = [] ∧
      ((dihedralGroup 4).subgroupLattice "D_4").marked = [0, 1, 6, 7, 8, 9] ∧
      figure_pins% galoisCorrespondence := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links galoisCorrespondence galoisCorrespondence_spec

/-- The subgroups of the quaternion group, of the cyclic group of order 12 and of the
alternating group of four letters. -/
@[figure]
def subgroupLattices : Picture Rat where
  title := "Three lattices of subgroups"
  description := "The lattices of the subgroups of the quaternion group, of the cyclic \
    group of order 12, and of the alternating group of four letters, with \
    the indices at the lines. Conjugate subgroups have a dashed frame, and \
    normal subgroups are blue."
  unit := some 34
  elems :=
    [ quaternionGroup.subgroupLattice "Q_8" |>.draw (name := "Q"),
      (cyclicGroup 12).subgroupLattice "C_{12}" |>.draw (name := "C") |>.shift (5, 0),
      (alternatingGroup 4).subgroupLattice "A_4" |>.draw (name := "A") |>.shift (0, -6) ]

/-- The groups have 6, 6 and 10 subgroups, and the pictures have lattices with multiplicative
indices. -/
theorem subgroupLattices_spec :
    subgroupLattices = {
      title := "Three lattices of subgroups"
      description := "The lattices of the subgroups of the quaternion group, of the cyclic \
        group of order 12, and of the alternating group of four letters, with \
        the indices at the lines. Conjugate subgroups have a dashed frame, and \
        normal subgroups are blue."
      unit := some 34
      elems :=
        [ quaternionGroup.subgroupLattice "Q_8" |>.draw (name := "Q"),
          (cyclicGroup 12).subgroupLattice "C_{12}" |>.draw (name := "C") |>.shift (5, 0),
          (alternatingGroup 4).subgroupLattice "A_4" |>.draw (name := "A") |>.shift (0, -6) ] } ∧
      [quaternionGroup, cyclicGroup 12, alternatingGroup 4].map (·.subgroups.length) = [6, 6, 10] ∧
      ((quaternionGroup.subgroupLattice "Q_8").problems = [] ∧
          ((cyclicGroup 12).subgroupLattice "C_{12}").problems = [] ∧
          ((alternatingGroup 4).subgroupLattice "A_4").problems = []) ∧
      figure_pins% subgroupLattices := by
  refine ⟨rfl, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links subgroupLattices subgroupLattices_spec

/-- The subgroups of the symmetric group of four letters up to conjugation. -/
@[figure illustration]
def symmetricGroupClasses : Picture Rat where
  title := "The subgroups of the symmetric group of four letters up to conjugation"
  description := "Eleven names in five rows. A line joins a class with a class above it \
    that has a larger subgroup, with the index."
  unit := some 34
  elems :=
    [ (symmetricGroup 4).subgroupClassLattice 
        (names := ["1", "C_2", "C_2'", "C_3", "V", "C_4", "V_4", "S_3",
          "D_4", "A_4", "S_4"]) |>.draw ]

/-- The spectral sequence of the circle bundle of the 5-sphere over the projective plane. -/
@[figure]
def circleBundle : Picture Rat where
  title := "The spectral sequence of a circle bundle"
  description := "Two pages of the spectral sequence of the bundle of the 5-sphere over \
    the complex projective plane. The second page has six groups and two \
    differentials, and the third one has two groups."
  unit := some 34
  elems :=
    let E : SpectralSequence :=
      { classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)), ("e", (0, 1)),
          ("ex", (2, 1)), ("ex^2", (4, 1))]
        differentials := [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]
        converged := true }
    E.row

/-- The differentials are well defined and have the bidegree `(2, -1)`, and only the classes at `(0,
0)` and `(4, 1)` are left: the cohomology of the 5-sphere. -/
theorem circleBundle_spec :
    circleBundle = {
      title := "The spectral sequence of a circle bundle"
      description := "Two pages of the spectral sequence of the bundle of the 5-sphere over \
        the complex projective plane. The second page has six groups and two \
        differentials, and the third one has two groups."
      unit := some 34
      elems :=
        let E : SpectralSequence :=
          { classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)), ("e", (0, 1)),
              ("ex", (2, 1)), ("ex^2", (4, 1))]
            differentials := [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]
            converged := true }
        E.row } ∧
      (let E : SpectralSequence :=
        { classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)), ("e", (0, 1)),
            ("ex", (2, 1)), ("ex^2", (4, 1))]
          differentials := [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]
          converged := true };
        E.problems = [] ∧ (E.page 2).Graded ∧
          (E.page 3).classes.map (·.place) = [(0, 0), (4, 1)]) ∧
      figure_pins% circleBundle := by
  refine ⟨rfl, ?_, by figure_pins⟩ <;> decide +kernel

figure_links circleBundle circleBundle_spec

/-- Two pages of the path fibration over an Eilenberg–Mac Lane space. The classes are those of the
total degrees up to 7, and `y`, the end of the longer differential. The
differentials to and from a class of a degree up to 7 that are not zero are in the list, so such a
class is right on each page. The classes of
higher degree, such as `x^3u`, are left out, and the picture says so. -/
@[figure]
def pathFibration : Picture Rat where
  title := "The path fibration over K(Z, 3) in the total degrees up to 7"
  description := "The third page of a spectral sequence with four differentials, and the \
    fifth page, where a group of order 3 is left with one longer differential. \
    The pages show the classes of the total degrees up to 7, and of the degree 8 \
    only the class y; other places of higher degree are empty here and not zero."
  unit := some 34
  elems :=
    let E : SpectralSequence :=
      { first := 3
        classes := [("1", (0, 0)), ("x", (0, 2)), ("x^2", (0, 4)), ("x^3", (0, 6)),
          ("u", (3, 0)), ("xu", (3, 2)), ("x^2u", (3, 4)), ("u^2", (6, 0)), ("y", (8, 0))]
        orders := [("u^2", 2), ("y", 3)]
        differentials := [⟨3, "x", "u", 1⟩, ⟨3, "x^2", "xu", 2⟩, ⟨3, "x^3", "x^2u", 3⟩,
          ⟨3, "xu", "u^2", 1⟩, ⟨5, "x^2u", "y", 1⟩] }
    [E.draw 3 .generators, E.draw 5 |>.shift (12, 0),
      node "" "Shown: all classes with $p + q \\le 7$, and $y$ of degree 8."
        |>.pos at(21 / 2, -5 / 4)]

/-- The differentials are well defined, with `d ∘ d = 0`. Of the classes of the list, two groups of
order 3 are left on the fifth page beside the class 1, and on the sixth page only the class 1 is.
All classes of the list but `y` have a total degree up to 7. -/
theorem pathFibration_spec :
    pathFibration = {
      title := "The path fibration over K(Z, 3) in the total degrees up to 7"
      description := "The third page of a spectral sequence with four differentials, and the \
        fifth page, where a group of order 3 is left with one longer differential. \
        The pages show the classes of the total degrees up to 7, and of the degree 8 \
        only the class y; other places of higher degree are empty here and not zero."
      unit := some 34
      elems :=
        let E : SpectralSequence :=
          { first := 3
            classes := [("1", (0, 0)), ("x", (0, 2)), ("x^2", (0, 4)), ("x^3", (0, 6)),
              ("u", (3, 0)), ("xu", (3, 2)), ("x^2u", (3, 4)), ("u^2", (6, 0)), ("y", (8, 0))]
            orders := [("u^2", 2), ("y", 3)]
            differentials := [⟨3, "x", "u", 1⟩, ⟨3, "x^2", "xu", 2⟩, ⟨3, "x^3", "x^2u", 3⟩,
              ⟨3, "xu", "u^2", 1⟩, ⟨5, "x^2u", "y", 1⟩] }
        [E.draw 3 .generators, E.draw 5 |>.shift (12, 0),
          node "" "Shown: all classes with $p + q \\le 7$, and $y$ of degree 8."
            |>.pos at(21 / 2, -5 / 4)] } ∧
      (let E : SpectralSequence :=
        { first := 3
          classes := [("1", (0, 0)), ("x", (0, 2)), ("x^2", (0, 4)), ("x^3", (0, 6)),
            ("u", (3, 0)), ("xu", (3, 2)), ("x^2u", (3, 4)), ("u^2", (6, 0)), ("y", (8, 0))]
          orders := [("u^2", 2), ("y", 3)]
          differentials := [⟨3, "x", "u", 1⟩, ⟨3, "x^2", "xu", 2⟩, ⟨3, "x^3", "x^2u", 3⟩,
            ⟨3, "xu", "u^2", 1⟩, ⟨5, "x^2u", "y", 1⟩] };
        E.problems = [] ∧
          (E.page 5).classes.map (·.group) = ["\\mathbb{Z}", "\\mathbb{Z}/3", "\\mathbb{Z}/3"] ∧
          (E.page 6).classes.map (·.place) = [(0, 0)] ∧
          (E.classes.filter fun c => 7 < c.2.1 + c.2.2).map (·.1) = ["y"]) ∧
      figure_pins% pathFibration := by
  refine ⟨rfl, ?_, by figure_pins⟩ <;> decide +kernel

figure_links pathFibration pathFibration_spec

/-- A page in the grading of Adams, and a homological spectral sequence with an extension. -/
@[figure]
def gradings : Picture Rat where
  title := "Spectral sequences in two other gradings"
  description := "On the left the start of a page for the prime 2 in the grading of Adams, \
    for the stems 0 to 3 and the filtrations 0 to 3: dots with lines for the \
    products with h0 and h1. On the right two pages of a homological \
    spectral sequence, with a dashed line for an extension on the last one."
  unit := some 34
  elems :=
    let E : SpectralSequence :=
      { grading := .adams
        classes := [("1", (0, 0)), ("h_0", (0, 1)), ("h_0^2", (0, 2)), ("h_0^3", (0, 3)),
          ("h_1", (1, 1)), ("h_1^2", (2, 2)), ("h_2", (3, 1)), ("h_0h_2", (3, 2)),
          ("h_1^3", (3, 3))]
        orders := ["1", "h_0", "h_0^2", "h_0^3", "h_1", "h_1^2", "h_2", "h_0h_2",
          "h_1^3"].map (·, 2)
        lines := [⟨"1", "h_0", some (0, 1)⟩, ⟨"h_0", "h_0^2", some (0, 1)⟩,
          ⟨"h_0^2", "h_0^3", some (0, 1)⟩, ⟨"1", "h_1", some (1, 1)⟩,
          ⟨"h_1", "h_1^2", some (1, 1)⟩, ⟨"h_1^2", "h_1^3", some (1, 1)⟩,
          ⟨"h_2", "h_0h_2", some (0, 1)⟩, ⟨"h_0h_2", "h_1^3", some (0, 1)⟩] }
    let F : SpectralSequence :=
      { grading := .homological
        classes := [("a", (0, 0)), ("b", (2, 0)), ("c", (0, 1)), ("g", (1, 0))]
        differentials := [⟨2, "b", "c", 2⟩]
        lines := [⟨"c", "g", none⟩]
        converged := true }
    E.draw 2 .dots true (name := "adams") :: F.row.map (·.shift (7, 1))

/-- The lines have the degrees that they claim, and the differential, which is the multiplication by
2, leaves a group of order 2. -/
theorem gradings_spec :
    gradings = {
      title := "Spectral sequences in two other gradings"
      description := "On the left the start of a page for the prime 2 in the grading of Adams, \
        for the stems 0 to 3 and the filtrations 0 to 3: dots with lines for the \
        products with h0 and h1. On the right two pages of a homological \
        spectral sequence, with a dashed line for an extension on the last one."
      unit := some 34
      elems :=
        let E : SpectralSequence :=
          { grading := .adams
            classes := [("1", (0, 0)), ("h_0", (0, 1)), ("h_0^2", (0, 2)), ("h_0^3", (0, 3)),
              ("h_1", (1, 1)), ("h_1^2", (2, 2)), ("h_2", (3, 1)), ("h_0h_2", (3, 2)),
              ("h_1^3", (3, 3))]
            orders := ["1", "h_0", "h_0^2", "h_0^3", "h_1", "h_1^2", "h_2", "h_0h_2",
              "h_1^3"].map (·, 2)
            lines := [⟨"1", "h_0", some (0, 1)⟩, ⟨"h_0", "h_0^2", some (0, 1)⟩,
              ⟨"h_0^2", "h_0^3", some (0, 1)⟩, ⟨"1", "h_1", some (1, 1)⟩,
              ⟨"h_1", "h_1^2", some (1, 1)⟩, ⟨"h_1^2", "h_1^3", some (1, 1)⟩,
              ⟨"h_2", "h_0h_2", some (0, 1)⟩, ⟨"h_0h_2", "h_1^3", some (0, 1)⟩] }
        let F : SpectralSequence :=
          { grading := .homological
            classes := [("a", (0, 0)), ("b", (2, 0)), ("c", (0, 1)), ("g", (1, 0))]
            differentials := [⟨2, "b", "c", 2⟩]
            lines := [⟨"c", "g", none⟩]
            converged := true }
        E.draw 2 .dots true (name := "adams") :: F.row.map (·.shift (7, 1)) } ∧
      (let E : SpectralSequence :=
        { grading := .adams
          classes := [("1", (0, 0)), ("h_0", (0, 1)), ("h_0^2", (0, 2)), ("h_0^3", (0, 3)),
            ("h_1", (1, 1)), ("h_1^2", (2, 2)), ("h_2", (3, 1)), ("h_0h_2", (3, 2)),
            ("h_1^3", (3, 3))]
          orders := ["1", "h_0", "h_0^2", "h_0^3", "h_1", "h_1^2", "h_2", "h_0h_2",
            "h_1^3"].map (·, 2)
          lines := [⟨"1", "h_0", some (0, 1)⟩, ⟨"h_0", "h_0^2", some (0, 1)⟩,
            ⟨"h_0^2", "h_0^3", some (0, 1)⟩, ⟨"1", "h_1", some (1, 1)⟩,
            ⟨"h_1", "h_1^2", some (1, 1)⟩, ⟨"h_1^2", "h_1^3", some (1, 1)⟩,
            ⟨"h_2", "h_0h_2", some (0, 1)⟩, ⟨"h_0h_2", "h_1^3", some (0, 1)⟩] };
        E.problems = []) ∧
      (let F : SpectralSequence :=
        { grading := .homological
          classes := [("a", (0, 0)), ("b", (2, 0)), ("c", (0, 1)), ("g", (1, 0))]
          differentials := [⟨2, "b", "c", 2⟩]
          lines := [⟨"c", "g", none⟩]
          converged := true };
        F.problems = [] ∧
          (F.page 3).classes.map (·.group) = ["\\mathbb{Z}", "\\mathbb{Z}/2", "\\mathbb{Z}"]) ∧
      figure_pins% gradings := by
  refine ⟨rfl, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links gradings gradings_spec

/-- The pages of `pathFibration` as a scene, with pause points. -/
def pathFilm : Scene Rat :=
  let E : SpectralSequence :=
    { first := 3
      classes := [("1", (0, 0)), ("x", (0, 2)), ("x^2", (0, 4)), ("x^3", (0, 6)),
        ("u", (3, 0)), ("xu", (3, 2)), ("x^2u", (3, 4)), ("u^2", (6, 0)), ("y", (8, 0))]
      orders := [("u^2", 2), ("y", 3)]
      differentials := [⟨3, "x", "u", 1⟩, ⟨3, "x^2", "xu", 2⟩, ⟨3, "x^3", "x^2u", 3⟩,
        ⟨3, "xu", "u^2", 1⟩, ⟨5, "x^2u", "y", 1⟩] }
  E.film

/-- The pictures over ℚ with the names of their files in `examples/`. -/
def pictures : List (String × Picture Rat) :=
  [("algebra-finite-types", finiteTypes), ("algebra-affine-types", affineTypes),
    ("algebra-other-diagrams", otherDiagrams),
    ("algebra-coxeter", coxeterDiagrams), ("algebra-more-root-systems", moreRootSystems),
    ("algebra-monoid-laws", monoidLaws), ("algebra-duals-braids", dualsAndBraids),
    ("algebra-galois", galoisCorrespondence), ("algebra-subgroups", subgroupLattices),
    ("algebra-symmetric-group", symmetricGroupClasses), ("algebra-circle-bundle", circleBundle),
    ("algebra-path-fibration", pathFibration), ("algebra-gradings", gradings)]

/-- The pictures over ℚ(√3) with the names of their files in `examples/`. -/
def irrationalPictures : List (String × Picture (QSqrt 3)) :=
  [("algebra-root-systems", rootSystems), ("algebra-weights", weightDiagrams)]

end PILeanTest.AlgebraPictures
