/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.IntervalCases
import PILeanMathlib.Braid
import PILeanMathlib.Coloring
import PILeanMathlib.Covering
import PILeanMathlib.Examples.TopologyFigures

/-!
# Pictures of topology and Mathlib's objects: the theorems

Each picture of `PILeanMathlib.Examples.TopologyFigures` is linked by `figure_links` to a theorem
that writes it out, says that its data is what one call makes of an object of Mathlib, and states
what it shows.

## Main results

* `groupCoverings_spec`: the coverings of two permutations (`RoseCover.ofPerms`) and of the
  generators of `DihedralGroup 3` (`RoseCover.ofGroup`), with the index of the first subgroup of the
  free group and the kernel that is the second one.
* `braidWords_spec`: the braids of three elements of free groups (`BraidWord.ofFreeGroup`). The
  first two are the two sides of the braid relation and one element of `BraidGroup 3`.
* `relators_spec`: the polygons of three elements of `FreeGroup String` (`EdgeWord.ofFreeGroup`).
* `knotColorings_spec`: colorings by `Quandle.Dihedral 3` and `Quandle.Dihedral 5`
  (`LinkDiagram.IsColoring`).
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.Topology PILean.Diagram Quandle
open scoped commutatorElement

/-! ### Coverings -/

/-- The permutations of three sheets: a cycle and a transposition. -/
def threePerms : Fin 2 → Equiv.Perm (Fin 3) := ![finRotate 3, Equiv.swap 0 1]

/-- The generators of the dihedral group of the triangle: a rotation and a reflection. -/
def dihedralGens : Fin 2 → DihedralGroup 3 := ![.r 1, .sr 0]

/-- The data of the picture is `RoseCover.ofPerms threePerms` and `RoseCover.ofGroup dihedralGens`,
the second one with places for the sheets. The sheets of the first covering have their numbers as
names. Those of the second one are the elements of the dihedral group with the names that are drawn.

Both graphs are connected. The words of the free group that fix a sheet are a subgroup of index 3 in
the first covering. In the second one they are, for every sheet, the kernel of the map to the
dihedral group. -/
theorem groupCoverings_spec :
    groupCoverings = {
      title := "Coverings from permutations and from the dihedral group"
      description := "Two graphs with arrows in two colors, each above a wedge of two circles a \
        and b. The first graph has three vertices, 0, 1 and 2. The second one has six, on two \
        triangles, with the names of the elements of the dihedral group."
      elems :=
        [ threeSheets.draw (sheetNames := threeNames),
          sixSheets.draw (bend := 1 / 10) |>.shift (6, 0),
          (Elem.scope {} sheetNames).shift (6, 0) ] } ∧
      threeNames = ["$0$", "$1$", "$2$"] ∧
      sheetNames =
        [ node "" "$r^0$" |>.pos at(0, 11 / 5),
          node "" "$r^1$" |>.pos at(2, -11 / 10),
          node "" "$r^2$" |>.pos at(-2, -11 / 10),
          node "" "$sr^0$" |>.pos at(2 / 5, 9 / 10),
          node "" "$sr^1$" |>.pos at(1 / 2, -4 / 5),
          node "" "$sr^2$" |>.pos at(-1 / 2, -4 / 5) ] ∧
      RoseCover.ofPerms threePerms = threeSheets ∧
      RoseCover.ofGroup dihedralGens = { sixSheets with points := [] } ∧
      (List.finRange 6).map (nth (DihedralGroup 3)) = [.r 0, .r 1, .r 2, .sr 0, .sr 1, .sr 2] ∧
      threeSheets.connected ∧ sixSheets.connected ∧
      (RoseCover.subgroup threePerms 0).index = 3 ∧
      (∀ x, RoseCover.subgroup (RoseCover.groupPerms dihedralGens) x =
        (FreeGroup.lift dihedralGens).ker) ∧
      figure_pins% groupCoverings := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, RoseCover.index_of_connected threePerms (by decide) ?_,
    RoseCover.subgroup_groupPerms dihedralGens, by figure_pins⟩ <;> decide +kernel

figure_links groupCoverings groupCoverings_spec

/-- The second covering is that of the action of the free group on the dihedral group. -/
theorem ofAction_dihedral :
    letI := MulAction.compHom (DihedralGroup 3) (FreeGroup.lift dihedralGens)
    RoseCover.ofAction 2 (DihedralGroup 3) = { sixSheets with points := [] } :=
  (RoseCover.ofAction_lift dihedralGens).trans (by decide +kernel)

/-! ### Braids -/

/-- The left side of the braid relation as an element of the free group. -/
def artinLeft : FreeGroup (Fin 2) := .of 0 * .of 1 * .of 0

/-- The right side of the braid relation as an element of the free group. -/
def artinRight : FreeGroup (Fin 2) := .of 1 * .of 0 * .of 1

/-- An element of the free group on three generators. -/
def threeGens : FreeGroup (Fin 3) := .of 0 * (.of 1)⁻¹ * .of 2 * (.of 1)⁻¹ * .of 0

/-- The braids of the picture are those of the elements `artinLeft`, `artinRight` and `threeGens` of
free groups. The first two are the same element of the braid group on three strands, by the
presentation of Artin, and so they have the same permutation. -/
theorem braidWords_spec :
    braidWords = {
      title := "Words of a free group as braids, and the braid relation"
      description := "Two braids on three strands in three colors with an equals sign between \
        them: they are equal in the braid group. And a braid on four strands with five crossings."
      elems :=
        [ braidLHS.draw (palette := strandInks),
          node "" "$=$" |>.pos at(3, -3 / 2),
          braidRHS.draw (palette := strandInks) |>.shift (4, 0),
          node "" "$\\sigma_1\\sigma_2\\sigma_1=\\sigma_2\\sigma_1\\sigma_2$"
            |>.pos at(3, -19 / 4),
          freeBraid.draw (palette := strandInks) |>.shift (8, 1),
          node "" "$\\sigma_1\\sigma_2^{-1}\\sigma_3\\sigma_2^{-1}\\sigma_1$"
            |>.pos at(19 / 2, -19 / 4) ] } ∧
      BraidWord.ofFreeGroup artinLeft = braidLHS ∧ BraidWord.ofFreeGroup artinRight = braidRHS ∧
      BraidWord.ofFreeGroup threeGens = freeBraid ∧
      braidLHS.toFreeGroup = artinLeft ∧ braidRHS.toFreeGroup = artinRight ∧
      freeBraid.toFreeGroup = threeGens ∧
      braidLHS.toBraidGroup = braidRHS.toBraidGroup ∧
      braidLHS.toPerm = Equiv.swap 0 2 ∧ braidRHS.toPerm = Equiv.swap 0 2 ∧
      figure_pins% braidWords := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, BraidWord.toBraidGroup_eq_of_rel ?_, ?_, ?_,
    by figure_pins⟩
  case refine_7 => exact ArtinRel.braid 0 1 rfl
  all_goals decide +kernel

figure_links braidWords braidWords_spec

/-! ### Relators -/

/-- The relator of the fundamental group of the Klein bottle. -/
def kleinRelator : FreeGroup String := .of "a" * .of "b" * (.of "a")⁻¹ * .of "b"

/-- The relator of the cyclic group with three elements. -/
def cubeRelator : FreeGroup String := FreeGroup.of "a" ^ 3

/-- The product of the commutators of `a` and `b` and of `c` and `d`. -/
def genusTwoRelator : FreeGroup String :=
  .of "a" * .of "b" * (.of "a")⁻¹ * (.of "b")⁻¹ * (.of "c" * .of "d" * (.of "c")⁻¹ * (.of "d")⁻¹)

/-- The polygons are those of three elements of the free group, whose reduced words are their
boundaries. By the count of the core, the first one glues to a Klein bottle and the third one to the
orientable surface of genus 2; the triangle does not glue to a surface. -/
theorem relators_spec :
    relators = {
      title := "Relators as polygons"
      description := "A square, a triangle and an octagon with named arrows on their edges, which \
        read the words below them."
      width := 480
      elems :=
        [ kleinWord.draw,
          node "" "$aba^{-1}b$" |>.pos at(0, -2),
          cubeWord.draw |>.shift (4, 0),
          node "" "$a^3$" |>.pos at(4, -2),
          genusTwoWord.draw |>.shift (8, 0),
          node "" "$[a,b][c,d]$" |>.pos at(8, -2) ] } ∧
      EdgeWord.ofFreeGroup kleinRelator = kleinWord ∧
      EdgeWord.ofFreeGroup cubeRelator = cubeWord ∧
      EdgeWord.ofFreeGroup genusTwoRelator = genusTwoWord ∧
      kleinWord.toFreeGroup = kleinRelator ∧ cubeWord.toFreeGroup = cubeRelator ∧
      genusTwoWord.toFreeGroup = genusTwoRelator ∧
      genusTwoRelator =
        ⁅FreeGroup.of "a", FreeGroup.of "b"⁆ * ⁅FreeGroup.of "c", FreeGroup.of "d"⁆ ∧
      kleinWord.surface? = EdgeWord.kleinBottle.surface? ∧ cubeWord.surface? = none ∧
      genusTwoWord.surface? = (EdgeWord.orientableWord 2).surface? ∧
      figure_pins% relators := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, by figure_pins⟩ <;> decide +kernel

figure_links relators relators_spec

/-! ### Colorings -/

open LinkDiagram in
/-- The colorings of the figure-eight diagram by three colors are constant. -/
theorem figureEight_coloring_three (f : ℕ → Dihedral 3) (h : figureEight.IsColoring f) :
    ∀ i < 4, f i = f 0 := by
  have key : ∀ a b c d : ZMod 3,
      figureEight.IsColoring (dihedral 3 [a.val, b.val, c.val, d.val]) →
        a = b ∧ a = c ∧ a = d := by decide +kernel
  have h4 : figureEight.arcs.length = 4 := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := key (f 0) (f 1) (f 2) (f 3) <| h.congr fun i hi => by
    rw [h4] at hi
    interval_cases i <;> exact (ZMod.natCast_zmod_val (n := 3) _).symm
  intro i hi
  interval_cases i
  exacts [rfl, h1.symm, h2.symm, h3.symm]

/-- The inks are those of the colorings `LinkDiagram.dihedral 3 trefoilColors` and
`LinkDiagram.dihedral 5 eightColors` by dihedral quandles, which obey the law of the quandle at each
crossing. The three arcs of the trefoil have all three colors. The figure-eight diagram has no
coloring by three colors but the constant ones. -/
theorem knotColorings_spec :
    knotColorings = {
      title := "Colorings of two knots"
      description := "A trefoil whose three arcs have three colors, and a figure-eight knot whose \
        four arcs have four colors. The number of each color is beside its arc."
      elems :=
        [ trefoil.drawColored fun i => colorInk (trefoilColors.getD i 0),
          figureEight.drawColored (fun i => colorInk (eightColors.getD i 0)) |>.shift (5, 0),
          colorName 0 (9 / 4) (4 / 5), colorName 1 0 (-11 / 5), colorName 2 (-9 / 4) (4 / 5),
          colorName 1 (41 / 10) 1, colorName 3 (71 / 10) 1, colorName 2 (29 / 10) (9 / 10),
          colorName 0 5 (-47 / 20),
          node "" "$\\mathbb{Z}/3$" |>.pos at(0, -3),
          node "" "$\\mathbb{Z}/5$" |>.pos at(5, -3) ] } ∧
      (∀ c, colorInk c = .series c) ∧
      (trefoil.drawColored (K := Rat) (fun i => colorInk (trefoilColors.getD i 0)) =
          trefoil.drawColoring (fun q : Dihedral 3 => colorInk (ZMod.val (q : ZMod 3)))
            (LinkDiagram.dihedral 3 trefoilColors)) ∧
      (figureEight.drawColored (K := Rat) (fun i => colorInk (eightColors.getD i 0)) =
          figureEight.drawColoring (fun q : Dihedral 5 => colorInk (ZMod.val (q : ZMod 5)))
            (LinkDiagram.dihedral 5 eightColors)) ∧
      trefoil.IsColoring (LinkDiagram.dihedral 3 trefoilColors) ∧
      figureEight.IsColoring (LinkDiagram.dihedral 5 eightColors) ∧
      trefoil.arcs.length = 3 ∧ trefoilColors.Nodup ∧
      figureEight.arcs.length = 4 ∧ eightColors.Nodup ∧
      (∀ f : ℕ → Dihedral 3, figureEight.IsColoring f → ∀ i < 4, f i = f 0) ∧
      figure_pins% knotColorings := by
  refine ⟨rfl, fun _ => rfl,
    (LinkDiagram.drawColoring_dihedral _ (by decide) colorInk (by decide) _).symm,
    (LinkDiagram.drawColoring_dihedral _ (by decide) colorInk (by decide) _).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, figureEight_coloring_three, by figure_pins⟩ <;> decide +kernel

figure_links knotColorings knotColorings_spec

end PILeanMathlib.Examples
