/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.ObjectFigures

/-!
# An automaton, a linear system, a monoid object and braids of Mathlib: the theorems

Each figure of `PILeanMathlib.Examples.ObjectFigures` is linked by `figure_links` to a theorem that
writes the figure out, lists the data that is drawn, and states what the data says about the object
of Mathlib.

## Main results

* `div3Figure_spec`: the automaton accepts the binary numbers that three divides.
* `systemFigure_spec`: each matrix of the picture has the solutions of `A *ᵥ x = b`, and there is
  one solution.
* `monoidObject_spec`: `MonObj.mul_assoc`, `MonObj.one_mul`, `MonObj.mul_one`.
* `braidWords_spec`: the two sides of the braid relation are one element of `BraidGroup 3`.
-/

open scoped Matrix

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.Logic PILean.Topology
open PILean.Diagram (picName)

/-! ### An automaton -/

/-- The number with the binary digits `w`, the highest one first. -/
def binaryValue (w : List (Fin 2)) : ℕ := Nat.ofDigits 2 (w.reverse.map Fin.val)

/-- The state of `div3` after the digits `w` is the remainder of their number by three. -/
theorem div3_eval (w : List (Fin 2)) : (div3.eval w : ℕ) = binaryValue w % 3 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d ih =>
    rw [DFA.eval_append_singleton]
    have hw : binaryValue (w ++ [d]) = d + 2 * binaryValue w := by
      simp [binaryValue, Nat.ofDigits_cons]
    change (2 * (div3.eval w : ℕ) + d) % 3 = _
    omega

/-- The figure is the state diagram of the `DFA` `div3`, with the transitions that are listed. The
diagram and the `DFA` accept the same words of digits: those of the binary numbers that three
divides. -/
theorem div3Figure_spec :
    div3Figure = (Automaton.ofDFA div3).picture
      (title := "The binary numbers that are divisible by three")
      (description := "A state diagram with the states 0, 1 and 2 in a row. State 0 is the start \
        and the only accepting state. The digit d leads from state r to the remainder of 2r + d by \
        3.") ∧
    figure_pins% div3Figure trusting Mathlib, Batteries ∧
    Automaton.ofDFA div3 =
      { states := ["0", "1", "2"]
        transitions := [("0", "0", "0"), ("0", "1", "1"), ("1", "0", "2"), ("1", "1", "0"),
          ("2", "0", "1"), ("2", "1", "2")]
        initial := ["0"]
        accepting := ["0"] } ∧
    (∀ w : List (Fin 2),
      (Automaton.ofDFA div3).accepts (w.map picName) = true ↔ w ∈ div3.accepts) ∧
    ∀ w : List (Fin 2), w ∈ div3.accepts ↔ 3 ∣ binaryValue w := by
  refine ⟨rfl, by figure_pins, by decide +kernel, fun w => ?_, fun w => ?_⟩
  · have := Automaton.accepts_ofDFA div3 picName picName w
    rwa [letterNames_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)] at this
  · rw [Nat.dvd_iff_mod_eq_zero, ← div3_eval]
    exact (Fin.ext_iff (a := div3.eval w) (b := 0))

figure_links div3Figure div3Figure_spec trusting Mathlib, Batteries

/-! ### A linear system -/

/-- The figure is the elimination for the system `systemMatrix *ᵥ x = systemRight`. Each matrix of
the picture has exactly the solutions of the system, and the last one shows that the only solution
is `(1, 2, 3)`. -/
theorem systemFigure_spec :
    systemFigure = (Elimination.ofSystem systemMatrix systemRight).picture
      (title := "A linear system, solved by elimination")
      (description := "The augmented matrix of three equations with three unknowns, and the \
        matrices after each step of the elimination of Gauss and Jordan, with the row operations \
        over the arrows. The last one has the identity matrix on the left and 1, 2, 3 on the \
        right.") ∧
    figure_pins% systemFigure trusting Mathlib, Batteries ∧
    Elimination.ofSystem systemMatrix systemRight =
      { Elimination.gauss [[1, 1, 1, 6], [1, 2, 3, 14], [1, 2, 4, 17]] 3 with bar := some 3 } ∧
    (∀ M ∈ (Elimination.ofSystem systemMatrix systemRight).matrices, ∀ x : Fin 3 → ℚ,
      SolvesSystem (List.ofFn x) M ↔ systemMatrix *ᵥ x = systemRight) ∧
    (Elimination.ofSystem systemMatrix systemRight).last =
      [[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 3]] ∧
    ∀ x : Fin 3 → ℚ, systemMatrix *ᵥ x = systemRight ↔ x = ![1, 2, 3] := by
  have hs : ∀ M ∈ (Elimination.ofSystem systemMatrix systemRight).matrices, ∀ x : Fin 3 → ℚ,
      SolvesSystem (List.ofFn x) M ↔ systemMatrix *ᵥ x = systemRight :=
    fun M hM x => Elimination.ofSystem_solutions _ _ hM x
  have hl : (Elimination.ofSystem systemMatrix systemRight).last =
      [[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 3]] := by decide +kernel
  refine ⟨rfl, by figure_pins, by decide +kernel, hs, hl, fun x => ?_⟩
  rw [← hs _ (List.mem_of_getLast? (Elimination.getLast?_matrices _)), hl,
    show ([[1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 3]] : RatRows) =
      rowsOf !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, 1, 3] by decide +kernel, solvesSystem_rowsOf]
  simp [funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

figure_links systemFigure systemFigure_spec trusting Mathlib, Batteries

/-! ### A monoid object -/

section Monoid

universe v u

open CategoryTheory MonoidalCategory PILean.Algebra
open PILean.Algebra.StringDiagram (equation Legend spider)
open scoped PILean.Algebra.StringDiagram

/-- `mulLeftHom`, read. -/
string_diagram mulLeftRead := mulLeftHom

/-- `mulRightHom`, read. -/
string_diagram mulRightRead := mulRightHom

/-- `oneMulHom`, read. -/
string_diagram oneMulRead := oneMulHom

/-- `mulOneHom`, read. -/
string_diagram mulOneRead := mulOneHom

/-- The picture shows the diagrams that are read from the morphisms `mulLeftHom`, `mulRightHom`,
`oneMulHom` and `mulOneHom`, with the pieces that are listed. In each monoidal category and for each
monoid object `M`, the values of the diagrams, with the legends that the reader makes, are these
morphisms. The two products of three factors are equal, and the products with the unit are the
unitors, whose diagram is a wire. -/
theorem monoidObject_spec :
    monoidObject = {
      title := "The laws of a monoid object"
      description := "Two equations of string diagrams, read from the top down: the two products \
        of three factors are equal, and a unit, a small circle, on either side of a wire can be \
        removed."
      unit := some 34
      elems :=
        [ equation [mulLeftRead, mulRightRead],
          equation [oneMulRead, .id ["M"], mulOneRead] |>.shift (15 / 2, 0) ] } ∧
    (mulLeftRead = (.spider ["M", "M"] ["M"] ⊗ .id ["M"]) ≫ .spider ["M", "M"] ["M"] ∧
      mulRightRead = (.id ["M"] ⊗ .spider ["M", "M"] ["M"]) ≫ .spider ["M", "M"] ["M"] ∧
      oneMulRead = (.spider [] ["M"] true ⊗ .id ["M"]) ≫ .spider ["M", "M"] ["M"] ∧
      mulOneRead = (.id ["M"] ⊗ .spider [] ["M"] true) ≫ .spider ["M", "M"] ["M"]) ∧
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) [MonObj M],
      let m : FreeMonoidalCategory Wire := .of "M"
      (mulLeftRead.legend M).Shows (a := .tensor (.tensor m m) m) (b := m) (mulLeftHom M)
        mulLeftRead ∧
      (mulRightRead.legend M).Shows (a := .tensor (.tensor m m) m) (b := m) (mulRightHom M)
        mulRightRead ∧
      (oneMulRead.legend M).Shows (a := .tensor .unit m) (b := m) (oneMulHom M) oneMulRead ∧
      (mulOneRead.legend M).Shows (a := .tensor m .unit) (b := m) (mulOneHom M) mulOneRead ∧
      (oneMulRead.legend M).Shows (a := .tensor .unit m) (b := m) (λ_ M).hom (.id ["M"]) ∧
      (mulOneRead.legend M).Shows (a := .tensor m .unit) (b := m) (ρ_ M).hom (.id ["M"]) ∧
      mulLeftHom M = mulRightHom M ∧ oneMulHom M = (λ_ M).hom ∧ mulOneHom M = (ρ_ M).hom) ∧
    figure_pins% monoidObject trusting Mathlib, Batteries := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, by figure_pins⟩
  intro C _ _ M _
  exact ⟨mulLeftRead.shows M, mulRightRead.shows M, oneMulRead.shows M, mulOneRead.shows M,
    Legend.shows_leftUnitor_hom (L := oneMulRead.legend M) (.of "M"),
    Legend.shows_rightUnitor_hom (L := mulOneRead.legend M) (.of "M"),
    MonObj.mul_assoc M, MonObj.one_mul M, MonObj.mul_one M⟩

figure_links monoidObject monoidObject_spec trusting Mathlib, Batteries

/-- Each place in the picture is exact. -/
theorem monoidObject_inexact : monoidObject.inexact = [] := by decide +kernel

end Monoid

/-! ### Braids -/

/-- The braids of the picture are those of the elements `artinLeft`, `artinRight` and `threeGens` of
free groups, with the crossings that are listed. The first two are the same element of the braid
group on three strands, by the presentation of Artin, and so they have the same permutation. -/
theorem braidWords_spec :
    braidWords = {
      title := "Words of a free group as braids, and the braid relation"
      description := "Two braids on three strands in three colors with an equals sign between \
        them: they are equal in the braid group. And a braid on four strands with five crossings."
      elems :=
        [ (BraidWord.ofFreeGroup (n := 3) artinLeft).draw (palette := strandInks),
          node "" "$=$" |>.pos at(3, -3 / 2),
          (BraidWord.ofFreeGroup (n := 3) artinRight).draw (palette := strandInks)
            |>.shift (4, 0),
          node "" "$\\sigma_1\\sigma_2\\sigma_1=\\sigma_2\\sigma_1\\sigma_2$"
            |>.pos at(3, -19 / 4),
          (BraidWord.ofFreeGroup (n := 4) threeGens).draw (palette := strandInks)
            |>.shift (8, 1),
          node "" "$\\sigma_1\\sigma_2^{-1}\\sigma_3\\sigma_2^{-1}\\sigma_1$"
            |>.pos at(19 / 2, -19 / 4) ] } ∧
    BraidWord.ofFreeGroup artinLeft = braid 3 [1, 2, 1] ∧
    BraidWord.ofFreeGroup artinRight = braid 3 [2, 1, 2] ∧
    BraidWord.ofFreeGroup threeGens = braid 4 [1, -2, 3, -2, 1] ∧
    (BraidWord.ofFreeGroup (n := 3) artinLeft).toFreeGroup = artinLeft ∧
    (BraidWord.ofFreeGroup (n := 3) artinRight).toFreeGroup = artinRight ∧
    (BraidWord.ofFreeGroup (n := 4) threeGens).toFreeGroup = threeGens ∧
    (BraidWord.ofFreeGroup (n := 3) artinLeft).toBraidGroup =
      (BraidWord.ofFreeGroup (n := 3) artinRight).toBraidGroup ∧
    (BraidWord.ofFreeGroup (n := 3) artinLeft).toPerm = Equiv.swap 0 2 ∧
    (BraidWord.ofFreeGroup (n := 3) artinRight).toPerm = Equiv.swap 0 2 ∧
    figure_pins% braidWords trusting Mathlib, Batteries := by
  have hl : BraidWord.ofFreeGroup (n := 3) artinLeft = braid 3 [1, 2, 1] := by decide +kernel
  have hr : BraidWord.ofFreeGroup (n := 3) artinRight = braid 3 [2, 1, 2] := by decide +kernel
  have h : (braid 3 [1, 2, 1]).toBraidGroup = (braid 3 [2, 1, 2]).toBraidGroup :=
    BraidWord.toBraidGroup_eq_of_rel <| by
      convert ArtinRel.braid (n := 3) 0 1 rfl using 1
      decide +kernel
  refine ⟨rfl, hl, hr, by decide +kernel, BraidWord.toFreeGroup_ofFreeGroup _,
    BraidWord.toFreeGroup_ofFreeGroup _, BraidWord.toFreeGroup_ofFreeGroup _, by rw [hl, hr, h],
    by decide +kernel, by decide +kernel, by figure_pins⟩

figure_links braidWords braidWords_spec trusting Mathlib, Batteries

/-- Each place in the picture is exact. -/
theorem braidWords_inexact : braidWords.inexact = [] := by decide +kernel

end PILeanMathlib.Examples
