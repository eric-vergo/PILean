/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Coxeter.Matrix
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Group
import PILean.Topology.Braid
import PILean.Topology.Polygon

/-!
# Words of free groups, drawn as braids and as polygons

* `BraidWord.ofFreeGroup w` for `w : FreeGroup (Fin (n - 1))` is the braid on `n` strands with the
  letters of the reduced word of `w`, from the top to the bottom: `FreeGroup.of i` is the crossing
  of the strands at the places `i` and `i + 1` (which `PILean.Topology.σ` numbers from 1), and its
  inverse is the opposite crossing.
* `BraidWord.ofCoxeterWord ω` is the positive braid of a word in the generators of the Coxeter group
  of type `A`.
* `EdgeWord.ofFreeGroup r` for `r : FreeGroup String` is the polygon whose boundary reads `r`: the
  2-cell of a relation.

## The braid group

Mathlib has no braid groups. `BraidGroup n` is defined here, as Mathlib's `PresentedGroup` of the
relations of Artin (`ArtinRel`). The theorems relate the drawn words to this group, to Mathlib's
free group and to permutations. No theorem says that `BraidGroup n` is the group of the braids in
space.

## Main results

* `BraidWord.toFreeGroup_ofFreeGroup`, `EdgeWord.toFreeGroup_ofFreeGroup`: the drawn letters read
  the given element of the free group.
* `BraidWord.place_eq_toPerm`: the strand at the top place `x` ends at the place `toPerm w x`.
* `BraidWord.permHom_toBraidGroup`: the permutation depends on the braid alone, and it is a
  homomorphism.
* `BraidWord.ofCoxeterWord_toPerm`: for a Coxeter word, it is the product of the reversed word,
  which is the inverse of the product of the word.

The first letter of a word is at the top, so its transposition acts first. In a product of
permutations the last factor acts first. This is why the words are reversed.

A generator has the strand that goes to the left over the other one, as `PILean.Topology.σ` has it.
The braiding `β_ X Y` in a string diagram (`PILeanMathlib.StringDiagramRead`) is the crossing of an
inverse generator.
-/

namespace PILean.Topology

/-- The relations of Artin on the generators `0, …, n - 2`. -/
inductive ArtinRel (n : ℕ) : FreeGroup (Fin (n - 1)) → Prop
  /-- Generators that are not neighbors commute. -/
  | comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) :
      ArtinRel n (.of i * .of j * (.of j * .of i)⁻¹)
  /-- The relation of two neighbors. -/
  | braid (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
      ArtinRel n (.of i * .of j * .of i * (.of j * .of i * .of j)⁻¹)

/-- The braid group on `n` strands, by the presentation of Artin. Mathlib has no braid groups, so
this is a definition of this package. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup {w | ArtinRel n w}

namespace BraidWord
variable {n : ℕ}

/-- The transposition of a letter. -/
def Letter.swap (a : Letter n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨a.i, by have := a.lt; omega⟩ ⟨a.i + 1, a.lt⟩

/-- `Letter.swap` moves the places as the drawn letter does. -/
theorem Letter.swap_apply (a : Letter n) (x : Fin n) : (Letter.swap a x : ℕ) = a.place x := by
  simp only [Letter.swap, Equiv.swap_apply_def, Topology.Letter.place, Fin.ext_iff]
  split_ifs <;> rfl

/-- The permutation of the places: top to bottom. -/
def toPerm (w : BraidWord n) : Equiv.Perm (Fin n) :=
  (w.letters.map Letter.swap).reverse.prod

/-- The strand at the top place `x` of the drawing ends at the bottom place `toPerm w x`. -/
theorem place_eq_toPerm (w : BraidWord n) (x : Fin n) : w.place x = w.toPerm x := by
  obtain ⟨as⟩ := w
  simp only [place, toPerm]
  induction as generalizing x with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ← Letter.swap_apply, ih]
    simp

/-- The element of the free group. A word of PILean goes down the page as a word of the free
group goes to the right. -/
def toFreeGroup (w : BraidWord n) : FreeGroup (Fin (n - 1)) :=
  .mk (w.letters.map fun a => (⟨a.i, by have := a.lt; omega⟩, a.positive))

/-- The braid of a word. -/
def toBraidGroup (w : BraidWord n) : BraidGroup n := PresentedGroup.mk _ w.toFreeGroup

theorem toFreeGroup_mul (u v : BraidWord n) :
    (u * v).toFreeGroup = u.toFreeGroup * v.toFreeGroup := by
  simp [toFreeGroup, letters_mul, FreeGroup.mul_mk]

theorem toFreeGroup_inv (w : BraidWord n) : (w⁻¹).toFreeGroup = w.toFreeGroup⁻¹ := by
  simp [toFreeGroup, letters_inv, FreeGroup.inv_mk, FreeGroup.invRev, Topology.Letter.inv,
    Function.comp_def]

/-- The braid word of an element of the free group: its reduced word. -/
def ofFreeGroup (w : FreeGroup (Fin (n - 1))) : BraidWord n :=
  ⟨w.toWord.map fun p => ⟨p.1, p.2, by omega⟩⟩

/-- The drawn word of an element of the free group is that element. -/
theorem toFreeGroup_ofFreeGroup (w : FreeGroup (Fin (n - 1))) :
    (ofFreeGroup (n := n) w).toFreeGroup = w := by
  simp [ofFreeGroup, toFreeGroup, Function.comp_def, FreeGroup.mk_toWord]

/-- The braid of the drawn word of `w` is the class of `w`. -/
theorem toBraidGroup_ofFreeGroup (w : FreeGroup (Fin (n - 1))) :
    (ofFreeGroup (n := n) w).toBraidGroup = PresentedGroup.mk _ w := by
  rw [toBraidGroup, toFreeGroup_ofFreeGroup]

/-- Two words have the same braid when their quotient is a relation. -/
theorem toBraidGroup_eq_of_rel {u v : BraidWord n}
    (h : ArtinRel n (u.toFreeGroup * v.toFreeGroup⁻¹)) : u.toBraidGroup = v.toBraidGroup :=
  (PresentedGroup.mk_eq_mk_of_mul_inv_mem h)

/-- The adjacent transposition number `i`. -/
def gen (i : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩

theorem gen_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) :
    (gen i : Equiv.Perm (Fin n)) * gen j = gen j * gen i := by
  ext x
  simp only [gen, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  grind

theorem gen_braid (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
    (gen i : Equiv.Perm (Fin n)) * gen j * gen i = gen j * gen i * gen j := by
  ext x
  simp only [gen, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  grind

/-- The permutation as a homomorphism (to the opposite order of products). -/
def permHom (n : ℕ) : BraidGroup n →* (Equiv.Perm (Fin n))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => MulOpposite.op (gen i)) <| by
  rintro _ (⟨i, j, h⟩ | ⟨i, j, h⟩)
  · rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    simp only [FreeGroup.lift_apply_of, ← MulOpposite.op_mul, gen_comm i j h]
  · rw [map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, FreeGroup.lift_apply_of, ← MulOpposite.op_mul, ← mul_assoc,
      gen_braid i j h]

/-- Words of the same braid have the same permutation, and `permHom` gives it. -/
theorem permHom_toBraidGroup (w : BraidWord n) :
    permHom n w.toBraidGroup = .op w.toPerm := by
  obtain ⟨as⟩ := w
  simp only [toBraidGroup, toFreeGroup, toPerm, permHom]
  induction as with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a as ih =>
    rw [List.map_cons, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, ih]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      MulOpposite.op_mul]
    congr 1
    rcases a with ⟨i, b, h⟩
    cases b
    · change PresentedGroup.toGroup _ (PresentedGroup.mk _ (FreeGroup.of _)⁻¹) = _
      rw [map_inv, map_inv]
      erw [PresentedGroup.toGroup.of]
      rw [← MulOpposite.op_inv, gen, Equiv.swap_inv]
      rfl
    · change PresentedGroup.toGroup _ (PresentedGroup.mk _ (FreeGroup.of _)) = _
      erw [PresentedGroup.toGroup.of]
      rfl

/-- Mathlib's Coxeter group of type A maps to the permutations, generator to transposition. -/
theorem gen_isLiftable (n : ℕ) :
    (CoxeterMatrix.A (n - 1)).IsLiftable (fun i => (gen i : Equiv.Perm (Fin n))) := by
  have sq : ∀ i, (gen i : Equiv.Perm (Fin n)) * gen i = 1 := fun i => Equiv.swap_mul_self _ _
  have three : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j →
      ((gen i : Equiv.Perm (Fin n)) * gen j) ^ 3 = 1 := by
    intro i j h
    calc ((gen i : Equiv.Perm (Fin n)) * gen j) ^ 3
        = (gen i * gen j * gen i) * (gen j * gen i * gen j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by
        rw [gen_braid i j h]
        simp [mul_assoc, ← mul_assoc (gen j) (gen j), sq,
          ← mul_assoc (gen i) (gen i)]
  have inv : ∀ i j : Fin (n - 1), ((gen i : Equiv.Perm (Fin n)) * gen j)⁻¹ = gen j * gen i := by
    intro i j
    simp [mul_inv_rev, gen]
  intro i j
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  split_ifs with h h'
  · subst h; simp [sq]
  · rcases h' with h' | h'
    · rw [← inv, inv_pow, three j i h', inv_one]
    · exact three i j h'
  · have hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
      have := Fin.val_ne_of_ne h
      omega
    have hc : (gen i : Equiv.Perm (Fin n)) * gen j = gen j * gen i := by
      rcases hij with h | h
      · exact gen_comm i j h
      · exact (gen_comm j i h).symm
    rw [pow_two]
    nth_rw 2 [hc]
    simp [mul_assoc, ← mul_assoc (gen j) (gen j), sq]

/-- The positive braid word of a word in the generators of the Coxeter group of type `A`. -/
def ofCoxeterWord (ω : List (Fin (n - 1))) : BraidWord n :=
  ⟨ω.map fun i : Fin (n - 1) => ⟨i, true, by have := i.2; omega⟩⟩

/-- The strands of a Coxeter word end where the product of the reversed word in Mathlib's Coxeter
group of type `A` takes them. That is the inverse of the product of the word: the drawing is read
from the top to the bottom, so the first letter acts first. -/
theorem ofCoxeterWord_toPerm (ω : List (Fin (n - 1))) :
    (ofCoxeterWord (n := n) ω).toPerm =
      ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.lift ⟨_, gen_isLiftable n⟩
        ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.wordProd ω.reverse)) := by
  simp only [ofCoxeterWord, toPerm, CoxeterSystem.wordProd, map_list_prod, List.map_map,
    ← List.map_reverse]
  congr 1

end BraidWord

/-! ### Polygons -/

namespace EdgeWord

/-- The element of the free group on the names that the boundary reads. -/
def toFreeGroup (w : EdgeWord) : FreeGroup String := .mk w.edges

theorem toFreeGroup_mul (u v : EdgeWord) : (u * v).toFreeGroup = u.toFreeGroup * v.toFreeGroup :=
  (FreeGroup.mul_mk (L₁ := u.edges) (L₂ := v.edges)).symm

theorem toFreeGroup_inv (w : EdgeWord) : (w⁻¹).toFreeGroup = w.toFreeGroup⁻¹ :=
  (FreeGroup.inv_mk (L := w.edges)).symm

theorem toFreeGroup_side (a : String) : (side a).toFreeGroup = .of a := rfl

/-- The polygon of a relator, its boundary the reduced word. -/
def ofFreeGroup (r : FreeGroup String) : EdgeWord := ⟨r.toWord⟩

/-- The boundary of the polygon of `r` reads `r`. -/
theorem toFreeGroup_ofFreeGroup (r : FreeGroup String) : (ofFreeGroup r).toFreeGroup = r :=
  FreeGroup.mk_toWord

theorem commutator_toFreeGroup (u v : EdgeWord) : (commutator u v).toFreeGroup =
    u.toFreeGroup * v.toFreeGroup * u.toFreeGroup⁻¹ * v.toFreeGroup⁻¹ := by
  simp only [commutator, toFreeGroup_mul, toFreeGroup_inv]

end EdgeWord

end PILean.Topology
