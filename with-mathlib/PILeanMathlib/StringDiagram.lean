/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import PILean.Algebra.StringDiagram

/-!
# The value of a string diagram in a monoidal category

A `StringDiagram` of PILean is drawn as rows of pieces between wires with names. A `Legend` says
what the names stand for in a monoidal category `C`: an object of `C` for each wire, and a morphism
of `C` for each piece in a list of pieces. With a legend that names every piece of a diagram, the
rows that are drawn have a value (`Legend.value`): the pieces of a row are tensored from the left to
the right, the rows are composed from the top down, and a straight wire is an identity.

`Legend.Shows f d` says that the value of the drawn rows of `d` is the morphism `f`. A diagram has
its wires in a list, without brackets, so `f` is composed with the canonical isomorphisms between
its bracketed ends and the lists of wires (`canonicalIso`). They are made of associators and
unitors only.

The lemmas `Legend.Shows.comp`, `tensorHom`, `whiskerLeft` and so on give the diagram of a composite
from the diagrams of its parts. `PILeanMathlib.StringDiagramRead` uses them to read a diagram off a
morphism, together with the proof that the diagram shows the morphism.

A legend has entries for the pieces in its list only. Nothing is asked for pieces that a diagram
does not have, so each morphism of each monoidal category is the value of a diagram
(`Legend.single_shows`).

## Main definitions

* `wiresObj`: the object of a list of wires. `wiresOf`, `canonicalIso`: the wires of a bracketed
  product of wires, which is an object of Mathlib's `FreeMonoidalCategory Wire`, and the
  isomorphism between the two objects.
* `LegendEntry`, `Legend`: the meaning of the names in a diagram.
* `Legend.value`: the value of the drawn rows. `Legend.Shows`: the value is a given morphism.

## Main results

* `Legend.Shows.comp`, `Legend.Shows.tensorHom`, `Legend.Shows.whiskerLeft`,
  `Legend.Shows.whiskerRight`, `Legend.shows_id`, `Legend.shows_associator_hom`, …: a composite of
  morphisms is shown by the composite of the diagrams.
* `Legend.Shows.unique`: two morphisms that one diagram shows are equal.
* `Legend.Shows.rowsValue_pad`: the value is the same with straight wires added above and below, as
  `StringDiagram.equation` draws them.
-/

open CategoryTheory MonoidalCategory

namespace PILean.Algebra.StringDiagram

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Lists of wires -/

section

omit [MonoidalCategory C]

theorem comp_congr {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    f ≫ g = f' ≫ g' := by
  rw [hf, hg]

theorem comp_congr₄ {V W X Y Z : C} {f : V ⟶ W} {g g' : W ⟶ X} {h : X ⟶ Y} {k k' : Y ⟶ Z}
    (hg : g = g') (hk : k = k') : f ≫ g ≫ h ≫ k = f ≫ g' ≫ h ≫ k' := by
  rw [hg, hk]

end

/-- The object of the wires in a list, beside each other: the product of their objects, bracketed
to the right, and the unit for no wire. -/
def wiresObj (ob : Wire → C) : List Wire → C
  | [] => 𝟙_ C
  | w :: ws => ob w ⊗ wiresObj ob ws

/-- The product of the objects of two lists of wires is the object of the joined list. -/
def wiresAppend (ob : Wire → C) :
    (A B : List Wire) → (wiresObj ob A ⊗ wiresObj ob B ≅ wiresObj ob (A ++ B))
  | [], _ => λ_ _
  | w :: ws, B => α_ _ _ _ ≪≫ whiskerLeftIso (ob w) (wiresAppend ob ws B)

section Lists

variable (ob : Wire → C)

/-- The identity between the objects of two equal lists of wires. -/
def recast {A B : List Wire} (h : A = B) : wiresObj ob A ⟶ wiresObj ob B :=
  eqToHom (congrArg (wiresObj ob) h)

@[simp] theorem recast_rfl (A : List Wire) (h : A = A) : recast ob h = 𝟙 _ := rfl

@[reassoc (attr := simp)]
theorem recast_trans {A B D : List Wire} (h : A = B) (h' : B = D) :
    recast ob h ≫ recast ob h' = recast ob (h.trans h') := by
  subst h h'
  simp

theorem recast_cons (w : Wire) {A B : List Wire} (h : A = B) (h' : w :: A = w :: B) :
    recast ob h' = ob w ◁ recast ob h := by
  subst h
  simp [wiresObj]

variable {ob}

/-- Two morphisms between lists of wires, beside each other. -/
def par {A B D E : List Wire} (f : wiresObj ob A ⟶ wiresObj ob B)
    (g : wiresObj ob D ⟶ wiresObj ob E) : wiresObj ob (A ++ D) ⟶ wiresObj ob (B ++ E) :=
  (wiresAppend ob A D).inv ≫ (f ⊗ₘ g) ≫ (wiresAppend ob B E).hom

theorem par_id (A B : List Wire) : par (𝟙 (wiresObj ob A)) (𝟙 (wiresObj ob B)) = 𝟙 _ := by
  simp [par]

theorem par_comp {A B D A' B' D' : List Wire} (f : wiresObj ob A ⟶ wiresObj ob B)
    (g : wiresObj ob B ⟶ wiresObj ob D) (f' : wiresObj ob A' ⟶ wiresObj ob B')
    (g' : wiresObj ob B' ⟶ wiresObj ob D') : par (f ≫ g) (f' ≫ g') = par f f' ≫ par g g' := by
  simp [par]

theorem recast_append {A B A' B' : List Wire} (h : A = B) (h' : A' = B')
    (e : A ++ A' = B ++ B') : recast ob e = par (recast ob h) (recast ob h') := by
  subst h h'
  simp [par_id]

theorem wiresAppend_assoc (A B D : List Wire) :
    (wiresAppend ob A B).hom ▷ wiresObj ob D ≫ (wiresAppend ob (A ++ B) D).hom =
      (α_ _ _ _).hom ≫ wiresObj ob A ◁ (wiresAppend ob B D).hom ≫
        (wiresAppend ob A (B ++ D)).hom ≫ recast ob (List.append_assoc A B D).symm := by
  induction A with
  | nil => simp [wiresAppend, wiresObj]
  | cons a A ih =>
    have h := congrArg (ob a ◁ ·) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    rw [recast_cons ob a (List.append_assoc A B D).symm]
    simp only [wiresAppend, wiresObj, List.cons_append, Iso.trans_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc, whisker_assoc] at h ⊢
    erw [Iso.inv_hom_id_assoc]
    rw [h]
    simp

variable (ob) in
/-- The right unitor of the object of a list, with the unit as the object of the empty list. -/
def nilUnitor (A : List Wire) : wiresObj ob A ⊗ wiresObj ob [] ≅ wiresObj ob A :=
  ρ_ (wiresObj ob A)

theorem wiresAppend_nil (A : List Wire) (h : A ++ [] = A) :
    (wiresAppend ob A []).hom ≫ recast ob h = (nilUnitor ob A).hom := by
  induction A with
  | nil =>
    change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (ρ_ (𝟙_ C)).hom
    rw [Category.comp_id, unitors_equal]
  | cons a A ih =>
    rw [recast_cons ob a (List.append_nil A) h]
    have := congrArg (ob a ◁ ·) (ih (List.append_nil A))
    simp only [MonoidalCategory.whiskerLeft_comp] at this
    change ((α_ (ob a) (wiresObj ob A) (𝟙_ C)).hom ≫ ob a ◁ (wiresAppend ob A []).hom) ≫
      ob a ◁ recast ob _ = (ρ_ (ob a ⊗ wiresObj ob A)).hom
    rw [Category.assoc]
    refine (congrArg _ this).trans ?_
    change (α_ (ob a) (wiresObj ob A) (𝟙_ C)).hom ≫ ob a ◁ (ρ_ (wiresObj ob A)).hom = _
    simp

theorem par_assoc {A B D A' B' D' : List Wire} (f : wiresObj ob A ⟶ wiresObj ob A')
    (g : wiresObj ob B ⟶ wiresObj ob B') (h : wiresObj ob D ⟶ wiresObj ob D') :
    par f (par g h) = recast ob (List.append_assoc A B D).symm ≫ par (par f g) h ≫
      recast ob (List.append_assoc A' B' D') := by
  have a1 := wiresAppend_assoc (ob := ob) A' B' D'
  have a2 := wiresAppend_assoc (ob := ob) A B D
  have e1 : (wiresAppend ob A' (B' ++ D')).hom =
      wiresObj ob A' ◁ (wiresAppend ob B' D').inv ≫ (α_ _ _ _).inv ≫
        (wiresAppend ob A' B').hom ▷ wiresObj ob D' ≫ (wiresAppend ob (A' ++ B') D').hom ≫
          recast ob (List.append_assoc A' B' D') := by
    rw [reassoc_of% a1]
    simp
  have e2 : (wiresAppend ob A (B ++ D)).inv = recast ob (List.append_assoc A B D).symm ≫
      (wiresAppend ob (A ++ B) D).inv ≫ (wiresAppend ob A B).inv ▷ wiresObj ob D ≫
        (α_ _ _ _).hom ≫ wiresObj ob A ◁ (wiresAppend ob B D).hom := by
    have e : (wiresAppend ob A (B ++ D)).hom = wiresObj ob A ◁ (wiresAppend ob B D).inv ≫
        (α_ _ _ _).inv ≫ (wiresAppend ob A B).hom ▷ wiresObj ob D ≫
          (wiresAppend ob (A ++ B) D).hom ≫ recast ob (List.append_assoc A B D) := by
      rw [reassoc_of% a2]
      simp
    rw [← cancel_epi (wiresAppend ob A (B ++ D)).hom, Iso.hom_inv_id, e]
    simp
  have x1 : f ⊗ₘ par g h = wiresObj ob A ◁ (wiresAppend ob B D).inv ≫ (α_ _ _ _).inv ≫
      ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom ≫ wiresObj ob A' ◁ (wiresAppend ob B' D').hom := by
    simp [par, ← id_tensorHom, tensorHom_comp_tensorHom]
  have x2 : par f g ⊗ₘ h = (wiresAppend ob A B).inv ▷ wiresObj ob D ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫
      (wiresAppend ob A' B').hom ▷ wiresObj ob D' := by
    simp only [par, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  change _ ≫ (f ⊗ₘ par g h) ≫ _ = _ ≫ (_ ≫ (par f g ⊗ₘ h) ≫ _) ≫ _
  rw [x1, x2, e1, e2]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

theorem par_conj {X Y X' Y' : C} {A B D E : List Wire} (p : X ≅ wiresObj ob A)
    (q : Y ≅ wiresObj ob B) (p' : X' ≅ wiresObj ob D) (q' : Y' ≅ wiresObj ob E) (f : X ⟶ Y)
    (g : X' ⟶ Y') : par (p.inv ≫ f ≫ q.hom) (p'.inv ≫ g ≫ q'.hom) =
      ((p ⊗ᵢ p') ≪≫ wiresAppend ob A D).inv ≫ (f ⊗ₘ g) ≫
        ((q ⊗ᵢ q') ≪≫ wiresAppend ob B E).hom := by
  simp [par]

theorem associator_wiresAppend {X Y Z : C} {A B D : List Wire} (p : X ⟶ wiresObj ob A)
    (q : Y ⟶ wiresObj ob B) (r : Z ⟶ wiresObj ob D) :
    (α_ X Y Z).hom ≫ (p ⊗ₘ (q ⊗ₘ r) ≫ (wiresAppend ob B D).hom) ≫
        (wiresAppend ob A (B ++ D)).hom =
      (((p ⊗ₘ q) ≫ (wiresAppend ob A B).hom ⊗ₘ r) ≫ (wiresAppend ob (A ++ B) D).hom) ≫
        recast ob (List.append_assoc A B D) := by
  have h : (wiresAppend ob A (B ++ D)).hom = wiresObj ob A ◁ (wiresAppend ob B D).inv ≫
      (α_ _ _ _).inv ≫ (wiresAppend ob A B).hom ▷ wiresObj ob D ≫
        (wiresAppend ob (A ++ B) D).hom ≫ recast ob (List.append_assoc A B D) := by
    rw [reassoc_of% wiresAppend_assoc (ob := ob) A B D]
    simp
  have h₁ : p ⊗ₘ (q ⊗ₘ r) ≫ (wiresAppend ob B D).hom =
      (p ⊗ₘ q ⊗ₘ r) ≫ wiresObj ob A ◁ (wiresAppend ob B D).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : (p ⊗ₘ q) ≫ (wiresAppend ob A B).hom ⊗ₘ r =
      ((p ⊗ₘ q) ⊗ₘ r) ≫ (wiresAppend ob A B).hom ▷ wiresObj ob D := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h, h₁, h₂]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc]

theorem rightUnitor_wiresAppend {X : C} {A : List Wire} (p : X ⟶ wiresObj ob A) :
    (ρ_ X).hom ≫ p =
      ((p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (wiresAppend ob A []).hom) ≫ recast ob (List.append_nil A) := by
  have h : (ρ_ X).hom ≫ p = (p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (wiresObj ob A)).hom := by simp
  exact h.trans ((comp_congr rfl (wiresAppend_nil A _).symm).trans (Category.assoc _ _ _).symm)

end Lists

/-! ### Bracketed products of wires -/

/-- The wires of a bracketed product, from the left to the right. The unit has none. -/
def wiresOf : FreeMonoidalCategory Wire → List Wire
  | .of w => [w]
  | .unit => []
  | .tensor a b => wiresOf a ++ wiresOf b

/-- The isomorphism from the object of a bracketed product of wires to the object of its list of
wires, made of associators and unitors. -/
def canonicalIso (ob : Wire → C) : (a : FreeMonoidalCategory Wire) →
    (FreeMonoidalCategory.projectObj ob a ≅ wiresObj ob (wiresOf a))
  | .of w => (ρ_ (ob w)).symm
  | .unit => Iso.refl _
  | .tensor a b =>
    (canonicalIso ob a ⊗ᵢ canonicalIso ob b) ≪≫ wiresAppend ob (wiresOf a) (wiresOf b)

/-! ### Legends -/

/-- What a piece of a diagram stands for: a morphism between products of the objects of its
wires. -/
structure LegendEntry (ob : Wire → C) where
  /-- The kind of the piece, with the name of a box. -/
  kind : PieceKind
  /-- The wires above the piece, as a bracketed product. -/
  dom : FreeMonoidalCategory Wire
  /-- The wires below the piece, as a bracketed product. -/
  cod : FreeMonoidalCategory Wire
  /-- The morphism. -/
  hom : FreeMonoidalCategory.projectObj ob dom ⟶ FreeMonoidalCategory.projectObj ob cod

namespace LegendEntry

variable {ob : Wire → C}

/-- The piece that the entry explains. -/
def piece (e : LegendEntry ob) : StringPiece := ⟨e.kind, wiresOf e.dom, wiresOf e.cod⟩

/-- The morphism of the entry, between the lists of wires. -/
def wiresHom (e : LegendEntry ob) : wiresObj ob e.piece.dom ⟶ wiresObj ob e.piece.cod :=
  (canonicalIso ob e.dom).inv ≫ e.hom ≫ (canonicalIso ob e.cod).hom

/-- The morphism of the first entry for the piece `p`. -/
def find : (es : List (LegendEntry ob)) → (p : StringPiece) → p ∈ es.map piece →
    (wiresObj ob p.dom ⟶ wiresObj ob p.cod)
  | e :: es, p, h =>
    if q : e.piece = p then q ▸ e.wiresHom
    else find es p ((List.mem_cons.1 h).resolve_left fun h => q h.symm)

/-- When no piece has two entries, `find` gives the morphism of the entry. -/
theorem find_piece {es : List (LegendEntry ob)} (hn : (es.map piece).Nodup) {e : LegendEntry ob}
    (he : e ∈ es) (h : e.piece ∈ es.map piece) : find es e.piece h = e.wiresHom := by
  induction es with
  | nil => cases he
  | cons a es ih =>
    rw [find]
    split
    · next q =>
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact absurd (q ▸ List.mem_map_of_mem he) (List.nodup_cons.1 hn).1
    · next q =>
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd rfl q
      · exact ih (List.nodup_cons.1 hn).2 he _

end LegendEntry

/-- The meaning of the names in a string diagram, in a monoidal category: an object for each wire,
and a morphism for each piece in a list of pieces. -/
structure Legend (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object of a wire. -/
  ob : Wire → C
  /-- The morphisms of the pieces. -/
  entries : List (LegendEntry ob)
  /-- No piece has two entries. -/
  nodup : (entries.map LegendEntry.piece).Nodup

/-- A straight wire, or straight wires, as a piece. -/
def _root_.PILean.Algebra.StringPiece.Straight (p : StringPiece) : Prop :=
  p.kind = .wire ∧ p.dom = p.cod

instance (p : StringPiece) : Decidable p.Straight := inferInstanceAs (Decidable (_ ∧ _))

theorem straight_of_mem {A : List Wire} {p : StringPiece} (h : p ∈ straight A) : p.Straight := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, rfl⟩

namespace Legend

variable (L : Legend C)

/-- The legend explains the piece: it is a straight wire, or it has an entry. -/
def Names (p : StringPiece) : Prop := p.Straight ∨ p ∈ L.entries.map LegendEntry.piece

/-- The legend explains each piece of the rows. -/
def NamesRows (rs : List (List StringPiece)) : Prop := ∀ r ∈ rs, ∀ p ∈ r, L.Names p

/-- The value of a piece: the identity for a straight wire, and else the morphism of its entry. -/
def pieceValue (p : StringPiece) (h : L.Names p) : wiresObj L.ob p.dom ⟶ wiresObj L.ob p.cod :=
  if q : p.Straight then recast L.ob q.2 else LegendEntry.find L.entries p (h.resolve_left q)

/-- The wires above the pieces of a row. -/
def doms : List StringPiece → List Wire
  | [] => []
  | p :: r => p.dom ++ doms r

/-- The wires below the pieces of a row. -/
def cods : List StringPiece → List Wire
  | [] => []
  | p :: r => p.cod ++ cods r

theorem doms_eq (r : List StringPiece) : r.flatMap (·.dom) = doms r := by
  induction r <;> simp_all [doms]

theorem cods_eq (r : List StringPiece) : r.flatMap (·.cod) = cods r := by
  induction r <;> simp_all [cods]

theorem doms_append (r s : List StringPiece) : doms (r ++ s) = doms r ++ doms s := by
  simp [← doms_eq]

theorem cods_append (r s : List StringPiece) : cods (r ++ s) = cods r ++ cods s := by
  simp [← cods_eq]

/-- The value of a row: the values of its pieces beside each other, from the left to the right. -/
def rowValue : (r : List StringPiece) → (∀ p ∈ r, L.Names p) →
    (wiresObj L.ob (doms r) ⟶ wiresObj L.ob (cods r))
  | [], _ => 𝟙 _
  | p :: r, h => par (L.pieceValue p (h p List.mem_cons_self))
      (rowValue r fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The value of rows that fit together: the composite of the values of the rows, from the top
down. -/
def rowsValue : (A : List Wire) → (rs : List (List StringPiece)) → (B : List Wire) →
    Fits A rs B → L.NamesRows rs → (wiresObj L.ob A ⟶ wiresObj L.ob B)
  | _, [], _, h, _ => recast L.ob h
  | _, r :: rs, B, h, hn => recast L.ob (h.1.symm.trans (doms_eq r)) ≫
      L.rowValue r (hn r List.mem_cons_self) ≫ recast L.ob (cods_eq r).symm ≫
        rowsValue _ rs B h.2 fun s hs => hn s (List.mem_cons_of_mem _ hs)

/-- The value of a string diagram: that of the rows that are drawn (`StringDiagram.rows`). -/
def value {A B : List Wire} (d : StringDiagram A B) (h : L.NamesRows d.rows) :
    wiresObj L.ob A ⟶ wiresObj L.ob B := L.rowsValue A d.rows B d.rows_fit h

variable {L}

theorem rowValue_append (r s : List StringPiece) (h : ∀ p ∈ r ++ s, L.Names p) :
    L.rowValue (r ++ s) h = recast L.ob (doms_append r s) ≫
      par (L.rowValue r fun p hp => h p (List.mem_append_left _ hp))
        (L.rowValue s fun p hp => h p (List.mem_append_right _ hp)) ≫
      recast L.ob (cods_append r s).symm := by
  induction r with
  | nil =>
    simp only [rowValue, par, wiresAppend, wiresObj, doms, cods, recast]
    simp only [id_tensorHom]
    erw [id_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | cons p r ih =>
    have hp := h p List.mem_cons_self
    have h' := congrArg (par (L.pieceValue p hp))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    change par (L.pieceValue p hp) (L.rowValue (r ++ s) _) = recast L.ob _ ≫
      par (par (L.pieceValue p hp) (L.rowValue r _)) (L.rowValue s _) ≫ recast L.ob _
    rw [h', ← Category.id_comp (L.pieceValue p hp), ← Category.comp_id (L.pieceValue p hp),
      par_comp, par_comp, par_assoc, Category.id_comp, Category.comp_id,
      ← recast_rfl L.ob p.dom rfl, ← recast_rfl L.ob p.cod rfl,
      ← recast_append rfl (doms_append r s) (by rw [doms_append]),
      ← recast_append rfl (cods_append r s).symm (by rw [cods_append])]
    simp

theorem rowValue_straight (A : List Wire) (h : ∀ p ∈ straight A, L.Names p) :
    L.rowValue (straight A) h =
      recast L.ob (by rw [← doms_eq, ← cods_eq, straight_dom, straight_cod]) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ha : L.pieceValue ⟨.wire, [a], [a]⟩ (h _ List.mem_cons_self) = recast L.ob rfl :=
      dite_eq_left ⟨rfl, rfl⟩
    refine (congrArg₂ par ha (ih fun p hp => h p (List.mem_cons_of_mem _ hp))).trans ?_
    exact (recast_append rfl _ _).symm

theorem rowsValue_append {A B D : List Wire} {rs ss : List (List StringPiece)}
    (h : Fits A rs B) (h' : Fits B ss D) (hn : L.NamesRows (rs ++ ss)) :
    L.rowsValue A (rs ++ ss) D (h.append h') hn =
      L.rowsValue A rs B h (fun r hr => hn r (List.mem_append_left _ hr)) ≫
        L.rowsValue B ss D h' fun r hr => hn r (List.mem_append_right _ hr) := by
  induction rs generalizing A with
  | nil =>
    cases h
    simp [rowsValue]
  | cons r rs ih =>
    simp only [rowsValue, Category.assoc]
    exact comp_congr₄ rfl (ih h.2 fun s hs => hn s (List.mem_cons_of_mem _ hs))

theorem namesRows_replicate (n : ℕ) (A : List Wire) :
    L.NamesRows (List.replicate n (straight A)) := by
  intro r hr p hp
  rw [List.eq_of_mem_replicate hr] at hp
  exact .inl (straight_of_mem hp)

theorem NamesRows.append {rs ss : List (List StringPiece)} (h : L.NamesRows rs)
    (h' : L.NamesRows ss) : L.NamesRows (rs ++ ss) := fun r hr =>
  (List.mem_append.1 hr).elim (h r) (h' r)

theorem NamesRows.pad {rs : List (List StringPiece)} (h : L.NamesRows rs) (n : ℕ)
    (A B : List Wire) : L.NamesRows (StringDiagram.pad n A B rs) :=
  ((namesRows_replicate _ A).append h).append (namesRows_replicate _ B)

theorem NamesRows.zip {rs ss : List (List StringPiece)} (h : L.NamesRows rs)
    (h' : L.NamesRows ss) : L.NamesRows (List.zipWith (· ++ ·) rs ss) := by
  induction rs generalizing ss with
  | nil => simp [NamesRows]
  | cons r rs ih =>
    cases ss with
    | nil => simp [NamesRows]
    | cons s ss =>
      intro t ht p hp
      rcases List.mem_cons.1 ht with rfl | ht
      · exact (List.mem_append.1 hp).elim (h r List.mem_cons_self p) (h' s List.mem_cons_self p)
      · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
          (fun r hr => h' r (List.mem_cons_of_mem _ hr)) t ht p hp

theorem rowsValue_replicate (n : ℕ) (A : List Wire) (h) (hn) :
    L.rowsValue A (List.replicate n (straight A)) A h hn = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have key : ∀ B (e : B = A) (h' : Fits B (List.replicate n (straight A)) A) (hn'),
        L.rowsValue B (List.replicate n (straight A)) A h' hn' = recast L.ob e := by
      rintro _ rfl h' hn'
      simpa using ih h' hn'
    refine (comp_congr₄ (rowValue_straight A _) (key _ (straight_cod A) _ _)).trans ?_
    simp

/-- Straight wires above and below do not change the value. -/
theorem rowsValue_pad {A B : List Wire} {rs : List (List StringPiece)} (h : Fits A rs B)
    (hn : L.NamesRows rs) (n : ℕ) (hn' : L.NamesRows (StringDiagram.pad n A B rs)) :
    L.rowsValue A (StringDiagram.pad n A B rs) B (h.pad n) hn' = L.rowsValue A rs B h hn := by
  have hA : L.NamesRows (List.replicate ((n - rs.length) / 2) (straight A)) :=
    namesRows_replicate _ _
  have hB : L.NamesRows (List.replicate (n - rs.length - (n - rs.length) / 2) (straight B)) :=
    namesRows_replicate _ _
  have := rowsValue_append ((fits_replicate ((n - rs.length) / 2) A).append h)
    (fits_replicate (n - rs.length - (n - rs.length) / 2) B) ((hA.append hn).append hB)
  refine (this.trans (comp_congr (rowsValue_append (fits_replicate _ A) h (hA.append hn))
    (rowsValue_replicate _ B _ _))).trans ?_
  refine (Category.comp_id _).trans ((comp_congr (rowsValue_replicate _ A _ _) rfl).trans ?_)
  exact Category.id_comp _

theorem rowsValue_zip {A B D E : List Wire} {rs ss : List (List StringPiece)} (h : Fits A rs B)
    (h' : Fits D ss E) (hl : rs.length = ss.length) (hr : L.NamesRows rs) (hs : L.NamesRows ss)
    (hn : L.NamesRows (List.zipWith (· ++ ·) rs ss)) :
    L.rowsValue (A ++ D) (List.zipWith (· ++ ·) rs ss) (B ++ E) (h.zip h' hl) hn =
      par (L.rowsValue A rs B h hr) (L.rowsValue D ss E h' hs) := by
  induction rs generalizing A D ss with
  | nil =>
    cases ss with
    | nil =>
      cases h
      cases h'
      exact (par_id _ _).symm
    | cons => cases hl
  | cons r rs ih =>
    cases ss with
    | nil => cases hl
    | cons s ss =>
      have hl' : rs.length = ss.length := by simpa using hl
      have hr' : L.NamesRows rs := fun t ht => hr t (List.mem_cons_of_mem _ ht)
      have hs' : L.NamesRows ss := fun t ht => hs t (List.mem_cons_of_mem _ ht)
      have key : ∀ X (e : X = r.flatMap (·.cod) ++ s.flatMap (·.cod))
          (hf : Fits X (List.zipWith (· ++ ·) rs ss) (B ++ E)) (hn'),
          L.rowsValue X (List.zipWith (· ++ ·) rs ss) (B ++ E) hf hn' =
            recast L.ob e ≫ par (L.rowsValue _ rs B h.2 hr') (L.rowsValue _ ss E h'.2 hs') := by
        rintro _ rfl hf hn'
        simpa using ih h.2 h'.2 hl' hr' hs' hn'
      refine (comp_congr₄ (rowValue_append r s _) (key _ (by simp) _ _)).trans ?_
      simp only [rowsValue, par_comp]
      rw [← recast_append _ _ (by rw [← h.1, ← h'.1, doms_eq, doms_eq]),
        ← recast_append (cods_eq r).symm (cods_eq s).symm (by rw [cods_eq, cods_eq])]
      simp

/-! ### The diagram of a morphism -/

variable (L) in
/-- **The diagram shows the morphism**: the legend explains each piece that is drawn, and the value
of the drawn rows is `f`, up to the canonical isomorphisms from the bracketed ends of `f` to the
lists of wires at the top and at the bottom of the diagram. -/
structure Shows {a b : FreeMonoidalCategory Wire}
    (f : FreeMonoidalCategory.projectObj L.ob a ⟶ FreeMonoidalCategory.projectObj L.ob b)
    (d : StringDiagram (wiresOf a) (wiresOf b)) : Prop where
  /-- Each piece has a meaning. -/
  names : L.NamesRows d.rows
  /-- The value of the rows is the morphism. -/
  value_eq : L.value d names = (canonicalIso L.ob a).inv ≫ f ≫ (canonicalIso L.ob b).hom

/-- The straight wires, as a diagram between two equal lists of wires. -/
def idCast {A B : List Wire} (h : A = B) : StringDiagram A B := h ▸ .id A

theorem idCast_rows {A B : List Wire} (h : A = B) : (idCast h).rows = [] := by
  subst h
  rfl

section Shows

variable {a b c d : FreeMonoidalCategory Wire}

/-- The object of a bracketed product of wires. -/
local notation "⟪" a "⟫" => FreeMonoidalCategory.projectObj L.ob a

/-- A diagram shows at most one morphism. -/
theorem Shows.unique {f g : ⟪a⟫ ⟶ ⟪b⟫} {D : StringDiagram (wiresOf a) (wiresOf b)}
    (hf : L.Shows f D) (hg : L.Shows g D) : f = g := by
  have h := hf.value_eq.symm.trans hg.value_eq
  simpa using h

/-- A diagram with the same rows, and so with the same drawing, shows the same morphism. -/
theorem Shows.of_rows {f : ⟪a⟫ ⟶ ⟪b⟫} {D E : StringDiagram (wiresOf a) (wiresOf b)}
    (h : L.Shows f D) (hr : D.rows = E.rows) : L.Shows f E := by
  have key : ∀ rs (_ : D.rows = rs) (hf : Fits (wiresOf a) rs (wiresOf b)) (hn : L.NamesRows rs),
      L.rowsValue _ rs _ hf hn = L.value D h.names := by
    rintro _ rfl _ _
    rfl
  exact ⟨hr ▸ h.names, (key _ hr _ _).trans h.value_eq⟩

/-- The value is the same with straight wires above and below, as `StringDiagram.equation` draws a
diagram beside a longer one. -/
theorem Shows.rowsValue_pad {f : ⟪a⟫ ⟶ ⟪b⟫} {D : StringDiagram (wiresOf a) (wiresOf b)}
    (h : L.Shows f D) (n : ℕ) :
    L.rowsValue _ (StringDiagram.pad n _ _ D.rows) _ (D.rows_fit.pad n) (h.names.pad n _ _) =
      (canonicalIso L.ob a).inv ≫ f ≫ (canonicalIso L.ob b).hom :=
  (Legend.rowsValue_pad D.rows_fit h.names n _).trans h.value_eq

theorem shows_coherence (h : wiresOf a = wiresOf b) {f : ⟪a⟫ ⟶ ⟪b⟫}
    (hf : f ≫ (canonicalIso L.ob b).hom = (canonicalIso L.ob a).hom ≫ recast L.ob h) :
    L.Shows f (idCast h) := by
  have hn : L.NamesRows (idCast h).rows := by simp [idCast_rows, NamesRows]
  refine ⟨hn, ?_⟩
  have key : ∀ rs (hrs : rs = []) (hf) (hn : L.NamesRows rs),
      L.rowsValue (wiresOf a) rs (wiresOf b) hf hn = recast L.ob h := by
    rintro _ rfl _ _
    rfl
  rw [value, key _ (idCast_rows h), hf, Iso.inv_hom_id_assoc]

variable (a) in
theorem shows_id : L.Shows (𝟙 ⟪a⟫) (.id (wiresOf a)) :=
  shows_coherence rfl (by simp)

theorem Shows.comp {f : ⟪a⟫ ⟶ ⟪b⟫} {g : ⟪b⟫ ⟶ ⟪c⟫} {D : StringDiagram (wiresOf a) (wiresOf b)}
    {E : StringDiagram (wiresOf b) (wiresOf c)} (hf : L.Shows f D) (hg : L.Shows g E) :
    L.Shows (f ≫ g) (D.comp E) := by
  refine ⟨hf.names.append hg.names, ?_⟩
  refine (rowsValue_append D.rows_fit E.rows_fit _).trans ?_
  change L.value D hf.names ≫ L.value E hg.names = _
  rw [hf.value_eq, hg.value_eq]
  simp

theorem Shows.tensorHom {f : ⟪a⟫ ⟶ ⟪b⟫} {g : ⟪c⟫ ⟶ ⟪d⟫}
    {D : StringDiagram (wiresOf a) (wiresOf b)} {E : StringDiagram (wiresOf c) (wiresOf d)}
    (hf : L.Shows f D) (hg : L.Shows g E) :
    L.Shows (a := .tensor a c) (b := .tensor b d) (f ⊗ₘ g) (D.tensor E) := by
  refine ⟨(hf.names.pad _ _ _).zip (hg.names.pad _ _ _), ?_⟩
  refine (rowsValue_zip (D.rows_fit.pad _) (E.rows_fit.pad _) ?_ (hf.names.pad _ _ _)
    (hg.names.pad _ _ _) _).trans ?_
  · exact (length_pad (Nat.le_max_left ..)).trans (length_pad (Nat.le_max_right ..)).symm
  rw [Legend.rowsValue_pad D.rows_fit hf.names, Legend.rowsValue_pad E.rows_fit hg.names]
  exact (congrArg₂ par hf.value_eq hg.value_eq).trans (par_conj _ _ _ _ f g)

variable (a) in
theorem Shows.whiskerLeft {f : ⟪b⟫ ⟶ ⟪c⟫} {D : StringDiagram (wiresOf b) (wiresOf c)}
    (hf : L.Shows f D) :
    L.Shows (a := .tensor a b) (b := .tensor a c) (⟪a⟫ ◁ f)
      ((StringDiagram.id (wiresOf a)).tensor D) := by
  have h := (shows_id a).tensorHom hf
  rwa [id_tensorHom] at h

theorem Shows.whiskerRight {f : ⟪a⟫ ⟶ ⟪b⟫} {D : StringDiagram (wiresOf a) (wiresOf b)}
    (hf : L.Shows f D) (c : FreeMonoidalCategory Wire) :
    L.Shows (a := .tensor a c) (b := .tensor b c) (f ▷ ⟪c⟫)
      (D.tensor (StringDiagram.id (wiresOf c))) := by
  have h := hf.tensorHom (shows_id c)
  rwa [tensorHom_id] at h

/-- An entry of the legend is shown by its piece. -/
theorem shows_entry (e : LegendEntry L.ob) (he : e ∈ L.entries) (hk : e.kind ≠ .wire) :
    L.Shows e.hom (.piece e.piece) := by
  have hm : e.piece ∈ L.entries.map LegendEntry.piece := List.mem_map_of_mem he
  have hn : L.NamesRows (StringDiagram.piece e.piece).rows := by
    simp only [NamesRows, rows, List.mem_singleton, forall_eq]
    exact .inr hm
  refine ⟨hn, ?_⟩
  have hv : L.pieceValue e.piece (.inr hm) = e.wiresHom := by
    exact (dite_eq_right fun q => hk q.1).trans (LegendEntry.find_piece L.nodup he _)
  have h : ∀ A B (g : wiresObj L.ob A ⟶ wiresObj L.ob B) (h₁ : A = A ++ []) (h₂ : B ++ [] = B),
      recast L.ob h₁ ≫ par g (𝟙 (wiresObj L.ob [])) ≫ recast L.ob h₂ = g := by
    intro A B g h₁ h₂
    have e' : recast L.ob h₁ ≫ (wiresAppend L.ob A []).inv = (nilUnitor L.ob A).inv := by
      rw [← cancel_mono (nilUnitor L.ob A).hom, Iso.inv_hom_id, ← wiresAppend_nil A h₁.symm]
      simp
    simp only [par, Category.assoc, wiresAppend_nil B h₂, reassoc_of% e', tensorHom_id]
    rw [Iso.inv_comp_eq]
    exact rightUnitor_naturality g
  refine Eq.trans ?_ hv
  change recast L.ob (A := e.piece.dom) (B := e.piece.dom ++ []) _ ≫
    par (L.pieceValue e.piece _) (𝟙 (wiresObj L.ob [])) ≫
      recast L.ob (A := e.piece.cod ++ []) (B := [e.piece].flatMap (·.cod)) _ ≫
        recast L.ob (A := [e.piece].flatMap (·.cod)) (B := e.piece.cod) _ = L.pieceValue e.piece _
  refine Eq.trans ?_ (h _ _ (L.pieceValue e.piece _) (List.append_nil _).symm (List.append_nil _))
  congr 2
  exact recast_trans L.ob _ _

/-- The inverse of an isomorphism that `shows_coherence` accepts. -/
theorem shows_coherence_inv (h : wiresOf a = wiresOf b) {e : ⟪a⟫ ≅ ⟪b⟫}
    (he : e.hom ≫ (canonicalIso L.ob b).hom = (canonicalIso L.ob a).hom ≫ recast L.ob h) :
    L.Shows e.inv (idCast h.symm) := by
  refine shows_coherence h.symm ?_
  rw [Iso.inv_comp_eq, reassoc_of% he]
  simp

variable (a b c) in
theorem associator_canonical :
    (α_ ⟪a⟫ ⟪b⟫ ⟪c⟫).hom ≫ (canonicalIso L.ob (.tensor a (.tensor b c))).hom =
      (canonicalIso L.ob (.tensor (.tensor a b) c)).hom ≫
        recast L.ob (List.append_assoc (wiresOf a) (wiresOf b) (wiresOf c)) :=
  associator_wiresAppend _ _ _

variable (a) in
theorem leftUnitor_canonical : (λ_ ⟪a⟫).hom ≫ (canonicalIso L.ob a).hom =
    (canonicalIso L.ob (.tensor .unit a)).hom ≫ recast L.ob (List.nil_append (wiresOf a)) := by
  change _ = ((𝟙 (𝟙_ C) ⊗ₘ (canonicalIso L.ob a).hom) ≫ (λ_ (wiresObj L.ob (wiresOf a))).hom) ≫ 𝟙 _
  simp

variable (a) in
theorem rightUnitor_canonical : (ρ_ ⟪a⟫).hom ≫ (canonicalIso L.ob a).hom =
    (canonicalIso L.ob (.tensor a .unit)).hom ≫ recast L.ob (List.append_nil (wiresOf a)) :=
  rightUnitor_wiresAppend _

variable (a b c) in
theorem shows_associator_hom :
    L.Shows (a := .tensor (.tensor a b) c) (b := .tensor a (.tensor b c)) (α_ ⟪a⟫ ⟪b⟫ ⟪c⟫).hom
      (idCast (List.append_assoc (wiresOf a) (wiresOf b) (wiresOf c))) :=
  shows_coherence _ (associator_canonical a b c)

variable (a b c) in
theorem shows_associator_inv :
    L.Shows (a := .tensor a (.tensor b c)) (b := .tensor (.tensor a b) c) (α_ ⟪a⟫ ⟪b⟫ ⟪c⟫).inv
      (idCast (List.append_assoc (wiresOf a) (wiresOf b) (wiresOf c)).symm) :=
  shows_coherence_inv (a := .tensor (.tensor a b) c) (b := .tensor a (.tensor b c)) _
    (associator_canonical a b c)

variable (a) in
theorem shows_leftUnitor_hom : L.Shows (a := .tensor .unit a) (λ_ ⟪a⟫).hom
    (idCast (List.nil_append (wiresOf a))) :=
  shows_coherence _ (leftUnitor_canonical a)

variable (a) in
theorem shows_leftUnitor_inv : L.Shows (b := .tensor .unit a) (λ_ ⟪a⟫).inv
    (idCast (List.nil_append (wiresOf a)).symm) :=
  shows_coherence_inv (a := .tensor .unit a) _ (leftUnitor_canonical a)

variable (a) in
theorem shows_rightUnitor_hom : L.Shows (a := .tensor a .unit) (ρ_ ⟪a⟫).hom
    (idCast (List.append_nil (wiresOf a))) :=
  shows_coherence _ (rightUnitor_canonical a)

variable (a) in
theorem shows_rightUnitor_inv : L.Shows (b := .tensor a .unit) (ρ_ ⟪a⟫).inv
    (idCast (List.append_nil (wiresOf a)).symm) :=
  shows_coherence_inv (a := .tensor a .unit) _ (rightUnitor_canonical a)

end Shows

end Legend

/-! ### Every morphism has a diagram -/

/-- The legend with one box `f`, from the wire `A` to the wire `B`. -/
def Legend.single {X Y : C} (f : X ⟶ Y) : Legend C where
  ob w := if w = ⟨"A", false⟩ then X else Y
  entries := [⟨.box "f", .of ⟨"A", false⟩, .of ⟨"B", false⟩, f⟩]
  nodup := by simp

/-- Each morphism of each monoidal category is the value of a diagram: that of one box. A legend
asks for no other morphism. -/
theorem Legend.single_shows {X Y : C} (f : X ⟶ Y) :
    (Legend.single f).Shows (a := .of ⟨"A", false⟩) (b := .of ⟨"B", false⟩) f
      (.box "f" ["A"] ["B"]) :=
  Legend.shows_entry (L := Legend.single f) _ (List.mem_singleton_self _) (by simp)

end PILean.Algebra.StringDiagram
