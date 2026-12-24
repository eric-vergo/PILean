/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Relrank
import PILeanMathlib.SubgroupLattice

/-!
# The Galois correspondence

The intermediate fields of a finite Galois extension `E / F` form the lattice of the subgroups of
the Galois group upside down. `FinMagma.fieldLattice G` draws them, when `G` is a numbered group
that is isomorphic to the Galois group:

```
/-- The fields between `ℚ` and an extension with the symmetric group of three letters. -/
def fields : IndexLattice := FinMagma.fieldLattice (Equiv.Perm (Fin 3))

/-- The picture of the correspondence. -/
def correspondence : Picture Rat where
  elems := [(FinMagma.of (Equiv.Perm (Fin 3))).subgroupLattice.draw (name := "groups"),
    fields.draw (name := "fields") |>.shift (7, 0)]
```

Member `i` of this picture is the fixed field of member `i` of the picture of the subgroups. The
theorems take the isomorphism `φ : G ≃* Gal(E/F)`: Mathlib's Galois group is a type of functions
without a numbering, so which group it is must be proved for each extension. As for subgroups, a
degree without a free place beside its line is left out of the drawing
(`IndexLattice.omittedDegrees`).

## Main definitions

* `FinMagma.fieldLattice G`: the picture of the fields.
* `FinMagma.nthField φ`: the intermediate field that member `i` stands for.

## Main results

* `FinMagma.presents_fieldLattice`: the members are all intermediate fields, each once, the lines
  are the covers `⋖`, and the number of a line is the degree of the upper field over the lower one.
* `FinMagma.mem_marked_fieldLattice`: a field is in color exactly when it is normal over `F`.
* `FinMagma.mem_classes_fieldLattice`: two fields are in one frame exactly when they are conjugate
  and not normal.
-/

namespace PILean.Diagram.FinMagma

open PILean.Algebra IntermediateField

variable (G : Type*) [FinEnum G] [PicName G] [Group G]

/-- The picture data of the intermediate fields of an extension with the Galois group `G`, the
smallest field below: member `i` is the fixed field of member `i` of the lattice of the subgroups.
The names are `names`, or, when there are none, `E^H` for the name `H` of the subgroup and the name
`field` of the largest field. -/
def fieldLattice (field : String := "E") (names : List String := []) : IndexLattice :=
  let L := (of G).subgroupLattice
  L.dual (if names.isEmpty then L.names.map fun s => field ++ "^{" ++ s ++ "}" else names)

variable {G} {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The fixed field of member `i` of the lattice of the subgroups, through an isomorphism of `G`
with the Galois group. -/
noncomputable def nthField [FiniteDimensional F E] [IsGalois F E] (φ : G ≃* Gal(E/F)) :
    Fin (of G).subgroups.length ≃ IntermediateField F E :=
  ((nthSubgroup G).trans φ.mapSubgroup.toEquiv).trans
    (OrderDual.toDual.trans
      (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := E)).symm.toEquiv)

variable [FiniteDimensional F E] [IsGalois F E] (φ : G ≃* Gal(E/F))

theorem nthField_eq (i : Fin (of G).subgroups.length) :
    nthField φ i = fixedField ((nthSubgroup G i).map φ) := rfl

/-- An element is in field `i` exactly when each automorphism in subgroup `i` fixes it. -/
theorem mem_nthField (i : Fin (of G).subgroups.length) (x : E) :
    x ∈ nthField φ i ↔ ∀ g ∈ nthSubgroup G i, φ g x = x := by
  rw [nthField_eq, mem_fixedField_iff]
  simp

/-- **The picture shows the intermediate fields**: its members are the fields between `F` and `E`,
each once, its lines are the covers `⋖`, and the number of a line is the degree
(`IntermediateField.relfinrank`). -/
theorem presents_fieldLattice (field : String) (names : List String)
    (hn : names = [] ∨ names.length = (of G).subgroups.length) :
    (fieldLattice G field names).Presents (nthField φ) relfinrank := by
  have h := presents_subgroupLattice (G := G) "G" [] (.inl rfl)
  refine h.dual (β := IntermediateField F E) ?_
    (φ.mapSubgroup.trans ((OrderIso.dualDual _).trans
      (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := E)).symm.dual)) _ fun H K hHK => ?_
  · rcases hn with rfl | hn
    · simpa [IndexLattice.size] using h.size
    · have : names.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hn]
        exact Fin.pos ((nthSubgroup G).symm ⊥)
      simp [this, hn]
  · change relfinrank (fixedField (K.map φ.toMonoidHom)) (fixedField (H.map φ.toMonoidHom)) =
      H.relIndex K
    have hHK' : H.map φ.toMonoidHom ≤ K.map φ.toMonoidHom := Subgroup.map_mono hHK.le
    have h1 := relfinrank_mul_finrank_top
      (fixedField_antitone hHK' : (fixedField _ : IntermediateField F E) ≤ _)
    rw [finrank_fixedField_eq_card, finrank_fixedField_eq_card] at h1
    have h2 := Subgroup.relIndex_mul_card (H.map φ.toMonoidHom) (K.map φ.toMonoidHom)
    rw [inf_eq_left.2 hHK', ← h1, Subgroup.relIndex_map_map_of_injective _ _ φ.injective] at h2
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm

omit [FinEnum G] [PicName G] in
/-- The fixed field of a subgroup is normal exactly when the subgroup is. -/
theorem normal_fixedField_iff (H : Subgroup G) :
    Normal F (fixedField (H.map φ) : IntermediateField F E) ↔ H.Normal := by
  constructor
  · intro h
    have h1 : IsGalois F (fixedField (H.map φ) : IntermediateField F E) :=
      { to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable F _ E, to_normal := h }
    have h2 : (H.map φ.toMonoidHom).Normal := by
      have := IsGalois.fixingSubgroup_normal_of_isGalois
        (fixedField (H.map φ) : IntermediateField F E)
      rwa [fixingSubgroup_fixedField] at this
    have h3 := h2.comap φ.toMonoidHom
    rwa [Subgroup.comap_map_eq_self_of_injective φ.injective] at h3
  · intro h
    have h2 : (H.map φ.toMonoidHom).Normal := h.map _ φ.surjective
    exact (IsGalois.of_fixedField_normal_subgroup (H.map φ.toMonoidHom)).to_normal

/-- **A field is in color exactly when it is normal over the smallest field.** -/
theorem mem_marked_fieldLattice (field : String) (names : List String)
    (i : Fin (of G).subgroups.length) :
    (i : ℕ) ∈ (fieldLattice G field names).marked ↔ Normal F (nthField φ i) := by
  rw [nthField_eq, normal_fixedField_iff]
  exact mem_marked_subgroupLattice "G" [] i

omit [FinEnum G] [PicName G] [FiniteDimensional F E] [IsGalois F E] in
/-- The fixed field of a conjugate subgroup is the image of the fixed field. -/
theorem fixedField_conjugate (H : Subgroup G) (g : G) :
    (fixedField ((conjugate g H).map φ) : IntermediateField F E) =
      (fixedField (H.map φ)).map (φ g).toAlgHom := by
  ext x
  rw [mem_fixedField_iff, IntermediateField.mem_map]
  constructor
  · intro h
    have hx : φ g ((φ g)⁻¹ x) = x := (φ g).apply_symm_apply x
    refine ⟨(φ g)⁻¹ x, ?_, hx⟩
    rw [mem_fixedField_iff]
    rintro _ ⟨y, hy, rfl⟩
    have := h (φ (g * y * g⁻¹)) ⟨_, ⟨y, hy, by simp⟩, rfl⟩
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
    apply (φ g).injective
    exact this.trans hx.symm
  · rintro ⟨y, hy, rfl⟩ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have := (mem_fixedField_iff _ _).1 hy (φ z) ⟨z, hz, rfl⟩
    change φ (g * z * g⁻¹) (φ g y) = φ g y
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      ← AlgEquiv.mul_apply (φ g)⁻¹, inv_mul_cancel, AlgEquiv.one_apply, this]

/-- **A frame holds a class of conjugate fields**: two fields are in one frame exactly when an
automorphism of `E` takes one to the other and they are not normal. -/
theorem mem_classes_fieldLattice (field : String) (names : List String)
    (i j : Fin (of G).subgroups.length) :
    (∃ d ∈ (fieldLattice G field names).classes, (i : ℕ) ∈ d ∧ (j : ℕ) ∈ d) ↔
      ¬ Normal F (nthField φ i) ∧
        ∃ σ : Gal(E/F), (nthField φ i).map σ.toAlgHom = nthField φ j := by
  refine (mem_classes_subgroupLattice "G" [] i j).trans ?_
  rw [nthField_eq, normal_fixedField_iff]
  refine and_congr_right fun _ => ⟨fun ⟨g, hg⟩ => ⟨φ g, ?_⟩, fun ⟨σ, h⟩ => ⟨φ.symm σ, ?_⟩⟩
  · rw [nthField_eq, ← hg]
    exact (fixedField_conjugate φ _ g).symm
  · obtain ⟨g, rfl⟩ := φ.surjective σ
    rw [φ.symm_apply_apply]
    rw [← fixedField_conjugate, nthField_eq] at h
    have := congrArg fixingSubgroup h
    rw [fixingSubgroup_fixedField, fixingSubgroup_fixedField] at this
    exact Subgroup.map_injective φ.injective this

end PILean.Diagram.FinMagma
