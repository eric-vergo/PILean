/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.FieldTheory.Galois.Basic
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

Member `i` of this picture stands for the fixed field of member `i` of the picture of the subgroups.
Mathlib's Galois group is a type of functions without a numbering, so the call takes the group `G`,
and that `G` is the Galois group of the extension is for the author to know. As for subgroups, a
degree without a free place beside its line is left out of the drawing
(`IndexLattice.omittedDegrees`).

## Main definitions

* `FinMagma.fieldLattice G`: the picture of the fields.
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

variable [FiniteDimensional F E] [IsGalois F E] (φ : G ≃* Gal(E/F))

end PILean.Diagram.FinMagma
