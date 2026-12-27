/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Subgroup
import PILeanMathlib.FiniteOrder

/-!
# The lattice of the subgroups of a finite group

`FinMagma.of G` is the multiplication table of a group `G` of Mathlib whose elements are numbered
(`FinEnum`) and named (`PicName`), and `subgroupLattice` of the core draws its subgroups:

```
/-- The subgroups of the dihedral group of order 8. -/
def subgroups : IndexLattice := (FinMagma.of (DihedralGroup 4)).subgroupLattice "D_4"

/-- Their picture. -/
def subgroupsPicture : Picture Rat where
  elems := [subgroups.draw]
```

Each subgroup has one name, which lists generators. A line is a cover, and its number is the index.
A normal subgroup is in color, and a frame holds a class of conjugate subgroups. An index that has
no free place beside its line is left out of the drawing. `IndexLattice.omittedDegrees` lists the
covers without one, for the same `rise` and `rows` as `draw`. In a large lattice, a larger `rise`
makes room: with the default one, the dihedral group of order 12 loses four indices, and with `rise
:= 2` it has them all.

## Which groups are practical

The search adds one generator after the other (`FinMagma.subgroups`), so its work grows with the
number of subgroups and not with the number of sets of elements. A group of order up to 24, such as
the symmetric group of four letters with its 30 subgroups, is found and placed in seconds. What
limits a picture before that is the room: a lattice of more than about 20 subgroups is hard to
read.

## Main definitions

* `FinMagma.of G`: the table of a numbered group, with the names of its elements.
-/

namespace PILean.Diagram.FinMagma

open PILean.Algebra PILean.Picture

/-! ### The core's lattice, for a numbering -/

section Numbered

variable {G : Type*} [Group G] {n : ℕ} {e : Fin n ≃ G} {names : Array String}
  {tex : String → String}

/-! ### The classes -/

variable (e names)

end Numbered

/-! ### A numbered group -/

variable (G : Type*) [FinEnum G] [PicName G] [Group G]

/-- The multiplication table of a numbered group: element `a` is `nth G a`, with its name
(`picName`), and `formulaName` gives the formula of a name. Each product is computed when it is
looked up; `subgroupLattice` first computes them all. -/
def of : FinMagma :=
  let f := Vector.ofFn (nth G)
  ⟨FinEnum.card G, fun a b => (nth G).symm (f[a] * f[b]), enumNames G, formulaName⟩

variable {G}

end PILean.Diagram.FinMagma
