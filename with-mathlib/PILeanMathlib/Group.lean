/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.Cover
import PILean.Diagram.Group

/-!
# Diagrams of finite groups of Mathlib

* `FinMagma.ofMul e`: the table of the multiplication of `G` through an enumeration `e : Fin n ≃ G`.
  Its cell `(a, b)` holds the number of `e a * e b`. The kinds of `PILean.Diagram` draw it as a
  table or as a Cayley graph.
* `FinMagma.of G` of `PILeanMathlib.SubgroupLattice` is the same for a group whose elements are
  numbered and named.
-/

namespace PILean.Diagram

namespace FinMagma

variable {G : Type*} {n : ℕ}

/-- The table of the multiplication of `G` enumerated by `e`: element `a` is `e a`. -/
abbrev ofMul [Mul G] (e : Fin n ≃ G) (names : Array String := #[])
    (tex : String → String := id) : FinMagma :=
  ⟨n, fun a b => e.symm (e a * e b), names, tex⟩

end FinMagma

end PILean.Diagram
