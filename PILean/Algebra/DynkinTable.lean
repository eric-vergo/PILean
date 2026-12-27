/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Cartan

/-!
# The marks and the comarks of the affine types

The matrix `DynkinType.cartan` is a table of this library. This module has a second table for the
affine types: the marks `aᵢ` and the comarks `aᵢ^∨` of the tables Aff 1, Aff 2 and Aff 3 in V. Kac,
*Infinite dimensional Lie algebras*, chapter 4. `Cartan.IsNull` compares a matrix with two such
lists, and the tests of the library do it for all affine types of a rank up to 16. Here `Mᵢⱼ` is
`⟨αᵢ, αⱼ^∨⟩`, as in `DynkinType.cartan`; the matrix of that book is the transposed one. The marks
are the coefficients of the null root, so they are positive with `Σᵢ aᵢ Mᵢⱼ = 0` for all `j`, and
the comarks are those of the transposed matrix. A bond between other vertices, or an arrow in the
opposite direction, changes one of the two sums.

The vertices are in the order of `DynkinType.cartan`: the affine root first, and then Bourbaki's
order, with the long root first in G₂.

## Main definitions

* `Cartan.IsNull`: two lists of numbers are the marks and the comarks of a matrix.
* `DynkinType.marks`, `DynkinType.comarks`: the two lists of numbers of an affine type.
* `DynkinType.affineTypes`: the affine types of a rank up to a number.
-/

namespace PILean.Algebra

/-- The property that `a` and `b` are the marks and the comarks of the matrix `M`: positive numbers,
one for each vertex, with `Σᵢ aᵢ Mᵢⱼ = 0` and `Σᵢ Mⱼᵢ bᵢ = 0` for all `j`. -/
def Cartan.IsNull (M : Cartan) (a b : List Nat) : Prop :=
  (a.length = M.size ∧ ∀ x ∈ a, 0 < x) ∧ (b.length = M.size ∧ ∀ x ∈ b, 0 < x) ∧
    ∀ j < M.size, ((List.range M.size).map fun i => (a.getD i 0 : Int) * M.entry i j).sum = 0 ∧
      ((List.range M.size).map fun i => M.entry j i * (b.getD i 0 : Int)).sum = 0

instance (M : Cartan) (a b : List Nat) : Decidable (M.IsNull a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace DynkinType

/-- The marks of an affine type, from the affine root on; nothing for a finite type. -/
def marks (t : DynkinType) : List Nat :=
  let n := t.rank
  match t.twist, t.family with
  | 1, .A => .replicate (n + 1) 1
  | 1, .B => 1 :: 1 :: .replicate (n - 1) 2
  | 1, .C => 1 :: (.replicate (n - 1) 2 ++ [1])
  | 1, .D => 1 :: 1 :: (.replicate (n - 3) 2 ++ [1, 1])
  | 1, .E => 1 :: (if n = 6 then [1, 2, 2, 3, 2, 1] else if n = 7 then [2, 2, 3, 4, 3, 2, 1]
      else [2, 3, 4, 6, 5, 4, 3, 2])
  | 1, .F => [1, 2, 3, 4, 2]
  | 1, .G => [1, 2, 3]
  | 2, .A => if n % 2 = 0 then .replicate (n / 2) 2 ++ [1]
      else 1 :: 1 :: (.replicate ((n + 1) / 2 - 2) 2 ++ [1])
  | 2, .D => .replicate n 1
  | 2, .E => [1, 2, 3, 2, 1]
  | 3, .D => [1, 2, 1]
  | _, _ => []

/-- The comarks of an affine type, from the affine root on; nothing for a finite type. -/
def comarks (t : DynkinType) : List Nat :=
  let n := t.rank
  match t.twist, t.family with
  | 1, .A => .replicate (n + 1) 1
  | 1, .B => 1 :: 1 :: (.replicate (n - 2) 2 ++ [1])
  | 1, .C => .replicate (n + 1) 1
  | 1, .D | 1, .E => t.marks
  | 1, .F => [1, 2, 3, 2, 1]
  | 1, .G => [1, 2, 1]
  | 2, .A => if n % 2 = 0 then 1 :: .replicate (n / 2) 2
      else 1 :: 1 :: .replicate ((n + 1) / 2 - 1) 2
  | 2, .D => 1 :: (.replicate (n - 2) 2 ++ [1])
  | 2, .E => [1, 2, 3, 4, 2]
  | 3, .D => [1, 2, 3]
  | _, _ => []

/-- The affine and twisted affine types of a rank up to `n`. -/
def affineTypes (n : Nat) : List DynkinType :=
  ([DynkinFamily.A, .B, .C, .D, .E, .F, .G].flatMap fun f => (List.range (n + 1)).flatMap fun r =>
    [⟨f, r, 1⟩, ⟨f, r, 2⟩, ⟨f, r, 3⟩]).filter valid

end DynkinType

end PILean.Algebra
