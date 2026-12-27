/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import PILean.CompGeom.Draw

/-!
# Convex hulls and Minkowski sums of Mathlib, drawn

A finite set of rational points, `s : Finset (ℚ × ℚ)`, draws its convex hull:

```
def sites : Finset (ℚ × ℚ) := {(0, 0), (4, 1), (2, 2), (1, 4)}

def picture : Picture ℚ where
  elems := [sites.drawHull, sites.drawSites]
```

The picture computes the vertices of the hull and tests them with `IsHull`; when the test fails, the
picture has a problem. In the same way `s.drawMinkowski t` draws the sum of the hulls of two sets.
The picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole library.

## Main definitions

* `Finset.toPoints`: the points of a finite set in lexicographic order.
* `Finset.drawSites`, `Finset.drawHull`, `Finset.drawMinkowski`.
-/

namespace PILean.CompGeom

open PILean.Picture Topology

/-! ### Rational points in the real plane -/

/-- A rational point in the real plane `ℝ × ℝ`, as a `ℚ`-linear map. -/
def toReal : Pt →ₗ[ℚ] ℝ × ℝ where
  toFun p := (p.1, p.2)
  map_add' p q := by simp
  map_smul' c p := by simp [Rat.smul_def]

@[simp] theorem toReal_fst (p : Pt) : (toReal p).1 = p.1 := rfl
@[simp] theorem toReal_snd (p : Pt) : (toReal p).2 = p.2 := rfl

/-! ### Finite sets of points -/

/-- The order of the hull algorithm is the lexicographic order. -/
theorem lexLe_iff (p q : Pt) : lexLe p q = true ↔ toLex p ≤ toLex q := by
  simp only [lexLe, Prod.Lex.le_iff]
  simp [Rat.lt_iff_le_and_ne]

/-- The points of a finite set, in lexicographic order. The kernel can evaluate the list. -/
def _root_.Finset.toPoints (s : Finset (ℚ × ℚ)) : List Pt :=
  Quotient.liftOn s.val (fun l => l.insertionSort fun p q => lexLe p q = true) fun l l' h => by
    have tr : IsTrans Pt fun p q => lexLe p q = true :=
      ⟨fun a b c => by simp only [lexLe_iff]; exact le_trans⟩
    have tot : Std.Total fun p q : Pt => lexLe p q = true :=
      ⟨fun a b => by simp only [lexLe_iff]; exact le_total _ _⟩
    have anti : Std.Antisymm fun p q : Pt => lexLe p q = true :=
      ⟨fun a b => by simp only [lexLe_iff]; intro h h'; exact toLex.injective (le_antisymm h h')⟩
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => anti.antisymm _ _)
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      (((List.perm_insertionSort _ l).trans h).trans (List.perm_insertionSort _ l').symm)

/-- A dot at each point of the set. -/
def _root_.Finset.drawSites (s : Finset (ℚ × ℚ)) : Elem ℚ := CompGeom.drawSites s.toPoints

/-- The convex hull of the set, drawn. -/
def _root_.Finset.drawHull (s : Finset (ℚ × ℚ)) : Elem ℚ := CompGeom.drawHull s.toPoints

/-- The Minkowski sum of the convex hulls of two sets, drawn. -/
def _root_.Finset.drawMinkowski (s t : Finset (ℚ × ℚ)) : Elem ℚ :=
  CompGeom.drawMinkowski s.toPoints t.toPoints

end PILean.CompGeom
