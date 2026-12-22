/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Exact.RealCyc
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Trust.Attr

/-!
# Pictures over the field of the regular heptagon

`seven` is a regular heptagon with two diagonals and the point where they meet, over
`PILean.Exact.PolygonField 7`: linked, and the audit draws it with its own renderer. `crooked` has a
number whose list of coefficients ends with zero, which is not in normal form: the audit does not
rebuild it. `own` has an instance of `PILean.Picture.Scalar` of the author, in which every number is
positive: no command links its theorem.
-/

open PILean PILean.Exact PILean.Picture PILean.Trust

namespace Fig.Heptagon

/-- A regular heptagon with two diagonals and the point where they meet. -/
def sevenValue : Picture (PolygonField 7) where
  elems :=
    let v k := vertex (K := PolygonField 7) 7 k
    [polygon ((List.range 7).map fun k => .pt (v k)),
      segment (.pt (v 0)) (.pt (v 2)) |>.named "a", segment (.pt (v 1)) (.pt (v 3)) |>.named "b",
      dot (.meet "a" "b")]

/-- A figure. -/
@[figure] def seven : Picture (PolygonField 7) := sevenValue

/-- Its equation. -/
theorem seven_spec : seven = sevenValue ∧ figure_pins% seven := ⟨rfl, by figure_pins⟩

figure_links seven seven_spec

/-- A segment to a point whose abscissa, zero, is written as a list that ends with zero. -/
def crookedValue : Picture (PolygonField 7) where
  elems := [segment at(2, 1) at(⟨[0]⟩, 0)]

/-- A figure with a number that is not in normal form. -/
@[figure] def crooked : Picture (PolygonField 7) := crookedValue

/-- Its equation. -/
theorem crooked_spec : crooked = crookedValue ∧ figure_pins% crooked := ⟨rfl, by figure_pins⟩

figure_links crooked crooked_spec

/-- An instance of the author, in which every number is positive. -/
instance (priority := high) positive : Scalar (PolygonField 7) :=
  { RealCyc.instScalar with pos := fun _ => true }

/-- A figure drawn with that instance. -/
@[figure] def own : Picture (PolygonField 7) := sevenValue

/-- Its equation. -/
theorem own_spec : own = sevenValue ∧ figure_pins% own := ⟨rfl, by figure_pins⟩

/--
error: the picture of Fig.Heptagon.own is not drawn from its value by a trusted library: it is drawn by Fig.Heptagon.positive, which is not of Lean's own libraries, of PILean's library or of a library that the link trusts. PILean does not check what such an instance draws. No link command links a theorem to such a figure
-/
#guard_msgs in
figure_links own own_spec

end Fig.Heptagon
