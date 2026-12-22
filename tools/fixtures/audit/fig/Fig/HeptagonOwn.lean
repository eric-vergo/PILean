/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Fig.Heptagon

/-!
# A heptagon with an instance of the author

`own` is the heptagon of `Fig.Heptagon` with an instance of `PILean.Picture.Scalar` of the author,
in which every number is positive: no command links its theorem. Where this module is imported, the
instance draws the figures of `Fig.Heptagon` too, and the audit does not classify them.
-/

open PILean PILean.Exact PILean.Picture PILean.Trust

namespace Fig.HeptagonOwn

/-- An instance of the author, in which every number is positive. -/
instance (priority := high) positive : Scalar (PolygonField 7) :=
  { RealCyc.instScalar with pos := fun _ => true }

/-- A figure drawn with that instance. -/
@[figure] def own : Picture (PolygonField 7) := Fig.Heptagon.sevenValue

/-- Its equation. -/
theorem own_spec : own = Fig.Heptagon.sevenValue ∧ figure_pins% own := ⟨rfl, by figure_pins⟩

/--
error: the picture of Fig.HeptagonOwn.own is not drawn from its value by a trusted library: it is drawn by Fig.HeptagonOwn.positive, which is not of Lean's own libraries, of PILean's library or of a library that the link trusts. PILean does not check what such an instance draws. No link command links a theorem to such a figure
-/
#guard_msgs in
figure_links own own_spec

end Fig.HeptagonOwn
