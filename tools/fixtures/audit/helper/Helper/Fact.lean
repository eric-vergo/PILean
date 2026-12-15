/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A fact of a second package of the figure's author

Its proof here uses no axiom. The audit's test builds the figure's package, then builds this module
again with a proof that uses an axiom of this package, so the figure's theorem rests on that axiom
through a library that the auditor takes as given.
-/

/-- A fact whose proof uses no axiom. -/
theorem Helper.fact : (1 : Nat) = 1 := rfl
