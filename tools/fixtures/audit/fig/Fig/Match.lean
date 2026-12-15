/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILean.Trust.Build

/-!
# A linked figure whose value uses a `match`

The matcher that Lean makes needs no pin; the audit must find it as the build does.
-/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Match

/-- A word for a number. -/
def word : Nat → String
  | 0 => "zero"
  | _ + 1 => "more"

/-- A figure titled by `word`. -/
@[figure] def fig : Diagram := { marks := [], title := word 1 }

/-- Its equation, with the pin of `word` that `figure_pins%` writes. -/
theorem fig_spec : figure_pins% fig ∧ fig = { marks := [], title := word 1 } :=
  ⟨by figure_pins, rfl⟩

figure_links fig fig_spec

#eval PILean.Trust.build figures% "out-match"

end Fig.Match
