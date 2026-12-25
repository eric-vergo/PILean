/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILeanMathlib

/-!
# The first picture of an object of Mathlib

The file that the chapter "Drawing Mathlib Objects" of the manual shows first, from its `import`
lines on and without this text. `lake test` in `manual/` compares the two.
-/

open PILean PILean.Picture

/-- The Cartan matrix of type E₈. -/
def e8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

/-- Its Dynkin diagram. -/
def e8Figure : Picture ℚ where
  elems := [e8.dynkin]
