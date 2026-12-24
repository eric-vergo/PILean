/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.NumberTheory.Divisors
import PILeanMathlib.Combinatorics
import PILeanMathlib.Enumeration
import PILeanMathlib.Group

/-!
# Finite types, listed and named: examples

The numbering and the names of `PILeanMathlib.Enumeration` for the types that it supports, each
computed by the kernel, and their use with the kinds of `PILean.Diagram`. A change to an order or
to a name breaks this file.

## Main definitions

* `Light`: an inductive type whose `FinEnum` and `PicName` are derived.
* `Step`: the same with arguments of the constructors.
* `Place`: the same for a structure.
-/

namespace PILeanMathlib.Examples

open PILean.Diagram

/-! ### Types of the user -/

/-- The lights of a traffic light. -/
inductive Light
  /-- Stop. -/
  | red
  /-- Go. -/
  | green
  /-- Wait. -/
  | blink_1
  deriving DecidableEq, FinEnum, PicName

example : FinEnum.toList Light = [.red, .green, .blink_1] := by decide +kernel
example : enumNames Light = #["red", "green", "blink\\_1"] := by decide +kernel
example : Function.Injective (picName : Light → String) := by decide +kernel

/-- A move on a board of width `n`. -/
inductive Step (n : ℕ)
  /-- No move. -/
  | stay
  /-- A move to column `i`, with or without a jump. -/
  | go (i : Fin n) (jump : Bool)
  deriving DecidableEq, Fintype

deriving instance FinEnum, PicName for Step

example : enumNames (Step 2) =
    #["stay", "go(0,false)", "go(0,true)", "go(1,false)", "go(1,true)"] := by decide +kernel

/-- A place on a board. -/
structure Place where
  /-- The row. -/
  row : Fin 2
  /-- The column. -/
  column : Fin 2
  deriving FinEnum, PicName

example : enumNames Place = #["(0,0)", "(0,1)", "(1,0)", "(1,1)"] := by decide +kernel

/-! ### Types of Mathlib -/

example : enumNames (Fin 3) = #["0", "1", "2"] := by decide +kernel
example : enumNames (ZMod 4) = #["0", "1", "2", "3"] := by decide +kernel
example : enumNames (Fin 2 × ZMod 2) = #["(0,0)", "(0,1)", "(1,0)", "(1,1)"] := by decide +kernel
example : enumNames (Fin 2 ⊕ Fin 1) = #["0", "1", "0′"] := by decide +kernel
example : enumNames (Option Bool) = #["false", "true", "none"] := by decide +kernel
example : enumNames (Fin 2 → Bool) =
    #["(false,false)", "(false,true)", "(true,false)", "(true,true)"] := by decide +kernel
example : enumNames (Equiv.Perm (Fin 3)) = #["012", "021", "102", "120", "210", "201"] := by
  decide +kernel
example : enumNames (DihedralGroup 4) = #["1", "r", "r²", "r³", "s", "sr", "sr²", "sr³"] := by
  decide +kernel
example : enumNames (QuaternionGroup 2) = #["1", "a", "a²", "a³", "x", "xa", "xa²", "xa³"] := by
  decide +kernel
example : enumNames (ZMod 8)ˣ = #["1", "3", "5", "7"] := by decide +kernel
example : enumNames (Multiplicative (ZMod 3)) = #["0", "1", "2"] := by decide +kernel
example : picName (.r (-12) : DihedralGroup 0) = "r⁻¹²" := by decide +kernel

/-- The braces of a finite set are written as LaTeX draws them. -/
example : enumNames (Finset (Fin 3)) =
    #["∅", "\\{0\\}", "\\{1\\}", "\\{0,1\\}", "\\{2\\}", "\\{0,2\\}", "\\{1,2\\}",
      "\\{0,1,2\\}"] := by
  decide +kernel

example : enumNames {s : Finset (Fin 3) // s.card = 2} =
    #["\\{0,1\\}", "\\{0,2\\}", "\\{1,2\\}"] := by decide +kernel

/-- Without comparing the sets with each other, the order is the same. -/
example : (@enumNames _ (subsetEnum fun s : Finset (Fin 3) => s.card = 2) _) =
    enumNames {s : Finset (Fin 3) // s.card = 2} := by decide +kernel

example : enumNames {d // d ∈ Nat.divisors 12} = #["1", "2", "3", "4", "6", "12"] := by
  decide +kernel

/-- A plain text keeps every sign. -/
example : escapeTeX "a_b {50%} \\ $x$" =
    "a\\_b \\{50\\%\\} \\textbackslash{} \\$x\\$" := by decide +kernel
example : escapeTeX "#&^~" = "\\#\\&$\\hat{\\ }$$\\sim$" := by decide +kernel

/-! ### Use with the kinds of `PILean.Diagram` -/

/-- The subsets of `Fin 3` ordered by inclusion. -/
def subsetsOf3 : FinPoset := .ofOrder (nth (Finset (Fin 3))) (enumNames (Finset (Fin 3)))

/-- An edge joins `a` to `b` exactly when set `b` has one element more than set `a`. -/
example (a b : Fin 8) : ((a : ℕ), (b : ℕ)) ∈ subsetsOf3.coverPairs ↔
    nth (Finset (Fin 3)) a ⋖ nth (Finset (Fin 3)) b :=
  FinPoset.ofOrder_mem_coverPairs _ _ a b

/-- Element `a` has the name of the set it stands for. -/
example (a : Fin 8) : subsetsOf3.toFinGraph.label a = picName (nth (Finset (Fin 3)) a) :=
  getD_enumNames (Finset (Fin 3)) a _

/-- The multiplication of the symmetric group of three letters. -/
def symmetricGroup3 : FinMagma :=
  .ofMul (nth (Equiv.Perm (Fin 3))) (enumNames (Equiv.Perm (Fin 3)))

example : symmetricGroup3.isGroup = true := FinMagma.ofMul_isGroup _ _

/-- The marks of the even numbers of `Fin 5`. -/
example : enumMarks (Fin 5) (fun i => i.val % 2 = 0) = #[true, false, true, false, true] := by
  decide +kernel

end PILeanMathlib.Examples
