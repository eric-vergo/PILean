/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A test of a `@[csimp]` theorem that swaps the code of a function of Lean's own library

`length_eq` makes the compiler run `lengthSwap`, whose code is `lengthImpl`, in place of
`String.length` in the code compiled after it. The library's code that a figure's code inlines can
contain `String.length`, so the check walks `lengthSwap` for every figure here, and refuses the
link: the code that would run is not the value that the kernel checked.
-/

namespace PILeanTest.TrustSwap

open Lean Meta Elab Command PILean PILean.Trust PILean.Diagram

/-- What runs in place of `String.length` after `length_eq`. -/
def lengthImpl (_ : String) : Nat := 99

/-- A function equal to `String.length` whose code is `lengthImpl`. -/
@[implemented_by lengthImpl] def lengthSwap (s : String) : Nat := s.length

/-- `String.length` swapped in compiled code for `lengthSwap`. -/
@[csimp] theorem length_eq : @String.length = @lengthSwap := rfl

/-- A figure whose title is the length of a string. -/
def swappedLength : Diagram := { marks := [], title := toString "abc".length }

/-- The equation of the figure. -/
theorem swappedLength_spec : swappedLength = { marks := [], title := toString "abc".length } :=
  rfl

/-- The check refuses the link. -/
def refused : MetaM Bool :=
  return (← linkClass ``swappedLength ``swappedLength_spec) matches .error _

/-- info: true -/
#guard_msgs in #eval refused

end PILeanTest.TrustSwap
