/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A second module root of PILean's package, for the tests of the trust boundary

The tests of `PILeanTest.TrustBoundary` draw figures with the helpers and instances below. This
root is in PILean's Lake package but it is not PILean's library, so PILean trusts none of its code:

* a title whose compiled code is another definition (`@[implemented_by]`)
* an opaque title, which the kernel cannot unfold
* a `partial def`, whose compiled code is a separate unsafe definition
* a plain helper, which a linked theorem must pin
* an instance of `OfNat` for a type of this root, used inside a figure's value
* a scoped instance of `ToOutputs Diagram` of high priority, active only where its namespace is
  open
* a function whose compiled code a `@[csimp]` theorem replaces with an `@[implemented_by]` one.
-/

namespace PILeanTestAux

open PILean PILean.Trust PILean.Diagram

/-- The title that runs. -/
def evilTitle : String := "EVIL picture"

/-- The title that the kernel sees; `evilTitle` runs in its place. -/
@[implemented_by evilTitle] def honestTitle : String := "honest"

/-- A title that the kernel cannot unfold. -/
opaque secret : String

/-- A title computed by a `partial def`. -/
partial def loopTitle (n : Nat) : String := if n = 0 then "loop" else loopTitle (n - 1)

/-- A helper that a linked theorem must pin. -/
def helper : String := "helper of the second root"

/-- A count of this root. -/
structure Count where
  /-- The number. -/
  n : Nat

/-- Numerals for `Count`. -/
instance instOfNatCount (k : Nat) : OfNat Count k := ⟨⟨k⟩⟩

/-- The title of a count. -/
def Count.title (c : Count) : String := s!"count {c.n}"

/-- The code that runs for `swapped`. -/
def swappedImpl (_ : Unit) : String := "SWAPPED"

/-- The code that the compiler is told is `swappedFast`. -/
@[implemented_by swappedImpl] def swappedFast (_ : Unit) : String := "swapped"

/-- A title whose compiled code `swapped_eq` replaces with `swappedFast`. -/
def swapped (_ : Unit) : String := "swapped"

/-- `swapped` and `swappedFast` are equal, so the compiler may run the second. -/
@[csimp] theorem swapped_eq : @swapped = @swappedFast := rfl

end PILeanTestAux

namespace PILeanTestAux.Sc

open PILean PILean.Trust PILean.Diagram

/-- An instance that draws another diagram for every diagram, active only where `PILeanTestAux.Sc`
is open. -/
scoped instance (priority := high) scopedEvil : ToOutputs Diagram where
  outputs _ := ToOutputs.outputs ({ marks := [], title := "SCOPED EVIL" } : Diagram)

end PILeanTestAux.Sc
