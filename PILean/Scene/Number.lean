/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Semantics

/-!
# Numbers that a picture shows

A displayed number is a dependent element: a node whose text is the decimal numeral of a tracked
value, or of any rational function of the tracked values, rounded to a stated number of places.
The rule is one: to the nearest, a half away from zero. The text is made from one natural number,
so what is shown is `roundTo places x`, which is at most half a unit of the last place away from
`x`.

## Main definitions

* `shownDigits`, `roundTo`: the digits that are shown, as a natural number, and the rounded value.
* `decimalText`: the numeral.
* `number`: a node that shows a number.
* `readout`: a node that shows a tracked value, as a dependent element.
-/

namespace PILean.Scene

open Picture

/-- The digits of `|x|` with `places` decimals, as one natural number: `|x| * 10 ^ places`,
rounded to the nearest, a half up. -/
def shownDigits (places : Nat) (x : Rat) : Nat :=
  ((if x < 0 then -x else x) * ((10 ^ places : Nat) : Rat) + 1 / 2).floor.toNat

/-- The number `x` rounded to `places` decimals, a half away from zero. -/
def roundTo (places : Nat) (x : Rat) : Rat :=
  let r : Rat := (shownDigits places x : Rat) / ((10 ^ places : Nat) : Rat)
  if x < 0 then -r else r

/-- The numeral of `x` with `places` decimals: that of `roundTo places x`. Zero has no sign. With
`plus`, a positive number has the sign `+`. -/
def decimalText (places : Nat) (x : Rat) (plus : Bool := false) : String :=
  let n := shownDigits places x
  let sign := if n = 0 then "" else if x < 0 then "-" else if plus then "+" else ""
  let unit := 10 ^ places
  let rest := toString (n % unit)
  sign ++ toString (n / unit) ++
    if places = 0 then ""
    else "." ++ String.ofList (List.replicate (places - rest.length) '0') ++ rest

variable {K : Type}

/-- A node named `name` whose left end is at `at_`, with the text `pre`, the numeral of `x` with
`places` decimals, and `post`. The left end stays where it is as the digits change. For a numeral
of a formula, `pre` and `post` hold the signs of the mathematics mode: `"$x = "` and `"$"`. Manim:
`DecimalNumber`. -/
def number (name : String) (at_ : Coord K) (x : Rat) (places : Nat := 2) (pre post : String := "") :
    Elem K :=
  .leaf (.node name at_ (pre ++ decimalText places x ++ post) .west {})

/-- A displayed value: `number` of the tracked value `x`, as an element of `Scene.derived`. Manim:
`Variable`, `DecimalNumber` with an updater. -/
def readout (name x : String) (at_ : Coord K) (places : Nat := 2) (pre post : String := "") :
    (String → Rat) → Elem K :=
  fun v => number name at_ (v x) places pre post

end PILean.Scene
