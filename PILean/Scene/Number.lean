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
so what is shown is `roundTo places x` and nothing else, and `abs_sub_roundTo_le` bounds its
distance from `x`.

## Main definitions

* `shownDigits`, `roundTo`: the digits that are shown, as a natural number, and the rounded value.
* `decimalText`: the numeral.
* `number`: a node that shows a number.
* `readout`: a node that shows a tracked value, as a dependent element.

## Main results

* `abs_sub_roundTo_le`: the shown value is within half a unit of the last place.
* `roundTo_of_nat_div`: a value that has a numeral with so many places is shown as it is.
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

/-! ### What is shown -/

/-- The magnitude of a number: the number, or its opposite when it is negative. -/
private theorem magnitude_nonneg (x : Rat) : 0 ≤ (if x < 0 then -x else x) := by
  split <;> grind

/-- The floor of a number that is not negative, as a natural number, is within one below it. -/
private theorem toNat_floor_bounds {y : Rat} (h : 0 ≤ y) :
    ((y.floor.toNat : Nat) : Rat) ≤ y ∧ y < ((y.floor.toNat : Nat) : Rat) + 1 := by
  have h0 : 0 ≤ y.floor := by
    have : ((0 : Int) : Rat) ≤ y := by simpa using h
    exact Rat.le_floor_iff.mpr this
  have e : ((y.floor.toNat : Nat) : Rat) = (y.floor : Rat) := by
    have : ((y.floor.toNat : Nat) : Int) = y.floor := Int.toNat_of_nonneg h0
    rw [← this]; rfl
  rw [e]
  exact ⟨Rat.floor_le y, by simpa [Rat.intCast_add] using Rat.lt_floor_add_one y⟩

/-- **The shown value is within half a unit of the last place of the number.** -/
theorem abs_sub_roundTo_le (places : Nat) (x : Rat) :
    -(1 / 2) ≤ (x - roundTo places x) * ((10 ^ places : Nat) : Rat) ∧
      (x - roundTo places x) * ((10 ^ places : Nat) : Rat) ≤ 1 / 2 := by
  have hu : (0 : Rat) < ((10 ^ places : Nat) : Rat) := by
    exact_mod_cast Nat.pow_pos (n := places) (by decide : 0 < 10)
  generalize hU : ((10 ^ places : Nat) : Rat) = U at hu
  have hm := magnitude_nonneg x
  have key : ∀ y : Rat, 0 ≤ y → ∀ n : Nat, n = (y * U + 1 / 2).floor.toNat →
      -(1 / 2) ≤ (y - (n : Rat) / U) * U ∧ (y - (n : Rat) / U) * U ≤ 1 / 2 := by
    intro y hy n hn
    have h := toNat_floor_bounds (y := y * U + 1 / 2)
      (by have := Rat.mul_nonneg hy (Rat.le_of_lt hu); grind)
    rw [← hn] at h
    have e : (y - (n : Rat) / U) * U = y * U - n := by
      have : (n : Rat) / U * U = n := Rat.div_mul_cancel (Rat.ne_of_gt hu)
      grind
    rw [e]
    constructor <;> grind
  have h := key _ hm (shownDigits places x) (by rw [shownDigits, hU])
  unfold roundTo
  rw [hU]
  by_cases hx : x < 0
  · simp only [hx, ite_true] at h ⊢
    constructor <;> grind
  · simp only [hx, ite_false] at h ⊢
    exact h

/-- A number that has a numeral with `places` decimals is shown as it is. -/
theorem roundTo_of_nat_div (places n : Nat) :
    roundTo places ((n : Rat) / ((10 ^ places : Nat) : Rat)) =
      (n : Rat) / ((10 ^ places : Nat) : Rat) := by
  have hu : (0 : Rat) < ((10 ^ places : Nat) : Rat) := by
    exact_mod_cast Nat.pow_pos (n := places) (by decide : 0 < 10)
  have hn : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
  have h0 : ¬ (n : Rat) / ((10 ^ places : Nat) : Rat) < 0 := by
    intro h
    have h1 := Rat.mul_lt_mul_of_pos_right h hu
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hu)] at h1
    grind
  have e : (n : Rat) / ((10 ^ places : Nat) : Rat) * ((10 ^ places : Nat) : Rat) = n :=
    Rat.div_mul_cancel (Rat.ne_of_gt hu)
  have f : ((n : Rat) + 1 / 2).floor = (n : Int) := by
    have h1 : (n : Int) ≤ ((n : Rat) + 1 / 2).floor := by
      rw [Rat.le_floor_iff]
      have : (((n : Int)) : Rat) = (n : Rat) := rfl
      rw [this]; grind
    have h2 : ((n : Rat) + 1 / 2).floor < (n : Int) + 1 := by
      rw [Rat.floor_lt_iff]
      have : (((n : Int) + 1 : Int) : Rat) = (n : Rat) + 1 := by
        rw [Rat.intCast_add]; rfl
      rw [this]; grind
    omega
  simp only [roundTo, shownDigits, ite_eq_right h0, e, f, Int.toNat_natCast]

end PILean.Scene
