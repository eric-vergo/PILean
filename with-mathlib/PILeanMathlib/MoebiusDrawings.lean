/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Hyperbolic.UHP

/-!
# Drawings of images under Möbius maps

The calls of this module draw the image of a segment, a circle, a perpendicular bisector or a
polygon of the upper half-plane under the map `z ↦ (a z + b) / (c z + d)` of a matrix `m` over the
field of the picture. The determinant of the matrix must be positive.

```
def m : Mob Rat := ⟨2, 1, 1, 1⟩

def images : Picture Rat where
  elems := [
    UHP.circle (0, 1) (0, 2), m.circle (0, 1) (0, 2),
    UHP.segment (0, 1) (1, 2), (m.zpow (-2)).segment (0, 1) (1, 2)]
```

A determinant that is not positive, or a point that is not above the axis, is a problem of the
picture. This module imports nothing from Mathlib, so that a program that writes a figure does not
need it. `PILeanMathlib.MoebiusMap` proves what the calls draw, and it has the calls for an element
of Mathlib's `SL(2, ℤ)`.

## Main definitions

* `Mob.inv`, `Mob.pow`, `Mob.zpow`: the inverse and the powers of a matrix.
* `Mob.segment`, `Mob.circle`, `Mob.bisector`, `Mob.polygon`: the elements of a picture.
-/

namespace PILean.Hyperbolic.Mob

open PILean.Picture Vec

variable {K : Type} [Scalar K]

/-! ### Powers -/

/-- The inverse matrix. -/
def inv (m : Mob K) : Mob K := ⟨m.d / m.det, -m.b / m.det, -m.c / m.det, m.a / m.det⟩

/-- The power of a matrix with a natural exponent. -/
def pow (m : Mob K) : Nat → Mob K
  | 0 => ⟨one, zero, zero, one⟩
  | n + 1 => (m.pow n).mul m

/-- The power of a matrix with an integer exponent. -/
def zpow (m : Mob K) : Int → Mob K
  | .ofNat n => m.pow n
  | .negSucc n => (m.pow (n + 1)).inv

/-! ### Elements of a picture -/

/-- The element `e`, or a problem of the picture when the determinant of `m` is not positive or a
point of `ps` is not above the axis. -/
def checked (m : Mob K) (ps : List (K × K)) (e : Elem K) : Elem K :=
  let nothing : Picture.Path (Coord K) := .segment (.pt origin) (.pt origin)
  if !Scalar.pos m.det then Picture.Impl.checked false
    "an image under a Möbius map (the determinant is not positive)" nothing
  else if !UHP.Impl.above ps then Picture.Impl.checked false UHP.Impl.notAbove nothing
  else e

/-- The image under `m` of the segment from `p` to `q` (`UHP.segment`). -/
def segment (m : Mob K) (p q : K × K) : Elem K :=
  m.checked [p, q] (UHP.segment (m.act p) (m.act q))

/-- The image under `m` of the circle about `o` through `p` (`UHP.circle`). -/
def circle (m : Mob K) (o p : K × K) : Elem K :=
  m.checked [o, p] (UHP.circle (m.act o) (m.act p))

/-- The image under `m` of the perpendicular bisector of `p` and `q` (`UHP.geodesic`). An image that
is a vertical line goes up to the height `top`. -/
def bisector (m : Mob K) (p q : K × K) (top : K := Scalar.ofRat 3) : Elem K :=
  m.checked [p, q] (UHP.geodesic (.bisector (m.act p) (m.act q)) top)

/-- The image under `m` of the polygon with the vertices `vs` (`UHP.polygon`). -/
def polygon (m : Mob K) (vs : List (K × K)) : Elem K :=
  m.checked vs (UHP.polygon (vs.map m.act))

end PILean.Hyperbolic.Mob
