/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Geometry.Euclidean.Incenter.Basic
import Mathlib.Geometry.Euclidean.MongePoint
import Mathlib.Geometry.Euclidean.NinePointCircle
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import PILean.Euclid.Draw
import PILeanMathlib.ExactField

/-!
# Triangles of Mathlib, drawn with their centers and circles

A triangle of Mathlib with exact coordinates, `T : Affine.Triangle K (K × K)`, draws itself:

```
def heron : Affine.Triangle ℚ (ℚ × ℚ) := .ofPoints (0, 0) (14, 0) (5, 12)

def picture : Picture ℚ where
  elems := [heron.draw, heron.toTri.incircle.draw, heron.toTri.circumcircle.draw]
```

`K` is `ℚ`, or `QSqrt d` with `open scoped PILean.Picture.ExactField`. `T.toTri` is the triangle of
the picture, a `Tri K` with three exact points, and its centers and circles are exact in `K`.
The picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole library.

The incenter and the excenters need the ratios of the lengths of the sides. The field does not hold
them for every triangle. Then the center is `none`, and a picture that draws the circle has a
problem.

## Main definitions

* `Affine.Triangle.ofPoints`, `toTri`, `draw`: a triangle of Mathlib from three points, as one of a
  picture, and drawn.
* `Geo.Tri.circumcenter`, `centroid`, `orthocenter`, `ninePointCenter`, `incenter?`, `excenter?`,
  `altitudeFoot`; `circumcircle`, `incircle`, `excircle`, `ninePointCircle`.
-/

namespace PILean.Picture

open Geo

variable {K : Type} [Scalar K]

/-! ### Triangles -/

namespace Geo

/-- The triangle with the vertices numbered from the vertex `i` on, in the same order around. -/
def Tri.from (t : Tri K) : Fin 3 → Tri K
  | 0 => t
  | 1 => ⟨t.b, t.c, t.a⟩
  | 2 => ⟨t.c, t.a, t.b⟩

/-! ### Centers in every field -/

/-- The center of the circle through the three vertices. -/
def Tri.circumcenter (t : Tri K) : K × K := Geo.circumcenter t.a t.b t.c

/-- The point where the medians meet. -/
def Tri.centroid (t : Tri K) : K × K := Geo.centroid t.a t.b t.c

/-- The point where the altitudes meet. -/
def Tri.orthocenter (t : Tri K) : K × K := Geo.orthocenter t.a t.b t.c

/-- The center of the nine-point circle. -/
def Tri.ninePointCenter (t : Tri K) : K × K := Geo.ninePointCenter t.a t.b t.c

/-- The foot of the altitude from the vertex `i`. -/
def Tri.altitudeFoot (t : Tri K) (i : Fin 3) : K × K :=
  foot (t.from i).a (t.from i).b (t.from i).c

/-! ### Centers from the lengths of the sides -/

/-- The center of the circle inside the triangle that touches its three sides, when the field holds
the ratios of the lengths of the sides. -/
def Tri.incenter? (t : Tri K) : Option (K × K) := Geo.incenter? t.a t.b t.c

/-- The center of the circle that touches the side opposite to the vertex `i` from the outside, when
the field holds the ratios of the lengths of the sides. -/
def Tri.excenter? (t : Tri K) (i : Fin 3) : Option (K × K) :=
  Geo.excenter? (t.from i).a (t.from i).b (t.from i).c

/-- The incenter of a triangle whose field holds it. -/
def Tri.incenter (t : Tri K) (h : t.incenter?.isSome = true := by geo_exists) : K × K :=
  t.incenter?.get h

/-- The excenter opposite to the vertex `i` of a triangle whose field holds it. -/
def Tri.excenter (t : Tri K) (i : Fin 3) (h : (t.excenter? i).isSome = true := by geo_exists) :
    K × K := (t.excenter? i).get h

/-! ### Circles -/

/-- The circle through the three vertices. -/
def Tri.circumcircle (t : Tri K) : Circ K := Geo.circumcircle t.a t.b t.c

/-- The circle inside the triangle that touches its three sides. -/
def Tri.incircle (t : Tri K) : Circ K := Geo.incircle t.a t.b t.c

/-- The circle that touches the side opposite to the vertex `i` from the outside, and the lines of
the two other sides. -/
def Tri.excircle (t : Tri K) (i : Fin 3) : Circ K :=
  Geo.excircle (t.from i).a (t.from i).b (t.from i).c

/-- The nine-point circle: it goes through the middles of the sides and the feet of the
altitudes. -/
def Tri.ninePointCircle (t : Tri K) : Circ K := Geo.ninePointCircle t.a t.b t.c

end Geo

/-! ### Triangles of Mathlib with exact coordinates -/

section Triangle

variable {F : Type} [Field F]

/-- Three points of `F × F` are affinely independent when their cross product is not zero. -/
theorem affineIndependent_iff_cross_ne_zero {a b c : F × F} : AffineIndependent F ![a, b, c] ↔
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub F _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  have e : (fun i : {x : Fin 3 // x ≠ 0} => (![a, b, c] i -ᵥ ![a, b, c] 0 : F × F)) ∘
      (finSuccAboveEquiv (0 : Fin 3)) = ![b - a, c - a] := by
    funext i
    fin_cases i <;> simp [finSuccAboveEquiv]
  rw [e, LinearIndependent.pair_iff]
  set u := b - a
  set v := c - a
  change _ ↔ u.1 * v.2 - u.2 * v.1 ≠ 0
  constructor
  · intro ind h0
    have h1 := ind v.2 (-u.2) (Prod.ext (by simp; linear_combination h0) (by simp; ring))
    have h2 := ind v.1 (-u.1) (Prod.ext (by simp; ring) (by simp; linear_combination -h0))
    exact one_ne_zero (ind 1 0 (Prod.ext (by simp; linear_combination -h2.2)
      (by simp; linear_combination -h1.2))).1
  · intro h s t e
    have e0 : s * u.1 + t * v.1 = 0 := congrArg Prod.fst e
    have e1 : s * u.2 + t * v.2 = 0 := congrArg Prod.snd e
    constructor
    · refine (mul_eq_zero.1 (?_ : s * _ = 0)).resolve_right h
      linear_combination v.2 * e0 - v.1 * e1
    · refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_right h
      linear_combination u.1 * e1 - u.2 * e0

/-- The triangle of Mathlib with three given vertices whose cross product is not zero. For
points that are written out, the last argument is found. -/
def _root_.Affine.Triangle.ofPoints (a b c : F × F)
    (h : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by decide +kernel) :
    Affine.Triangle F (F × F) :=
  ⟨![a, b, c], affineIndependent_iff_cross_ne_zero.2 h⟩

-- `F` has the operations of Mathlib and those of the picture
set_option linter.overlappingInstances false

/-- The triangle of a picture with the vertices of a triangle of Mathlib. -/
def _root_.Affine.Triangle.toTri (T : Affine.Triangle F (F × F)) : Tri F :=
  ⟨T.points 0, T.points 1, T.points 2⟩

/-- A triangle of Mathlib, drawn: its three sides as a closed path. -/
def _root_.Affine.Triangle.draw [Scalar F] (T : Affine.Triangle F (F × F)) : Elem F := T.toTri.draw

end Triangle

end PILean.Picture
