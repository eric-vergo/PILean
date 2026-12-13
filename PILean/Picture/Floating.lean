/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Render

/-!
# Lengths and points along curves, in floating point

The length of a path with a curve, and the point at a fraction of it, are not numbers of the
field of a picture (`PILean.Picture.Length` gives the cases that are). The renderer measures them
in floating point, with additions, multiplications, divisions and square roots only, so that the
bits are the same on every machine.

The two functions are `opaque`: no proof can unfold them, and no theorem speaks about their
values. Compiled code runs their implementations, which read the drawing of the picture
(`Picture.drawWith`) in the light theme. A path is measured as it is placed: before the cuts for
its tips, before `shorten` and `trim`, and without its decoration.

An animation that draws a path progressively uses the style field `trim`, which the renderer
applies by these lengths.

## Main definitions

* `Picture.pathLength`: the length on the page of each subpath of an element.
* `Picture.pointAt`: the point of the page at a fraction of the length of a subpath.
-/

namespace PILean

open Picture

/-- The implementation of `Picture.pathLength`. -/
def Picture.pathLengthImpl {K : Type} [Picture.Scalar K] [Picture.Approx K] (pic : Picture K)
    (m : Picture.Measure) (id : String) : Option (Array Float) :=
  ((pic.drawWith m).items.find? fun it => it.id == id && it.path).map fun it =>
    Curve.lengths it.outline

/-- The implementation of `Picture.pointAt`. -/
def Picture.pointAtImpl {K : Type} [Picture.Scalar K] [Picture.Approx K] (pic : Picture K)
    (m : Picture.Measure) (id : String) (subpath : Nat) (t : Rat) : Option (Float × Float) :=
  ((pic.drawWith m).items.find? fun it => it.id == id && it.path).bind fun it =>
    (Curve.subs it.outline)[subpath]?.map fun s =>
      let t := Exact.toFloat (if t < 0 then 0 else if t > 1 then 1 else t)
      let p := (s.pointAt (t * s.length)).1
      (p.x, p.y)

/-- The length on the page, in points, of each subpath of the path of the element `id`, as the
renderer measures it by the measure `m`; `none` when the element is not a path. -/
@[implemented_by Picture.pathLengthImpl]
opaque Picture.pathLength {K : Type} [Picture.Scalar K] [Picture.Approx K] (pic : Picture K)
    (m : Picture.Measure) (id : String) : Option (Array Float)

/-- The point of the page (in points, `y` up, a world point without an offset at the unit times
its coordinates) at the fraction `t` of the length of subpath number `subpath` of the path of the
element `id`, as the renderer measures it by the measure `m`. -/
@[implemented_by Picture.pointAtImpl]
opaque Picture.pointAt {K : Type} [Picture.Scalar K] [Picture.Approx K] (pic : Picture K)
    (m : Picture.Measure) (id : String) (subpath : Nat) (t : Rat) : Option (Float × Float)

end PILean
