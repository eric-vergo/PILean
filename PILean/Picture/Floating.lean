/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Marks

/-!
# Lengths and points along curves, in floating point

The length of a path with a curve, and the point at a fraction of it, are not numbers of the
field of a picture (`PILean.Picture.Length` gives the cases that are). The renderer measures them
in floating point, with additions, multiplications, divisions and square roots only, so that the
bits are the same on every machine.

This module declares the two functions. They are `opaque`: no proof can unfold them, and no
theorem speaks about their values. The modules that draw a picture give their implementations.

## Main definitions

* `Picture.pathLength`: the length on the page of each subpath of an element.
* `Picture.pointAt`: the point of the page at a fraction of the length of a subpath.
-/

namespace PILean

/-- The length on the page, in points, of each subpath of the path of the element `id`, as the
renderer measures it by the measure `m`; `none` when the element is not a path. -/
opaque Picture.pathLength {K : Type} [Picture.Scalar K] (pic : Picture K) (m : Picture.Measure)
    (id : String) : Option (Array Float)

/-- The point of the page, in points, at the fraction `t` of the length of subpath number
`subpath` of the path of the element `id`, as the renderer measures it by the measure `m`. -/
opaque Picture.pointAt {K : Type} [Picture.Scalar K] (pic : Picture K) (m : Picture.Measure)
    (id : String) (subpath : Nat) (t : Rat) : Option (Float × Float)

end PILean
