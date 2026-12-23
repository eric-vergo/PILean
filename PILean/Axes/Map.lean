/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Build
import PILean.Picture.Resolve

/-!
# Drawing in the coordinates of data

An `AxisMap` is the map from the coordinates of data to the coordinates of a picture:
`(x, y)` goes to `(sx x + tx, sy y + ty)`. `AxisMap.elems` applies it to ordinary elements: the
marks of the elements that it gives have the exact locations that the marks of the elements have
in a scope with the transformation `AxisMap.xform` (`AxisMap.locs_elems`, in
`PILean.Axes.Proofs`). The scope is not made. So a scale far from 1, which data commonly need, is
not a scale of a scope, which the rules about what can hide a mark limit (`Hide.collapse`), and a
named element of the plot is a name inside and outside the data.

## What the map does to an element

* A point is mapped, and a vector is mapped by the linear part. A name keeps its place.
* `between`, `corner`, `foot` and `lineMeet` are of the mapped points. A foot is a foot on the
  page, and a right angle at it is checked as such.
* A circle about a point through a point is an ellipse when the two scales differ.
* A transformation `s` of a scope in the elements becomes `m ∘ s ∘ m⁻¹`, as steps.
* The rays of an angle mark change places when one axis is reversed: the angle is the same one.
* A label, a line width, a tip and an offset in points do not change.
* An element without an exact image is `misused`, with the text `AxisMap.inexactText`: a bend, an
  arc, and a circle that a name places, in unequal scales; a curve by directions (`Seg.outIn`) in
  unequal scales and on a reversed axis; a direction that the field does not hold in unequal
  scales. Nothing is approximated.
* A map with a scale of zero has no picture of the data: every element is `misused`, with the text
  `AxisMap.flatText`.

## Main definitions

* `AxisMap`, `AxisMap.apply`, `AxisMap.lin`, `AxisMap.toAff`, `AxisMap.xform`.
* `AxisMap.coord?`, `AxisMap.path?`, `AxisMap.step?`: the image of a coordinate, of a path and of a
  step of a transformation, or `none` when it has no exact image.
* `AxisMap.elems`: the image of elements.
-/

namespace PILean.Picture

open Vec

/-- The map from the coordinates of data to those of the picture: `(x, y)` goes to
`(sx x + tx, sy y + ty)`. -/
structure AxisMap (K : Type) where
  /-- The length in the picture of a unit of the abscissas. -/
  sx : K
  /-- The length in the picture of a unit of the ordinates. -/
  sy : K
  /-- The abscissa in the picture of the abscissa zero. -/
  tx : K
  /-- The ordinate in the picture of the ordinate zero. -/
  ty : K
  deriving DecidableEq, Repr

namespace AxisMap

variable {K : Type} [Scalar K]

/-! ### The map of the plane -/

/-- The image of a point. -/
def apply (m : AxisMap K) (p : K × K) : K × K := (m.sx * p.1 + m.tx, m.sy * p.2 + m.ty)

/-- The image of a vector: the linear part alone. -/
def lin (m : AxisMap K) (v : K × K) : K × K := (m.sx * v.1, m.sy * v.2)

/-- The map as an affine map of the picture core. -/
def toAff (m : AxisMap K) : Aff K := ⟨m.sx, zero, zero, m.sy, m.tx, m.ty⟩

omit [Scalar K] in
/-- The map as the transformation of a scope: a scaling, then a translation. -/
def xform (m : AxisMap K) : Xform K := ⟨[.scale m.sx m.sy, .shift (m.tx, m.ty)]⟩

/-- True if a scale is zero: the data are not seen. -/
def flat (m : AxisMap K) : Bool := Scalar.isZero m.sx || Scalar.isZero m.sy

/-- True if the two scales are equal. -/
def equal (m : AxisMap K) : Bool := keq m.sx m.sy

/-- True if the two scales are opposite: one axis is reversed. -/
def opposite (m : AxisMap K) : Bool := keq m.sx (-m.sy)

/-- True if the scales have one size: the map carries circles to circles. -/
def conformal (m : AxisMap K) : Bool := m.equal || m.opposite

/-- True if the map turns the plane over: exactly one of the two scales is negative. -/
def mirrors (m : AxisMap K) : Bool := Scalar.pos (-(m.sx * m.sy))

/-- True if the map keeps directions. -/
def homothetic (m : AxisMap K) : Bool := m.equal && Scalar.pos m.sx

/-! ### Coordinates and paths -/

/-- The image of a coordinate; `none` when it has no exact image (a direction that the field does
not hold, in unequal scales). -/
def coord? (m : AxisMap K) : Coord K → Option (Coord K)
  | .pt p => some (.pt (m.apply p))
  | .anchor n a => some (.anchor n a)
  | .border n c => (m.coord? c).map (.border n)
  | .shift c v => (m.coord? c).map (.shift · (m.lin v))
  | .nudge c d => (m.coord? c).map (.nudge · d)
  | .between a b t => (m.coord? a).bind fun a => (m.coord? b).map fun b => .between a b t
  | .corner a b => (m.coord? a).bind fun a => (m.coord? b).map fun b => .corner a b
  | .polar c r t =>
    if m.equal then (m.coord? c).map (.polar · (m.sx * r) t)
    else if m.opposite then (m.coord? c).map (.polar · (m.sx * r) (-t))
    else (Scalar.unit? (K := K) t).bind fun u =>
      (m.coord? c).map (.shift · (m.lin (vsmul r u)))
  | .foot p a b =>
    (m.coord? p).bind fun p => (m.coord? a).bind fun a => (m.coord? b).map fun b => .foot p a b
  | .lineMeet a b c d =>
    (m.coord? a).bind fun a => (m.coord? b).bind fun b => (m.coord? c).bind fun c =>
      (m.coord? d).map fun d => .lineMeet a b c d
  | .meet p q k => some (.meet p q k)
  | .along p t => some (.along p t)

/-- The ellipse that is the image of the circle about the point `o` through the point `c`. -/
def Impl.oval (m : AxisMap K) (o c : K × K) : Seg (Coord K) :=
  .ellipse (.pt (m.apply o)) (.pt (m.apply c)) (.pt (m.apply (vadd o (vperp (vsub c o)))))

/-- The image of a segment; `none` when it has no exact image. `round` is true when the scopes
inside the data around the segment carry circles to circles: in other scopes a circle about a point
is an ellipse of the core, and in opposite scales the second radius of the core's ellipse is the
other one, so the ellipse is written out. -/
def seg? (m : AxisMap K) (round : Bool) (s : Seg (Coord K)) : Option (Seg (Coord K)) :=
  match s with
  | .bend c t =>
    if m.conformal then (m.coord? c).map (.bend · (if m.equal then t else -t)) else none
  | .arc o c ccw =>
    if m.conformal then
      (m.coord? o).bind fun o => (m.coord? c).map (.arc o · (if m.equal then ccw else !ccw))
    else none
  | .arcBy o sweep =>
    if m.conformal then (m.coord? o).map (.arcBy · (if m.equal then sweep else -sweep)) else none
  | .outIn .. => if m.homothetic then s.traverse m.coord? else none
  | .circle o c ccw =>
    match o, c with
    | .pt o, .pt c =>
      if m.equal || (m.opposite && round) then
        some (.circle (.pt (m.apply o)) (.pt (m.apply c)) (if m.equal then ccw else !ccw))
      else some (Impl.oval m o c)
    | o, c =>
      if m.conformal then
        (m.coord? o).bind fun o =>
          (m.coord? c).map (.circle o · (if m.equal then ccw else !ccw))
      else none
  | s => s.traverse m.coord?

/-- The image of a path in the scopes that `round` describes (`AxisMap.seg?`). -/
def Impl.pathIn? (m : AxisMap K) (round : Bool) : Path (Coord K) → Option (Path (Coord K))
  | .segs ss r => (Impl.traverseList (m.seg? round) ss).map (.segs · r)
  | .ofName n => some (.ofName n)
  | .op o p q => (pathIn? m round p).bind fun p => (pathIn? m round q).map (.op o p ·)

/-- The image of a path in the coordinates of the data; `none` when it has no exact image. -/
def path? (m : AxisMap K) (p : Path (Coord K)) : Option (Path (Coord K)) := Impl.pathIn? m true p

/-- The image of a mark of geometry. When one axis is reversed, the rays of an angle change places
(`Annot.mirrored`), so the mark shows the same angle. -/
def annot? (m : AxisMap K) : Annot (Coord K) → Option (Annot (Coord K))
  | .rightAngle a v b =>
    (m.coord? a).bind fun a => (m.coord? v).bind fun v => (m.coord? b).map (.rightAngle a v ·)
  | .angle a v b n =>
    (m.coord? a).bind fun a => (m.coord? v).bind fun v => (m.coord? b).map fun b =>
      if m.mirrors then .angle b v a n else .angle a v b n
  | .corner p q => (m.coord? p).bind fun p => (m.coord? q).map (.corner p ·)

/-! ### Transformations -/

/-- The map `m ∘ n ∘ m⁻¹` for an affine map `n`, as steps. -/
def Impl.conjugate (m : AxisMap K) (n : Aff K) : List (Xform.Step K) :=
  [.shift (vneg (m.tx, m.ty)), .matrix n.a (n.b * m.sy / m.sx) (n.c * m.sx / m.sy) n.d,
    .shift (vadd (m.lin (n.e, n.f)) (m.tx, m.ty))]

/-- The step `s` in the coordinates of the picture, `m ∘ s ∘ m⁻¹`, as steps; `none` when it has no
exact image. A translation, a scaling, and in scales of one size a rotation and a reflection stay
steps of their kind. A scope placed at a coordinate is placed at the image of the coordinate, less
the image of the origin. -/
def step? (m : AxisMap K) (s : Xform.Step K) : Option (List (Xform.Step K)) :=
  match s with
  | .shift v => some [.shift (m.lin v)]
  | .scale a b => some [.shift (vneg (m.tx, m.ty)), .scale a b, .shift (m.tx, m.ty)]
  | .matrix a b c d => some (Impl.conjugate m ⟨a, b, c, d, zero, zero⟩)
  | .rotate t o =>
    if m.equal then some [.rotate t (m.apply o)]
    else if m.opposite then some [.rotate (-t) (m.apply o)]
    else (Aff.ofStep? s).map (Impl.conjugate m)
  | .reflect a b =>
    if m.conformal then some [.reflect (m.apply a) (m.apply b)]
    else (Aff.ofStep? s).map (Impl.conjugate m)
  | .origin c => (m.coord? c).map fun c => [.origin (.shift c (vneg (m.tx, m.ty)))]

/-- True if the transformation carries circles to circles, or if the field does not hold it. -/
def Impl.round (x : Xform K) : Bool :=
  match (stepsAff x.steps none none).1 with
  | .ok (some a) => a.conformal
  | _ => true

/-! ### Elements -/

/-- The text in the problem `misused` of an element that has no exact image under the map. -/
def inexactText : String :=
  Leaf.fault "it has no exact image in the coordinates of the data (a bend or an arc needs equal \
    scales on the two axes)"

/-- The text in the problem `misused` of an element on an axis whose two ends are one number. -/
def flatText : String := Leaf.fault "it is on an axis whose two ends are one number"

/-- The image of a leaf in the scopes that `round` describes (`AxisMap.seg?`); the leaf, marked
`misused`, when it has no exact image. -/
def Impl.leaf (m : AxisMap K) (round : Bool) (l : Leaf K) : Leaf K :=
  let image : Option (Leaf K) := match l with
    | .path n p st ls => (Impl.pathIn? m round p).map (.path n · st ls)
    | .node n c t a st ls ps => (m.coord? c).map (.node n · t a st ls ps)
    | .coord n c => (m.coord? c).map (.coord n)
    | .annot n a st => (m.annot? a).map (.annot n · st)
    | .raster n lo hi im =>
      (m.coord? lo).bind fun lo => (m.coord? hi).map (.raster n lo · im)
    | l => some l
  image.getD (.misused inexactText l)

/-- The options of the image of a scope: its transformation and its clip mapped. A scope without an
exact image is marked `misused`, and has no transformation and no clip. -/
def Impl.scope (m : AxisMap K) (round : Bool) (s : Scope K) : Scope K :=
  match Impl.traverseList m.step? s.xform.steps, s.clip.map (Impl.pathIn? m round) with
  | some ss, none => { s with xform := ⟨ss.flatten⟩ }
  | some ss, some (some p) => { s with xform := ⟨ss.flatten⟩, clip := some p }
  | _, _ => { s with xform := {}, clip := none, misused := s.misused ++ [inexactText] }

mutual

/-- The image of an element in the scopes that `round` describes (`AxisMap.seg?`). -/
def Impl.elem (m : AxisMap K) (round : Bool) : Elem K → Elem K
  | .leaf l => .leaf (Impl.leaf m round l)
  | .scope s body =>
    .scope (Impl.scope m (round && Impl.round s.xform) s)
      (Impl.elemList m (round && Impl.round s.xform) body)

/-- The images of the elements of a list. -/
def Impl.elemList (m : AxisMap K) (round : Bool) : List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Impl.elem m round e :: Impl.elemList m round es

end

/-- The elements in the coordinates of the picture: their marks have the exact locations that the
marks of the scope `scope es |>.xform m.xform` have, and the scope is not made. -/
def elems (m : AxisMap K) (es : List (Elem K)) : List (Elem K) :=
  if m.flat then es.map fun
    | .leaf l => .leaf (.misused flatText l)
    | .scope s body => .scope { s with misused := s.misused ++ [flatText] } body
  else Impl.elemList m true es

end AxisMap

end PILean.Picture
