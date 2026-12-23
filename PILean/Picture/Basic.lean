/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Style

/-!
# The authored picture

A picture is a value of `Picture K`, where `K` is the type of its numbers (`Rat`, `QSqrt d`,
`Float`). It has no function inside, so two pictures are compared with `=` (`DecidableEq`), and a
theorem can state one.

World coordinates have `y` up. Lengths on the page are rationals in points, with `y` up too. An
angle is a `Turn`. A reference to an element is a string, its name (`PILean.Picture.Name`).

## Main definitions

* `Anchor`, `Side`: named points of a node's box, and sides.
* `Coord`: a coordinate, a world point or a point given by other elements. `at(x, y)` is the
  world point `(x, y)` where a coordinate is expected.
* `Seg`, `Path`, `BoolOp`: path segments and paths, generic in the type of their coordinates, with
  the Boolean operations `∪`, `∩`, `\` as constructors.
* `Xform`: a transformation of a scope, as steps.
* `Label`, `Annot`, `Pixels`, `Leaf`, `Scope`, `Elem`: the elements.
* `ShapeDef`, `PicDef`, `Picture`: the picture with its named styles, shapes and small pictures.
* `Lens`: a second view of a picture, a region drawn again in a box of the page.

## Main results

* `Seg.map_map`, `Path.map_map`, `Path.map_id`: `map` is a functor.
* `Xform.comp_assoc`: transformations compose in one way.

## Implementation notes

`Elem` is a nested inductive type (a scope holds a list of elements), for which Lean does not
derive `DecidableEq`; the instance is written out.
-/

namespace PILean.Picture

open Vec

/-! ### Anchors and sides -/

/-- A named point of a node's box. -/
inductive Anchor where
  /-- The center. -/
  | center
  /-- The middle of the top side. -/
  | north
  /-- The top right corner. -/
  | northEast
  /-- The middle of the right side. -/
  | east
  /-- The bottom right corner. -/
  | southEast
  /-- The middle of the bottom side. -/
  | south
  /-- The bottom left corner. -/
  | southWest
  /-- The middle of the left side. -/
  | west
  /-- The top left corner. -/
  | northWest
  /-- The point of the text's baseline under the center. -/
  | base
  /-- The left end of the baseline, on the border. -/
  | baseWest
  /-- The right end of the baseline, on the border. -/
  | baseEast
  /-- The point at half the height of a lowercase letter above the baseline, under the center. -/
  | mid
  /-- The left end of the line through `mid`, on the border. -/
  | midWest
  /-- The right end of the line through `mid`, on the border. -/
  | midEast
  /-- The left end of the baseline of the text itself. -/
  | text
  /-- The point of the border in the direction of a turn. -/
  | angle (t : Turn)
  /-- An anchor that the node's shape names (`ShapeDef.anchors`). -/
  | named (n : String)
  deriving DecidableEq, Repr, Inhabited

/-- A side of a point, a node or a path. -/
inductive Side where
  /-- Above. -/
  | above
  /-- Below. -/
  | below
  /-- To the left (of a path: on the left of its direction). -/
  | left
  /-- To the right. -/
  | right
  /-- Above and to the left. -/
  | aboveLeft
  /-- Above and to the right. -/
  | aboveRight
  /-- Below and to the left. -/
  | belowLeft
  /-- Below and to the right. -/
  | belowRight
  /-- On the point. -/
  | center
  /-- The side that the label placement chooses. -/
  | auto
  deriving DecidableEq, Repr, Inhabited

/-- The unit step of a side on the page (`y` up); zero for `center` and `auto`. -/
def Side.dir : Side → Rat × Rat
  | .above => (0, 1) | .below => (0, -1) | .left => (-1, 0) | .right => (1, 0)
  | .aboveLeft => (-1, 1) | .aboveRight => (1, 1) | .belowLeft => (-1, -1)
  | .belowRight => (1, -1) | .center | .auto => (0, 0)

/-- The anchor of a box on a side, and the anchor on the opposite side. -/
def Side.anchors : Side → Anchor × Anchor
  | .right => (.east, .west) | .left => (.west, .east) | .above => (.north, .south)
  | .below => (.south, .north) | .aboveRight => (.northEast, .southWest)
  | .aboveLeft => (.northWest, .southEast) | .belowRight => (.southEast, .northWest)
  | .belowLeft => (.southWest, .northEast) | .center | .auto => (.center, .center)

/-! ### Coordinates -/

/-- A coordinate of an authored picture: a world point, or a point given by other elements. A
name is the name of an element earlier in the picture. -/
inductive Coord (K : Type) where
  /-- The world point `p`, in the coordinates of the scope. -/
  | pt (p : K × K)
  /-- The anchor `a` of the node `node`, or the point of a named coordinate. -/
  | anchor (node : String) (a : Anchor := .center)
  /-- The point where the ray from the center of `node` toward `toward` leaves its border. -/
  | border (node : String) (toward : Coord K)
  /-- `c` moved by the vector `v` of the scope. -/
  | shift (c : Coord K) (v : K × K)
  /-- `c` moved by `d` points on the page, whatever the scale of the picture. -/
  | nudge (c : Coord K) (d : Rat × Rat)
  /-- The point `t` of the way from `a` to `b`. -/
  | between (a b : Coord K) (t : Rat)
  /-- The point with the abscissa of `a` and the ordinate of `b`, in the coordinates of the
  picture. -/
  | corner (a b : Coord K)
  /-- `c` moved by the length `r` in the direction of the turn `t` of the scope. -/
  | polar (c : Coord K) (r : K) (t : Turn)
  /-- The foot of the perpendicular from `p` to the line through `a` and `b`. -/
  | foot (p a b : Coord K)
  /-- The point where the line through `a` and `b` meets the line through `c` and `d`. -/
  | lineMeet (a b c d : Coord K)
  /-- The intersection number `k` of the named paths `p` and `q`, in the order of `p`. -/
  | meet (p q : String) (k : Nat := 0)
  /-- The point at the fraction `t` of the length of the named path: of all its subpaths together,
  one after the other in their order. -/
  | along (path : String) (t : Rat)
  deriving DecidableEq, Repr

instance {K : Type} : Coe (K × K) (Coord K) := ⟨.pt⟩
instance {K : Type} : Coe String (Coord K) := ⟨fun n => .anchor n⟩

/-- `at(x, y)` is the world point `(x, y)` where a coordinate is expected:
`segment at(0, 0) "A"`. The numerals are numbers of the picture's field. A point with a name is a
`let`: `let A : QPoint := (0, 0)`.

The notation is active where the namespace `PILean.Picture` is open. `at` is a reserved word of
Lean, so no variable and no function has this name, and the notation changes the meaning of no
other text. -/
scoped macro:max "at(" x:term ", " y:term ")" : term => `(Coord.pt ($x, $y))

/-- The anchor `a` of the node `n`. -/
def anchor {K : Type} (n : String) (a : Anchor) : Coord K := .anchor n a

/-- The middle of two coordinates. -/
def Coord.mid {K : Type} (a b : Coord K) : Coord K := .between a b (1 / 2)

/-- An end of an edge at `c`: the border of the node toward `other` when `c` is a node's center,
else `c`. -/
def Coord.clipToward {K : Type} (c other : Coord K) : Coord K :=
  match c with
  | .anchor n .center => .border n other
  | c => c

/-! ### Paths -/

/-- A segment of a path. `C` is the type of its coordinates: `Coord K` in an authored picture, a
resolved location in a mark. -/
inductive Seg (C : Type) where
  /-- Start a subpath at `c`. -/
  | move (c : C)
  /-- A line to `c`. -/
  | line (c : C)
  /-- A horizontal line, then a vertical line to `c`, in the coordinates of the picture. -/
  | hv (c : C)
  /-- A vertical line, then a horizontal line to `c`. -/
  | vh (c : C)
  /-- A quadratic Bézier curve with the control point `c1` to `c`. -/
  | quad (c1 c : C)
  /-- A cubic Bézier curve with the control points `c1` and `c2` to `c`. -/
  | cubic (c1 c2 c : C)
  /-- A conic (rational quadratic) with the control point `c1` and the weight `w` to `c`: an arc
  of an ellipse for `w < 1`, of a parabola for `w = 1`, of a hyperbola for `w > 1`. -/
  | conic (c1 c : C) (w : Rat)
  /-- A curved line to `c` that leaves the chord by the fraction `by_` of its length, to the left
  for a positive fraction: the quadratic curve whose control point is the middle of the chord
  moved by `2 * by_` times the chord turned a quarter turn. -/
  | bend (c : C) (by_ : Rat)
  /-- A curve to `c` that leaves in the direction of the turn `out` and arrives from the direction
  of the turn `in_`, with control points at `loose` times the usual distance. -/
  | outIn (c : C) (out in_ : Turn) (loose : Rat := 1)
  /-- The arc of the circle about `center` from the current point to the ray toward `to`,
  counterclockwise when `ccw`. -/
  | arc (center to : C) (ccw : Bool := true)
  /-- The arc of the circle about `center` from the current point through the turn `sweep`. -/
  | arcBy (center : C) (sweep : Turn)
  /-- The circle about `center` through `through`, as a closed subpath that starts at `through`
  and goes counterclockwise when `ccw`. An authored circle goes counterclockwise; its image in a
  scope that turns the plane over goes clockwise. -/
  | circle (center through : C) (ccw : Bool := true)
  /-- The ellipse about `center` with the conjugate radii to `a` and to `b`, as a closed
  subpath. -/
  | ellipse (center a b : C)
  /-- Close the subpath with a line to its start. -/
  | close
  deriving DecidableEq, Repr

namespace Seg

variable {C D E : Type}

/-- The segment with each coordinate mapped. -/
def map (f : C → D) : Seg C → Seg D
  | .move c => .move (f c)
  | .line c => .line (f c)
  | .hv c => .hv (f c)
  | .vh c => .vh (f c)
  | .quad c1 c => .quad (f c1) (f c)
  | .cubic c1 c2 c => .cubic (f c1) (f c2) (f c)
  | .conic c1 c w => .conic (f c1) (f c) w
  | .bend c t => .bend (f c) t
  | .outIn c o i l => .outIn (f c) o i l
  | .arc o c ccw => .arc (f o) (f c) ccw
  | .arcBy o s => .arcBy (f o) s
  | .circle o c ccw => .circle (f o) (f c) ccw
  | .ellipse o a b => .ellipse (f o) (f a) (f b)
  | .close => .close

/-- The coordinates of a segment. -/
def coords : Seg C → List C
  | .move c | .line c | .hv c | .vh c | .bend c _ | .arcBy c _ | .outIn c .. => [c]
  | .quad c1 c | .conic c1 c _ | .arc c1 c _ | .circle c1 c _ => [c1, c]
  | .cubic c1 c2 c | .ellipse c1 c2 c => [c1, c2, c]
  | .close => []

/-- True if the segment is curved. -/
def curved : Seg C → Bool
  | .move _ | .line _ | .hv _ | .vh _ | .close => false
  | _ => true

/-- Mapping twice is mapping the composition. -/
theorem map_map (f : C → D) (g : D → E) (s : Seg C) : (s.map f).map g = s.map (g ∘ f) := by
  cases s <;> rfl

/-- Mapping the identity changes nothing. -/
@[simp] theorem map_id (s : Seg C) : s.map id = s := by cases s <;> rfl

/-- The coordinates of a mapped segment are the mapped coordinates. -/
theorem coords_map (f : C → D) (s : Seg C) : (s.map f).coords = s.coords.map f := by
  cases s <;> rfl

end Seg

/-- A Boolean operation on the regions of two paths. -/
inductive BoolOp where
  /-- The points of either region. -/
  | union
  /-- The points of both regions. -/
  | inter
  /-- The points of the first region that are not of the second. -/
  | diff
  /-- The points of exactly one region. -/
  | xor
  deriving DecidableEq, Repr, Inhabited

/-- A path: segments with a fill rule, the outline of an earlier named element, or a Boolean
operation on the regions of two paths. `p ∪ q`, `p ∩ q` and `p \ q` are the operations. -/
inductive Path (C : Type) where
  /-- The segments, in order. -/
  | segs (ss : List (Seg C)) (rule : FillRule := .nonzero)
  /-- The outline of the named path, or the border of the named node. -/
  | ofName (n : String)
  /-- The region of `p` and the region of `q` under `o`. -/
  | op (o : BoolOp) (p q : Path C)
  deriving DecidableEq, Repr

instance {C : Type} : Union (Path C) := ⟨.op .union⟩
instance {C : Type} : Inter (Path C) := ⟨.op .inter⟩
instance {C : Type} : SDiff (Path C) := ⟨.op .diff⟩
instance {C : Type} : Inhabited (Path C) := ⟨.segs []⟩

namespace Path

variable {C D E : Type}

/-- The path with each coordinate mapped. -/
def map (f : C → D) : Path C → Path D
  | .segs ss r => .segs (ss.map (·.map f)) r
  | .ofName n => .ofName n
  | .op o p q => .op o (p.map f) (q.map f)

/-- The coordinates of a path. -/
def coords : Path C → List C
  | .segs ss _ => ss.flatMap Seg.coords
  | .ofName _ => []
  | .op _ p q => p.coords ++ q.coords

/-- The names of the outlines that a path takes. -/
def names : Path C → List String
  | .segs .. => []
  | .ofName n => [n]
  | .op _ p q => p.names ++ q.names

/-- True if the path has a curved segment or takes another outline. -/
def curved : Path C → Bool
  | .segs ss _ => ss.any Seg.curved
  | .ofName _ => true
  | .op _ p q => p.curved || q.curved

/-- The path with a segment added (a Boolean operation is unchanged). -/
def push (p : Path C) (s : Seg C) : Path C :=
  match p with
  | .segs ss r => .segs (ss ++ [s]) r
  | p => p

/-- The path with the even-odd fill rule. -/
def evenOdd : Path C → Path C
  | .segs ss _ => .segs ss .evenOdd
  | p => p

/-- The region of exactly one of two paths. -/
def xor (p q : Path C) : Path C := .op .xor p q

/-- Mapping twice is mapping the composition. -/
theorem map_map (f : C → D) (g : D → E) : (p : Path C) → (p.map f).map g = p.map (g ∘ f)
  | .segs ss r => by
    simp only [map, List.map_map, segs.injEq, and_true]
    exact List.map_congr_left fun s _ => Seg.map_map f g s
  | .ofName _ => rfl
  | .op o p q => by simp only [map, map_map f g p, map_map f g q]

/-- Mapping the identity changes nothing. -/
@[simp] theorem map_id : (p : Path C) → p.map id = p
  | .segs ss r => by
    simp only [map, segs.injEq, and_true]
    exact (List.map_congr_left fun s _ => Seg.map_id s).trans (List.map_id ss)
  | .ofName _ => rfl
  | .op o p q => by simp only [map, map_id p, map_id q]

/-- The coordinates of a mapped path are the mapped coordinates. -/
theorem coords_map (f : C → D) : (p : Path C) → (p.map f).coords = p.coords.map f
  | .segs ss r => by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [map, coords, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ih, Seg.coords_map]
  | .ofName _ => rfl
  | .op o p q => by simp only [map, coords, coords_map f p, coords_map f q, List.map_append]

end Path

namespace Path

variable {K : Type}

/-- The path that starts at `c`. -/
def start (c : Coord K) : Path (Coord K) := .segs [.move c]

/-- The path with a new subpath that starts at `c`. -/
def moveTo (p : Path (Coord K)) (c : Coord K) : Path (Coord K) := p.push (.move c)

/-- The path with a line to `c`. -/
def lineTo (p : Path (Coord K)) (c : Coord K) : Path (Coord K) := p.push (.line c)

/-- The path with a horizontal line, then a vertical line to `c`. -/
def hvTo (p : Path (Coord K)) (c : Coord K) : Path (Coord K) := p.push (.hv c)

/-- The path with a vertical line, then a horizontal line to `c`. -/
def vhTo (p : Path (Coord K)) (c : Coord K) : Path (Coord K) := p.push (.vh c)

/-- The path with a quadratic curve to `c`. -/
def quadTo (p : Path (Coord K)) (c1 c : Coord K) : Path (Coord K) := p.push (.quad c1 c)

/-- The path with a cubic curve to `c`. -/
def cubicTo (p : Path (Coord K)) (c1 c2 c : Coord K) : Path (Coord K) := p.push (.cubic c1 c2 c)

/-- The path with a conic of the weight `w` to `c`. -/
def conicTo (p : Path (Coord K)) (c1 c : Coord K) (w : Rat) : Path (Coord K) :=
  p.push (.conic c1 c w)

/-- The path with a line to `c` bent by the fraction `by_` of its length. -/
def bendTo (p : Path (Coord K)) (c : Coord K) (by_ : Rat := 1 / 5) : Path (Coord K) :=
  p.push (.bend c by_)

/-- The path with a curve to `c` that leaves at the turn `out` and arrives from the turn `in_`. -/
def outInTo (p : Path (Coord K)) (c : Coord K) (out in_ : Turn) (loose : Rat := 1) :
    Path (Coord K) := p.push (.outIn c out in_ loose)

/-- The path with an arc about `center` to the ray toward `to`. -/
def arcTo (p : Path (Coord K)) (center to : Coord K) (ccw : Bool := true) : Path (Coord K) :=
  p.push (.arc center to ccw)

/-- The path with an arc about `center` through the turn `sweep`. -/
def arcBy (p : Path (Coord K)) (center : Coord K) (sweep : Turn) : Path (Coord K) :=
  p.push (.arcBy center sweep)

/-- The path with its subpath closed. -/
def close (p : Path (Coord K)) : Path (Coord K) := p.push .close

/-- The segment from `a` to `b`. -/
def segment (a b : Coord K) : Path (Coord K) := .segs [.move a, .line b]

/-- The open polyline through the coordinates. -/
def polyline : List (Coord K) → Path (Coord K)
  | [] => .segs []
  | c :: cs => .segs (.move c :: cs.map .line)

/-- The closed polygon with these vertices. -/
def polygon (cs : List (Coord K)) : Path (Coord K) := (polyline cs).close

/-- The circle about `center` through `through`. -/
def circle (center through : Coord K) : Path (Coord K) := .segs [.circle center through]

/-- The ellipse about `center` with the conjugate radii to `a` and to `b`. -/
def ellipse (center a b : Coord K) : Path (Coord K) := .segs [.ellipse center a b]

/-- The rectangle with the opposite corners `a` and `b`. When both corners are points, the other
two corners are points of the scope too, so the rectangle turns with its scope. When a corner is
given by a name, the other two corners are `Coord.corner`, in the coordinates of the picture. -/
def rect (a b : Coord K) : Path (Coord K) :=
  match a, b with
  | .pt p, .pt q => polygon [a, .pt (q.1, p.2), b, .pt (p.1, q.2)]
  | _, _ => polygon [a, .corner b a, b, .corner a b]

/-- The circle about the coordinate `center` with the radius `r`: the boundary of a disk. Its
starting point is `center` moved by `(r, 0)`. -/
def disk [Scalar K] (center : Coord K) (r : K) : Path (Coord K) :=
  match center with
  | .pt c => circle (.pt c) (.pt (vadd c (r, Scalar.ofRat 0)))
  | c => circle c (.shift c (r, Scalar.ofRat 0))

end Path

/-! ### Transformations -/

/-- A step of a transformation of the plane. -/
inductive Xform.Step (K : Type) where
  /-- The translation by `v`. -/
  | shift (v : K × K)
  /-- The scaling by `sx` and `sy` about the origin. -/
  | scale (sx sy : K)
  /-- The rotation by the turn `t` about `about`. It is exact when the field holds the turn
  (`Scalar.unit?`). -/
  | rotate (t : Turn) (about : K × K)
  /-- The reflection in the line through `a` and `b`. -/
  | reflect (a b : K × K)
  /-- The linear map with the matrix `(a c; b d)`: `(x, y)` goes to `(a x + c y, b x + d y)`. -/
  | matrix (a b c d : K)
  /-- The translation that puts the origin at the coordinate `c` of the scope around: a scope
  placed at a point. -/
  | origin (c : Coord K)
  deriving DecidableEq, Repr

/-- A transformation: steps applied in order, the first step first. -/
structure Xform (K : Type) where
  /-- The steps. -/
  steps : List (Xform.Step K) := []
  deriving DecidableEq, Repr

instance {K : Type} : Inhabited (Xform K) := ⟨{}⟩

/-- `x.comp y` applies `y`, then `x`. -/
def Xform.comp {K : Type} (x y : Xform K) : Xform K := ⟨y.steps ++ x.steps⟩

/-- Transformations compose in one way. -/
theorem Xform.comp_assoc {K : Type} (x y z : Xform K) :
    (x.comp y).comp z = x.comp (y.comp z) := by
  simp [Xform.comp, List.append_assoc]

/-- The empty transformation changes nothing in a composition. -/
@[simp] theorem Xform.comp_empty {K : Type} (x : Xform K) : x.comp {} = x := by
  simp [Xform.comp]

/-! ### Elements -/

/-- A text attached to an element: on a path at a fraction of its length, or beside a node. -/
structure Label where
  /-- The text, as LaTeX. -/
  text : String
  /-- The side of the path (the left of its direction for `left`), or of the node. -/
  side : Side := .auto
  /-- The fraction of the path's length where it stands. -/
  pos : Rat := 1 / 2
  /-- True if the text turns with the path. -/
  sloped : Bool := false
  /-- The distance in points from the element; the theme's when `none`. -/
  distance : Option Rat := none
  /-- The length in points of a line from the text to the node (a pin), or `none` for no line. -/
  pin : Option Rat := none
  /-- True if the line of a pin ends in an arrow tip at the node. -/
  arrow : Bool := false
  deriving DecidableEq, Repr

/-- A raster image of `width × height` RGBA pixels. -/
structure Pixels where
  /-- The width in pixels. -/
  width : Nat
  /-- The height in pixels. -/
  height : Nat
  /-- The samples, four bytes for each pixel. -/
  rgba : ByteArray
  deriving DecidableEq

instance : Repr Pixels := ⟨fun p _ => s!"Pixels {p.width}×{p.height}"⟩

/-- A mark of geometry, of a size on the page. The picture is refused when its coordinates are
exact and do not have the property that the mark states. -/
inductive Annot (C : Type) where
  /-- A right angle at `v` between the rays to `a` and to `b`. -/
  | rightAngle (a v b : C)
  /-- The angle at `v` from the ray to `a` to the ray to `b`, with `arcs` arcs. -/
  | angle (a v b : C) (arcs : Nat := 1)
  /-- A corner at `at_`, open toward `toward` (the mark of a pullback or a pushout). -/
  | corner (at_ toward : C)
  deriving DecidableEq, Repr

/-- The mark with each coordinate mapped. -/
def Annot.map {C D : Type} (f : C → D) : Annot C → Annot D
  | .rightAngle a v b => .rightAngle (f a) (f v) (f b)
  | .angle a v b n => .angle (f a) (f v) (f b) n
  | .corner p q => .corner (f p) (f q)

/-- The coordinates of a mark. -/
def Annot.coords {C : Type} : Annot C → List C
  | .rightAngle a v b | .angle a v b _ => [a, v, b]
  | .corner p q => [p, q]

/-- The coordinates of a mapped mark are the mapped coordinates. -/
theorem Annot.coords_map {C D : Type} (f : C → D) (a : Annot C) :
    (a.map f).coords = a.coords.map f := by cases a <;> rfl

/-- The mark in a mirror image: the rays of an angle change places, because an angle goes
counterclockwise from its first ray to its second one. -/
def Annot.mirrored {C : Type} : Annot C → Annot C
  | .angle a v b n => .angle b v a n
  | a => a

/-- An element that is not a scope. An element with the name `""` has no name. -/
inductive Leaf (K : Type) where
  /-- A path with its style and its labels. -/
  | path (name : String) (path : Path (Coord K)) (style : StyleDelta := {})
      (labels : List Label := [])
  /-- A node: the text `text` in a box, with the anchor `anchor` of the box at `pos`. `parts` are
  changes of style for named parts of the text. -/
  | node (name : String) (pos : Coord K) (text : String) (anchor : Anchor := .center)
      (style : StyleDelta := {}) (labels : List Label := [])
      (parts : List (String × StyleDelta) := [])
  /-- A named coordinate. -/
  | coord (name : String) (c : Coord K)
  /-- A node whose box is the smallest box around the named nodes, coordinates and paths, with `sep`
  points of room. The box of a path is that of its outline, without the width of its line. -/
  | fit (name : String) (around : List String) (sep : Rat := 4) (style : StyleDelta := {})
  /-- A mark of geometry. -/
  | annot (name : String) (a : Annot (Coord K)) (style : StyleDelta := {})
  /-- A raster image between two corners. No theorem speaks about what it shows. -/
  | raster (name : String) (lo hi : Coord K) (image : Pixels)
  /-- An element to which a modifier was applied that does not apply to it, or an element with a
  fault (`Leaf.fault`). `Picture.resolve` reports it. -/
  | misused (modifier : String) (l : Leaf K)
  deriving DecidableEq, Repr

/-- The text for `Leaf.misused` and `Scope.misused` of a fault of an element that is not a modifier:
`what` is a sentence without its first capital letter and its period, and the problem is told as the
element, a colon and `what`. -/
def Leaf.fault (what : String) : String := ": " ++ what

/-- The name of a leaf (`""` for none). -/
def Leaf.name {K : Type} : Leaf K → String
  | .path n .. | .node n .. | .coord n _ | .fit n .. | .annot n .. | .raster n .. => n
  | .misused _ l => l.name

/-! ### Changes between two drawings -/

/-- How a drawing changes into another one. -/
inductive MorphKind where
  /-- The outlines of the one go to the outlines of the other, point by point
  (`PILean.Morph.match?`). -/
  | shape
  /-- The one, as a whole, is stretched to the box of the other and fades out, and the other
  comes from the box of the one and fades in. -/
  | fade
  /-- Like `fade`, for each pair of parts. -/
  | pieces
  /-- The parts of a formula go to the parts of the other formula with the same source text or
  the same glyph, or with the name that a pair of `keys` gives; the rest fades. -/
  | formula (keys : List (String × String) := [])
  deriving DecidableEq, Repr, Inhabited

/-- The options of a change of a drawing into another one. -/
structure Morphing where
  /-- What the shapes between the two are. -/
  kind : MorphKind := .shape
  /-- The turn of the ways of the points, counterclockwise: 0 for straight ways, `1 / 2` for half
  circles. -/
  turn : Turn := 0
  /-- True if the first drawing stays, and a copy of it changes. -/
  copy : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What is done to a part of the text of a node, beyond its style. -/
structure PartChange (K : Type) where
  /-- The transformation of the part, in world units with the center of the box of the part at the
  origin. -/
  pose : Xform K := {}
  /-- The fraction of the part that is written, when it is not written in full. -/
  written : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

/-- A change that the elements of a scope are in: the renderer draws them together, by what is
drawn between the two ends of the change. The scope is a declared illustration. -/
inductive Change (K : Type) where
  /-- The elements change into those of the scope with `enter` and the same key, and are drawn
  with them. -/
  | leave (key : String)
  /-- The elements of the scope with `leave` and the same key change into these: the fraction `p`
  of the change is done. -/
  | enter (key : String) (p : Rat) (how : Morphing := {})
  /-- The fraction `p` of the elements is written, stroke by stroke. -/
  | write (p : Rat)
  /-- The named parts of the texts of the elements are changed. -/
  | parts (cs : List (String × PartChange K))
  deriving DecidableEq, Repr

/-- The reason that the resolver lists for the elements inside a change. -/
def Change.why {K : Type} : Change K → String
  | .leave _ | .enter .. => "the shapes between the two ends of a morph"
  | .write _ => "the strokes of a formula that is being written"
  | .parts _ => "the parts of a text that move by themselves"

/-- The options of a scope. -/
structure Scope (K : Type) where
  /-- The name: the names of the scope's elements are under it (`scope.element`). -/
  name : String := ""
  /-- The transformation of the scope's coordinates. -/
  xform : Xform K := {}
  /-- The path that the scope's elements are clipped to, in the scope's coordinates. -/
  clip : Option (Path (Coord K)) := none
  /-- True if the elements are clipped to the outside of the clip path. -/
  clipInverse : Bool := false
  /-- The opacity of the scope as a whole: its elements are drawn together, then made
  transparent. -/
  opacity : Option Rat := none
  /-- The change of style that the scope's elements inherit. -/
  style : StyleDelta := {}
  /-- Named styles as the scope's elements see them: each change is on top of the style of that
  name outside the scope. -/
  styles : List (String × StyleDelta) := []
  /-- Why the scope's elements are an illustration, when the author declares them one: no theorem
  speaks about what they show. -/
  illustration : Option String := none
  /-- The change that the scope's elements are in: they are then an illustration. -/
  change : Option (Change K) := none
  /-- True if a modifier made the scope around one element (to move it, to clip it): a modifier
  of an element then applies to the element inside. -/
  wrapper : Bool := false
  /-- The modifiers that were applied to the scope and do not apply to a scope.
  `Picture.plan` reports them. -/
  misused : List String := []
  deriving DecidableEq, Repr

/-- An element of a picture: a leaf, or a scope with its elements. -/
inductive Elem (K : Type) where
  /-- A leaf. -/
  | leaf (l : Leaf K)
  /-- A scope. -/
  | scope (s : Scope K) (body : List (Elem K))
  deriving Repr

instance {K : Type} : Inhabited (Elem K) := ⟨.scope {} []⟩

mutual

/-- Equality of elements is decidable (written out because the type is nested). -/
def Elem.decEq {K : Type} [DecidableEq K] : (a b : Elem K) → Decidable (a = b)
  | .leaf a, .leaf b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .leaf _, .scope .. => isFalse (by intro e; cases e)
  | .scope .., .leaf _ => isFalse (by intro e; cases e)
  | .scope s xs, .scope t ys =>
    if h : s = t then
      match Elem.decEqList xs ys with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h rfl)

/-- Equality of lists of elements is decidable. -/
def Elem.decEqList {K : Type} [DecidableEq K] : (xs ys : List (Elem K)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | x :: xs, y :: ys =>
    match Elem.decEq x y, Elem.decEqList xs ys with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)

end

instance {K : Type} [DecidableEq K] : DecidableEq (Elem K) := Elem.decEq

/-- The name of an element (`""` for none). -/
def Elem.name {K : Type} : Elem K → String
  | .leaf l => l.name
  | .scope s _ => s.name

/-- A node shape as data: its outline and its named anchors on the node's box. -/
structure ShapeDef where
  /-- The outline. -/
  outline : List (Seg BoxPt)
  /-- The named anchors. -/
  anchors : List (String × BoxPt) := []
  deriving DecidableEq, Repr

/-- A small picture with a name, for a pattern or a marking: its elements, one world unit to the
point, and the period with which a pattern repeats it. -/
structure PicDef where
  /-- The elements. -/
  body : List (Elem Rat)
  /-- The period of a pattern, in points. -/
  period : Rat × Rat := (8, 8)
  deriving DecidableEq, Repr

/-- A second view of the elements of a picture: the region `view` of the world, drawn again in a box
of the page, over what the picture draws there. The box is given by its corners `lo` (the lower
left) and `hi` (the upper right), as fractions of the width and of the height of the page. The
scale is the same along both axes: the height of the region fills the height of the box.

The geometry is magnified, and the marks are not: line widths, dots, tips, dashes and texts are as
long on the page as in the picture itself. So two lines that are too near each other to be told
apart in the picture are apart in the second view. `marks` changes that. -/
structure Lens (K : Type) where
  /-- The name. -/
  name : String := ""
  /-- The region of the world, as two corners. -/
  view : (K × K) × (K × K)
  /-- The lower left corner of the box, as fractions of the page. -/
  lo : Rat × Rat
  /-- The upper right corner of the box, as fractions of the page. -/
  hi : Rat × Rat
  /-- The style of the border of the box; lengths are in points of the page. -/
  border : StyleDelta := {}
  /-- The style of the border of the region, drawn in the picture itself where the region is;
  `none` draws none. Lengths are in points of the page. -/
  region : Option StyleDelta := none
  /-- The lengths of the marks in the second view (line widths, dots, tips, dashes, texts, all that
  is given in points), as a factor of their lengths in the picture itself. `none` magnifies them
  with the geometry, as a magnifying glass does. -/
  marks : Option Rat := some 1
  /-- The opacity of the second view as one whole, with its border and that of its region. -/
  opacity : Rat := 1
  deriving DecidableEq, Repr

/-- Marks of a picture that are fixed to the page: they are drawn as in the picture whose view is
`view`, over everything else, whatever the view of the picture itself is. The view of the picture
can move and zoom under them. A second view does not show them. -/
structure Pinned (K : Type) where
  /-- The ids of the elements: a mark is fixed when its id is one of them, or is under one. -/
  ids : List String
  /-- The view in which their coordinates and their lengths in points are given, as two corners. It
  is fitted to the height and to the center of the page. -/
  view : (K × K) × (K × K)
  deriving DecidableEq, Repr

end Picture

open Picture in
/-- A picture: elements drawn in order (later ones on top, layer by layer) over the numbers `K`,
with its own named styles, shapes and small pictures. -/
structure Picture (K : Type) where
  /-- The elements. -/
  elems : List (Elem K)
  /-- The named styles of the picture. -/
  styles : List (String × StyleDelta) := []
  /-- The node shapes of the picture. -/
  shapes : List (String × ShapeDef) := []
  /-- The small pictures of the picture, for patterns and markings. -/
  pics : List (String × PicDef) := []
  /-- The width of the page in points. -/
  width : Rat := 360
  /-- The length in points of one world unit. `none` fits the picture to `width`. -/
  unit : Option Rat := none
  /-- The world box to show, as two corners. `none` fits the elements. -/
  view : Option ((K × K) × (K × K)) := none
  /-- True if lengths in points (line widths, tips, text) scale with the view. -/
  scaleLengths : Bool := false
  /-- The name of the coordinate or node whose height is the baseline of the picture in a line of
  text (`""` for none). -/
  baseline : String := ""
  /-- The style of a rectangle drawn behind the picture, around its view. -/
  frame : Option StyleDelta := none
  /-- The second views: regions of the picture drawn again in boxes of the page, in order. -/
  lenses : List (Lens K) := []
  /-- The marks that are fixed to the page while the view changes. -/
  pinned : Option (Pinned K) := none
  /-- The title (the accessible name). -/
  title : String := ""
  /-- A description of what is drawn. -/
  description : String := ""
  deriving DecidableEq, Repr

end PILean
