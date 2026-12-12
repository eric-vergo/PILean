/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Canvas
import PILean.Exact.Plane

/-!
# The picture core: the design's signatures

This module holds the declarations of the design in `docs/design/picture-core.md`, so that the
design is checked by Lean. It is not the picture core: the library root does not import it, and
no figure is drawn through it. Its types are written in full. Its functions are the simplest
total definitions of their types: `Picture.resolve` checks names, inherits styles, computes the
locations that need only arithmetic, and leaves every other location to the renderer. The
renderer `Picture.render` and the default measure are `opaque`. The picture core itself replaces
the bodies and keeps the types.

A picture has three levels.

* The **authored picture** is a value of `Picture K`, where `K` is the type of its numbers
  (`Rat`, `Float`). It has no functions inside, so two pictures can be compared, and a theorem
  can state one.
* The **exact marks** are `Picture.marks`: the picture resolved and flattened. Each `Mark` has an
  id, a layer, the transformation of its scopes, a shape with resolved locations and an inherited
  style. A location is an exact position (`Loc.exact`) or the authored coordinate with the reason
  that it is left to the renderer (`Loc.deferred`).
* The **drawing** is `Picture.render`, a `Canvas.Shape` in floating point.

World coordinates have `y` up. Lengths on the page are rationals in points, with `y` up too. An
angle is a `Turn`: a rational fraction of a full turn, counterclockwise.

## Main definitions

* `Scalar`: the numbers of a picture.
* `Coord`, `Seg`, `Path`, `Xform`: coordinates, path segments, paths with Boolean operations,
  transformations.
* `Ink`, `Paint`, `Dash`, `Tip`, `Tips`, `Decoration`, `NodeShape`, `Layer`, `StyleDelta`: styles.
* `Leaf`, `Elem`, `Picture`: the elements and the picture.
* `Measure`, `Pos`, `Loc`, `Mark`, `Problem`, `Resolved`: the resolved picture.
* `Picture.resolve`, `Picture.marks`, `Picture.problems`, `Picture.ids`, `Picture.inexact`,
  `Picture.Exactly`, `Picture.modify`, `Picture.replace`, and the read-backs
  `Resolved.center?`, `Resolved.anchor?`, `Resolved.pathOf?`, `Resolved.textOf?`.
* `Picture.render`, `Picture.pathLength`, `Picture.pointAt`, `Picture.boundsOf`,
  `Picture.viewTransform`: the floating level, `opaque` here.
* The builders (`node`, `segment`, `circle`, `arrow`, `scope`, …) and the modifiers of `Elem`
  (`Elem.dashed`, `Elem.label`, `Elem.rightOf`, `Elem.belowOf`, …).

## Main results

* `Coord.eval_pt`: an absolute coordinate resolves to itself, in every environment.
* `Picture.exactly_iff`: `Picture.Exactly` unfolded.
-/

namespace PILean

deriving instance DecidableEq for Rgba

namespace Picture

open Lean (Name)

/-! ### Numbers -/

/-- A fraction of a full turn, counterclockwise: `1 / 4` is a right angle. -/
abbrev Turn := Rat

/-- The numbers of a picture: a field with the rationals in it. A world point of a picture over
`K` is a pair `K × K`.

An exact field (`Rat`) gives a picture whose marks a theorem can state. `Float` gives a picture
of which every part is floating (`floating`). `sqrt?` and `unit?` say which square roots and
which directions the field holds: a construction that needs another one is left to the renderer
and listed by `Picture.inexact`. -/
class Scalar (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K where
  /-- The rational `q` as a number of the field. -/
  ofRat : Rat → K
  /-- True if the number is zero. -/
  isZero : K → Bool
  /-- The square root of a number that has one in the field. -/
  sqrt? : K → Option K := fun _ => none
  /-- The unit vector `(cos, sin)` at a turn that the field holds. -/
  unit? : Turn → Option (K × K) := fun _ => none
  /-- True if the numbers are floating point. -/
  floating : Bool := false

/-- The unit vector at a multiple of a quarter turn, the only turns with rational directions. -/
def quarterUnit? {K : Type} (ofRat : Rat → K) (t : Turn) : Option (K × K) :=
  let q := t * 4
  if q.den != 1 then none
  else match q.num % 4 with
    | 0 => some (ofRat 1, ofRat 0)
    | 1 => some (ofRat 0, ofRat 1)
    | 2 => some (ofRat (-1), ofRat 0)
    | _ => some (ofRat 0, ofRat (-1))

/-- The rationals: square roots of squares of rationals, and quarter turns. -/
instance : Scalar Rat where
  ofRat := id
  isZero := (· == 0)
  sqrt? q :=
    if q < 0 then none
    else
      let n := Exact.isqrt q.num.toNat
      let d := Exact.isqrt q.den
      if n * n == q.num.toNat && d * d == q.den then some ((n : Rat) / (d : Rat)) else none
  unit? := quarterUnit? id

/-- Floating-point numbers: every part of such a picture is floating. The picture core gives
`unit?` for every turn with arithmetic and `sqrt` only, so that its bytes agree on every
platform; here it has the quarter turns. -/
instance : Scalar Float where
  ofRat := Exact.toFloat
  isZero := (· == 0)
  sqrt? x := if x ≥ 0 then some x.sqrt else none
  unit? := quarterUnit? Exact.toFloat
  floating := true

section Vec

variable {K : Type} [Scalar K]

/-- The origin. -/
def origin : K × K := (Scalar.ofRat 0, Scalar.ofRat 0)

/-- The sum of two vectors. -/
def vadd (p q : K × K) : K × K := (p.1 + q.1, p.2 + q.2)

/-- The difference of two vectors. -/
def vsub (p q : K × K) : K × K := (p.1 - q.1, p.2 - q.2)

/-- The point `t` of the way from `p` to `q`. -/
def vlerp (p q : K × K) (t : Rat) : K × K :=
  (p.1 + Scalar.ofRat t * (q.1 - p.1), p.2 + Scalar.ofRat t * (q.2 - p.2))

/-- The dot product. -/
def vdot (p q : K × K) : K := p.1 * q.1 + p.2 * q.2

/-- The middle of two points. -/
def midpoint (p q : K × K) : K × K := vlerp p q (1 / 2)

/-- The foot of the perpendicular from `p` to the line through `a` and `b`. -/
def foot (p a b : K × K) : K × K :=
  let d := vsub b a
  let t := vdot (vsub p a) d / vdot d d
  (a.1 + t * d.1, a.2 + t * d.2)

/-- The center of the circle through three points that are not on a line. -/
def circumcenter (a b c : K × K) : K × K :=
  let two : K := Scalar.ofRat 2
  let d := two * (a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2))
  let (na, nb, nc) := (vdot a a, vdot b b, vdot c c)
  ((na * (b.2 - c.2) + nb * (c.2 - a.2) + nc * (a.2 - b.2)) / d,
   (na * (c.1 - b.1) + nb * (a.1 - c.1) + nc * (b.1 - a.1)) / d)

end Vec

/-- A point with rational coordinates. -/
abbrev QPoint := Rat × Rat

/-- True if the name is `Name.anonymous`: the element has no name. -/
def unnamed (n : Name) : Bool := n == .anonymous

/-! ### Coordinates -/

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
  /-- The point of the border in the direction of a turn. -/
  | angle (t : Turn)
  /-- An anchor that the node's shape names (`ShapeDef.anchors`). -/
  | named (n : Name)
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

/-- The unit step of a side on the page (`y` up); none for `center` and `auto`. -/
def Side.dir : Side → Rat × Rat
  | .above => (0, 1) | .below => (0, -1) | .left => (-1, 0) | .right => (1, 0)
  | .aboveLeft => (-1, 1) | .aboveRight => (1, 1) | .belowLeft => (-1, -1)
  | .belowRight => (1, -1) | .center | .auto => (0, 0)

/-- A coordinate of an authored picture: a world point, or a point given by other elements. A
name is the name of an element earlier in the picture. -/
inductive Coord (K : Type) where
  /-- The world point `p`, in the coordinates of the scope. -/
  | pt (p : K × K)
  /-- The anchor `a` of the node `node`, or the point of a named coordinate (`a` is then
  `center`). -/
  | anchor (node : Name) (a : Anchor := .center)
  /-- The point where the ray from the center of `node` toward `toward` leaves its border. -/
  | border (node : Name) (toward : Coord K)
  /-- `c` moved by the world vector `v`. -/
  | move (c : Coord K) (v : K × K)
  /-- `c` moved by `d` points on the page, whatever the scale of the picture. -/
  | shift (c : Coord K) (d : Rat × Rat)
  /-- The point `t` of the way from `a` to `b`. -/
  | between (a b : Coord K) (t : Rat)
  /-- The point with the abscissa of `a` and the ordinate of `b`. -/
  | corner (a b : Coord K)
  /-- The intersection number `k` of the named paths `p` and `q`, in the order of `p`. -/
  | meet (p q : Name) (k : Nat := 0)
  /-- The point at the fraction `t` of the length of the named path. -/
  | along (path : Name) (t : Rat)
  deriving DecidableEq, Repr

instance {K : Type} : Coe (K × K) (Coord K) := ⟨.pt⟩
instance {K : Type} : Coe Name (Coord K) := ⟨fun n => .anchor n⟩

/-- The anchor `a` of the node `n`. -/
def anchor {K : Type} (n : Name) (a : Anchor) : Coord K := .anchor n a

/-- The middle of two coordinates. -/
def Coord.mid {K : Type} (a b : Coord K) : Coord K := .between a b (1 / 2)

/-- The names that a coordinate refers to. -/
def Coord.refs {K : Type} : Coord K → List Name
  | .pt _ => []
  | .anchor n _ => [n]
  | .border n c => n :: c.refs
  | .move c _ | .shift c _ => c.refs
  | .between a b _ | .corner a b => a.refs ++ b.refs
  | .meet p q _ => [p, q]
  | .along p _ => [p]

/-- An end of an edge at `c`: the border of the node toward `other` when `c` is a node's center,
else `c`. -/
def Coord.clipToward {K : Type} (c other : Coord K) : Coord K :=
  match c with
  | .anchor n .center => .border n other
  | c => c

/-! ### Paths -/

/-- A segment of a path. `C` is the type of its coordinates: `Coord K` in an authored picture,
`Loc K` in a mark. -/
inductive Seg (C : Type) where
  /-- Start a subpath at `c`. -/
  | move (c : C)
  /-- A line to `c`. -/
  | line (c : C)
  /-- A horizontal line, then a vertical line to `c`. -/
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
  /-- The arc of the circle about `center` from the current point to the ray toward `to`,
  counterclockwise when `ccw`. -/
  | arc (center to : C) (ccw : Bool := true)
  /-- The arc of the circle about `center` from the current point through the turn `sweep`. -/
  | arcBy (center : C) (sweep : Turn)
  /-- The circle about `center` through `through`, as a closed subpath. -/
  | circle (center through : C)
  /-- The ellipse about `center` with the conjugate radii to `a` and to `b`, as a closed
  subpath. -/
  | ellipse (center a b : C)
  /-- Close the subpath with a line to its start. -/
  | close
  deriving DecidableEq, Repr

/-- The segment with each coordinate mapped. -/
def Seg.map {C D : Type} (f : C → D) : Seg C → Seg D
  | .move c => .move (f c)
  | .line c => .line (f c)
  | .hv c => .hv (f c)
  | .vh c => .vh (f c)
  | .quad c1 c => .quad (f c1) (f c)
  | .cubic c1 c2 c => .cubic (f c1) (f c2) (f c)
  | .conic c1 c w => .conic (f c1) (f c) w
  | .bend c t => .bend (f c) t
  | .arc o c ccw => .arc (f o) (f c) ccw
  | .arcBy o s => .arcBy (f o) s
  | .circle o c => .circle (f o) (f c)
  | .ellipse o a b => .ellipse (f o) (f a) (f b)
  | .close => .close

/-- The coordinates of a segment. -/
def Seg.coords {C : Type} : Seg C → List C
  | .move c | .line c | .hv c | .vh c | .bend c _ | .arcBy c _ => [c]
  | .quad c1 c | .conic c1 c _ | .arc c1 c _ | .circle c1 c => [c1, c]
  | .cubic c1 c2 c | .ellipse c1 c2 c => [c1, c2, c]
  | .close => []

/-- True if the segment is curved. -/
def Seg.curved {C : Type} : Seg C → Bool
  | .move _ | .line _ | .hv _ | .vh _ | .close => false
  | _ => true

/-- Which points a closed path holds. -/
inductive FillRule where
  /-- The points with a winding number other than zero. -/
  | nonzero
  /-- The points with an odd winding number. -/
  | evenOdd
  deriving DecidableEq, Repr, Inhabited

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
  | ofName (n : Name)
  /-- The region of `p` and the region of `q` under `o`. -/
  | op (o : BoolOp) (p q : Path C)
  deriving DecidableEq, Repr

instance {C : Type} : Union (Path C) := ⟨.op .union⟩
instance {C : Type} : Inter (Path C) := ⟨.op .inter⟩
instance {C : Type} : SDiff (Path C) := ⟨.op .diff⟩

namespace Path

variable {C D : Type}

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
def names : Path C → List Name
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

end Path

namespace Path

variable {K : Type}

/-- The path that starts at `c`. -/
def start (c : Coord K) : Path (Coord K) := .segs [.move c]

/-- The path with a line to `c`. -/
def lineTo (p : Path (Coord K)) (c : Coord K) : Path (Coord K) := p.push (.line c)

/-- The path with a quadratic curve to `c`. -/
def quadTo (p : Path (Coord K)) (c1 c : Coord K) : Path (Coord K) := p.push (.quad c1 c)

/-- The path with a cubic curve to `c`. -/
def cubicTo (p : Path (Coord K)) (c1 c2 c : Coord K) : Path (Coord K) := p.push (.cubic c1 c2 c)

/-- The path with an arc about `center` to the ray toward `to`. -/
def arcTo (p : Path (Coord K)) (center to : Coord K) (ccw : Bool := true) : Path (Coord K) :=
  p.push (.arc center to ccw)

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

/-- The rectangle with the opposite corners `a` and `b`. -/
def rect (a b : Coord K) : Path (Coord K) := polygon [a, .corner b a, b, .corner a b]

/-- The circle about the world point `center` with the radius `r`: the boundary of a disk. -/
def disk [Scalar K] (center : K × K) (r : K) : Path (Coord K) :=
  circle (.pt center) (.pt (vadd center (r, Scalar.ofRat 0)))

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
  /-- The linear map with the matrix `(a c; b d)`. -/
  | matrix (a b c d : K)
  deriving DecidableEq, Repr

/-- A transformation: steps applied in order, the first step first. -/
structure Xform (K : Type) where
  /-- The steps. -/
  steps : List (Xform.Step K) := []
  deriving DecidableEq, Repr

/-- `x.comp y` applies `y`, then `x`. -/
def Xform.comp {K : Type} (x y : Xform K) : Xform K := ⟨y.steps ++ x.steps⟩

/-- True if every step is exact over the field. -/
def Xform.exact {K : Type} [Scalar K] (x : Xform K) : Bool :=
  x.steps.all fun
    | .rotate t _ => (Scalar.unit? (K := K) t).isSome
    | _ => true

/-! ### Styles -/

/-- A color as a role of the theme, resolved when the picture is drawn. -/
inductive Ink where
  /-- The ink of lines and text. -/
  | ink
  /-- The faint ink of construction lines. -/
  | faint
  /-- The page. -/
  | page
  /-- Accent `k` of the theme. -/
  | accent (k : Nat)
  /-- Series color `k` of the theme. -/
  | series (k : Nat)
  /-- A role that the theme names. -/
  | role (n : Name)
  /-- A fixed color, the same in every theme. -/
  | rgba (c : Rgba)
  /-- The mixture of two inks, `t` of the way from `a` to `b`. -/
  | mix (a b : Ink) (t : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- How a region is filled. -/
inductive Paint where
  /-- Nothing. -/
  | none
  /-- An ink at the theme's tint opacity (`solid := false`) or opaque. -/
  | flat (i : Ink) (solid : Bool := false)
  /-- Parallel lines at the turn `angle`, `sep` points apart. -/
  | hatch (i : Ink) (angle : Turn) (sep : Rat)
  /-- Two sets of parallel lines at `angle` and across it. -/
  | crosshatch (i : Ink) (angle : Turn) (sep : Rat)
  /-- Dots on a grid, `sep` points apart. -/
  | dots (i : Ink) (sep : Rat)
  /-- A linear shading from `a` to `b` along the turn `angle`. -/
  | shade (a b : Ink) (angle : Turn)
  deriving DecidableEq, Repr, Inhabited

/-- A dash pattern. -/
inductive Dash where
  /-- A solid line. -/
  | solid
  /-- The theme's dashes. -/
  | dashed
  /-- The theme's dots. -/
  | dotted
  /-- Lengths on and off in points, with a phase. -/
  | pattern (lengths : List Rat) (phase : Rat := 0)
  deriving DecidableEq, Repr, Inhabited

/-- The outline of an arrow tip. -/
inductive TipKind where
  /-- A filled triangle with a concave back. -/
  | stealth
  /-- A filled triangle. -/
  | latex
  /-- The open tip of the arrows of mathematics. -/
  | to
  /-- A bar across the line. -/
  | bar
  /-- A hook, on the left when `left`. -/
  | hook (left : Bool := true)
  /-- A half tip, on the left when `left`. -/
  | harpoon (left : Bool := true)
  /-- A circle. -/
  | circle
  /-- A diamond. -/
  | diamond
  /-- A square bracket. -/
  | bracket
  deriving DecidableEq, Repr, Inhabited

/-- An arrow tip. -/
structure Tip where
  /-- The outline. -/
  kind : TipKind := .to
  /-- The size as a multiple of the theme's size for the line width. -/
  scale : Rat := 1
  /-- True if the outline is not filled. -/
  hollow : Bool := false
  /-- True if the tip points backward. -/
  reversed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The tips of a path: those at its start (`tail`) and at its end (`head`), each list from the
end of the path inward. -/
structure Tips where
  /-- The tips at the start. -/
  tail : List Tip := []
  /-- The tips at the end. -/
  head : List Tip := []
  deriving DecidableEq, Repr, Inhabited

/-- A decoration: an outline that the renderer draws in place of the path, or along it. Lengths
are in points. -/
inductive Decoration where
  /-- A brace of the height `amplitude`, on the left of the path, or on the right when
  `mirror`. -/
  | brace (amplitude : Rat := 5) (mirror : Bool := false)
  /-- A zigzag. -/
  | zigzag (amplitude : Rat := 2) (length : Rat := 4)
  /-- A wavy line. -/
  | snake (amplitude : Rat := 2) (length : Rat := 6)
  /-- A coil. -/
  | coil (amplitude : Rat := 3) (length : Rat := 4)
  /-- `count` short strokes across the path at its middle (equal lengths). -/
  | ticks (count : Nat := 1)
  /-- A tip at each of the fractions `at_` of the length. -/
  | tipsAt (at_ : List Rat) (tip : Tip := {})
  deriving DecidableEq, Repr, Inhabited

/-- The outline of a node. -/
inductive NodeShape where
  /-- No outline: the text alone. -/
  | plain
  /-- A rectangle. -/
  | rect
  /-- A rectangle with corners of the radius `r` points. -/
  | rounded (r : Rat := 3)
  /-- A circle. -/
  | circle
  /-- An ellipse. -/
  | ellipse
  /-- A marker of a point, of the theme's radius: the node has no text box. -/
  | dot
  /-- A shape that the picture defines (`Picture.shapes`). -/
  | named (n : Name)
  deriving DecidableEq, Repr, Inhabited

/-- A layer: elements of a lower rank are drawn first, and elements of one rank in the order of
the picture. -/
structure Layer where
  /-- The rank. -/
  rank : Int
  deriving DecidableEq, Repr, Inhabited

/-- The layer behind the main layer. -/
def Layer.background : Layer := ⟨-1⟩

/-- The layer of an element that names none. -/
def Layer.main : Layer := ⟨0⟩

/-- The layer in front of the main layer. -/
def Layer.foreground : Layer := ⟨1⟩

/-- A change of style. Each field is `none` to leave the inherited value. An element takes the
theme's values, then the changes of its scopes from the outside in, then its own. In one change,
the named styles of `use` apply first, in order, then the fields. Lengths are in points. -/
structure StyleDelta where
  /-- Named styles of the picture (`Picture.styles`) or of the theme. -/
  use : List Name := []
  /-- The ink of the line. -/
  stroke : Option Ink := none
  /-- The fill. -/
  fill : Option Paint := none
  /-- The line width. -/
  width : Option Rat := none
  /-- The dash pattern. -/
  dash : Option Dash := none
  /-- The opacity of the whole element, from 0 to 1. -/
  opacity : Option Rat := none
  /-- The gap of a double line. -/
  double : Option Rat := none
  /-- The width of a line of the page's color under the line, so that it crosses over the lines
  below it. -/
  halo : Option Rat := none
  /-- The radius of rounded corners. -/
  rounded : Option Rat := none
  /-- The arrow tips. -/
  tips : Option Tips := none
  /-- The lengths cut from the start and from the end of a path. -/
  shorten : Option (Rat × Rat) := none
  /-- The part of a path that is drawn, as two fractions of its length. -/
  trim : Option (Rat × Rat) := none
  /-- The decoration. -/
  decoration : Option Decoration := none
  /-- The layer. -/
  layer : Option Layer := none
  /-- The outline of a node. -/
  shape : Option NodeShape := none
  /-- The room between a node's text and its outline. -/
  innerSep : Option Rat := none
  /-- The room between a node's outline and what is attached to it. -/
  outerSep : Option Rat := none
  /-- The least width and height of a node. -/
  minSize : Option (Rat × Rat) := none
  /-- The size of text. -/
  textSize : Option Rat := none
  /-- The ink of text. -/
  textInk : Option Ink := none
  /-- The width at which text is broken into lines. -/
  textWidth : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

/-- The change `d` after the change `base`: each field of `d` that is set, else that of `base`.
The named styles of `base` come first. -/
def StyleDelta.over (d base : StyleDelta) : StyleDelta where
  use := base.use ++ d.use
  stroke := d.stroke <|> base.stroke
  fill := d.fill <|> base.fill
  width := d.width <|> base.width
  dash := d.dash <|> base.dash
  opacity := d.opacity <|> base.opacity
  double := d.double <|> base.double
  halo := d.halo <|> base.halo
  rounded := d.rounded <|> base.rounded
  tips := d.tips <|> base.tips
  shorten := d.shorten <|> base.shorten
  trim := d.trim <|> base.trim
  decoration := d.decoration <|> base.decoration
  layer := d.layer <|> base.layer
  shape := d.shape <|> base.shape
  innerSep := d.innerSep <|> base.innerSep
  outerSep := d.outerSep <|> base.outerSep
  minSize := d.minSize <|> base.minSize
  textSize := d.textSize <|> base.textSize
  textInk := d.textInk <|> base.textInk
  textWidth := d.textWidth <|> base.textWidth

/-- The change with the named styles that `styles` defines put in place, to the depth `fuel`. A
name that `styles` does not define stays in `use`, for the theme. -/
def StyleDelta.expand (styles : List (Name × StyleDelta)) : Nat → StyleDelta → StyleDelta
  | 0, d => d
  | fuel + 1, d =>
    let own := { d with use := [] }
    let step (acc : StyleDelta) (n : Name) : StyleDelta :=
      match styles.lookup n with
      | some s => (expand styles fuel s).over acc
      | none => { acc with use := acc.use ++ [n] }
    own.over (d.use.foldl step {})

/-- A point of a node's box: fractions of its half width and half height from its center, plus an
offset in points. -/
structure BoxPt where
  /-- The fraction of the half width. -/
  fx : Rat
  /-- The fraction of the half height. -/
  fy : Rat
  /-- The offset to the right. -/
  dx : Rat := 0
  /-- The offset upward. -/
  dy : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A node shape as data: its outline and its named anchors on the node's box. -/
structure ShapeDef where
  /-- The outline. -/
  outline : List (Seg BoxPt)
  /-- The named anchors. -/
  anchors : List (Name × BoxPt) := []
  deriving DecidableEq, Repr

/-! ### Elements -/

/-- A text on a path. -/
structure PathLabel where
  /-- The text, as LaTeX. -/
  text : String
  /-- The fraction of the path's length where it stands. -/
  pos : Rat := 1 / 2
  /-- The side of the path. -/
  side : Side := .left
  /-- True if the text turns with the path. -/
  sloped : Bool := false
  deriving DecidableEq, Repr

/-- A text attached to a node: beside it, or at a distance with a line or an arrow to it. -/
structure NodeLabel where
  /-- The text, as LaTeX. -/
  text : String
  /-- The side of the node. -/
  side : Side := .above
  /-- The length in points of the line from the text to the node, or `none` for no line. -/
  pin : Option Rat := none
  /-- True if the line ends in an arrow tip at the node. -/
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

/-- An element that is not a scope. An element with the name `Name.anonymous` has no name. -/
inductive Leaf (K : Type) where
  /-- A path with its style and its labels. -/
  | path (name : Name) (path : Path (Coord K)) (style : StyleDelta := {})
      (labels : List PathLabel := [])
  /-- A node: the text `text` in a box, with the anchor `anchor` of the box at `pos`. -/
  | node (name : Name) (pos : Coord K) (text : String) (anchor : Anchor := .center)
      (style : StyleDelta := {}) (labels : List NodeLabel := [])
  /-- A named coordinate. -/
  | coord (name : Name) (c : Coord K)
  /-- A node whose box is the smallest box around the named nodes and coordinates, with `sep`
  points of room. -/
  | fit (name : Name) (around : List Name) (sep : Rat := 4) (style : StyleDelta := {})
  /-- A mark of geometry. -/
  | annot (name : Name) (a : Annot (Coord K)) (style : StyleDelta := {})
  /-- A raster image between two corners. No theorem speaks about what it shows. -/
  | raster (name : Name) (lo hi : Coord K) (image : Pixels)
  /-- An element to which a modifier was applied that does not apply to it. `Picture.resolve`
  reports it. -/
  | misused (modifier : String) (l : Leaf K)
  deriving DecidableEq, Repr

/-- The options of a scope. -/
structure Scope (K : Type) where
  /-- The name: the names of the scope's elements are under it (`scope.element`). -/
  name : Name := .anonymous
  /-- The transformation of the scope's coordinates. -/
  xform : Xform K := {}
  /-- The path that the scope's elements are clipped to, in the scope's coordinates. -/
  clip : Option (Path (Coord K)) := none
  /-- The change of style that the scope's elements inherit. -/
  style : StyleDelta := {}
  /-- Named styles as the scope's elements see them: each change is on top of the style of that
  name outside the scope. -/
  styles : List (Name × StyleDelta) := []
  /-- Why the scope's elements are an illustration, when the author declares them one: no theorem
  speaks about what they show. -/
  illustration : Option String := none
  deriving DecidableEq, Repr

/-- An element of a picture: a leaf, or a scope with its elements. -/
inductive Elem (K : Type) where
  /-- A leaf. -/
  | leaf (l : Leaf K)
  /-- A scope. -/
  | scope (s : Scope K) (body : List (Elem K))
  deriving Repr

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

end Picture

open Picture in
/-- A picture: elements drawn in order (later ones on top, layer by layer) over the numbers `K`,
with its own named styles and shapes. -/
structure Picture (K : Type) where
  /-- The elements. -/
  elems : List (Elem K)
  /-- The named styles of the picture. -/
  styles : List (Lean.Name × StyleDelta) := []
  /-- The node shapes of the picture. -/
  shapes : List (Lean.Name × ShapeDef) := []
  /-- The width of the page in points. -/
  width : Rat := 360
  /-- The length in points of one world unit. `none` fits the picture to `width`. -/
  unit : Option Rat := none
  /-- The world box to show, as two corners. `none` fits the elements. -/
  view : Option ((K × K) × (K × K)) := none
  /-- The named coordinate whose height is the baseline of the picture in a line of text. -/
  baseline : Lean.Name := .anonymous
  /-- The title (the accessible name). -/
  title : String := ""
  /-- A description of what is drawn. -/
  description : String := ""
  deriving DecidableEq, Repr

namespace Picture

open Lean (Name)

/-! ### The resolved picture -/

/-- The size of a text: its width, its height above the baseline and its depth below it, in
points. -/
structure TextBox where
  /-- The width. -/
  width : Rat
  /-- The height above the baseline. -/
  height : Rat
  /-- The depth below the baseline. -/
  depth : Rat
  deriving DecidableEq, Repr, Inhabited

/-- What `Picture.resolve` needs of the typesetter and of the theme: the size of a text at a text
size (`none` is the theme's), and the theme's node metrics. It is a parameter, so that a theorem
about positions is a statement for every measure. -/
structure Measure where
  /-- The size of a text. -/
  text : String → Option Rat → TextBox
  /-- The room between a node's text and its outline. -/
  innerSep : Rat
  /-- The radius of the marker of a point. -/
  dotRadius : Rat

instance : Inhabited Measure := ⟨⟨fun _ _ => ⟨0, 0, 0⟩, 0, 0⟩⟩

/-- The measure of the default theme with LeAnTeX's boxes. It is opaque: no proof can unfold
it. -/
opaque Measure.default : Measure

/-- A resolved position: a world point and an offset on the page in points. -/
structure Pos (K : Type) where
  /-- The world point. -/
  world : K × K
  /-- The offset on the page (`y` up). -/
  page : Rat × Rat := (0, 0)
  deriving DecidableEq, Repr

/-- Why a location or a part is not an exact position. -/
inductive Reason where
  /-- A point of a node's border: the renderer cuts the path at the outline. -/
  | border
  /-- An anchor that depends on the outline of the node's shape. -/
  | outline
  /-- The numbers of the picture are floating point. -/
  | floating
  /-- A turn that the field does not hold. -/
  | turn
  /-- An intersection that the picture core does not compute exactly in the field. -/
  | meet
  /-- A position by the length of a curve. -/
  | length
  /-- A raster image. -/
  | raster
  /-- The author declared the part an illustration. -/
  | declared (why : String)
  deriving DecidableEq, Repr

/-- True if the reason is a convention of drawing that every picture has: the part still counts as
exact. The other reasons make the part floating (`Picture.inexact`). -/
def Reason.conventional : Reason → Bool
  | .border | .outline => true
  | _ => false

/-- A resolved location: an exact position, or the authored coordinate (its names known) that the
renderer solves, with the reason. -/
inductive Loc (K : Type) where
  /-- An exact position. -/
  | exact (p : Pos K)
  /-- A coordinate left to the renderer. -/
  | deferred (why : Reason) (c : Coord K)
  deriving DecidableEq, Repr

/-- The exact position, if the location has one. -/
def Loc.pos? {K : Type} : Loc K → Option (Pos K)
  | .exact p => some p
  | .deferred .. => none

/-- The box of a node around its center, in points: its half width, its half height, and the
height of its center above the baseline of its text. -/
structure NodeBox where
  /-- The half width. -/
  halfWidth : Rat
  /-- The half height. -/
  halfHeight : Rat
  /-- The height of the center above the baseline. -/
  axis : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The offset of an anchor from the center of a box, for the anchors that the box alone gives. -/
def NodeBox.offset? (b : NodeBox) : Anchor → Option (Rat × Rat)
  | .center => some (0, 0)
  | .north => some (0, b.halfHeight)
  | .northEast => some (b.halfWidth, b.halfHeight)
  | .east => some (b.halfWidth, 0)
  | .southEast => some (b.halfWidth, -b.halfHeight)
  | .south => some (0, -b.halfHeight)
  | .southWest => some (-b.halfWidth, -b.halfHeight)
  | .west => some (-b.halfWidth, 0)
  | .northWest => some (-b.halfWidth, b.halfHeight)
  | .base => some (0, -b.axis)
  | .angle _ | .named _ => none

/-- The shape of a mark. -/
inductive Mark.Shape (K : Type) where
  /-- A path. -/
  | path (p : Path (Loc K))
  /-- A node: its center, its box, its outline and its text. -/
  | node (center : Loc K) (box : NodeBox) (shape : NodeShape) (text : String)
  /-- A text attached to the element `of`: on a path at a fraction of its length, or beside a
  node. -/
  | label (of : Name) (text : String) (side : Side) (pos : Rat)
  /-- A mark of geometry. -/
  | annot (a : Annot (Loc K))
  /-- A raster image between two corners. -/
  | raster (lo hi : Loc K) (image : Pixels)
  deriving DecidableEq, Repr

/-- A mark: one drawable of the resolved picture. -/
structure Mark (K : Type) where
  /-- The id: the element's name under the names of its scopes, or its number in its scope when it
  has no name. -/
  id : Name
  /-- The shape. -/
  shape : Mark.Shape K
  /-- The inherited style: the changes of the scopes and of the element in one, with the
  picture's named styles in place. The names left in `use` and the fields left `none` are the
  theme's. -/
  style : StyleDelta := {}
  /-- The layer. -/
  layer : Layer := .main
  /-- The transformation of the element's scopes, composed. -/
  xform : Xform K := {}
  /-- The ids of the scopes whose clips apply, from the outside in. -/
  clips : List Name := []
  /-- The declared reason, when a scope of the element is declared an illustration. -/
  illustration : Option String := none
  deriving DecidableEq, Repr

/-- A problem of a picture, found when it is resolved. A picture with a problem is not drawn under
`@[figure]`. -/
inductive Problem where
  /-- The element `at_` refers to a name that no earlier element has. -/
  | unknownName (at_ ref : Name)
  /-- Two elements have the name. -/
  | duplicateName (n : Name)
  /-- A modifier was applied to an element that it does not apply to. -/
  | misused (at_ : Name) (modifier : String)
  /-- A mark of geometry states a property that the exact coordinates do not have. -/
  | falseMark (at_ : Name) (what : String)
  /-- A named style refers to itself. -/
  | styleCycle (n : Name)
  deriving DecidableEq, Repr

/-- The problem in words. -/
def Problem.text : Problem → String
  | .unknownName a r => s!"{a} refers to {r}, which no earlier element names"
  | .duplicateName n => s!"two elements have the name {n}"
  | .misused a m => s!"{m} does not apply to {a}"
  | .falseMark a w => s!"{a} marks {w}, which the coordinates do not have"
  | .styleCycle n => s!"the style {n} refers to itself"

/-- What a name stands for in a resolved picture. -/
inductive Entry (K : Type) where
  /-- A node: its center, its box and its text. -/
  | node (center : Loc K) (box : NodeBox) (text : String)
  /-- A named coordinate. -/
  | coord (at_ : Loc K)
  /-- A named path. -/
  | path (p : Path (Loc K))
  /-- A scope. -/
  | scope
  deriving DecidableEq, Repr

/-- A resolved picture: its marks in the order of the picture, its names and its problems. -/
structure Resolved (K : Type) where
  /-- The marks, in the order of the picture. -/
  marks : List (Mark K) := []
  /-- The names, the latest first. -/
  names : List (Name × Entry K) := []
  /-- The problems, in the order found. -/
  problems : List Problem := []
  deriving DecidableEq, Repr

/-- The name without its last part. -/
def parent : Name → Name
  | .str p _ | .num p _ => p
  | .anonymous => .anonymous

/-- The entry that `n` refers to from inside the scope `scope`: the name under the scope, or under
one of the scopes around it, the innermost first. `fuel` bounds the depth of scopes. -/
def Resolved.find? {K : Type} (r : Resolved K) (n : Name) : Nat → Name → Option (Name × Entry K)
  | 0, _ => (r.names.lookup n).map (n, ·)
  | fuel + 1, scope =>
    match r.names.lookup (scope ++ n) with
    | some e => some (scope ++ n, e)
    | none => if unnamed scope then none else r.find? n fuel (parent scope)

/-- The depth of scopes that names are searched through. -/
def maxDepth : Nat := 64

/-- The center of the node, or the point of the coordinate, named `n` (a full name). -/
def Resolved.center? {K : Type} (r : Resolved K) (n : Name) : Option (Loc K) :=
  match r.names.lookup n with
  | some (.node c _ _) => some c
  | some (.coord c) => some c
  | _ => none

/-- The anchor `a` of the node named `n`, when its center is exact and its box alone gives the
anchor. -/
def Resolved.anchor? {K : Type} (r : Resolved K) (n : Name) (a : Anchor) : Option (Pos K) :=
  match r.names.lookup n with
  | some (.node (.exact p) box _) =>
    (box.offset? a).map fun d => { p with page := (p.page.1 + d.1, p.page.2 + d.2) }
  | some (.coord (.exact p)) => if a = .center then some p else none
  | _ => none

/-- The resolved path named `n`. -/
def Resolved.pathOf? {K : Type} (r : Resolved K) (n : Name) : Option (Path (Loc K)) :=
  match r.names.lookup n with
  | some (.path p) => some p
  | _ => none

/-- The text of the node named `n`. -/
def Resolved.textOf? {K : Type} (r : Resolved K) (n : Name) : Option String :=
  match r.names.lookup n with
  | some (.node _ _ t) => some t
  | _ => none

/-- The mark with the id `id`. -/
def Resolved.mark? {K : Type} (r : Resolved K) (id : Name) : Option (Mark K) :=
  r.marks.find? (·.id == id)

section Resolve

variable {K : Type} [Scalar K]

/-- The location of a coordinate in the resolved picture `r`, from inside the scope `scope`. The
kinds that need only arithmetic give exact positions. The others are left to the renderer. A name
that `r` does not have gives a deferred location; `Picture.resolve` reports it. -/
def Coord.eval (r : Resolved K) (scope : Name) : Coord K → Loc K
  | .pt p => .exact { world := p }
  | .anchor n a =>
    match r.find? n maxDepth scope with
    | some (full, e) =>
      match r.anchor? full a with
      | some p => .exact p
      | none =>
        let why := match e with
          | .node (.deferred w _) .. | .coord (.deferred w _) => w
          | _ => .outline
        .deferred why (.anchor full a)
    | none => .deferred .outline (.anchor n a)
  | .border n c => .deferred .border (.border n c)
  | .move c v =>
    match eval r scope c with
    | .exact p => .exact { p with world := vadd p.world v }
    | .deferred why _ => .deferred why (.move c v)
  | .shift c d =>
    match eval r scope c with
    | .exact p => .exact { p with page := (p.page.1 + d.1, p.page.2 + d.2) }
    | .deferred why _ => .deferred why (.shift c d)
  | .between a b t =>
    match eval r scope a, eval r scope b with
    | .exact p, .exact q =>
      .exact { world := vlerp p.world q.world t,
               page := (p.page.1 + t * (q.page.1 - p.page.1),
                        p.page.2 + t * (q.page.2 - p.page.2)) }
    | .deferred why _, _ | _, .deferred why _ => .deferred why (.between a b t)
  | .corner a b =>
    match eval r scope a, eval r scope b with
    | .exact p, .exact q => .exact { world := (p.world.1, q.world.2), page := (p.page.1, q.page.2) }
    | .deferred why _, _ | _, .deferred why _ => .deferred why (.corner a b)
  | .meet p q k => .deferred .meet (.meet p q k)
  | .along p t => .deferred .length (.along p t)

/-- An absolute coordinate resolves to itself, in every resolved picture and scope. -/
@[simp] theorem Coord.eval_pt (r : Resolved K) (scope : Name) (p : K × K) :
    (Coord.pt p).eval r scope = .exact { world := p } := rfl

/-- What a leaf inherits from its scopes. -/
structure Context (K : Type) where
  /-- The names of the scopes, as one name. -/
  scope : Name := .anonymous
  /-- The change of style of the scopes. -/
  style : StyleDelta := {}
  /-- The named styles, those of the innermost scope first. -/
  styles : List (Name × StyleDelta) := []
  /-- The transformation of the scopes. -/
  xform : Xform K := {}
  /-- The ids of the scopes with a clip. -/
  clips : List Name := []
  /-- The reason of a scope declared an illustration. -/
  illustration : Option String := none

/-- The name of a leaf (`Name.anonymous` for none). -/
def Leaf.name : Leaf K → Name
  | .path n .. | .node n .. | .coord n _ | .fit n .. | .annot n .. | .raster n .. => n
  | .misused _ l => l.name

/-- The id of an element in the scope `scope`: its name under the scope, or its number `i` in the
scope when it has no name. -/
def idOf (scope name : Name) (i : Nat) : Name :=
  if unnamed name then .num scope i else scope ++ name

/-- The id of label `k` of the element `id`. -/
def labelId (id : Name) (k : Nat) : Name := .num (.str id "label") k

/-- The ids of the marks of a leaf with the id `id`: the leaf, then its labels. A named
coordinate has no mark. -/
def Leaf.ids (id : Name) : Leaf K → List Name
  | .path _ _ _ labels => id :: (List.range labels.length).map (labelId id)
  | .node _ _ _ _ _ labels => id :: (List.range labels.length).map (labelId id)
  | .coord .. => []
  | .fit .. | .annot .. | .raster .. => [id]
  | .misused _ l => l.ids id

/-- The names that a leaf refers to. -/
def Leaf.refs : Leaf K → List Name
  | .path _ p _ _ => p.names ++ p.coords.flatMap Coord.refs
  | .node _ pos .. => pos.refs
  | .coord _ c => c.refs
  | .fit _ around .. => around
  | .annot _ a _ => a.coords.flatMap Coord.refs
  | .raster _ lo hi .. => lo.refs ++ hi.refs
  | .misused _ l => l.refs

/-- The box of a node with the text `text` in the style `st`, by the measure `m`. -/
def nodeBox (m : Measure) (st : StyleDelta) (text : String) : NodeBox :=
  if st.shape == some .dot then { halfWidth := m.dotRadius, halfHeight := m.dotRadius }
  else
    let t := m.text text st.textSize
    let sep := st.innerSep.getD m.innerSep
    let w := max (t.width + 2 * sep) (st.minSize.map (·.1) |>.getD 0)
    let h := max (t.height + t.depth + 2 * sep) (st.minSize.map (·.2) |>.getD 0)
    { halfWidth := w / 2, halfHeight := h / 2, axis := (t.height - t.depth) / 2 }

/-- True if the exact positions `a`, `v`, `b` (with no offset on the page) make a right angle at
`v`; true also when one of them is not such a position, which the renderer then draws as given. -/
def rightAngleOk : Loc K → Loc K → Loc K → Bool
  | .exact a, .exact v, .exact b =>
    a.page != (0, 0) || v.page != (0, 0) || b.page != (0, 0) ||
      Scalar.isZero (vdot (vsub a.world v.world) (vsub b.world v.world))
  | _, _, _ => true

/-- The resolved picture with the leaf `l` added: its marks, its name and its problems. `i` is
the number of the leaf in its scope. -/
def Resolved.addLeaf (m : Measure) (ctx : Context K) (i : Nat) (l : Leaf K) (r : Resolved K) :
    Resolved K :=
  let styles := ctx.styles
  let id := idOf ctx.scope l.name i
  let ev := Coord.eval r ctx.scope
  let style (d : StyleDelta) : StyleDelta := (d.over ctx.style).expand styles styles.length
  let mark (shape : Mark.Shape K) (d : StyleDelta) : Mark K :=
    let st := style d
    { id, shape, style := st, layer := st.layer.getD .main, xform := ctx.xform,
      clips := ctx.clips, illustration := ctx.illustration }
  let unknown := (l.refs.eraseDups.filter fun n => (r.find? n maxDepth ctx.scope).isNone).map
    (Problem.unknownName id)
  let dup := if !unnamed l.name && (r.names.lookup id).isSome then [Problem.duplicateName id]
    else []
  let named (e : Entry K) (r : Resolved K) : Resolved K :=
    if unnamed l.name then r else { r with names := (id, e) :: r.names }
  let r := { r with problems := r.problems ++ unknown ++ dup }
  let rec go : Leaf K → Resolved K
    | .path _ p st labels =>
      let q := p.map ev
      let ls := labels.zipIdx.map fun (lb, k) =>
        { mark (.label id lb.text lb.side lb.pos) {} with id := labelId id k }
      named (.path q) { r with marks := r.marks ++ mark (.path q) st :: ls }
    | .node _ pos text a st labels =>
      let box := nodeBox m (style st) text
      let center := match ev pos, box.offset? a with
        | .exact p, some d => Loc.exact { p with page := (p.page.1 - d.1, p.page.2 - d.2) }
        | .exact _, none => .deferred .outline pos
        | .deferred why c, _ => .deferred why c
      let ls := labels.zipIdx.map fun (lb, k) =>
        { mark (.label id lb.text lb.side 0) {} with id := labelId id k }
      named (.node center box text)
        { r with marks := r.marks ++ mark (.node center box (st.shape.getD .plain) text) st :: ls }
    | .coord _ c => named (.coord (ev c)) r
    | .fit _ around sep st =>
      -- the picture core computes the box around the named boxes; here the box is empty
      let center := Loc.deferred .outline (.anchor (around.headD .anonymous))
      let box : NodeBox := { halfWidth := sep, halfHeight := sep }
      named (.node center box "")
        { r with marks := r.marks ++ [mark (.node center box (st.shape.getD .rect) "") st] }
    | .annot _ a st =>
      let b := a.map ev
      let bad := match b with
        | .rightAngle x v y =>
          if rightAngleOk x v y then [] else [Problem.falseMark id "a right angle"]
        | _ => []
      { r with marks := r.marks ++ [mark (.annot b) st], problems := r.problems ++ bad }
    | .raster _ lo hi image =>
      { r with marks := r.marks ++ [mark (.raster (ev lo) (ev hi) image) {}] }
    | .misused modifier l =>
      let r' := go l
      { r' with problems := r'.problems ++ [.misused id modifier] }
  go l

/-- The context inside the scope `s`, which is element `i` of the scope of `ctx`. -/
def Context.enter (ctx : Context K) (s : Scope K) (i : Nat) : Context K :=
  let id := idOf ctx.scope s.name i
  { scope := if unnamed s.name then ctx.scope else id
    style := s.style.over ctx.style
    styles :=
      s.styles.map (fun (n, d) => (n, d.over ((ctx.styles.lookup n).getD {}))) ++ ctx.styles
    xform := ctx.xform.comp s.xform
    clips := if s.clip.isSome then ctx.clips ++ [id] else ctx.clips
    illustration := s.illustration <|> ctx.illustration }

mutual

/-- The resolved picture with the element `e` added (element `i` of its scope). -/
def Elem.resolveInto (m : Measure) (ctx : Context K) (i : Nat) : Elem K → Resolved K → Resolved K
  | .leaf l, r => r.addLeaf m ctx i l
  | .scope s body, r =>
    let r := if unnamed s.name then r
      else { r with names := (idOf ctx.scope s.name i, .scope) :: r.names }
    Elem.resolveListInto m (ctx.enter s i) 0 body r

/-- The resolved picture with the elements added, numbered from `i`. -/
def Elem.resolveListInto (m : Measure) (ctx : Context K) (i : Nat) : List (Elem K) → Resolved K → Resolved K
  | [], r => r
  | e :: es, r =>
    Elem.resolveListInto m ctx (i + 1) es (Elem.resolveInto m ctx i e r)

end

mutual

/-- The ids of the marks of an element (element `i` of the scope `scope`), in order. -/
def Elem.ids (scope : Name) (i : Nat) : Elem K → List Name
  | .leaf l => l.ids (idOf scope l.name i)
  | .scope s body =>
    Elem.idsList (if unnamed s.name then scope else idOf scope s.name i) 0 body

/-- The ids of the marks of the elements, numbered from `i`. -/
def Elem.idsList (scope : Name) (i : Nat) : List (Elem K) → List Name
  | [] => []
  | e :: es => Elem.ids scope i e ++ Elem.idsList scope (i + 1) es

end

end Resolve

end Picture

namespace Picture

open Lean (Name)

variable {K : Type} [Scalar K]

/-- The picture resolved by the measure `m`: one pass in the order of the picture. It is total. A
reference to a name that no earlier element has is a problem, not a guess. -/
def resolve (pic : Picture K) (m : Measure := .default) : Resolved K :=
  Elem.resolveListInto m { styles := pic.styles } 0 pic.elems {}

/-- The exact marks of the picture, in the order of the picture. -/
def marks (pic : Picture K) (m : Measure := .default) : List (Mark K) := (pic.resolve m).marks

/-- The problems of the picture. -/
def problems (pic : Picture K) (m : Measure := .default) : List Problem :=
  (pic.resolve m).problems

/-- The ids of the picture's marks, in order. It does not need the measure. -/
def ids (pic : Picture K) : List Name := Elem.idsList .anonymous 0 pic.elems

/-- The marks in the order of drawing: by layer, and in the order of the picture inside a layer.
-/
def drawOrder (pic : Picture K) (m : Measure := .default) : List (Mark K) :=
  let ms := pic.marks m
  let ranks := (ms.map (·.layer.rank)).foldl (fun acc k => if acc.contains k then acc else
    (acc.filter (· < k)) ++ k :: acc.filter (k < ·)) []
  ranks.flatMap fun k => ms.filter (·.layer.rank == k)

/-- The reasons that a location is floating. -/
def Loc.inexact : Loc K → List Reason
  | .exact _ => []
  | .deferred why _ => if why.conventional then [] else [why]

/-- The reasons that a mark is floating: its declared reason, floating numbers, a transformation
that the field does not hold, a raster, and each location left to the renderer for a reason that
is not a convention of drawing. -/
def Mark.inexact (mk : Mark K) : List Reason :=
  (mk.illustration.map Reason.declared).toList ++
  (if Scalar.floating K then [.floating] else []) ++
  (if mk.xform.exact then [] else [.turn]) ++
  match mk.shape with
  | .path p => p.coords.flatMap Loc.inexact
  | .node c .. => c.inexact
  | .label .. => []
  | .annot a => a.coords.flatMap Loc.inexact
  | .raster .. => [.raster]

/-- The floating parts of the picture: each mark that has a reason, with its reasons. A picture
with none is exact. It does not depend on the measure. -/
def inexact (pic : Picture K) : List (Name × List Reason) :=
  (pic.marks ⟨fun _ _ => ⟨0, 0, 0⟩, 0, 0⟩).filterMap fun mk =>
    let rs := mk.inexact
    if rs.isEmpty then none else some (mk.id, rs)

mutual

/-- The element with `f` applied to the element whose id is `id` (element `i` of the scope
`scope`). -/
def Elem.modifyAt (id : Name) (f : Elem K → Elem K) (scope : Name) (i : Nat) : Elem K → Elem K
  | .leaf l => if idOf scope l.name i == id then f (.leaf l) else .leaf l
  | .scope s body =>
    let own := idOf scope s.name i
    if !unnamed s.name && own == id then f (.scope s body)
    else .scope s (Elem.modifyListAt id f (if unnamed s.name then scope else own) 0 body)

/-- The elements with `f` applied to the element whose id is `id`, numbered from `i`. -/
def Elem.modifyListAt (id : Name) (f : Elem K → Elem K) (scope : Name) (i : Nat) :
    List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Elem.modifyAt id f scope i e :: Elem.modifyListAt id f scope (i + 1) es

end

/-- The picture with `f` applied to the element whose id is `id`: a leaf by the id of its mark, a
scope by its name. The animation layer changes one named element of a picture with it. -/
def modify (pic : Picture K) (id : Name) (f : Elem K → Elem K) : Picture K :=
  { pic with elems := Elem.modifyListAt id f .anonymous 0 pic.elems }

/-- The picture with the element whose id is `id` replaced by `e`. -/
def replace (pic : Picture K) (id : Name) (e : Elem K) : Picture K := pic.modify id fun _ => e

/-- The property that the marks of the picture are `ms m` for every measure `m`: a statement of
everything that the picture draws, glyphs excepted. -/
def Exactly (pic : Picture K) (ms : Measure → List (Mark K)) : Prop := ∀ m, pic.marks m = ms m

/-- `Picture.Exactly` unfolded. -/
theorem exactly_iff (pic : Picture K) (ms : Measure → List (Mark K)) :
    pic.Exactly ms ↔ ∀ m, pic.marks m = ms m := Iff.rfl

end Picture

/-- A theme: what the drawing takes that the picture leaves open. The package of themes gives the
palettes for light and dark surfaces, the metrics and the text style. -/
structure Picture.Theme where
  /-- The name. -/
  name : String := "default"
  /-- The named styles of the theme. -/
  styles : List (Lean.Name × Picture.StyleDelta) := []
  /-- The style that every element starts from. -/
  base : Picture.StyleDelta := {}
  /-- True if text is typeset by LeAnTeX; false for the single-stroke lettering. -/
  tex : Bool := true

/-- The drawing of the picture in a theme: the marks in drawing order, fitted to the page, with
colors, text, tips, decorations and patterns. It is tested code; no theorem speaks about it. -/
opaque Picture.render {K : Type} [Picture.Scalar K] [Exact.RealValue K] (pic : Picture K)
    (theme : Picture.Theme := {}) (m : Picture.Measure := .default) : Canvas.Shape

/-- The length on the page of the named path, as the renderer measures it. -/
opaque Picture.pathLength {K : Type} [Picture.Scalar K] [Exact.RealValue K] (pic : Picture K)
    (id : Lean.Name) (m : Picture.Measure := .default) : Option Float

/-- The point of the page at the fraction `t` of the length of the named path. -/
opaque Picture.pointAt {K : Type} [Picture.Scalar K] [Exact.RealValue K] (pic : Picture K)
    (id : Lean.Name) (t : Rat) (m : Picture.Measure := .default) : Option Point

/-- The box on the page of the mark with the id `id`. -/
opaque Picture.boundsOf {K : Type} [Picture.Scalar K] [Exact.RealValue K] (pic : Picture K)
    (id : Lean.Name) (m : Picture.Measure := .default) : Option Box

/-- The transformation from world coordinates to the page: the fit to the width, or the fixed
unit, with `y` turned down. -/
opaque Picture.viewTransform {K : Type} [Picture.Scalar K] [Exact.RealValue K] (pic : Picture K)
    (m : Picture.Measure := .default) : Affine

namespace Picture

open Lean (Name)

/-! ### Builders

Each builder gives an `Elem K`, so that a list of them is a `List (Elem K)` without a
coercion. -/

section Builders

variable {K : Type}

/-- The path `p`, stroked. -/
def draw (p : Path (Coord K)) : Elem K := .leaf (.path .anonymous p)

/-- The region of the path `p`, filled with the ink `i` and not stroked. -/
def fill (p : Path (Coord K)) (i : Ink := .accent 0) : Elem K :=
  .leaf (.path .anonymous p { fill := some (.flat i), width := some 0 })

/-- The segment from `a` to `b`. -/
def segment (a b : Coord K) : Elem K := draw (.segment a b)

/-- The open polyline through the coordinates. -/
def polyline (cs : List (Coord K)) : Elem K := draw (.polyline cs)

/-- The closed polygon with these vertices. -/
def polygon (cs : List (Coord K)) : Elem K := draw (.polygon cs)

/-- The circle about `center` through `through`. -/
def circle (center through : Coord K) : Elem K := draw (.circle center through)

/-- The rectangle with the opposite corners `a` and `b`. -/
def rect (a b : Coord K) : Elem K := draw (.rect a b)

/-- A line from `a` to `b`, cut at the border of each end that is a node. -/
def edge (a b : Coord K) : Elem K := draw (.segment (a.clipToward b) (b.clipToward a))

/-- An edge with an arrow tip at `b`. -/
def arrow (a b : Coord K) (tip : Tip := {}) : Elem K :=
  .leaf (.path .anonymous (.segment (a.clipToward b) (b.clipToward a))
    { tips := some { head := [tip] } })

/-- A loop at the node `n`, on the side `side`: a cubic curve from its border to its border. -/
def loop (n : Name) (side : Side := .above) (tip : Tip := {}) : Elem K :=
  let (dx, dy) := side.dir
  let t : Turn := match side with
    | .above => 1 / 4 | .left => 1 / 2 | .below => 3 / 4 | .right => 0
    | .aboveRight => 1 / 8 | .aboveLeft => 3 / 8 | .belowLeft => 5 / 8 | _ => 7 / 8
  let a : Coord K := .anchor n (.angle (t - 1 / 24))
  let b : Coord K := .anchor n (.angle (t + 1 / 24))
  .leaf (.path .anonymous
    (.segs [.move a, .cubic (.shift a (24 * dx + 12 * dy, 24 * dy - 12 * dx))
      (.shift b (24 * dx - 12 * dy, 24 * dy + 12 * dx)) b])
    { tips := some { head := [tip] } })

/-- A brace from `a` to `b`, on the left of that direction. -/
def brace (a b : Coord K) : Elem K :=
  .leaf (.path .anonymous (.segment a b) { decoration := some (.brace) })

/-- A node with the name `name` and the text `text` (LaTeX), at the origin until it is placed
(`Elem.pos`, `Elem.rightOf`, …). -/
def node [Scalar K] (name : Name) (text : String) : Elem K :=
  .leaf (.node name (.pt origin) text)

/-- A marker at `p`. -/
def dot (p : Coord K) : Elem K := .leaf (.node .anonymous p "" .center { shape := some .dot })

/-- The named coordinate `name` at `c`. -/
def coord (name : Name) (c : Coord K) : Elem K := .leaf (.coord name c)

/-- A frame named `name` around the named nodes. -/
def fit (name : Name) (around : List Name) (sep : Rat := 4) : Elem K :=
  .leaf (.fit name around sep)

/-- A mark of a right angle at `v` between the rays to `a` and to `b`. -/
def rightAngle (a v b : Coord K) : Elem K := .leaf (.annot .anonymous (.rightAngle a v b))

/-- A mark of the angle at `v` from the ray to `a` to the ray to `b`. -/
def angleMark (a v b : Coord K) (arcs : Nat := 1) : Elem K :=
  .leaf (.annot .anonymous (.angle a v b arcs))

/-- The corner mark of a pullback at the node `at_`, open toward `toward`. -/
def cornerMark (at_ toward : Coord K) : Elem K := .leaf (.annot .anonymous (.corner at_ toward))

/-- A scope with the elements `body`. -/
def scope (body : List (Elem K)) : Elem K := .scope {} body

/-- A state of an automaton: a node with a circle around it. -/
def state [Scalar K] (name : Name) (text : String) : Elem K :=
  .leaf (.node name (.pt origin) text .center { shape := some .circle })

end Builders

/-! ### Modifiers

A modifier that does not apply to an element gives the element marked `Leaf.misused`, which
`Picture.resolve` reports. -/

namespace Elem

variable {K : Type}

/-- The element with its style changed by `f`: the style of a leaf, or of a scope. -/
def mapStyle (f : StyleDelta → StyleDelta) : Elem K → Elem K
  | .leaf l => .leaf (go l)
  | .scope s body => .scope { s with style := f s.style } body
where
  /-- The leaf with its style changed. -/
  go : Leaf K → Leaf K
    | .path n p st ls => .path n p (f st) ls
    | .node n pos t a st ls => .node n pos t a (f st) ls
    | .fit n around sep st => .fit n around sep (f st)
    | .annot n a st => .annot n a (f st)
    | .misused m l => .misused m (go l)
    | l => .misused "a style" l

/-- The element with the change of style `d` on top of its own. -/
def style (e : Elem K) (d : StyleDelta) : Elem K := e.mapStyle d.over

/-- The element with the named style `n` applied. -/
def use (e : Elem K) (n : Name) : Elem K := e.mapStyle fun s => { s with use := s.use ++ [n] }

/-- The element with the name `n`. -/
def named (n : Name) : Elem K → Elem K
  | .leaf (.path _ p st ls) => .leaf (.path n p st ls)
  | .leaf (.node _ pos t a st ls) => .leaf (.node n pos t a st ls)
  | .leaf (.coord _ c) => .leaf (.coord n c)
  | .leaf (.fit _ around sep st) => .leaf (.fit n around sep st)
  | .leaf (.annot _ a st) => .leaf (.annot n a st)
  | .leaf (.raster _ lo hi image) => .leaf (.raster n lo hi image)
  | .leaf l => .leaf (.misused "a name" l)
  | .scope s body => .scope { s with name := n } body

/-- The element stroked in the ink `i`. -/
def stroke (e : Elem K) (i : Ink) : Elem K := e.style { stroke := some i }

/-- The element in accent `k`. -/
def accent (e : Elem K) (k : Nat) : Elem K := e.stroke (.accent k)

/-- The element in the faint ink. -/
def faint (e : Elem K) : Elem K := e.stroke .faint

/-- The element filled with the paint `p`. -/
def paint (e : Elem K) (p : Paint) : Elem K := e.style { fill := some p }

/-- The element tinted with the ink `i`. -/
def tint (e : Elem K) (i : Ink := .accent 0) : Elem K := e.paint (.flat i)

/-- The element hatched at the turn `angle`, the lines `sep` points apart. -/
def hatch (e : Elem K) (angle : Turn := 1 / 8) (sep : Rat := 5) (i : Ink := .ink) : Elem K :=
  e.paint (.hatch i angle sep)

/-- The element with a dashed line. -/
def dashed (e : Elem K) : Elem K := e.style { dash := some .dashed }

/-- The element with a dotted line. -/
def dotted (e : Elem K) : Elem K := e.style { dash := some .dotted }

/-- The element with a line of the width `w` points. -/
def width (e : Elem K) (w : Rat) : Elem K := e.style { width := some w }

/-- The element with the named style `thick` of the theme. -/
def thick (e : Elem K) : Elem K := e.use `thick

/-- The element with a double line. -/
def double (e : Elem K) (gap : Rat := 2) : Elem K := e.style { double := some gap }

/-- The element with the tips `t`. -/
def tips (e : Elem K) (t : Tips) : Elem K := e.style { tips := some t }

/-- The element on the layer `l`. -/
def onLayer (e : Elem K) (l : Layer) : Elem K := e.style { layer := some l }

/-- The node with the outline `s`. -/
def shape (e : Elem K) (s : NodeShape) : Elem K := e.style { shape := some s }

/-- The element with the text `text` attached: on a path at the fraction `pos` of its length, on
its left (`side`); beside a node. -/
def label (e : Elem K) (text : String) (side : Side := .auto) (pos : Rat := 1 / 2) : Elem K :=
  match e with
  | .leaf (.path n p st ls) =>
    .leaf (.path n p st (ls ++ [{ text, pos, side := if side = .auto then .left else side }]))
  | .leaf (.node n c t a st ls) => .leaf (.node n c t a st (ls ++ [{ text, side }]))
  | .leaf l => .leaf (.misused "a label" l)
  | e => e

/-- The path with its labels and its brace on the other side. -/
def mirror : Elem K → Elem K
  | .leaf (.path n p st ls) =>
    let flip : Side → Side
      | .left => .right | .right => .left | .above => .below | .below => .above | s => s
    let deco := st.decoration.map fun
      | .brace a m => .brace a (!m)
      | d => d
    .leaf (.path n p { st with decoration := deco }
      (ls.map fun l => { l with side := flip l.side }))
  | .leaf l => .leaf (.misused "mirror" l)
  | e => e

/-- The edge curved to the left by the fraction `t` of its length (to the right for a negative
fraction). -/
def bend (e : Elem K) (t : Rat := 1 / 5) : Elem K :=
  match e with
  | .leaf (.path n (.segs [.move a, .line b] rule) st ls) =>
    .leaf (.path n (.segs [.move a, .bend b t] rule) st ls)
  | .leaf l => .leaf (.misused "bend" l)
  | e => e

/-- The node with the anchor `a` of its box at `c`. -/
def pos (e : Elem K) (c : Coord K) (a : Anchor := .center) : Elem K :=
  match e with
  | .leaf (.node n _ t _ st ls) => .leaf (.node n c t a st ls)
  | .leaf l => .leaf (.misused "a position" l)
  | e => e

section Placement

variable [Scalar K]

/-- The node with its center `by_` world units to the right of the center of the node `of`. -/
def rightOf (e : Elem K) (of : Name) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.move (.anchor of) (by_, Scalar.ofRat 0))

/-- The node with its center `by_` world units to the left of the center of the node `of`. -/
def leftOf (e : Elem K) (of : Name) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.move (.anchor of) (-by_, Scalar.ofRat 0))

/-- The node with its center `by_` world units above the center of the node `of`. -/
def aboveOf (e : Elem K) (of : Name) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.move (.anchor of) (Scalar.ofRat 0, by_))

/-- The node with its center `by_` world units below the center of the node `of`. -/
def belowOf (e : Elem K) (of : Name) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.move (.anchor of) (Scalar.ofRat 0, -by_))

end Placement

/-- The node beside the node `of`, their borders `gap` points apart, whatever the scale of the
picture. -/
def beside (e : Elem K) (of : Name) (side : Side := .right) (gap : Rat := 12) : Elem K :=
  let (dx, dy) := side.dir
  let (to, own) : Anchor × Anchor := match side with
    | .right => (.east, .west) | .left => (.west, .east) | .above => (.north, .south)
    | .below => (.south, .north) | .aboveRight => (.northEast, .southWest)
    | .aboveLeft => (.northWest, .southEast) | .belowRight => (.southEast, .northWest)
    | .belowLeft => (.southWest, .northEast) | _ => (.center, .center)
  e.pos (.shift (.anchor of to) (gap * dx, gap * dy)) own

/-- The state marked as the start: a short arrow into it from the left. -/
def initial (e : Elem K) (text : String := "") : Elem K :=
  match e with
  | .leaf (.node n c t a st ls) =>
    .leaf (.node n c t a st (ls ++ [{ text, side := .left, pin := some 18, arrow := true }]))
  | .leaf l => .leaf (.misused "initial" l)
  | e => e

/-- The state marked as accepting: a double outline. -/
def accepting (e : Elem K) : Elem K := e.double

/-- The element inside a scope with the transformation `x`; a scope takes `x` after its own. -/
def xform (e : Elem K) (x : Xform K) : Elem K :=
  match e with
  | .scope s body => .scope { s with xform := x.comp s.xform } body
  | e => .scope { xform := x } [e]

/-- The element moved by the world vector `v`. -/
def shift (e : Elem K) (v : K × K) : Elem K := e.xform ⟨[.shift v]⟩

/-- The element turned by `t` about `about`. -/
def rotate [Scalar K] (e : Elem K) (t : Turn) (about : K × K := origin) : Elem K :=
  e.xform ⟨[.rotate t about]⟩

/-- The element scaled by `k` about the origin. -/
def scale (e : Elem K) (k : K) : Elem K := e.xform ⟨[.scale k k]⟩

/-- The element reflected in the line through `a` and `b`. -/
def reflect (e : Elem K) (a b : K × K) : Elem K := e.xform ⟨[.reflect a b]⟩

/-- The element in a scope where the named style `n` is changed by `d`. -/
def restyle (e : Elem K) (n : Name) (d : StyleDelta) : Elem K :=
  match e with
  | .scope s body => .scope { s with styles := (n, d) :: s.styles } body
  | e => .scope { styles := [(n, d)] } [e]

/-- The element clipped to the path `p`. -/
def clip (e : Elem K) (p : Path (Coord K)) : Elem K :=
  match e with
  | .scope s body => .scope { s with clip := some p } body
  | e => .scope { clip := some p } [e]

/-- The element declared an illustration, for the reason `why`. -/
def illustration (e : Elem K) (why : String) : Elem K :=
  match e with
  | .scope s body => .scope { s with illustration := some why } body
  | e => .scope { illustration := some why } [e]

end Elem

end Picture

end PILean
