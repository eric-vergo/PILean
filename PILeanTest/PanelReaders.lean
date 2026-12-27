/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean

/-!
# Readers of the elements of panels, for the tests

Functions that list what the elements of a panel are, so that a test can compare the list with the
data of the panel. The changes that the tests plant in a panel must change the list.

## Main definitions

* `shapes?`: the shapes of the elements of a panel of a `Diagram`.
* `drawnNodes`, `drawnEdges`: the nodes and the edges of a panel of a `Graph`.
* `drawnArrows`: the arrows of a panel of a `CommDiagram`, with their ends.
* `paths`: the paths and the clip paths of elements. `outlines`: those of a shape of the canvas.
-/

namespace PILeanTest.PanelReaders

open PILean PILean.Picture PILean.Diagram

/-! ### Shapes of a diagram -/

/-- The side of the point on which a text with the anchor at the point stands. -/
def sideOfAnchor? : Picture.Anchor → Option Diagram.Side
  | .center => some .center
  | .south => some .above
  | .north => some .below
  | .east => some .left
  | .west => some .right
  | .southEast => some .aboveLeft
  | .southWest => some .aboveRight
  | .northEast => some .belowLeft
  | .northWest => some .belowRight
  | _ => none

/-- The shape as a picture has it: the side of a text is `Side.drawn`, and the gap of a double line
is `PILean.Diagram.Shape.doubleGap`, in points. -/
def drawnShape : Shape → Shape
  | .text s p side => .text s p side.drawn
  | .path ps (.double _) => .path ps (.double PILean.Diagram.Shape.doubleGap)
  | s => s

/-- The point of a coordinate, when it is a point. -/
def point? : Coord Rat → Option Diagram.QPoint
  | .pt p => some p
  | _ => none

/-- The end of a segment that is a line to a point. -/
def lineTo? : Seg (Coord Rat) → Option Diagram.QPoint
  | .line c => point? c
  | _ => none

/-- The points of an open polyline, when the segments are one. -/
def points? : List (Seg (Coord Rat)) → Option (List Diagram.QPoint)
  | [] => some []
  | .move c :: ss => do
    let p ← point? c
    let ps ← ss.mapM lineTo?
    return p :: ps
  | _ => none

/-- The stroke of the body of an arrow with the style `st`. -/
def strokeOfLook (st : StyleDelta) : Stroke :=
  match st.double, st.dash with
  | some g, _ => .double g
  | none, some _ => .dashed
  | none, none => .solid

/-- The shape of a leaf, the inverse of `Shape.toLeaf`: `none` for a leaf that is no shape of a
diagram, for a coordinate that is not a point, for a rectangle with a corner at another place, and
for a leaf with a label. -/
def shapeOfLeaf? : Leaf Rat → Option Shape
  | .node _ (.pt p) t a st [] [] =>
    match st.shape with
    | none => (sideOfAnchor? a).map (.text t p)
    | some .dot => if t = "" ∧ a = .center then some (.dot p) else none
    | some _ => none
  | .path _ (.segs [.circle (.pt c) (.pt q) true] .nonzero) _ [] =>
    if q.2 = c.2 then some (.circle c (q.1 - c.1)) else none
  | .path _ (.segs ss .nonzero) st [] =>
    match points? ss with
    | none => none
    | some ps =>
      if st.use = ["every edge"] then some (.path ps (strokeOfLook st))
      else if st.join = some .round then
        match st.tips with
        | none => some (.polyline ps)
        | some t => if t = { head := [{}] } then some (.curvedArrow ps) else none
      else match ps with
        | [p, q] =>
          match st.tips with
          | none => some (.segment p q)
          | some t => if t = { head := [{}] } then some (.arrow p q) else none
        | [p, q, r, s, p'] =>
          if p' = p ∧ q = (r.1, p.2) ∧ s = (p.1, r.2) ∧ st.cap = some .square then some (.rect p r)
          else none
        | _ => none
  | _ => none

/-- The shapes of a list of elements, in order: `none` when an element is no shape of a diagram. -/
def shapes? : List (Elem Rat) → Option (List Shape)
  | [] => some []
  | .leaf l :: es => do return (← shapeOfLeaf? l) :: (← shapes? es)
  | .scope .. :: _ => none

/-- The point of the picture that a location is given by, when it is exact: the location is there or
at an offset on the page from it, as the center of the box of a text beside a point is. -/
def worldPoint? : Picture.SLoc Rat → Option Diagram.QPoint
  | .exact p => some p.world
  | .deferred .. => none

/-! ### Nodes and edges of a graph -/

/-- The nodes among the elements at exact points, in order: the name, the text and the point of
each. A node placed by another element is not among them. -/
def drawnNodes (es : List (Elem Rat)) : List (String × String × (Rat × Rat)) :=
  es.filterMap fun
    | .leaf (.node n (.pt p) t .center _ _ _) => some (n, t, p)
    | _ => none

/-- The node that a coordinate is at the border of, or an anchor of. -/
def nodeOf : Coord Rat → Option String
  | .border n _ | .anchor n _ => some n
  | _ => none

/-- The edges among the elements, in order: for each path from a node to a node, the names of the
two nodes, and whether it has an arrow tip at its end. -/
def drawnEdges (es : List (Elem Rat)) : List (String × String × Bool) :=
  es.filterMap fun
    | .leaf (.path _ (.segs (.move a :: ss) _) st _) =>
      match nodeOf a, ((ss.getLast?.map Seg.coords).bind List.getLast?).bind nodeOf with
      | some a, some b => some (a, b, !((st.tips.getD {}).head.isEmpty))
      | _, _ => none
    | _ => none

/-! ### Arrows of a commutative diagram -/

/-- True for the name of an object: it starts with `v`. -/
def isObject (s : String) : Bool := s.toList.head? == some 'v'

/-- True for the name of an arrow or of a piece of one: it starts with `a`, and has no `t`, as the
names of tips and tails have. -/
def isArrow (s : String) : Bool := s.toList.head? == some 'a' && !s.toList.contains 't'

/-- The part of a name before the first hyphen. -/
def baseName (s : String) : String := String.ofList (s.toList.takeWhile (· != '-'))

/-- The object that a coordinate is at, when it is the border or an anchor of one, or moved from
there on the page. -/
def objectAt? : Coord Rat → Option String
  | .border n _ => if isObject n then some n else none
  | .anchor n _ => if isObject n then some n else none
  | .nudge c _ => objectAt? c
  | _ => none

/-- The arrow that a path is of, and the object that its first line starts at. -/
def arrowStart? : Elem Rat → Option (String × String)
  | .leaf (.path n (.segs (.move c :: _)) ..) =>
    if isArrow n then (objectAt? c).map (baseName n, ·) else none
  | _ => none

/-- The end of a line. -/
def segEnd : Seg (Coord Rat) → Option (Coord Rat)
  | .line c | .quad _ c | .cubic _ _ c | .bend c _ | .outIn c .. => some c
  | _ => none

/-- The arrow that a path is of, and the object that its last line ends at. -/
def arrowEnd? : Elem Rat → Option (String × String)
  | .leaf (.path n (.segs ss) ..) =>
    if isArrow n then
      ((ss.getLast?.bind segEnd).bind objectAt?).map (baseName n, ·)
    else none
  | _ => none

/-- The arrows that a panel draws, in order: the name of each, the object that it starts at, and the
name and the object of the end that is at the same place of the list. -/
def drawnArrows (p : Picture.Panel Rat) :
    List ((String × String) × String × String) :=
  (p.body.filterMap arrowStart?).zip (p.body.filterMap arrowEnd?)

/-! ### Paths of a drawing -/

mutual

/-- The paths in an element, in order: those of its leaves, and the clip paths of its scopes. -/
def paths {K : Type} : Elem K → List (Picture.Path (Coord K))
  | .leaf l => leafPaths l
  | .scope s body => s.clip.toList ++ pathsList body
where
  /-- The path of a leaf that is one. -/
  leafPaths : Leaf K → List (Picture.Path (Coord K))
    | .path _ p _ _ => [p]
    | .misused _ l => leafPaths l
    | _ => []

/-- The paths in a list of elements, in order. -/
def pathsList {K : Type} : List (Elem K) → List (Picture.Path (Coord K))
  | [] => []
  | e :: es => paths e ++ pathsList es

end

/-- The outlines of a shape as the canvas draws them, nested at most `fuel` deep: the paths and the
clip paths, under the transformation `m` and those of their groups. -/
def outlinesAt : Nat → Affine → Canvas.Shape → List Outline
  | 0, _, _ => []
  | fuel + 1, m, s => match s with
    | .path p .. => [p.transform m]
    | .text .. => []
    | .group children t _ clip _ =>
      (clip.map (·.transform (m.comp t))).toList ++
        children.toList.flatMap (outlinesAt fuel (m.comp t))
    | .tagged _ child => outlinesAt fuel m child

/-- The outlines of a shape as the canvas draws them (`outlinesAt`). -/
def outlines (s : Canvas.Shape) : List Outline := outlinesAt 256 Affine.id s

end PILeanTest.PanelReaders
