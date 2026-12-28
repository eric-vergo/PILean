/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Basic

/-!
# Builders and modifiers of the elements of a picture

Every builder (`node`, `dot`, `segment`, `circle`, `arrow`, `scope`, …) gives an `Elem K`, so a
list of them is a `List (Elem K)` without a coercion. Every modifier is a function on `Elem K`,
used with `|>.`:

```
[ node "P" "$P$",
  node "A" "$A$" |>.rightOf "P" 2,
  arrow "P" "A" |>.label "$f$" |>.dashed ]
```

A modifier that does not apply to an element (a bend of a node, a label of a scope, the style of
a node on a path) is never dropped: the element is marked (`Leaf.misused`, `Scope.misused`), and
`Picture.plan` reports the problem `misused`.

The modifiers apply in the order written, with these rules:

* A modifier that moves, clips, restyles or fades an element that is not a scope puts it in a
  scope (a wrapper). A modifier of the element itself (`named`, `label`, `pin`, `pos`, `rightOf`,
  `beside`, `bend`, `mirror`, `part`, and every style) applied afterwards reaches the element
  inside its wrappers. So `node "A" "a" |>.shift v |>.named "B"` names the node.
* A transformation after a clip moves the clipped element and the clip region together. A clip
  after a transformation clips the moved element to a region in the coordinates around it.
* A transformation of an element that is not a scope (`shift`, `rotate`, `scale`, `scaleXY`,
  `reflect`, `matrix`, `placedAt`) moves the whole element. An end that the element takes from a
  name (the center or an anchor of a node, a named coordinate, a meeting point, a point along a
  named path) moves with it: the end is the named location under the transformation. So
  `segment "a" "b" |>.shift v` is the segment between the two named points, moved by `v`.
* An end that is not an exact position cannot be moved, and the transformation is then the
  problem `misused`: a cut at the border of a node (an arrow between two nodes: the nodes decide
  it), an anchor on a curved outline, a point of a fitted box, a floating location, and every
  named end under a rotation that the field does not hold. So are the outline of a named element
  (`Path.ofName`) and a box that fits around elements (`fit`) in a transformed element.
* On a scope that the author made (`scope [...]`), a style is inherited by its elements, `named`
  names the scope, and `label`, `pin`, `pos`, the placements, `bend`, `mirror` and `part` are
  problems. A transformation of such a scope is a transformation of its coordinates: inside the
  scope a name keeps its place, as in TikZ, so `scope [segment "a" "b"] |>.shift v` draws the
  segment between the two named points where they are.

A small picture that is used again is a Lean function that gives an element. A repetition is
`List.map`.

## Main definitions

* Builders: `draw`, `fill`, `segment`, `polyline`, `polygon`, `circle`, `ellipse`, `rect`, `disk`,
  `edge`, `arrow`, `loop`, `brace`, `grid`, `node`, `dot`, `state`, `coord`, `fit`, `raster`,
  `rightAngle`, `angleMark`, `cornerMark`, `scope`.
* Styles: `Elem.style`, `use`, `stroke`, `accent`, `faint`, `paint`, `tint`, `hatch`, `shade`,
  `dashed`, `dotted`, `dash`, `width`, `thick`, `thin`, `double`, `halo`, `rounded`, `cap`, `join`,
  `opacity`, `fillOpacity`, `shadow`, `tips`, `shorten`, `trim`, `decorate`, `onLayer`, `evenOdd`.
* Nodes: `Elem.shape`, `pos`, `rightOf`, `leftOf`, `aboveOf`, `belowOf`, `beside`, `label`, `pin`,
  `initial`, `accepting`, `innerSep`, `outerSep`, `minSize`, `textSize`, `textInk`, `textWidth`,
  `part`.
* Paths: `Elem.label`, `mirror`, `bend`.
* Scopes: `Elem.named`, `xform`, `shift`, `rotate`, `scale`, `scaleXY`, `reflect`, `matrix`,
  `placedAt`, `restyle`, `clip`, `clipOut`, `groupOpacity`, `illustration`.
-/

namespace PILean.Picture

open Vec

/-! ### Builders -/

section Builders

variable {K : Type}

/-- The path `p`, stroked. -/
def draw (p : Path (Coord K)) : Elem K := .leaf (.path "" p)

/-- The region of the path `p`, filled with the ink `i` and not stroked. -/
def fill (p : Path (Coord K)) (i : Ink := .accent 0) : Elem K :=
  .leaf (.path "" p { fill := some (.flat i), stroked := some false })

/-- The segment from `a` to `b`. -/
def segment (a b : Coord K) : Elem K := draw (.segment a b)

/-- The open polyline through the coordinates. -/
def polyline (cs : List (Coord K)) : Elem K := draw (.polyline cs)

/-- The closed polygon with these vertices. -/
def polygon (cs : List (Coord K)) : Elem K := draw (.polygon cs)

/-- The circle about `center` through `through`. -/
def circle (center through : Coord K) : Elem K := draw (.circle center through)

/-- The ellipse about `center` with the conjugate radii to `a` and to `b`. -/
def ellipse (center a b : Coord K) : Elem K := draw (.ellipse center a b)

/-- The rectangle with the opposite corners `a` and `b` (`Path.rect`): with two points as
corners, it turns with its scope. -/
def rect (a b : Coord K) : Elem K := draw (.rect a b)

/-- The circle about the coordinate `center` with the radius `r`. -/
def disk [Scalar K] (center : Coord K) (r : K) : Elem K := draw (.disk center r)

/-- A line from `a` to `b`, cut at the border of each end that is a node. -/
def edge (a b : Coord K) : Elem K :=
  .leaf (.path "" (.segment (a.clipToward b) (b.clipToward a)) { use := ["every edge"] })

/-- An edge with an arrow tip at `b`. -/
def arrow (a b : Coord K) (tip : Tip := {}) : Elem K :=
  .leaf (.path "" (.segment (a.clipToward b) (b.clipToward a))
    { use := ["every edge"], tips := some { head := [tip] } })

/-- The turn of the direction of a side; a quarter turn up for `center` and `auto`. -/
def Side.turn : Side → Turn
  | .right => 0 | .aboveRight => 1 / 8 | .above => 1 / 4 | .aboveLeft => 3 / 8
  | .left => 1 / 2 | .belowLeft => 5 / 8 | .below => 3 / 4 | .belowRight => 7 / 8
  | .center | .auto => 1 / 4

/-- A loop at the node `n`, on the side `side`: a cubic curve from its border to its border, with
an arrow tip at its end. The loop goes clockwise, so a label on its left is outside it. -/
def loop (n : String) (side : Side := .above) (tip : Tip := {}) : Elem K :=
  let (dx, dy) := (if side = .center ∨ side = .auto then Side.above else side).dir
  let t := side.turn
  let a : Coord K := .anchor n (.angle (t + 1 / 24))
  let b : Coord K := .anchor n (.angle (t - 1 / 24))
  .leaf (.path ""
    (.segs [.move a, .cubic (.nudge a (28 * dx - 14 * dy, 28 * dy + 14 * dx))
      (.nudge b (28 * dx + 14 * dy, 28 * dy - 14 * dx)) b])
    { use := ["every edge"], tips := some { head := [tip] } })

/-- A brace from `a` to `b`, on the left of that direction. -/
def brace (a b : Coord K) : Elem K :=
  .leaf (.path "" (.segment a b) { decoration := some { kind := .brace, amplitude := 5 } })

/-- A node with the name `name` and the text `text` (LaTeX), at the origin until it is placed
(`Elem.pos`, `Elem.rightOf`, …). -/
def node [Scalar K] (name : String) (text : String) : Elem K :=
  .leaf (.node name (.pt origin) text)

/-- A marker at `p`. -/
def dot (p : Coord K) : Elem K := .leaf (.node "" p "" .center { shape := some .dot })

/-- A state of an automaton: a node with a circle around it. -/
def state [Scalar K] (name : String) (text : String) : Elem K :=
  .leaf (.node name (.pt origin) text .center { shape := some .circle })

/-- The named coordinate `name` at `c`. -/
def coord (name : String) (c : Coord K) : Elem K := .leaf (.coord name c)

/-- A frame named `name` around the named nodes, coordinates and paths, with `sep` points of room. -/
def fit (name : String) (around : List String) (sep : Rat := 4) : Elem K :=
  .leaf (.fit name around sep)

/-- A raster image between the corners `lo` and `hi`. -/
def raster (lo hi : Coord K) (image : Pixels) : Elem K := .leaf (.raster "" lo hi image)

/-- A mark of a right angle at `v` between the rays to `a` and to `b`. The picture has a problem
when the exact coordinates do not make a right angle. -/
def rightAngle (a v b : Coord K) : Elem K := .leaf (.annot "" (.rightAngle a v b))

/-- A mark of the angle at `v` from the ray to `a` to the ray to `b`. -/
def angleMark (a v b : Coord K) (arcs : Nat := 1) : Elem K :=
  .leaf (.annot "" (.angle a v b arcs))

/-- The corner mark of a pullback at the node `at_`, open toward `toward`. -/
def cornerMark (at_ toward : Coord K) : Elem K := .leaf (.annot "" (.corner at_ toward))

/-- A scope with the elements `body`. -/
def scope (body : List (Elem K)) : Elem K := .scope {} body

/-- The lines of a grid from `lo` to `hi`, `count.1` steps wide and `count.2` steps high, as a
scope of segments. -/
def grid [Scalar K] (lo hi : Rat × Rat) (count : Nat × Nat) : Elem K :=
  let pt (x y : Rat) : Coord K := .pt (Scalar.ofRat x, Scalar.ofRat y)
  let xs := (List.range (count.1 + 1)).map fun (i : Nat) =>
    let x : Rat := lo.1 + (hi.1 - lo.1) * (i : Rat) / ((max count.1 1 : Nat) : Rat)
    segment (pt x lo.2) (pt x hi.2)
  let ys := (List.range (count.2 + 1)).map fun (j : Nat) =>
    let y : Rat := lo.2 + (hi.2 - lo.2) * (j : Rat) / ((max count.2 1 : Nat) : Rat)
    segment (pt lo.1 y) (pt hi.1 y)
  .scope {} (xs ++ ys)

end Builders

/-! ### Modifiers -/

namespace Elem

variable {K : Type}

mutual

/-- The element with `f` applied to the element inside its wrappers: a scope that a modifier made
around one element (to move it, to clip it) is passed through. -/
def onElement (f : Elem K → Elem K) : Elem K → Elem K
  | .leaf l => f (.leaf l)
  | .scope s body => if s.wrapper then .scope s (onFirst f body) else f (.scope s body)

/-- The elements with `f` applied to the first one, inside its wrappers. -/
def onFirst (f : Elem K → Elem K) : List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => onElement f e :: es

end

/-- The scope marked with a modifier that does not apply to a scope. -/
def scopeMisused (m : String) (s : Scope K) (body : List (Elem K)) : Elem K :=
  .scope { s with misused := s.misused ++ [m] } body

/-- The leaf with its style changed by `f`; a leaf without a style is marked `misused`. -/
def mapStyle.go (f : StyleDelta → StyleDelta) : Leaf K → Leaf K
  | .path n p st ls => .path n p (f st) ls
  | .node n pos t a st ls ps => .node n pos t a (f st) ls ps
  | .fit n around sep st => .fit n around sep (f st)
  | .annot n a st => .annot n a (f st)
  | .misused m l => .misused m (mapStyle.go f l)
  | l => .misused "a style" l

/-- The element with its style changed by `f`: the style of a leaf (inside its wrappers), or the
style that the elements of a scope inherit. -/
def mapStyle (f : StyleDelta → StyleDelta) (e : Elem K) : Elem K :=
  e.onElement fun
    | .leaf l => .leaf (mapStyle.go f l)
    | .scope s body => .scope { s with style := f s.style } body

/-- The element with the change of style `d` on top of its own. -/
def style (e : Elem K) (d : StyleDelta) : Elem K := e.mapStyle d.over

/-- The node with the change of style `d`, which is of nodes only: on a path it is the problem
`misused`. The nodes of a scope inherit it. -/
def nodeStyle (e : Elem K) (d : StyleDelta) : Elem K :=
  e.onElement fun
    | .leaf (.node n pos t a st ls ps) => .leaf (.node n pos t a (d.over st) ls ps)
    | .leaf (.fit n around sep st) => .leaf (.fit n around sep (d.over st))
    | .leaf l => .leaf (.misused "the style of a node" l)
    | .scope s body => .scope { s with style := d.over s.style } body

/-- The path with the change of style `d`, which is of paths only: on a node it is the problem
`misused`. The paths of a scope inherit it. -/
def pathStyle (e : Elem K) (d : StyleDelta) : Elem K :=
  e.onElement fun
    | .leaf (.path n p st ls) => .leaf (.path n p (d.over st) ls)
    | .leaf l => .leaf (.misused "the style of a path" l)
    | .scope s body => .scope { s with style := d.over s.style } body

/-- The element with the named style `n` applied. -/
def use (e : Elem K) (n : String) : Elem K := e.mapStyle fun s => { s with use := s.use ++ [n] }

/-- The leaf with the name `n`. -/
def setName (n : String) : Leaf K → Leaf K
  | .path _ p st ls => .path n p st ls
  | .node _ pos t a st ls ps => .node n pos t a st ls ps
  | .coord _ c => .coord n c
  | .fit _ around sep st => .fit n around sep st
  | .annot _ a st => .annot n a st
  | .raster _ lo hi image => .raster n lo hi image
  | .misused m l => .misused m (setName n l)

/-- The element with the name `n`: the element inside its wrappers, or the scope. -/
def named (e : Elem K) (n : String) : Elem K :=
  e.onElement fun
    | .leaf l => .leaf (setName n l)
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

/-- The element filled with the pattern `p` in the ink `i`. -/
def pattern (e : Elem K) (p : Pattern) (i : Ink := .ink) : Elem K := e.paint (.pattern p i)

/-- The element filled with the shading `s`. -/
def shade (e : Elem K) (s : Shading) : Elem K := e.paint (.shade s)

/-- The element with a dashed line. -/
def dashed (e : Elem K) : Elem K := e.style { dash := some (.dashed) }

/-- The element with a dotted line. -/
def dotted (e : Elem K) : Elem K := e.style { dash := some (.dotted) }

/-- The element with the dash pattern `d`. -/
def dash (e : Elem K) (d : Dash) : Elem K := e.style { dash := some d }

/-- The element with a line of the width `w` points. -/
def width (e : Elem K) (w : Rat) : Elem K := e.style { width := some w }

/-- The element with the named style `thick` of the theme. -/
def thick (e : Elem K) : Elem K := e.use "thick"

/-- The element with the named style `thin` of the theme. -/
def thin (e : Elem K) : Elem K := e.use "thin"

/-- The element with a double line. -/
def double (e : Elem K) (gap : Rat := 2) : Elem K := e.style { double := some gap }

/-- The element with a line of the page's color under its line, so that it crosses over the lines
below it. -/
def halo (e : Elem K) (w : Rat := 4) : Elem K := e.style { halo := some w }

/-- The element with rounded corners of the radius `r` points. -/
def rounded (e : Elem K) (r : Rat := 3) : Elem K := e.style { rounded := some r }

/-- The element with the line ends `c`. -/
def cap (e : Elem K) (c : LineCap) : Elem K := e.style { cap := some c }

/-- The element with the line corners `j`, and the miter limit `limit` when it is given. -/
def join (e : Elem K) (j : LineJoin) (limit : Option Rat := none) : Elem K :=
  e.style { join := some j, miterLimit := limit }

/-- The element with the opacity `o` of its line and its fill. -/
def opacity (e : Elem K) (o : Rat) : Elem K := e.style { opacity := some o }

/-- The element without a line: its outline is not drawn. -/
def noStroke (e : Elem K) : Elem K := e.style { stroked := some false }

/-- The element with the opacity `o` of its line alone. -/
def strokeOpacity (e : Elem K) (o : Rat) : Elem K := e.style { strokeOpacity := some o }

/-- The element with the opacity `o` of its fill alone. -/
def fillOpacity (e : Elem K) (o : Rat) : Elem K := e.style { fillOpacity := some o }

/-- The element with a shadow. -/
def shadow (e : Elem K) (s : Shadow := {}) : Elem K := e.style { shadow := some s }

/-- The element with the tips `t`. -/
def tips (e : Elem K) (t : Tips) : Elem K := e.pathStyle { tips := some t }

/-- The path with the lengths `start` and `end_`, in points, cut from its ends. A path that is not
longer than the two together is a problem of the drawing. -/
def shorten (e : Elem K) (start end_ : Rat) : Elem K :=
  e.pathStyle { shorten := some (start, end_) }

/-- The path drawn from the fraction `from_` to the fraction `to` of its length. Each subpath of a
path is cut by itself. For two equal fractions nothing is drawn, which is the start of a path that
grows; when `from_` is greater than `to`, the drawing has a problem. -/
def trim (e : Elem K) (from_ to : Rat) : Elem K := e.pathStyle { trim := some (from_, to) }

/-- The path with the decoration `d`. -/
def decorate (e : Elem K) (d : Decoration) : Elem K := e.pathStyle { decoration := some d }

/-- The element on the layer `l`. -/
def onLayer (e : Elem K) (l : Layer) : Elem K := e.style { layer := some l }

/-- The element filled by the even-odd rule. -/
def evenOdd (e : Elem K) : Elem K := e.style { fillRule := some .evenOdd }

/-- The node with the outline `s`. -/
def shape (e : Elem K) (s : NodeShape) : Elem K := e.nodeStyle { shape := some s }

/-- The node with `sep` points of room between its text and its outline. -/
def innerSep (e : Elem K) (sep : Rat) : Elem K := e.nodeStyle { innerSep := some sep }

/-- The node with `sep` points of room between its outline and what is attached to it. -/
def outerSep (e : Elem K) (sep : Rat) : Elem K := e.nodeStyle { outerSep := some sep }

/-- The element with text of the size `size` points. -/
def textSize (e : Elem K) (size : Rat) : Elem K := e.style { textSize := some size }

/-- The element with text in the ink `i`. -/
def textInk (e : Elem K) (i : Ink) : Elem K := e.style { textInk := some i }

/-- The node with the least width `w` and the least height `h`. -/
def minSize (e : Elem K) (w h : Rat) : Elem K := e.nodeStyle { minSize := some (w, h) }

/-- The node with its text broken into lines of the width `w`, which are flush left, centered, flush
right or justified. An engine that is not a typesetter sets the text in one line. -/
def textWidth (e : Elem K) (w : Rat) (align : TextAlign := .left) : Elem K :=
  e.nodeStyle { textWidth := some w, textAlign := some align }

/-- The element with the text `text` attached: on a path at the fraction `pos` of its length, on
its left (`side`); beside a node. A label with the side `auto` keeps it: the renderer puts it on
the left of the path, or on the right when the decoration of the path is mirrored, so that the
label of a brace stands at the point of the brace whatever the order of the modifiers. On a
scope it is the problem `misused`. -/
def label (e : Elem K) (text : String) (side : Side := .auto) (pos : Rat := 1 / 2)
    (sloped : Bool := false) : Elem K :=
  e.onElement fun
    | .leaf (.path n p st ls) =>
      .leaf (.path n p st (ls ++ [{ text, pos, sloped, side }]))
    | .leaf (.node n c t a st ls ps) => .leaf (.node n c t a st (ls ++ [{ text, side }]) ps)
    | .leaf l => .leaf (.misused "a label" l)
    | .scope s body => scopeMisused "a label" s body

/-- The node with the text `text` at the distance `length` points on the side `side`, and a line
to the node. -/
def pin (e : Elem K) (text : String) (side : Side := .above) (length : Rat := 18)
    (arrow : Bool := false) : Elem K :=
  e.onElement fun
    | .leaf (.node n c t a st ls ps) =>
      .leaf (.node n c t a st (ls ++ [{ text, side, pin := some length, arrow }]) ps)
    | .leaf l => .leaf (.misused "a pin" l)
    | .scope s body => scopeMisused "a pin" s body

/-- The side on the other side of a path. The side `auto` of a label of a path is its left, so
its other side is the right. -/
def flipSide : Side → Side
  | .left | .auto => .right | .right => .left | .above => .below | .below => .above | s => s

/-- The path with the labels and the decoration that it has now on the other side. A path that has
none of the two is a problem of the picture. -/
def mirror (e : Elem K) : Elem K :=
  e.onElement fun
    | .leaf (.path n p st ls) =>
      if st.decoration.isNone && ls.isEmpty then
        .leaf (.misused "mirror (the path has no label and no decoration here)" (.path n p st ls))
      else
      let deco := st.decoration.map fun d => { d with mirror := !d.mirror }
      .leaf (.path n p { st with decoration := deco }
        (ls.map fun l => { l with side := flipSide l.side }))
    | .leaf l => .leaf (.misused "mirror" l)
    | .scope s body => scopeMisused "mirror" s body

/-- The edge curved to the left by the fraction `t` of its length (to the right for a negative
fraction). -/
def bend (e : Elem K) (t : Rat := 1 / 5) : Elem K :=
  e.onElement fun
    | .leaf (.path n (.segs [.move a, .line b] rule) st ls) =>
      .leaf (.path n (.segs [.move a, .bend b t] rule) st ls)
    | .leaf l => .leaf (.misused "bend" l)
    | .scope s body => scopeMisused "bend" s body

/-- The node with the anchor `a` of its box at `c`. -/
def pos (e : Elem K) (c : Coord K) (a : Anchor := .center) : Elem K :=
  e.onElement fun
    | .leaf (.node n _ t _ st ls ps) => .leaf (.node n c t a st ls ps)
    | .leaf l => .leaf (.misused "a position" l)
    | .scope s body => scopeMisused "a position" s body

/-- The node with the change of style `d` for the part `part` of its text. -/
def part (e : Elem K) (part : String) (d : StyleDelta) : Elem K :=
  e.onElement fun
    | .leaf (.node n c t a st ls ps) => .leaf (.node n c t a st ls (ps ++ [(part, d)]))
    | .leaf l => .leaf (.misused "a part" l)
    | .scope s body => scopeMisused "a part" s body

section Placement

variable [Scalar K]

/-- The node with its center `by_` world units to the right of the center of the node `of`. -/
def rightOf (e : Elem K) (of : String) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.shift (.anchor of) (by_, Scalar.ofRat 0))

/-- The node with its center `by_` world units to the left of the center of the node `of`. -/
def leftOf (e : Elem K) (of : String) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.shift (.anchor of) (-by_, Scalar.ofRat 0))

/-- The node with its center `by_` world units above the center of the node `of`. -/
def aboveOf (e : Elem K) (of : String) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.shift (.anchor of) (Scalar.ofRat 0, by_))

/-- The node with its center `by_` world units below the center of the node `of`. -/
def belowOf (e : Elem K) (of : String) (by_ : K := Scalar.ofRat 1) : Elem K :=
  e.pos (.shift (.anchor of) (Scalar.ofRat 0, -by_))

end Placement

/-- The node beside the node `of`, their borders `gap` points apart, whatever the scale of the
picture. -/
def beside (e : Elem K) (of : String) (side : Side := .right) (gap : Rat := 12) : Elem K :=
  let (dx, dy) := side.dir
  let (to, own) := side.anchors
  e.pos (.nudge (.anchor of to) (gap * dx, gap * dy)) own

/-- The state marked as the start: a short arrow into it from the left. -/
def initial (e : Elem K) (text : String := "") : Elem K :=
  e.pin text .left 18 true

/-- The state marked as accepting: a double outline. -/
def accepting (e : Elem K) : Elem K := e.double

/-- The element under the transformation `x`: a scope takes `x` after its own transformation, so
its clip moves with it; another element is put in a scope, a wrapper. The transformation of a
wrapper moves the whole element, its ends that are given by names too (`Ctx.named`); the
transformation of a scope that the author made is of its coordinates, and a name inside keeps
its place. -/
def xform (e : Elem K) (x : Xform K) : Elem K :=
  match e with
  | .scope s body => .scope { s with xform := x.comp s.xform } body
  | e => .scope { xform := x, wrapper := true } [e]

/-- The element moved by the world vector `v`. An element that is not a scope moves as a whole:
an end given by a name is the named location moved by `v`. An end that is not an exact position
(a cut at the border of a node, as in an arrow between two nodes) cannot be moved: the problem
`misused`. -/
def shift (e : Elem K) (v : K × K) : Elem K := e.xform ⟨[.shift v]⟩

/-- The element turned by `t` about `about`. An element that is not a scope turns as a whole, its
ends that are given by names too (`Elem.shift`); when the field does not hold the turn, a named
end cannot be turned: the problem `misused`. -/
def rotate [Scalar K] (e : Elem K) (t : Turn) (about : K × K := origin) : Elem K :=
  e.xform ⟨[.rotate t about]⟩

/-- The element scaled by `k` about the origin. An element that is not a scope is scaled as a
whole, its ends that are given by names too (`Elem.shift`). -/
def scale (e : Elem K) (k : K) : Elem K := e.xform ⟨[.scale k k]⟩

/-- The element scaled by `sx` and `sy` about the origin. -/
def scaleXY (e : Elem K) (sx sy : K) : Elem K := e.xform ⟨[.scale sx sy]⟩

/-- The element reflected in the line through `a` and `b`. -/
def reflect (e : Elem K) (a b : K × K) : Elem K := e.xform ⟨[.reflect a b]⟩

/-- The element under the linear map with the matrix `(a c; b d)`. -/
def matrix (e : Elem K) (a b c d : K) : Elem K := e.xform ⟨[.matrix a b c d]⟩

/-- The element in a scope whose origin is at the coordinate `c`. An element that is not a scope
moves as a whole, its ends that are given by names too (`Elem.shift`). A transformation after it
moves the place too. When `c` takes a location from a name, only a translation can move it, and
another transformation after it is a problem of the picture. -/
def placedAt (e : Elem K) (c : Coord K) : Elem K := e.xform ⟨[.origin c]⟩

/-- The element in a scope where the named style `n` is changed by `d`. When nothing in the element
uses this style, the picture has a problem. -/
def restyle (e : Elem K) (n : String) (d : StyleDelta) : Elem K :=
  match e with
  | .scope s body => .scope { s with styles := (n, d) :: s.styles } body
  | e => .scope { styles := [(n, d)], wrapper := true } [e]

/-- The element as it is now, clipped to the path `p` (or to its outside when `inverse`), in the
coordinates around the element: a transformation applied before does not move the clip region,
and a transformation applied after moves the clipped element and the region together. -/
def clipWith (e : Elem K) (p : Path (Coord K)) (inverse : Bool) : Elem K :=
  match e with
  | .scope s body =>
    if s.xform.steps.isEmpty && s.clip.isNone then
      .scope { s with clip := some p, clipInverse := inverse } body
    else .scope { clip := some p, clipInverse := inverse, wrapper := true } [.scope s body]
  | e => .scope { clip := some p, clipInverse := inverse, wrapper := true } [e]

/-- The element clipped to the path `p` (`Elem.clipWith`). -/
def clip (e : Elem K) (p : Path (Coord K)) : Elem K := e.clipWith p false

/-- The element clipped to the outside of the path `p` (`Elem.clipWith`). -/
def clipOut (e : Elem K) (p : Path (Coord K)) : Elem K := e.clipWith p true

/-- The element drawn as one whole at the opacity `o`. -/
def groupOpacity (e : Elem K) (o : Rat) : Elem K :=
  match e with
  | .scope s body => .scope { s with opacity := some o } body
  | e => .scope { opacity := some o, wrapper := true } [e]

/-- The element declared an illustration, for the reason `why`. -/
def illustration (e : Elem K) (why : String) : Elem K :=
  match e with
  | .scope s body => .scope { s with illustration := some why } body
  | e => .scope { illustration := some why, wrapper := true } [e]

end Elem

end PILean.Picture
