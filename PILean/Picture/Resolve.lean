/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Applies
import PILean.Picture.Name
import PILean.Picture.TeXParts
import PILean.Picture.Page
import PILean.Picture.Meet
import PILean.Picture.Length

/-!
# Resolution of a picture

`Picture.plan` resolves a picture in one pass in the order of the picture: names are looked up,
styles are inherited, the transformations of scopes are applied, and every coordinate becomes a
location. It is total, and it does not need the sizes of texts.

A location (`LocOf`) is an exact position, or the authored coordinate with the reason that it is
left to the renderer. An exact position is a point of the picture (the transformations of the
scopes applied) and an offset on the page. In a plan the offset is a linear form in the dimensions
of the boxes of the nodes (`Page`). `Picture.resolve pic m` is the plan with every form evaluated
by the measure `m` and every box measured (`Plan.apply`).

A failure is never silent. A reference to a name that no earlier element has, a second element of
one name, a name that is not a name, a modifier on the wrong kind of element, a mark that the
coordinates contradict, an intersection that does not exist: each is a `Problem`, and the location
is deferred with the reason `unresolved`. A construction that the field cannot hold (a square
root, a direction, an intersection of curves) is deferred with its reason, and the picture lists
the part as floating (`Picture.inexact`).

A location that only the renderer gives (a cut at the border of a node, an anchor on a curved
outline, a point of a fitted box) is a convention of drawing only where it is used as it is: as
an end of a straight or bent edge, as the place of a marker or a label, or moved on the page.
Every other use computes from it and is floating, with the reason `derived`
(`Reason.conventional`, `segStep`). A label or a marking at a fraction of the length of a path
is exact on a straight segment and where the field holds the point, and floating (`length`)
elsewhere (`alongWhy`). A line that is drawn in part (`StyleDelta.trim`) is exact when the field
holds the lengths of its path, and floating (`length`) otherwise (`partWhys`). A label, a marking or
a position along a path with rounded corners is on the line that the renderer draws, and floating
(`length`), and so is a meeting point with such a path (`meet`).

A transformation that was applied to one element (not to a scope that the author made) moves
the whole element: a location that the element takes from a name is moved too (`Ctx.moved`,
`Ctx.named`), and a named location that is not an exact position is then a problem.

## Main definitions

* `Measure`, `TextBox`, `NodeBox`, `BoxSpec`, `nodeBox`: text sizes and boxes of nodes.
* `Pos`, `SPos`, `Reason`, `LocOf`, `Loc`, `SLoc`: positions and locations.
* `Mark.ShapeOf`, `MarkOf`, `EntryOf`, `GroupOf`, `ResolvedOf`: the resolved picture, generic in
  the type of positions and of boxes. `Plan` and `Resolved` are its two forms.
* `Problem`: what can be wrong in a picture.
* `Aff`: an affine map, the composed transformation of scopes.
* `Where`: the place of an element in the scopes, which gives its id.
* `Coord.run`, `Coord.eval`: the location of a coordinate.
* `Moved`, `Ctx.named`: a named location under the transformation of the element itself.
* `segStep`, `segsWhy`, `pathWhy`, `alongWhy`, `partWhys`: the reasons of a path, of a position
  along it and of a drawn part of it that are not reasons of its locations.
* `Picture.plan`, `Plan.apply`, `Picture.resolve`.

## Implementation notes

The resolved lists are built in reverse and turned at the end, and the table of names is a trie
of keys, so resolution is linear in the size of the picture, in compiled code and in the kernel.
Every function is structurally recursive. Scopes are followed to the depth `maxDepth`; a deeper
scope is a problem and its elements are not resolved.
-/

namespace PILean.Picture

open Vec Geo Impl

/-! ### Measures and boxes -/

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

/-- What resolution needs of the typesetter and of the theme: the size of a text at a text size
and a width for its lines (`none` is the theme's size, or no breaking), and the theme's node
metrics. It is a parameter of resolution. -/
structure Measure where
  /-- The size of a text, at a text size, broken into lines of a width. -/
  text : String → Option Rat → Option Rat → TextBox
  /-- The room between a node's text and its outline. -/
  innerSep : Rat
  /-- The radius of the marker of a point. -/
  dotRadius : Rat
  /-- The height of a lowercase letter at a text size. -/
  exHeight : Option Rat → Rat

instance : Inhabited Measure := ⟨⟨fun _ _ _ => ⟨0, 0, 0⟩, 0, 0, fun _ => 0⟩⟩

/-- The box of a node around its center, in points: the bounding box of its outline. -/
structure NodeBox where
  /-- The half width. -/
  halfWidth : Rat
  /-- The half height. -/
  halfHeight : Rat
  /-- The height of the center above the baseline of the text. -/
  axis : Rat := 0
  /-- The height of the anchor `mid` above the center. -/
  mid : Rat := 0
  /-- The half width of the text alone. -/
  textHalfWidth : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-- What the box of a node is computed from: its text and the fields of its style that change the
box. -/
structure BoxSpec where
  /-- The outline. -/
  shape : NodeShape := .plain
  /-- The text, with the alignment of its lines (`StyleDelta.aligned`). -/
  text : String := ""
  /-- The size of the text. -/
  textSize : Option Rat := none
  /-- The width at which the text is broken into lines. -/
  textWidth : Option Rat := none
  /-- The room between the text and the outline. -/
  innerSep : Option Rat := none
  /-- The least width and height. -/
  minSize : Option (Rat × Rat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The box specification of a node with the text `text` in the style `st`. -/
def BoxSpec.ofStyle (st : StyleDelta) (text : String) : BoxSpec :=
  { shape := st.shape.getD .plain, text := st.aligned text, textSize := st.textSize,
    textWidth := st.textWidth, innerSep := st.innerSep, minSize := st.minSize }

/-- A rational bound above `√2 - 1`: with it, the circle of a node holds the box of its text. -/
def circleSlack : Rat := 41422 / 100000

/-- A rational bound above `√2`: with it, the ellipse of a node holds the box of its text. -/
def ellipseSlack : Rat := 14143 / 10000

/-- The box of a node by the measure `m`: the bounding box of its outline. A marker of a point is
a square of the theme's radius. The box of a text is its measured size with the inner separation
around it, not less than the least size. A circle has the radius `max + circleSlack * min` of the
half sizes of that box, an ellipse has `ellipseSlack` times them, and a diamond with the aspect
`a` has the half diagonals `w + a h` and `h + w / a`: each outline holds the box of the text, and
its size is rational. A measure can give a negative width for a text that it cannot set: the box
takes such a width as zero, so the box of a node is never narrower than its inner separations,
and the half width of its text is never negative. -/
def nodeBox (m : Measure) (s : BoxSpec) : NodeBox :=
  match s.shape with
  | .dot => { halfWidth := m.dotRadius, halfHeight := m.dotRadius }
  | .point => { halfWidth := 0, halfHeight := 0 }
  | shape =>
    let t := m.text s.text s.textSize s.textWidth
    let sep := s.innerSep.getD m.innerSep
    let tw := max t.width 0
    let w := max (tw + 2 * sep) ((s.minSize.map (·.1)).getD 0) / 2
    let h := max (t.height + t.depth + 2 * sep) ((s.minSize.map (·.2)).getD 0) / 2
    let (bw, bh) : Rat × Rat := match shape with
      | .circle => let r := max w h + circleSlack * min w h; (r, r)
      | .ellipse => (ellipseSlack * w, ellipseSlack * h)
      | .diamond a => if a = 0 then (2 * w, 2 * h) else (w + a * h, h + w / a)
      | _ => (w, h)
    let axis := (t.height - t.depth) / 2
    { halfWidth := bw, halfHeight := bh, axis, mid := m.exHeight s.textSize / 2 - axis,
      textHalfWidth := tw / 2 }

/-- The dimension number `dim` of a box: 0 the half width, 1 the half height, 2 the axis, 3 the
height of `mid`, 4 the half width of the text. -/
def NodeBox.dim (b : NodeBox) (dim : Nat) : Rat :=
  match dim with
  | 0 => b.halfWidth
  | 1 => b.halfHeight
  | 2 => b.axis
  | 3 => b.mid
  | _ => b.textHalfWidth

/-- The box of a node in a plan: the number of the node among the nodes of the picture, and what
its box is computed from. -/
structure BoxRef where
  /-- The number of the node. -/
  index : Nat
  /-- What the box is computed from. -/
  spec : BoxSpec
  deriving DecidableEq, Repr, Inhabited

/-- The linear form of the dimension `dim` of the box of the node number `k`. -/
def boxAtom (k dim : Nat) : Lin := .atom (5 * k + dim)

/-- The offset `(fx · half width + dx, fy · half height + dy)` of the box of the node number
`k`. -/
def boxOffset (k : Nat) (fx fy : Rat) (dx dy : Rat := 0) : Page :=
  ⟨Lin.smul fx (boxAtom k 0) + Lin.ofRat dx, Lin.smul fy (boxAtom k 1) + Lin.ofRat dy⟩

/-- The anchors that are the corners of the box of a rectangle. -/
def Anchor.corner? : Anchor → Option (Rat × Rat)
  | .northEast => some (1, 1) | .southEast => some (1, -1)
  | .southWest => some (-1, -1) | .northWest => some (-1, 1)
  | _ => none

/-- The offset of an anchor from the center of the box of the node number `k` with the outline
`shape`, as a linear form in the dimensions of the box, for the anchors that the box gives
exactly. An anchor on a curved outline that is not at a quarter turn has no rational form: it is
`none`, and a coordinate that asks for it is left to the renderer. -/
def anchorOffset? (shapes : List (String × ShapeDef)) (k : Nat) (shape : NodeShape) :
    Anchor → Option Page
  | .center => some 0
  | .north => some (boxOffset k 0 1)
  | .south => some (boxOffset k 0 (-1))
  | .east => some (boxOffset k 1 0)
  | .west => some (boxOffset k (-1) 0)
  | .base => some ⟨0, -boxAtom k 2⟩
  | .mid => some ⟨0, boxAtom k 3⟩
  | .text => some ⟨-boxAtom k 4, -boxAtom k 2⟩
  | .angle t =>
    let q := t * 4
    if q.den != 1 then none
    else match q.num % 4 with
      | 0 => some (boxOffset k 1 0)
      | 1 => some (boxOffset k 0 1)
      | 2 => some (boxOffset k (-1) 0)
      | _ => some (boxOffset k 0 (-1))
  | .named n =>
    match shape with
    | .named s =>
      ((shapes.lookup s).bind fun d => d.anchors.lookup n).map fun b =>
        boxOffset k b.fx b.fy b.dx b.dy
    | _ => none
  | a =>
    let rectangular := match shape with
      | .plain | .rect | .rounded _ | .named _ => true
      | _ => false
    match a.corner?, shape with
    | some (fx, fy), .diamond _ => some (boxOffset k (fx / 2) (fy / 2))
    | some (fx, fy), _ => if rectangular then some (boxOffset k fx fy) else none
    | none, _ =>
      if rectangular then
        match a with
        | .baseWest => some ⟨-boxAtom k 0, -boxAtom k 2⟩
        | .baseEast => some ⟨boxAtom k 0, -boxAtom k 2⟩
        | .midWest => some ⟨-boxAtom k 0, boxAtom k 3⟩
        | .midEast => some ⟨boxAtom k 0, boxAtom k 3⟩
        | _ => none
      else none

/-! ### Positions and locations -/

/-- A resolved position: a point of the picture and an offset on the page in points. -/
structure Pos (K : Type) where
  /-- The point, in the coordinates of the picture. -/
  world : K × K
  /-- The offset on the page (`y` up). -/
  page : Rat × Rat := (0, 0)
  deriving DecidableEq, Repr

/-- A position of a plan: a point of the picture and an offset on the page as a linear form in the
dimensions of the boxes of the nodes. -/
structure SPos (K : Type) where
  /-- The point, in the coordinates of the picture. -/
  world : K × K
  /-- The offset on the page (`y` up). -/
  page : Page := 0
  deriving DecidableEq, Repr

/-- Why a location or a part is not an exact position. -/
inductive Reason where
  /-- A point of a node's border: the renderer cuts the path at the outline. -/
  | border
  /-- An anchor that depends on the outline of the node's shape. -/
  | outline
  /-- A point of a box that fits around other elements: the box depends on the scale. -/
  | fit
  /-- The numbers of the picture are floating point. -/
  | floating
  /-- A turn whose direction the field does not hold. -/
  | turn
  /-- A square root that the field does not hold. -/
  | root
  /-- An intersection of curves, which the picture core does not compute exactly. -/
  | meet
  /-- A position by the length of a path whose length is not in the field. -/
  | length
  /-- A construction on positions with offsets on the page, which depends on the scale. -/
  | mixed
  /-- A segment that the transformation of its scope does not carry to a segment of its kind. -/
  | frame
  /-- A position or a curve computed from a location that only the renderer gives (a border cut,
  an anchor on a curved outline, a point of a fitted box). -/
  | derived
  /-- A raster image. -/
  | raster
  /-- The author declared the part an illustration. -/
  | declared (why : String)
  /-- The picture has a problem here (`Picture.problems`). -/
  | unresolved
  /-- A mark of geometry whose property is not decided: it depends on offsets on the page that a
  measure gives, on a scale of the page or a location that only the renderer gives, or on a turn
  that the field does not hold, and with a direction near that of the turn it is not false by more
  than the error (`Impl.nearError`). -/
  | unchecked
  deriving DecidableEq, Repr, Inhabited

/-- True if the reason is a convention of drawing that every picture has: the part still counts as
exact. The other reasons make the part floating (`Picture.inexact`).

A location that the renderer gives is a convention only where it is used as it is: as an end of
a straight or bent edge, as the place of a marker or a label put exactly there, or as such a
point moved on the page by a number of points (also as a control point of a bent edge between
two such ends, the loop of a node). Every other use computes from it and has the reason
`derived`: the center or the direction of an arc, a circle or an ellipse about it or through it,
a control point of a curve, the corner of `hv` and `vh`, an arc that starts at it, a point
between it and another, a box that fits around it, a scope placed at it. -/
def Reason.conventional : Reason → Bool
  | .border | .outline | .fit => true
  | _ => false

/-- The reason of a position that is computed from a location left to the renderer for the reason
`w`: a convention of drawing does not carry over (the result is `derived`, which is floating);
another reason stays. -/
def Reason.input (w : Reason) : Reason := if w.conventional then .derived else w

/-- Of two reasons, one that is not a convention of drawing, if there is one. -/
def Reason.worst (a b : Reason) : Reason := if a.conventional then b else a

/-- A resolved location: an exact position of the type `P`, or the authored coordinate (its names
made full ids) that the renderer solves in the coordinates of the transformation `frame`, with the
reason. -/
inductive LocOf (P K : Type) where
  /-- An exact position. -/
  | exact (p : P)
  /-- A coordinate left to the renderer. -/
  | deferred (why : Reason) (c : Coord K) (frame : Xform K := {})
  deriving DecidableEq, Repr

/-- A location of a resolved picture. -/
abbrev Loc (K : Type) := LocOf (Pos K) K

/-- A location of a plan. -/
abbrev SLoc (K : Type) := LocOf (SPos K) K

namespace LocOf

variable {P Q K : Type}

/-- The location with its exact position mapped. -/
def map (f : P → Q) : LocOf P K → LocOf Q K
  | .exact p => .exact (f p)
  | .deferred why c frame => .deferred why c frame

/-- The exact position, if the location has one. -/
def pos? : LocOf P K → Option P
  | .exact p => some p
  | .deferred .. => none

/-- The reason that the location is left to the renderer, if it is. -/
def why? : LocOf P K → Option Reason
  | .exact _ => none
  | .deferred why .. => some why

/-- The reasons that a location is floating: none for an exact position and for a convention of
drawing. -/
def inexact : LocOf P K → List Reason
  | .exact _ => []
  | .deferred why .. => if why.conventional then [] else [why]

end LocOf

/-- The world point of a location of a plan that is exact and has no offset on the page. -/
def SLoc.world? {K : Type} : SLoc K → Option (K × K)
  | .exact p => if p.page.isZero then some p.world else none
  | .deferred .. => none

/-! ### The resolved picture -/

/-- The shape of a mark, with positions of the type `P` and boxes of the type `B`. -/
inductive Mark.ShapeOf (P B K : Type) where
  /-- A path. -/
  | path (p : Path (LocOf P K))
  /-- A node: its center, its box, its outline and its text. When `center` is left to the renderer,
  it is the location of the anchor `anchor` of the box, and the renderer puts that anchor there. A
  node is upright: the transformation of its scope moves its center and does not turn its box. -/
  | node (center : LocOf P K) (box : B) (shape : NodeShape) (text : String)
      (anchor : Anchor := .center)
  /-- A text attached to the element `of`: on a path at a fraction of its length, or beside a
  node. -/
  | label (of : String) (l : Label)
  /-- A box that fits around the elements `around`, with `sep` points of room. -/
  | fit (around : List String) (sep : Rat) (shape : NodeShape)
  /-- A mark of geometry. -/
  | annot (a : Annot (LocOf P K))
  /-- A raster image between two corners. -/
  | raster (lo hi : LocOf P K) (image : Pixels)
  deriving DecidableEq, Repr

/-- The locations of a shape. -/
def Mark.ShapeOf.locs {P B K : Type} : Mark.ShapeOf P B K → List (LocOf P K)
  | .path p => p.coords
  | .node c .. => [c]
  | .label .. | .fit .. => []
  | .annot a => a.coords
  | .raster lo hi _ => [lo, hi]

/-- The shape with its positions and its boxes mapped. -/
def Mark.ShapeOf.map {P Q B C K : Type} (f : P → Q) (g : B → C) :
    Mark.ShapeOf P B K → Mark.ShapeOf Q C K
  | .path p => .path (p.map (LocOf.map f))
  | .node c b s t a => .node (c.map f) (g b) s t a
  | .label o l => .label o l
  | .fit a sep s => .fit a sep s
  | .annot a => .annot (a.map (LocOf.map f))
  | .raster lo hi im => .raster (lo.map f) (hi.map f) im

/-- A mark: one drawable of the resolved picture. -/
structure MarkOf (P B K : Type) where
  /-- The id: the element's name under the names of its scopes, or its number in its scope when it
  has no name. -/
  id : String
  /-- The shape. -/
  shape : Mark.ShapeOf P B K
  /-- The inherited style: the changes of the scopes and of the element in one, with the
  picture's named styles in place. The names left in `use` and the fields left `none` are the
  theme's. -/
  style : StyleDelta := {}
  /-- The layer. -/
  layer : Layer := .main
  /-- The transformation of the element's scopes, composed. Exact locations have it applied. -/
  frame : Xform K := {}
  /-- The reason that the transformation of the scopes is not exact in the field, if it is not. -/
  frameWhy : Option Reason := none
  /-- The ids of the scopes with a clip, an opacity or a change around the element, from the outside
  in. -/
  groups : List String := []
  /-- The declared reason, when a scope of the element is declared an illustration. -/
  illustration : Option String := none
  /-- The changes of style of named parts of a node's text. -/
  parts : List (String × StyleDelta) := []
  /-- The reasons that the mark is floating that are not reasons of its locations: an arc or a
  curve by directions that the field does not hold, a curve computed from a point that the
  renderer gives, a marking or a label at a fraction of the length of a path that the field does
  not hold, a box that fits around a floating element. -/
  why : List Reason := []
  deriving DecidableEq, Repr

/-- The mark with its positions and its boxes mapped. -/
def MarkOf.map {P Q B C K : Type} (f : P → Q) (g : B → C) (mk : MarkOf P B K) : MarkOf Q C K :=
  { id := mk.id, shape := mk.shape.map f g, style := mk.style, layer := mk.layer,
    frame := mk.frame, frameWhy := mk.frameWhy, groups := mk.groups,
    illustration := mk.illustration, parts := mk.parts, why := mk.why }

/-- What a name stands for in a resolved picture. -/
inductive EntryOf (P B K : Type) where
  /-- A node: its center, its box, its outline and its text. -/
  | node (center : LocOf P K) (box : B) (shape : NodeShape) (text : String)
  /-- A named coordinate. -/
  | coord (at_ : LocOf P K)
  /-- A named path; `rounded` is true when its style rounds its corners (`roundsCorners`). -/
  | path (p : Path (LocOf P K)) (rounded : Bool := false)
  /-- A box that fits around other elements; `why` is the reason that it is floating, if it is. -/
  | fit (around : List String) (why : Option Reason := none)
  /-- A mark of geometry or a raster image, which has no point to refer to. -/
  | other
  /-- A scope. -/
  | scope
  deriving DecidableEq, Repr

/-- The entry with its positions and its boxes mapped. -/
def EntryOf.map {P Q B C K : Type} (f : P → Q) (g : B → C) : EntryOf P B K → EntryOf Q C K
  | .node c b s t => .node (c.map f) (g b) s t
  | .coord c => .coord (c.map f)
  | .path p r => .path (p.map (LocOf.map f)) r
  | .fit a w => .fit a w
  | .other => .other
  | .scope => .scope

/-- A scope that clips its elements, draws them as one transparent whole, or has them in a
change. -/
structure GroupOf (P K : Type) where
  /-- The id of the scope. -/
  id : String
  /-- The clip path, resolved. -/
  clip : Option (Path (LocOf P K)) := none
  /-- True if the elements are clipped to the outside of the clip path. -/
  clipInverse : Bool := false
  /-- The opacity of the scope as a whole. -/
  opacity : Option Rat := none
  /-- The change that the elements are in. -/
  change : Option (Change K) := none
  /-- The reasons that the clip path is floating that are not reasons of its locations. -/
  why : List Reason := []
  deriving DecidableEq, Repr

/-- A problem of a picture, found when it is resolved. A picture with a problem is not drawn under
`@[figure]`. `at_` is the id of the element with the problem. -/
inductive Problem where
  /-- The element refers to a name that no element has. -/
  | unknownName (at_ ref : String)
  /-- The element refers to a name that only a later element has. -/
  | forwardReference (at_ ref : String)
  /-- Two elements have the name. -/
  | duplicateName (n : String)
  /-- The text is not a name: it is empty where a reference is needed, or it has a separator `.`
  or starts with `#` where an element is named. -/
  | badName (at_ name : String)
  /-- A modifier was applied to an element that it does not apply to, or the element has the fault
  that the text tells (`Leaf.fault`). -/
  | misused (at_ modifier : String)
  /-- The name is of an element of a kind that the reference cannot use. -/
  | wrongKind (at_ ref expected : String)
  /-- A mark of geometry states a property that the exact coordinates do not have. -/
  | falseMark (at_ what : String)
  /-- The named paths `p` and `q` have `count` intersections, so there is no intersection number
  `k`. -/
  | noMeet (at_ p q : String) (k count : Nat)
  /-- A construction has no result: parallel lines have no meeting point, a line needs two
  points. -/
  | degenerate (at_ what : String)
  /-- The element uses a thing of the kind `kind` (a small picture, a node shape, an anchor) with
  a name that the picture does not define. -/
  | undefined (at_ kind name : String)
  /-- A named style refers to itself. -/
  | styleCycle (n : String)
  /-- A scope is nested deeper than `maxDepth`: its elements are not resolved. -/
  | tooDeep (at_ : String)
  deriving DecidableEq, Repr

/-- The problem in words, with the element of the id `a` told as `d a`. -/
def Problem.textWith (d : String → String) : Problem → String
  | .unknownName a r => s!"{d a} refers to {r}, which no element names"
  | .forwardReference a r => s!"{d a} refers to {r}, which only a later element names"
  | .duplicateName n => s!"two elements have the name {n}"
  | .badName a n => s!"{d a}: \"{n}\" is not a name of an element"
  | .misused a m =>
    match m.toList with
    | ':' :: ' ' :: what => s!"{d a}: {String.ofList what}"
    | _ => s!"{m} does not apply to {d a}"
  | .wrongKind a r e => s!"{d a} refers to {r}, which is not {e}"
  | .falseMark a w => s!"{d a} marks {w}, which the coordinates do not have"
  | .noMeet a p q k n =>
    s!"{d a}: {p} and {q} have {n} intersections, so none has the number {k}"
  | .degenerate a w => s!"{d a}: {w}"
  | .undefined a k n => s!"{d a} uses the {k} {n}, which the picture does not define"
  | .styleCycle n => s!"the style {n} refers to itself"
  | .tooDeep a => s!"the scope {d a} is nested too deep"

/-- The problem in words, with the id of its element. -/
def Problem.text (p : Problem) : String := p.textWith id

/-- A resolved picture, with positions of the type `P` and boxes of the type `B`: its marks in
the order of the picture, its names, its groups and its problems. -/
structure ResolvedOf (P B K : Type) where
  /-- The marks, in the order of the picture. -/
  marks : List (MarkOf P B K) := []
  /-- What the ids stand for, by the keys of the ids. -/
  names : Trie (EntryOf P B K) := .nil
  /-- The scopes with a clip or an opacity, in the order of the picture. -/
  groups : List (GroupOf P K) := []
  /-- The problems, in the order found. -/
  problems : List Problem := []
  /-- The boxes of the nodes, in the order of their numbers. -/
  boxes : List B := []
  /-- The node shapes of the picture. -/
  shapes : List (String × ShapeDef) := []
  /-- The floating parts that have no mark and no group: a named coordinate that is floating, and
  the floating parts of the small pictures (`Picture.pics`), each with its reasons. -/
  notes : List (String × List Reason) := []
  deriving DecidableEq, Repr

/-- The resolved picture with its positions and its boxes mapped. -/
def ResolvedOf.map {P Q B C K : Type} (f : P → Q) (g : B → C) (r : ResolvedOf P B K) :
    ResolvedOf Q C K :=
  { marks := r.marks.map (·.map f g), names := r.names.map (·.map f g),
    groups := r.groups.map fun gr =>
      { id := gr.id, clip := gr.clip.map (·.map (LocOf.map f)), clipInverse := gr.clipInverse,
        opacity := gr.opacity, change := gr.change, why := gr.why },
    problems := r.problems, boxes := r.boxes.map g, shapes := r.shapes, notes := r.notes }

/-- A mark of a resolved picture. -/
abbrev Mark (K : Type) := MarkOf (Pos K) NodeBox K

/-- A mark of a plan. -/
abbrev PMark (K : Type) := MarkOf (SPos K) BoxRef K

/-- An entry of the names of a plan. -/
abbrev PEntry (K : Type) := EntryOf (SPos K) BoxRef K

/-- A resolved picture: positions with offsets in points, and measured boxes. -/
abbrev Resolved (K : Type) := ResolvedOf (Pos K) NodeBox K

/-- A plan: a picture resolved for every measure. Positions have offsets as linear forms in the
dimensions of the boxes of the nodes, and a box is what it is computed from. -/
abbrev Plan (K : Type) := ResolvedOf (SPos K) BoxRef K

/-! ### Affine maps -/

/-- An affine map of the plane: `(x, y)` goes to `(a x + c y + e, b x + d y + f)`. -/
structure Aff (K : Type) where
  /-- The coefficient of `x` in the abscissa. -/
  a : K
  /-- The coefficient of `x` in the ordinate. -/
  b : K
  /-- The coefficient of `y` in the abscissa. -/
  c : K
  /-- The coefficient of `y` in the ordinate. -/
  d : K
  /-- The constant of the abscissa. -/
  e : K
  /-- The constant of the ordinate. -/
  f : K
  deriving DecidableEq, Repr

namespace Aff

variable {K : Type} [Scalar K]

/-- The identity. -/
def id : Aff K := ⟨one, zero, zero, one, zero, zero⟩

instance : Inhabited (Aff K) := ⟨id⟩

/-- The image of a point. -/
def apply (m : Aff K) (p : K × K) : K × K :=
  (m.a * p.1 + m.c * p.2 + m.e, m.b * p.1 + m.d * p.2 + m.f)

/-- The image of a vector: the linear part alone. -/
def lin (m : Aff K) (v : K × K) : K × K := (m.a * v.1 + m.c * v.2, m.b * v.1 + m.d * v.2)

/-- `m.comp n` applies `n`, then `m`. -/
def comp (m n : Aff K) : Aff K :=
  { a := m.a * n.a + m.c * n.b, b := m.b * n.a + m.d * n.b
    c := m.a * n.c + m.c * n.d, d := m.b * n.c + m.d * n.d
    e := m.a * n.e + m.c * n.f + m.e, f := m.b * n.e + m.d * n.f + m.f }

/-- The map with its constant replaced: the origin goes to `p`. -/
def withOrigin (m : Aff K) (p : K × K) : Aff K := { m with e := p.1, f := p.2 }

/-- The determinant of the linear part. -/
def det (m : Aff K) : K := m.a * m.d - m.b * m.c

/-- The inverse map, when the determinant of the linear part is not zero. -/
def inv? (m : Aff K) : Option (Aff K) :=
  let det := m.det
  if Scalar.isZero det then none
  else
    let a := m.d / det
    let b := -m.b / det
    let c := -m.c / det
    let d := m.a / det
    some ⟨a, b, c, d, -(a * m.e + c * m.f), -(b * m.e + d * m.f)⟩

/-- True if the map is a similarity: it carries circles to circles. -/
def conformal (m : Aff K) : Bool :=
  keq (m.a * m.a + m.b * m.b) (m.c * m.c + m.d * m.d) && Scalar.isZero (m.a * m.c + m.b * m.d)

/-- True if the map turns the orientation of the plane over. -/
def mirror (m : Aff K) : Bool := Scalar.pos (-m.det)

/-- True if the linear part is a positive multiple of the identity: directions are kept. -/
def homothetic (m : Aff K) : Bool :=
  Scalar.isZero m.b && Scalar.isZero m.c && keq m.a m.d && Scalar.pos m.a

/-- The map of a step that is not an `origin` step, when the field holds it: `none` for a
rotation by a turn whose direction the field does not hold. -/
def ofStep? : Xform.Step K → Option (Aff K)
  | .shift v => some ⟨one, zero, zero, one, v.1, v.2⟩
  | .scale sx sy => some ⟨sx, zero, zero, sy, zero, zero⟩
  | .rotate t o =>
    (Scalar.unit? (K := K) t).map fun u =>
      let l : Aff K := ⟨u.1, u.2, -u.2, u.1, zero, zero⟩
      let q := l.lin o
      { l with e := o.1 - q.1, f := o.2 - q.2 }
  | .reflect p q =>
    let v := vsub q p
    let n := vdot v v
    if Scalar.isZero n then some id
    else
      let l : Aff K := ⟨(v.1 * v.1 - v.2 * v.2) / n, (v.1 * v.2 + v.1 * v.2) / n,
        (v.1 * v.2 + v.1 * v.2) / n, (v.2 * v.2 - v.1 * v.1) / n, zero, zero⟩
      let r := l.lin p
      some { l with e := p.1 - r.1, f := p.2 - r.2 }
  | .matrix a b c d => some ⟨a, b, c, d, zero, zero⟩
  | .origin _ => some id

end Aff

/-! ### The place of an element -/

/-- The depth to which scopes are followed. -/
def maxDepth : Nat := 256

/-- The place of an element in the scopes of a picture, which gives its id. -/
structure Where where
  /-- The id of the nearest scope with a name around the element (`""` at the top). -/
  id : String := ""
  /-- The id of the scope around the element, with or without a name. -/
  pos : String := ""
  /-- The number of scopes that can still be entered. -/
  depth : Nat := maxDepth
  deriving DecidableEq, Repr, Inhabited

/-- The id of element number `i` of the scope, with the name `name`: the name under the names of
the scopes, or the number under the scope when the element has no name. The id of a named element
does not depend on the scopes without a name around it. -/
def Where.idOf (w : Where) (name : String) (i : Nat) : String :=
  if validSegment name then joinId w.id name else joinId w.pos (positional i)

/-- The place of the elements of the scope that is element number `i`, with the name `name`. -/
def Where.enter (w : Where) (name : String) (i : Nat) : Where :=
  let id := w.idOf name i
  { id := if validSegment name then id else w.id, pos := id, depth := w.depth - 1 }

/-- The id of label `k` of the element `id`. -/
def labelId (id : String) (k : Nat) : String := id ++ ".#l" ++ toString k

/-! ### Contexts -/

/-- How the transformations that were applied to an element itself (those of its wrappers,
`Scope.wrapper`) move a location that the element takes from a name. -/
inductive Moved (K : Type) where
  /-- The element has no transformation of its own: a named location is used as it is. -/
  | fixed
  /-- A named location goes through the map `g` of the picture, and its offset on the page takes
  `page` more. -/
  | by_ (g : Aff K) (page : Page)
  /-- The field does not hold the transformation, or the map of the scope around has no inverse:
  a named location cannot be moved. -/
  | lost

/-- True if a named location is used as it is. -/
def Moved.isFixed {K : Type} : Moved K → Bool
  | .fixed => true
  | _ => false

/-- What an element inherits from its scopes. -/
structure Ctx (K : Type) where
  /-- The place of the element. -/
  place : Where := {}
  /-- The ids and the keys of the scopes with a name around the element, the innermost first. -/
  scopes : List (String × Key) := []
  /-- The keys of all the names of the picture, to tell a forward reference from an unknown
  name. -/
  declared : Trie Unit := .nil
  /-- The node shapes of the picture. -/
  shapes : List (String × ShapeDef) := []
  /-- The names of the small pictures of the picture. -/
  pics : List String := []
  /-- The change of style of the scopes. -/
  style : StyleDelta := {}
  /-- The named styles, those of the innermost scope first. -/
  styles : List (String × StyleDelta) := []
  /-- The map from the coordinates of the scope to the coordinates of the picture; `none` for the
  identity, so that a point outside every transformation is not changed by arithmetic. -/
  aff : Option (Aff K) := none
  /-- True if `aff` is a similarity. -/
  conformal : Bool := true
  /-- True if `aff` turns the orientation over. -/
  mirror : Bool := false
  /-- True if `aff` keeps directions. -/
  homothetic : Bool := true
  /-- The offset on the page of the origin of the scope. -/
  page : Page := 0
  /-- The transformation of the scopes, as steps. -/
  frame : Xform K := {}
  /-- The reason that the transformation is not exact, if it is not: every location in the scope
  is then left to the renderer. -/
  why : Option Reason := none
  /-- True if the transformation has a turn that the field does not hold. Then `aff` is without the
  steps of the scopes that have such a turn; `conformal` and `mirror` are for all the steps. -/
  turned : Bool := false
  /-- True where a path that draws nothing is not a fault of its own: in the picture of a moment
  (`Picture.moment`), and inside a leaf that is marked `misused`, whose path can be a stand-in and
  whose problem has told the fault. -/
  mayVanish : Bool := false
  /-- True in the picture of a moment (`Picture.moment`): a line that is whole at the moment can be
  drawn in part at another one, so a change of its ends is not a mistake there (`Ctx.idle`). -/
  moment : Bool := false
  /-- The ids of the scopes with a clip or an opacity, from the outside in. -/
  groups : List String := []
  /-- The reason of a scope declared an illustration. -/
  illustration : Option String := none
  /-- The meeting points of pairs of named paths that are computed already, by the full ids of
  the two paths: a coordinate that asks for them does not compute them again. -/
  meets : List ((String × String) × Except Reason (List (K × K))) := []
  /-- The map of the innermost scope that the author made (`aff` without the transformations of
  the wrappers of the element). -/
  base : Option (Aff K) := none
  /-- The offset on the page of the origin of the innermost scope that the author made. -/
  basePage : Page := 0
  /-- How the transformations of the element itself move a location given by a name. -/
  moved : Moved K := .fixed
  /-- The length of a unit of the picture on the page, in points, when the picture fixes it: its
  `unit`, or the width of the page over the width of its view. With it, a position with a constant
  offset on the page has a place on the page that the field holds (`rightAngleCheck`). -/
  pageScale : Option K := none
  /-- The innermost scope around that the author made and transformed (not a wrapper of one
  element): its id, and the names that were resolved before it. A location that an element in it
  takes from such a name keeps its place, so the element is `misused`
  (`Ctx.scopeNameProblems`). -/
  ownScope : Option (String × Trie (PEntry K)) := none

/-- The result of the evaluation of a coordinate: its location, the coordinate with its names made
full ids, and the problems found. -/
structure Eval (K : Type) where
  /-- The location. -/
  loc : SLoc K
  /-- The coordinate with its names made full ids. -/
  full : Coord K
  /-- The problems. -/
  problems : List Problem := []

section Resolve

variable {K : Type} [Scalar K]

/-- The entry in `tbl` that the reference `n` stands for from inside the named scopes `scopes`
(the innermost first), with its full id. The reference stands for the name under the innermost
scope in which the picture declares that name anywhere (`declared` has the keys of all the names
of the picture), else for the name at the top. The scope is chosen by what the whole picture
declares, not by what comes before the reference: so a reference does not change its meaning
when an element is added before or after it. When the chosen element comes later, `tbl` does not
have it yet and the result is `none`. -/
def Impl.lookupIn {α : Type} (declared : Trie Unit) (tbl : Trie α) (n : String) (nk : Key) :
    List (String × Key) → Option (String × α)
  | [] => (tbl.find? nk).map fun e => (n, e)
  | (sid, sk) :: rest =>
    match declared.find? (Key.join sk nk) with
    | some _ => (tbl.find? (Key.join sk nk)).map fun e => (joinId sid n, e)
    | none => lookupIn declared tbl n nk rest

/-- The entry that the reference `n` stands for from the context `ctx`, with its full id
(`Impl.lookupIn`). -/
def Ctx.lookup (ctx : Ctx K) (tbl : Trie (PEntry K)) (n : String) : Option (String × PEntry K) :=
  lookupIn ctx.declared tbl n (keyOf n) ctx.scopes

/-- The problem of a reference `n` that the names do not have: a text that is not a name (the
empty text, or a positional id such as `#3`, which is not a reference), a name that only a later
element has, or a name that no element has. -/
def Ctx.missing (ctx : Ctx K) (at_ n : String) : Problem :=
  if n.isEmpty || (n.splitOn ".").any (·.startsWith "#") then .badName at_ n
  else if (lookupIn ctx.declared ctx.declared n (keyOf n) ctx.scopes).isSome then
    .forwardReference at_ n
  else .unknownName at_ n

/-- The full id of the part of the text of a node that the reference `n` stands for: the longest
node that `n` is under, when its text may have the part (`hasPart`), and the name of the part. -/
def Ctx.partOf (ctx : Ctx K) (tbl : Trie (PEntry K)) (n : String) : Option String :=
  (partSplits n).findSome? fun (node, part) =>
    match ctx.lookup tbl node with
    | some (id, .node _ _ _ text) => if hasPart text part then some (id ++ "." ++ part) else none
    | _ => none

/-- The reason that a box around a part of a text is floating. -/
def partWhy : String := "the place of a part of a text, which the typesetter gives"

/-- The location, in the context, of the exact position `p` of the picture. -/
def Ctx.exact (_ctx : Ctx K) (p : SPos K) : SLoc K := .exact p

/-- The position, in the picture, of the point `p` of the scope. -/
def Ctx.point (ctx : Ctx K) (p : K × K) : SPos K :=
  match ctx.aff with
  | none => ⟨p, ctx.page⟩
  | some m => ⟨m.apply p, ctx.page⟩

/-- The vector, in the picture, of the vector `v` of the scope. -/
def Ctx.lin (ctx : Ctx K) (v : K × K) : K × K :=
  match ctx.aff with
  | none => v
  | some m => m.lin v

/-- True if the transformation of the scopes does not keep each axis on itself, or if the field does
not hold it. -/
def Ctx.slanted (ctx : Ctx K) : Bool :=
  ctx.turned || match ctx.aff with
    | some m => !(Scalar.isZero m.b && Scalar.isZero m.c)
    | none => false

/-- True if the transformation of the scopes takes the plane to a line or to a point. -/
def Ctx.singular (ctx : Ctx K) : Bool :=
  match ctx.aff with
  | some m => Scalar.isZero m.det
  | none => false

/-- A location left to the renderer for the reason `why`, in the frame of the context. -/
def Ctx.defer (ctx : Ctx K) (why : Reason) (c : Coord K) : SLoc K := .deferred why c ctx.frame

/-- The modifier in the problem `misused` of a transformation of an element that has an end given
by a name that is not an exact position. -/
def Impl.movedEnd : String := "a transformation (a named end is not an exact position)"

/-- What is misused when an element of a scope that the author transformed takes a location from
a name outside that scope: the name keeps its place, so the element would not move with the scope
(`Ctx.ownScope`). -/
def Impl.scopeName : String :=
  "a name outside a transformed scope (the name keeps its place, so the element would not move \
    with the scope; name an element inside the scope, or transform the element itself)"

/-- The modifier in the problem `misused` of a map that is not diagonal (that does not keep each
axis on itself), around a corner of a location that is not a point of the scope: `Coord.corner` and
the corners of `Path.rect` for a location given by a name, and the corner of `Seg.hv` and `Seg.vh`
for a line that does not go from a point to a point. -/
def Impl.slantedCorner : String :=
  "a transformation that does not keep the axes (a corner of a location given by a name)"

/-- The modifier in the problem `misused` of a transformation of an element that is a scope placed
at a location given by a name (an `origin` step with a name). -/
def Impl.movedOrigin : String :=
  "a transformation (the element is a scope placed at a location given by a name)"

/-- The modifier in the problem `misused` of a transformation of an element that takes its outline
from named elements: the outline of a named path or node, a box that fits around elements. -/
def Impl.movedOutline : String :=
  "a transformation (the element takes its outline from named elements)"

/-- The location `l`, which the element `at_` takes from a name by the coordinate `full`, under
the transformations of the element itself, and the problems: an exact position is moved with the
element (its offset on the page stays); a location that is not an exact position cannot be moved,
which is the problem `misused` (the nodes decide a border cut, and the renderer has no rule for
the rest). Without a transformation of the element, the location is as the name gives it. -/
def Ctx.named (ctx : Ctx K) (at_ : String) (full : Coord K) (l : SLoc K) :
    SLoc K × List Problem :=
  match ctx.moved with
  | .fixed => (l, [])
  | .by_ g d =>
    match l with
    | .exact p => (.exact ⟨g.apply p.world, p.page + d⟩, [])
    | .deferred .unresolved .. => (ctx.defer .unresolved full, [])
    | .deferred .. => (ctx.defer .unresolved full, [.misused at_ movedEnd])
  | .lost =>
    match l with
    | .deferred .unresolved .. => (ctx.defer .unresolved full, [])
    | _ => (ctx.defer .unresolved full, [.misused at_ movedEnd])

/-- The evaluation of a coordinate `full` that gives the named location `l` (`Ctx.named`), after
the problems `ps`. -/
def Ctx.namedEval (ctx : Ctx K) (at_ : String) (full : Coord K) (l : SLoc K)
    (ps : List Problem := []) : Eval K :=
  ⟨(ctx.named at_ full l).1, full, ps ++ (ctx.named at_ full l).2⟩

/-- The location computed from one exact location, or deferred as the location is. -/
def Ctx.lift1 (ctx : Ctx K) (full : Coord K) (a : SLoc K) (f : SPos K → SLoc K) : SLoc K :=
  match a with
  | .exact p => f p
  | .deferred why .. => ctx.defer why.input full

/-- The location computed from two exact locations, or deferred as one of them is. -/
def Ctx.lift2 (ctx : Ctx K) (full : Coord K) (a b : SLoc K) (f : SPos K → SPos K → SLoc K) :
    SLoc K :=
  match a, b with
  | .exact p, .exact q => f p q
  | .deferred w .., .deferred w' .. => ctx.defer (w.input.worst w'.input) full
  | .deferred w .., _ | _, .deferred w .. => ctx.defer w.input full

/-- The world points of exact locations without an offset on the page, or the reason that one is
not such a location. -/
def Impl.worldPoints : List (SLoc K) → Except Reason (List (K × K))
  | [] => .ok []
  | .exact p :: ls =>
    if p.page.isZero then (worldPoints ls).map (p.world :: ·) else .error .mixed
  | .deferred why .. :: _ => .error why.input

/-- The path of world points of a resolved path, or the reason that it has none. -/
def Impl.worldPath (p : Path (SLoc K)) : Except Reason (Path (K × K)) :=
  match p.traverse SLoc.world? with
  | some q => .ok q
  | none =>
    match worldPoints p.coords with
    | .error r => .error r
    | .ok _ => .error .meet

/-- All the meeting points of two resolved paths, in the order of the first, or the reason that
they are not exact: a location that is not a world point, a segment that is not straight or
circular (`meet`), a square root that the field does not hold (`root`). -/
def Impl.meetResult (pp qq : Path (SLoc K)) : Except Reason (List (K × K)) :=
  match worldPath pp, worldPath qq with
  | .ok wp, .ok wq =>
    match wp.pieces?, wq.pieces? with
    | some _, some _ =>
      match wp.meets? wq with
      | some xs => .ok xs
      | none => .error .root
    | _, _ => .error .meet
  | .error why, _ | _, .error why => .error why

/-- The pairs of names of paths whose meeting points a coordinate asks for. -/
def Coord.meetPairs : Coord K → List (String × String)
  | .pt _ | .anchor .. | .along .. => []
  | .border _ c | .shift c _ | .nudge c _ | .polar c _ _ => c.meetPairs
  | .between a b _ | .corner a b => a.meetPairs ++ b.meetPairs
  | .foot p a b => p.meetPairs ++ a.meetPairs ++ b.meetPairs
  | .lineMeet a b c d => a.meetPairs ++ b.meetPairs ++ c.meetPairs ++ d.meetPairs
  | .meet p q _ => [(p, q)]

/-- The names that the coordinate takes locations from. -/
def Coord.nameRefs : Coord K → List String
  | .pt _ => []
  | .anchor n _ | .border n _ => [n]
  | .meet p q _ => [p, q]
  | .along p _ => [p]
  | .shift c _ | .nudge c _ | .polar c _ _ => c.nameRefs
  | .between a b _ | .corner a b => a.nameRefs ++ b.nameRefs
  | .foot p a b => p.nameRefs ++ a.nameRefs ++ b.nameRefs
  | .lineMeet a b c d => a.nameRefs ++ b.nameRefs ++ c.nameRefs ++ d.nameRefs

/-- True if the coordinate takes a location from a name. -/
def Coord.hasName : Coord K → Bool
  | .pt _ => false
  | .anchor .. | .meet .. | .along .. => true
  | .border .. => true
  | .shift c _ | .nudge c _ | .polar c _ _ => c.hasName
  | .between a b _ | .corner a b => a.hasName || b.hasName
  | .foot p a b => p.hasName || a.hasName || b.hasName
  | .lineMeet a b c d => a.hasName || b.hasName || c.hasName || d.hasName

/-- The problem of the element `at_` whose coordinates `cs` resolve to the locations `ls`, when
the element itself was transformed: a location that is left to the renderer (for a reason other
than a problem that is told already), with a coordinate that takes a location from a name, is
`misused`. So no location that the renderer solves has a named end under a transformation of its
own element. -/
def Ctx.movedProblems (ctx : Ctx K) (at_ : String) (cs : List (Coord K)) (ls : List (SLoc K)) :
    List Problem :=
  if ctx.moved.isFixed then []
  else if (cs.zip ls).any fun (c, l) => c.hasName && (l.why?.map (· != .unresolved)).getD false
  then [.misused at_ movedEnd]
  else []

/-- The evaluation of a coordinate in the names `tbl`, from the context `ctx`, for the element
`at_`. The kinds that need only the arithmetic of the field give exact positions. A kind that
needs a root, a direction or an intersection that the field does not hold gives a deferred
location with the reason. A name that `tbl` does not have gives a deferred location and a
problem. A location that a name gives moves with the element when the element itself was
transformed (`Ctx.named`). -/
def Coord.run (tbl : Trie (PEntry K)) (ctx : Ctx K) (at_ : String) : Coord K → Eval K
  | .pt p => ⟨.exact (ctx.point p), .pt p, []⟩
  | .anchor n a =>
    match ctx.lookup tbl n with
    | none => ⟨ctx.defer .unresolved (.anchor n a), .anchor n a, [ctx.missing at_ n]⟩
    | some (fid, e) =>
      let full := Coord.anchor fid a
      match e with
      | .node (.exact p) box shape _ =>
        match anchorOffset? ctx.shapes box.index shape a, a with
        | some off, _ => ctx.namedEval at_ full (.exact { p with page := p.page + off })
        | none, .named an => ⟨ctx.defer .unresolved full, full, [.undefined at_ "anchor" an]⟩
        | none, _ => ctx.namedEval at_ full (ctx.defer .outline full)
      | .node (.deferred why ..) box shape _ =>
        match anchorOffset? ctx.shapes box.index shape a, a with
        | none, .named an => ⟨ctx.defer .unresolved full, full, [.undefined at_ "anchor" an]⟩
        | _, _ => ctx.namedEval at_ full (ctx.defer why full)
      | .coord l => ctx.namedEval at_ full l
      | .fit _ why => ctx.namedEval at_ full (ctx.defer (why.getD .fit) full)
      | _ => ⟨ctx.defer .unresolved full, full, [.wrongKind at_ fid "a node or a coordinate"]⟩
  | .border n c =>
    let sub := run tbl ctx at_ c
    match ctx.lookup tbl n with
    | none => ⟨ctx.defer .unresolved (.border n sub.full), .border n sub.full,
        ctx.missing at_ n :: sub.problems⟩
    | some (fid, e) =>
      let full := Coord.border fid sub.full
      match e with
      | .node (.deferred why ..) .. =>
        ctx.namedEval at_ full (ctx.defer (why.worst .border) full) sub.problems
      | .node .. | .fit .. =>
        ctx.namedEval at_ full (ctx.defer (((sub.loc.why?).getD .border).worst .border) full)
          sub.problems
      | .coord l => ctx.namedEval at_ full l sub.problems
      | _ => ⟨ctx.defer .unresolved full, full,
          .wrongKind at_ fid "a node or a coordinate" :: sub.problems⟩
  | .shift c v =>
    let sub := run tbl ctx at_ c
    let full := Coord.shift sub.full v
    ⟨ctx.lift1 full sub.loc fun p => .exact { p with world := vadd p.world (ctx.lin v) }, full,
      sub.problems⟩
  | .nudge c d =>
    let sub := run tbl ctx at_ c
    let full := Coord.nudge sub.full d
    let loc : SLoc K := match sub.loc with
      | .exact p => .exact { p with page := p.page + Page.ofPts d }
      | .deferred why .. => ctx.defer why full
    ⟨loc, full, sub.problems⟩
  | .between a b t =>
    let ea := run tbl ctx at_ a
    let eb := run tbl ctx at_ b
    let full := Coord.between ea.full eb.full t
    ⟨ctx.lift2 full ea.loc eb.loc fun p q =>
        .exact ⟨vlerp p.world q.world t, Page.smul (1 - t) p.page + Page.smul t q.page⟩,
      full, ea.problems ++ eb.problems⟩
  | .corner a b =>
    let ea := run tbl ctx at_ a
    let eb := run tbl ctx at_ b
    let full := Coord.corner ea.full eb.full
    -- a corner in the coordinates of the picture of a location given by a name, under a map that
    -- is not diagonal (or that the field does not hold): the corner is not the corner of the
    -- transformed element. Under a slanted map a rectangle through it collapses; under a quarter
    -- turn or a swap of the axes the corner is the opposite one, and a rectangle is traced the
    -- other way
    let bad : List Problem :=
      if (a.hasName || b.hasName) && ctx.slanted then [.misused at_ slantedCorner] else []
    ⟨ctx.lift2 full ea.loc eb.loc fun p q =>
        .exact ⟨(p.world.1, q.world.2), ⟨p.page.x, q.page.y⟩⟩,
      full, ea.problems ++ eb.problems ++ bad⟩
  | .polar c r t =>
    let sub := run tbl ctx at_ c
    let full := Coord.polar sub.full r t
    match Scalar.unit? (K := K) t with
    | some u =>
      ⟨ctx.lift1 full sub.loc fun p =>
          .exact { p with world := vadd p.world (ctx.lin (vsmul r u)) }, full, sub.problems⟩
    | none => ⟨ctx.defer (((sub.loc.why?).map Reason.input).getD .turn |>.worst .turn) full, full,
        sub.problems⟩
  | .foot p a b =>
    let ep := run tbl ctx at_ p
    let ea := run tbl ctx at_ a
    let eb := run tbl ctx at_ b
    let full := Coord.foot ep.full ea.full eb.full
    let problems := ep.problems ++ ea.problems ++ eb.problems
    match worldPoints [ep.loc, ea.loc, eb.loc] with
    | .ok [x, y, z] =>
      if veq y z then
        ⟨ctx.defer .unresolved full, full, problems ++ [.degenerate at_ "a line needs two points"]⟩
      else ⟨.exact ⟨Geo.foot x y z, 0⟩, full, problems⟩
    | .ok _ => ⟨ctx.defer .unresolved full, full, problems⟩
    | .error why => ⟨ctx.defer why full, full, problems⟩
  | .lineMeet a b c d =>
    let ea := run tbl ctx at_ a
    let eb := run tbl ctx at_ b
    let ec := run tbl ctx at_ c
    let ed := run tbl ctx at_ d
    let full := Coord.lineMeet ea.full eb.full ec.full ed.full
    let problems := ea.problems ++ eb.problems ++ ec.problems ++ ed.problems
    match worldPoints [ea.loc, eb.loc, ec.loc, ed.loc] with
    | .ok [w, x, y, z] =>
      match lineMeet? w x y z with
      | some m => ⟨.exact ⟨m, 0⟩, full, problems⟩
      | none => ⟨ctx.defer .unresolved full, full,
          problems ++ [.degenerate at_ "the lines are parallel"]⟩
    | .ok _ => ⟨ctx.defer .unresolved full, full, problems⟩
    | .error why => ⟨ctx.defer why full, full, problems⟩
  | .meet p q k =>
    match ctx.lookup tbl p, ctx.lookup tbl q with
    | some (fp, ep), some (fq, eq) =>
      let full := Coord.meet fp fq k
      match ep, eq with
      | .path pp rounded, .path qq rounded' =>
        -- the line of a path with rounded corners is that of the renderer
        match if rounded || rounded' then .error .meet
          else (ctx.meets.lookup (fp, fq)).getD (meetResult pp qq) with
        | .ok xs =>
          match xs[k]? with
          | some x => ctx.namedEval at_ full (.exact ⟨x, 0⟩)
          | none => ⟨ctx.defer .unresolved full, full, [.noMeet at_ fp fq k xs.length]⟩
        | .error why => ctx.namedEval at_ full (ctx.defer why full)
      | .node .., _ | .fit .., _ | _, .node .. | _, .fit .. =>
        ctx.namedEval at_ full (ctx.defer .meet full)
      | _, _ => ⟨ctx.defer .unresolved full, full, [.wrongKind at_ (fp ++ ", " ++ fq) "a path"]⟩
    | none, _ => ⟨ctx.defer .unresolved (.meet p q k), .meet p q k, [ctx.missing at_ p]⟩
    | _, none => ⟨ctx.defer .unresolved (.meet p q k), .meet p q k, [ctx.missing at_ q]⟩
  | .along path t =>
    match ctx.lookup tbl path with
    | none => ⟨ctx.defer .unresolved (.along path t), .along path t, [ctx.missing at_ path]⟩
    | some (fid, e) =>
      let full := Coord.along fid t
      match e with
      | .path pp rounded =>
        match worldPath pp with
        | .ok wp =>
          -- the line of a path with rounded corners is that of the renderer
          match if rounded then none else wp.pointAt? t with
          | some x => ctx.namedEval at_ full (.exact ⟨x, 0⟩)
          | none => ctx.namedEval at_ full (ctx.defer .length full)
        | .error why =>
          ctx.namedEval at_ full (ctx.defer (if why == .meet then .length else why) full)
      | _ => ⟨ctx.defer .unresolved full, full, [.wrongKind at_ fid "a path"]⟩

/-- The location of a coordinate in the names `tbl`, from the context `ctx`. In a scope whose
transformation is not exact, every location is left to the renderer. -/
def Coord.eval (tbl : Trie (PEntry K)) (ctx : Ctx K) (c : Coord K) : SLoc K :=
  let e := c.run tbl ctx ""
  match ctx.why with
  | none => e.loc
  | some why => ctx.defer (((e.loc.why?).getD why).worst why) e.full

/-- The problems of a coordinate. -/
def Coord.problems (tbl : Trie (PEntry K)) (ctx : Ctx K) (at_ : String) (c : Coord K) :
    List Problem := (c.run tbl ctx at_).problems

/-! ### Paths -/

/-- The resolved segment of an authored segment, in the context. The transformation of the scope
is applied to the points. A mirror image turns a bend, an arc and a circle the other way. A
transformation that is not a similarity makes an ellipse of a circle given by two world points, with
the direction of the circle, and leaves a bend, an arc and a circle given otherwise to the renderer
(`Reason.frame`); so does a transformation that does not keep directions for a curve given by
directions. A transformation that the field does not hold is treated in the same way, with its
locations left to the renderer. -/
def resolveSeg (tbl : Trie (PEntry K)) (ctx : Ctx K) (s : Seg (Coord K)) : Seg (SLoc K) :=
  let ev := Coord.eval tbl ctx
  let framed (s : Seg (Coord K)) : Seg (SLoc K) :=
    s.map fun c => ctx.defer .frame (c.run tbl ctx "").full
  match s with
    | .bend c t => if !ctx.conformal then framed s else .bend (ev c) (if ctx.mirror then -t else t)
    | .arc o c ccw =>
      if !ctx.conformal then framed s else .arc (ev o) (ev c) (if ctx.mirror then !ccw else ccw)
    | .arcBy o sw =>
      if !ctx.conformal then framed s else .arcBy (ev o) (if ctx.mirror then -sw else sw)
    | .outIn .. => if ctx.homothetic then s.map ev else framed s
    | .circle o c ccw =>
      if ctx.conformal then .circle (ev o) (ev c) (if ctx.mirror then !ccw else ccw)
      else match o, c with
        | .pt po, .pt pc =>
          let side := vperp (vsub pc po)
          .ellipse (ev o) (ev c) (ev (.pt (if ccw then vadd po side else vsub po side)))
        | _, _ => framed s
    | s => s.map ev

/-- The point of a coordinate that is a point of the scope. -/
def Impl.ptOf : Coord K → Option (K × K)
  | .pt p => some p
  | _ => none

/-- The segments `ss` with the lines `hv` and `vh` between two points of the scope as two lines
through their corner, from the current point `cur` of a subpath that started at `start` (`none` for
a location that is not a point of the scope). So the corner is a point of the scope, and moves with
the transformations of the scope. -/
def Impl.withCorners : List (Seg (Coord K)) → Option (K × K) → Option (K × K) → List (Seg (Coord K))
  | [], _, _ => []
  | s :: ss, cur, start =>
    match s with
    | .hv c => match cur, ptOf c with
      | some p, some q => .line (.pt (q.1, p.2)) :: .line c :: withCorners ss (some q) start
      | _, q => s :: withCorners ss q start
    | .vh c => match cur, ptOf c with
      | some p, some q => .line (.pt (p.1, q.2)) :: .line c :: withCorners ss (some q) start
      | _, q => s :: withCorners ss q start
    | .move c | .circle _ c _ | .ellipse _ c _ => s :: withCorners ss (ptOf c) (ptOf c)
    | .line c | .quad _ c | .cubic _ _ c | .conic _ c _ | .bend c _ | .outIn c .. =>
      s :: withCorners ss (ptOf c) start
    | .arc .. | .arcBy .. => s :: withCorners ss none start
    | .close => s :: withCorners ss start start

/-- The segments of a path as the context resolves them: under a transformation that does not keep
the axes, a horizontal and a vertical line become the two lines of the scope (`Impl.withCorners`).
-/
def Ctx.segments (ctx : Ctx K) (ss : List (Seg (Coord K))) : List (Seg (Coord K)) :=
  if ctx.slanted then withCorners ss none none else ss

/-- The resolved path of an authored path, in the context: its coordinates evaluated, and the
outline of a named path put in its place. -/
def resolvePath (tbl : Trie (PEntry K)) (ctx : Ctx K) : Path (Coord K) → Path (SLoc K)
  | .segs ss r => .segs ((ctx.segments ss).map (resolveSeg tbl ctx)) r
  | .ofName n =>
    match ctx.lookup tbl n with
    | some (_, .path p) => p
    | some (fid, _) => .ofName fid
    | none => .ofName n
  | .op o p q => .op o (resolvePath tbl ctx p) (resolvePath tbl ctx q)

/-- The problems of an authored path: those of its coordinates, a horizontal and a vertical line
whose corner does not move with a transformation (`Ctx.segments`), a name that is not of a path or a
node, and the outline of a named element in an element that was itself transformed (the named
element decides the outline, so the transformation is `misused`). -/
def pathProblems (tbl : Trie (PEntry K)) (ctx : Ctx K) (at_ : String) :
    Path (Coord K) → List Problem
  | .segs ss _ =>
    (ss.flatMap fun s => s.coords.flatMap (Coord.problems tbl ctx at_) ++
      ctx.movedProblems at_ s.coords (resolveSeg tbl ctx s).coords) ++
    if ctx.slanted && (ctx.segments ss).any fun
        | .hv _ | .vh _ => true
        | _ => false
    then [.misused at_ slantedCorner] else []
  | .ofName n =>
    match ctx.lookup tbl n with
    | some (_, .path ..) | some (_, .node ..) | some (_, .fit ..) =>
      if ctx.moved.isFixed then [] else [.misused at_ movedOutline]
    | some (fid, _) => [.wrongKind at_ fid "a path or a node"]
    | none => [ctx.missing at_ n]
  | .op _ p q => pathProblems tbl ctx at_ p ++ pathProblems tbl ctx at_ q

/-- What the current point of a subpath is, for the reasons of the segments after it. -/
inductive Impl.Cur (K : Type) where
  /-- An exact point of the picture, with no offset on the page. -/
  | at_ (p : K × K)
  /-- A point that the renderer gives by a convention of drawing: a border cut, an anchor on a
  curved outline, a point of a fitted box, each also moved on the page. -/
  | given
  /-- Another point: a point with an offset on the page, a point left to the renderer for a reason
  that is not a convention, the end of an arc that the field does not hold. -/
  | other

/-- True if the renderer gives the point by a convention of drawing. -/
def Impl.Cur.isGiven : Cur K → Bool
  | .given => true
  | _ => false

/-- What a location is as the current point of a subpath. -/
def SLoc.cur : SLoc K → Cur K
  | .exact p => if p.page.isZero then .at_ p.world else .other
  | .deferred why .. => if why.conventional then .given else .other

/-- The reason `derived` for a location that the renderer gives by a convention of drawing, where
a segment computes from it: a control point, a point of a circle or of an ellipse. A location
that is floating for another reason has that reason itself (`LocOf.inexact`). -/
def SLoc.usedWhy : SLoc K → List Reason
  | .deferred why .. => if why.conventional then [.derived] else []
  | .exact _ => []

/-- The reason that the center or the direction of an arc at the location is not a point of the
field: `derived` for a location that the renderer gives by a convention of drawing, `mixed` for
a position with an offset on the page. A location that is floating for another reason has that
reason itself (`LocOf.inexact`). -/
def SLoc.centerWhy : SLoc K → List Reason
  | .deferred why .. => if why.conventional then [.derived] else []
  | .exact p => if p.page.isZero then [] else [.mixed]

/-- The reason of a control point of a cubic curve: as `SLoc.usedWhy`, but a point that the
renderer gives, moved on the page, is a convention when the curve is a bent edge between two
points that the renderer gives (`edge`): the loop of a node. -/
def SLoc.ctrlWhy (edge : Bool) : SLoc K → List Reason
  | .deferred why (.nudge ..) _ => if why.conventional && !edge then [.derived] else []
  | l => l.usedWhy

/-- The reasons of one segment and the points after it. -/
structure Impl.SegStep (K : Type) where
  /-- The reasons that the segment is floating that are not reasons of its locations. -/
  why : List Reason
  /-- The current point after the segment. -/
  cur : Cur K
  /-- The start of the subpath after the segment. -/
  start : Cur K

/-- The reasons that the segment `s` is floating that are not reasons of its locations, from the
current point `cur` of a subpath that started at `start`, and the points after it:

* an arc whose end the field does not hold (`turn`, `root`), and a curve given by directions
  that the field does not hold (`turn`) or with control points at a distance that it does not
  hold (`root`);
* a segment that computes from a point that the renderer gives (`derived`): an arc about it,
  toward it or from it, a circle or an ellipse about it or through it, a control point, the
  corner of `hv` and `vh`;
* an arc about a point, or toward a point, with an offset on the page (`mixed`).

A line, a bend and a curve by directions between two points that the renderer gives have no
reason: the edge is the drawing of a relation between two nodes. -/
def segStep (s : Seg (SLoc K)) (cur start : Cur K) : SegStep K :=
  match s with
  | .move c => ⟨[], c.cur, c.cur⟩
  | .line c | .bend c _ => ⟨[], c.cur, start⟩
  | .hv c | .vh c => ⟨if cur.isGiven || c.cur.isGiven then [.derived] else [], c.cur, start⟩
  | .quad c1 c | .conic c1 c _ => ⟨c1.usedWhy, c.cur, start⟩
  | .cubic c1 c2 c =>
    let edge := cur.isGiven && c.cur.isGiven
    ⟨c1.ctrlWhy edge ++ c2.ctrlWhy edge, c.cur, start⟩
  | .close => ⟨[], start, start⟩
  | .circle o c _ => ⟨o.usedWhy ++ c.usedWhy, c.cur, c.cur⟩
  | .ellipse o a b => ⟨o.usedWhy ++ a.usedWhy ++ b.usedWhy, a.cur, a.cur⟩
  | .outIn c o i _ =>
    let turn : List Reason :=
      if (Scalar.unit? (K := K) o).isNone || (Scalar.unit? (K := K) i).isNone then [.turn] else []
    let root : List Reason := match cur, c.cur with
      | .at_ a, .at_ b => if (dist? a b).isNone then [.root] else []
      | .other, .at_ _ => [.derived]
      | _, _ => []
    ⟨turn ++ root, c.cur, start⟩
  | .arcBy o sweep =>
    match cur, o.world? with
    | .at_ a, some c =>
      match rotate? sweep c a with
      | some e => ⟨[], .at_ e, start⟩
      | none => ⟨[.turn], .other, start⟩
    | .given, _ => ⟨[.derived], .other, start⟩
    | .other, some _ => ⟨[.derived], .other, start⟩
    | _, none => ⟨o.centerWhy, .other, start⟩
  | .arc o to _ =>
    match cur, o.world?, to.world? with
    | .at_ a, some c, some t =>
      let r2 := radiusSq c a
      let t2 := radiusSq c t
      if keq r2 t2 then ⟨[], .at_ t, start⟩
      else if Scalar.isZero t2 then ⟨[.root], .other, start⟩
      else match Scalar.sqrt? (r2 / t2) with
        | some k => ⟨[], .at_ (homothety c k t), start⟩
        | none => ⟨[.root], .other, start⟩
    | .given, _, _ => ⟨[.derived], .other, start⟩
    | .other, some _, some _ => ⟨[.derived], .other, start⟩
    | _, _, _ => ⟨o.centerWhy ++ to.centerWhy, .other, start⟩

/-- The reasons of the segments `ss` from the current point `cur` of a subpath that started at
`start`, after the reasons `acc` in reverse. -/
def segsWhyGo : List (Seg (SLoc K)) → Cur K → Cur K → List Reason → List Reason
  | [], _, _, acc => acc.reverse
  | s :: ss, cur, start, acc =>
    segsWhyGo ss (segStep s cur start).cur (segStep s cur start).start
      ((segStep s cur start).why.reverse ++ acc)

/-- The reasons that the segments `ss` are floating that are not reasons of their locations, from
the current point `cur` of a subpath that started at `start`: those of each segment in order
(`segStep`). -/
def segsWhy (ss : List (Seg (SLoc K))) (cur start : Cur K) : List Reason :=
  segsWhyGo ss cur start []

/-- The reasons that a resolved path is floating that are not reasons of its locations. -/
def pathWhy : Path (SLoc K) → List Reason
  | .segs ss _ => segsWhy ss .other .other
  | .ofName _ => []
  | .op _ p q => pathWhy p ++ pathWhy q

/-- True if the resolved path is an edge attached to a node: its first or its last location is
given by the renderer by a convention of drawing. -/
def Impl.attached (q : Path (SLoc K)) : Bool :=
  let given (l : Option (SLoc K)) : Bool := ((l.bind LocOf.why?).map Reason.conventional).getD false
  given q.coords.head? || given q.coords.getLast?

/-- True if the style `st` rounds a corner of the path `p`: it has a radius for the corners, and
the path has two straight pieces or takes the outline of other elements. The line that the renderer
draws is then not the path itself. -/
def roundsCorners {C : Type} (st : StyleDelta) (p : Path C) : Bool :=
  st.rounded.any (0 < ·) && match p with
    | .segs ss _ => 2 ≤ ss.countP (fun
        | .line _ | .close => true
        | _ => false) || ss.any fun
        | .hv _ | .vh _ => true
        | _ => false
    | _ => true

/-- The reasons that the position at the fraction `t` of the length of the resolved path `q` is
floating, for a label or a marking there; `rounded` is true for a path whose style rounds its
corners (`roundsCorners`):

* on a path with rounded corners, `length`: the position is on the line that the renderer draws;
* on one straight segment, and on an edge attached to a node (`Impl.attached`: the renderer puts
  the label on the edge that it cuts, by the same convention), the reasons of the locations of
  the path;
* at the middle of one bent segment between two positions, none (the curve is symmetric);
* else none when the field holds the point (`Path.pointAt?`), and `length`, or the reason that
  the path is not a path of points of the field, when it does not. -/
def alongWhy (q : Path (SLoc K)) (t : Rat) (rounded : Bool := false) : List Reason :=
  if rounded then [.length] else match q with
  | .segs [.move a, .line b] _ => a.inexact ++ b.inexact
  | q =>
    if attached q then q.coords.flatMap LocOf.inexact
    else match q, t == 1 / 2 with
      | .segs [.move a, .bend b _] _, true => a.inexact ++ b.inexact
      | q, _ =>
        match worldPath q with
        | .ok wp => if (wp.pointAt? t).isSome then [] else [.length]
        | .error why => [if why == .meet then .length else why]

/-- The reason `length` for a mark of the shape `shape` of whose line the style `st` draws only a
part that ends inside it: the renderer puts the ends of the part by length, on the outline of a node
or on a path. None when the field holds the lengths of the path, whose pieces are straight then; the
line is not shortened and has no rounded corner. None also for a node that has no line. -/
def partWhys (st : StyleDelta) (shape : Mark.ShapeOf (SPos K) BoxRef K) : List Reason :=
  match st.trim with
  | none => []
  | some (a, b) =>
    if !st.stroked.getD true || b ≤ a || (a ≤ 0 && 1 ≤ b) then []
    else match shape with
      | .path q =>
        let held := !roundsCorners st q && st.shorten.isNone && match worldPath q with
          | .ok wp => match wp.lengths? with
            | some ls => ls.all (·.arcs.isEmpty)
            | none => false
          | .error _ => false
        if held then [] else [.length]
      | .node _ _ s _ _ => if s matches .plain then [] else [.length]
      | _ => []

/-! ### Elements -/

/-- The state of a resolution: the resolved picture so far, with its lists in reverse. -/
structure St (K : Type) where
  /-- The marks, the last first. -/
  marks : List (PMark K) := []
  /-- The names. -/
  names : Trie (PEntry K) := .nil
  /-- The groups, the last first. -/
  groups : List (GroupOf (SPos K) K) := []
  /-- The problems, the last first. -/
  problems : List Problem := []
  /-- The boxes of the nodes, the last first. -/
  boxes : List BoxRef := []
  /-- The number of nodes. -/
  nboxes : Nat := 0
  /-- The floating parts without a mark, the last first. -/
  notes : List (String × List Reason) := []
  /-- The meeting points of pairs of named paths that are computed already (`Ctx.meets`). -/
  meets : List ((String × String) × Except Reason (List (K × K))) := []

/-- The state with the entry `e` at the name `name` of an element with the id `id` in the context:
nothing for an element without a name; a problem for a text that is not a name, and for a name
that an earlier element has. The first element of a name keeps it. -/
def St.name (st : St K) (ctx : Ctx K) (name id : String) (e : PEntry K) : St K :=
  match nameKey? name with
  | none => if name.isEmpty then st else { st with problems := .badName id name :: st.problems }
  | some k =>
    let fk := Key.join ((ctx.scopes.head?.map (·.2)).getD []) k
    match st.names.find? fk with
    | some _ => { st with problems := .duplicateName id :: st.problems }
    | none => { st with names := st.names.insert fk e }

/-- The problems `ps` in reverse order, each once (`seen` are those met), in front of `acc`. -/
def Impl.reportRev : List Problem → List Problem → List Problem → List Problem
  | [], _, acc => acc
  | p :: ps, seen, acc =>
    if seen.contains p then reportRev ps seen acc else reportRev ps (p :: seen) (p :: acc)

/-- The state with the problems `ps` (in order, each once) added. -/
def St.report (st : St K) (ps : List Problem) : St K :=
  { st with problems := reportRev ps [] st.problems }

/-- The state with the note that the element `id` without a mark is floating for the reasons
`rs`; nothing for no reason. -/
def St.note (st : St K) (id : String) (rs : List Reason) : St K :=
  match rs with
  | [] => st
  | rs => { st with notes := (id, rs) :: st.notes }

/-- The style of an element with the change `d` in the context: the changes of the scopes, then
`d`, with the named styles of the picture put in place. -/
def Ctx.styleOf (ctx : Ctx K) (d : StyleDelta) (every : List String := []) : StyleDelta :=
  let s := d.over ctx.style
  { s with use := every ++ s.use }.expand ctx.styles ctx.styles.length

/-- The problems of the style `sty` of the element `id`: a pattern or a marking with a small
picture, or a node shape, that the picture does not define. -/
def Ctx.styleProblems (ctx : Ctx K) (id : String) (sty : StyleDelta) : List Problem :=
  let pic (n : String) : List Problem :=
    if ctx.pics.contains n then [] else [.undefined id "small picture" n]
  (match sty.fill with
    | some (.pattern (.tile n) _) => pic n
    | _ => []) ++
  (match sty.decoration.map (·.kind) with
    | some (.markings ms) => ms.flatMap fun m =>
      match m.2 with
      | .pic n => pic n
      | _ => []
    | _ => []) ++
  (match sty.shape with
    | some (.named n) =>
      if (ctx.shapes.lookup n).isSome then [] else [.undefined id "node shape" n]
    | _ => [])

/-- The mark of an element with the id `id`, the shape `shape` and the change of style `d`, in
the context. -/
def Ctx.mark (ctx : Ctx K) (id : String) (shape : Mark.ShapeOf (SPos K) BoxRef K)
    (d : StyleDelta) (parts : List (String × StyleDelta) := []) (why : List Reason := [])
    (every : List String := []) : PMark K :=
  let st := ctx.styleOf d every
  { id, shape, style := st, layer := st.layer.getD .main, frame := ctx.frame,
    frameWhy := ctx.why, groups := ctx.groups, illustration := ctx.illustration, parts, why }

/-- The marks of the labels `ls` of the element `id`, numbered from `k`, in front of `acc` in
reverse order. `why` gives the reasons that the place of a label is floating. -/
def Ctx.labelMarks (ctx : Ctx K) (id : String) (why : Label → List Reason) :
    Nat → List Label → List (PMark K) → List (PMark K)
  | _, [], acc => acc
  | k, l :: ls, acc =>
    ctx.labelMarks id why (k + 1) ls
      (ctx.mark (labelId id k) (.label id l) {} [] (why l) :: acc)

/-- The place on the page, in points, of the exact position `l` whose offset on the page is a
constant, for the length `s` of a unit: `s · world + offset`. None for a location left to the
renderer and for an offset that depends on a measure (the size of a box). -/
def pagePoint? (s : K) : SLoc K → Option (K × K)
  | .exact p =>
    if p.page.x.terms.isEmpty && p.page.y.terms.isEmpty then
      some (s * p.world.1 + Scalar.ofRat p.page.x.const,
        s * p.world.2 + Scalar.ofRat p.page.y.const)
    else none
  | _ => none

/-- The transformation of a scope, composed from its steps, after the map `m` (`none` for the
identity): the affine map of the steps, or the reason `turn` when the field does not hold a
rotation. An `origin` step is the identity here (`splitOrigin`, `Ctx.enter`). -/
def stepsAff : List (Xform.Step K) → Option (Aff K) → Except Reason (Option (Aff K))
  | [], m => .ok m
  | .origin _ :: ss, m => stepsAff ss m
  | s :: ss, m =>
    match Aff.ofStep? s, m with
    | some n, some m => stepsAff ss (some (n.comp m))
    | some n, none => stepsAff ss (some n)
    | none, _ => .error .turn

/-- True if the step is a similarity; a rotation is one also when the field does not hold it. -/
def Impl.stepConformal (s : Xform.Step K) : Bool := ((Aff.ofStep? s).map Aff.conformal).getD true

/-! ### What a mark states, after a transformation

A similarity keeps right angles and the equality of lengths and of angles, so the outermost
similarities of a frame do not count, also when the field does not hold their turns. The other steps
are taken exactly when the field holds their turns. Otherwise the turns are taken near
(`NearTurn.unit`), in the arithmetic of the field: a property that is then false by more than the
error (`nearError`) is false, and a property that is not is not decided. -/

/-- The frame without its outermost similarities (its last steps). -/
def Impl.shapeSteps : List (Xform.Step K) → List (Xform.Step K)
  | [] => []
  | s :: ss =>
    match shapeSteps ss with
    | [] => if stepConformal s then [] else [s]
    | rest => s :: rest

/-- The steps with each run of rotations about one point as one rotation. -/
def Impl.mergeTurns : List (Xform.Step K) → List (Xform.Step K)
  | [] => []
  | s :: ss =>
    match s, mergeTurns ss with
    | .rotate t o, .rotate u o' :: rest =>
      if veq o o' then .rotate (t + u) o :: rest else .rotate t o :: .rotate u o' :: rest
    | s, rest => s :: rest

/-- The steps for vectors: without translations and scalings that are the same in all directions,
which keep what a mark states, and with every rotation about the origin. -/
def Impl.vectorSteps (ss : List (Xform.Step K)) : List (Xform.Step K) :=
  mergeTurns (ss.filterMap fun
    | .shift _ | .origin _ => none
    | .scale sx sy => if keq sx sy then none else some (.scale sx sy)
    | .rotate t _ => some (.rotate t origin)
    | s => some s)

/-- An affine map that is exact, or near an exact one: with bounds for the sizes (`Vec.vsize`) of
the images of a vector and of the origin, from which the error of a near map follows. -/
structure Impl.NearAff (K : Type) where
  /-- The map. -/
  map : Aff K
  /-- The size of the image of a vector is at most `grow` times the size of the vector. -/
  grow : K
  /-- A bound for the size of the image of the origin, and of the numbers that it comes from. -/
  shift : K
  /-- True if the map is exact. -/
  exact : Bool

/-- The exact map `m`. -/
def Impl.NearAff.ofAff (m : Aff K) : NearAff K :=
  ⟨m, vsize (m.a, m.b) + vsize (m.c, m.d), vsize (m.e, m.f), true⟩

/-- The map of a step that is not an `origin` step, near it when the field does not hold its
turn. -/
def Impl.NearAff.ofStep (s : Xform.Step K) : NearAff K :=
  match Aff.ofStep? s, s with
  | some m, .rotate _ o => { ofAff m with shift := Scalar.ofRat 3 * vsize o }
  | some m, .reflect a _ => { ofAff m with shift := Scalar.ofRat 3 * vsize a }
  | some m, _ => ofAff m
  | none, .rotate t o =>
    let u := NearTurn.unit t
    let l : Aff K := { Aff.id with
      a := Scalar.ofRat u.1, b := Scalar.ofRat u.2
      c := Scalar.ofRat (-u.2), d := Scalar.ofRat u.1 }
    { ofAff (l.withOrigin (vsub o (l.lin o))) with
      shift := Scalar.ofRat 3 * vsize o, exact := false }
  | none, _ => ofAff Aff.id

/-- The map of the steps `ss`, the first step first. An `origin` step puts the origin at its point,
which is in the coordinates of the steps after it, and keeps the linear part of these; `none` when
its coordinate is not a point. -/
def Impl.NearAff.ofSteps : List (Xform.Step K) → Option (NearAff K)
  | [] => some (ofAff Aff.id)
  | s :: outer =>
    (ofSteps outer).bind fun F =>
      match s with
      | .origin (.pt p) =>
        some { F with map := F.map.withOrigin (F.map.apply p), shift := F.grow * vsize p + F.shift }
      | .origin _ => none
      | s =>
        let n := ofStep s
        some ⟨F.map.comp n.map, F.grow * n.grow, F.grow * n.shift + F.shift, F.exact && n.exact⟩

/-- The bound of the error of a computation with near turns, for numbers of the size 1. The turns
are within `10⁻²⁶`, and the computations have some tens of steps. -/
def Impl.nearError : Rat := 1 / 10 ^ 20

/-- True if a number computed with near turns from terms of the size `size` is not zero. -/
def Impl.farFromZero (v size : K) : Bool := klt (Scalar.ofRat nearError * size) (kabs v)

/-- True if the vectors `x` and `y`, computed with near turns from numbers of the sizes `sx` and
`sy`, are not at a right angle. -/
def Impl.notRight (x y : K × K) (sx sy : K) : Bool := farFromZero (vdot x y) (sx * sy)

/-- True if the property, which is stated of points before the near map `m`, is false after it. -/
def Impl.nearFalse (m : NearAff K) (c : Claim (K × K)) : Bool :=
  let vec := fun (p q : K × K) =>
    let v := vsub q p
    (m.map.lin v, m.grow * vsize v)
  let lengths := fun (segs : List ((K × K) × (K × K))) =>
    match segs.map fun s => vec s.1 s.2 with
    | [] => false
    | (x, sx) :: rest => rest.any fun (y, sy) =>
        farFromZero (vnormSq x - vnormSq y) (sx * sx + sy * sy)
  let angles := fun (as : List ((K × K) × (K × K) × (K × K))) =>
    match as.map fun s =>
      let ((x, sx), (y, sy)) := (vec s.2.1 s.1, vec s.2.1 s.2.2)
      (cosineSq x origin y, (sx * sy) * (sx * sy)) with
    | [] => false
    | (c, sc) :: rest => rest.any fun (e, se) => farFromZero (c.1 * e.2 - e.1 * c.2) (sc * se)
  match c with
  | .equalLengths segs => lengths segs
  | .equalAngles as => angles as
  | .equalArcs arcs => lengths (arcs.flatMap fun s => [(s.1, s.2.1), (s.1, s.2.2)]) ||
      angles (arcs.map fun s => (s.2.1, s.1, s.2.2))
  | .rightAngle a v b =>
    let ((x, sx), (y, sy)) := (vec v a, vec v b)
    notRight x y sx sy

/-- Whether the property, which is stated in the coordinates of the scope of `ctx`, holds in the
picture: `none` when it is not decided. In a floating field it is not tested. -/
def Ctx.claimCheck (ctx : Ctx K) (c : Claim (K × K)) : Option Bool :=
  if Scalar.floating K || ctx.conformal then some true
  else if !ctx.turned then some ((c.map (ctx.aff.getD Aff.id).apply).holds)
  else match shapeSteps (vectorSteps ctx.frame.steps) with
    | [] => some true
    | ss => (NearAff.ofSteps ss).bind fun m =>
      if m.exact then some ((c.map m.map.apply).holds)
      else if nearFalse m c then some false else none

/-- A point that is exact, or near an exact one, with a bound for the sizes of the numbers that it
comes from. -/
structure Impl.NearPt (K : Type) where
  /-- The point. -/
  at_ : K × K
  /-- The bound. -/
  size : K
  /-- True if the point is exact. -/
  exact : Bool

/-- True if the two steps are one step; false for some steps that are one but have coordinates that
are not points or anchors. -/
def Impl.sameStep : Xform.Step K → Xform.Step K → Bool
  | .shift v, .shift w => veq v w
  | .scale x y, .scale x' y' => veq (x, y) (x', y')
  | .rotate t o, .rotate t' o' => t == t' && veq o o'
  | .reflect a b, .reflect a' b' => veq a a' && veq b b'
  | .matrix a b c d, .matrix a' b' c' d' => veq (a, b) (a', b') && veq (c, d) (c', d')
  | .origin (.pt p), .origin (.pt q) => veq p q
  | .origin (.anchor n a), .origin (.anchor n' a') => n == n' && a == a'
  | _, _ => false

/-- The map from the coordinates of a frame to those before the steps `base`; `none` when `base` is
not the end of the frame. -/
def Impl.mapBefore (base : List (Xform.Step K)) (frame : Xform K) : Option (NearAff K) :=
  let n := frame.steps.length - base.length
  let after := frame.steps.drop n
  if after.length == base.length && (after.zip base).all fun (s, t) => sameStep s t then
    NearAff.ofSteps (mergeTurns (frame.steps.take n))
  else none

/-- The point of the coordinate `c`, whose names are full ids, by the rules of `Coord.run`, with
near turns where the field does not hold them, in the coordinates before the steps `base`. `F` is
the map of its frame to these coordinates.
`none` for a point that depends on the page or on a curve, for a corner after a transformation, and
when the depth is used up. -/
def Impl.pointBefore (tbl : Trie (PEntry K)) (base : List (Xform.Step K)) :
    Nat → NearAff K → Coord K → Option (NearPt K)
  | 0, _, _ => none
  | fuel + 1, F, c =>
    let go := pointBefore tbl base fuel F
    let moved := fun (p : NearPt K) (v : K × K) (size : K) (exact : Bool) =>
      (⟨vadd p.at_ (F.map.lin v), p.size + F.grow * size, p.exact && F.exact && exact⟩ : NearPt K)
    let loc : SLoc K → Option (NearPt K) := fun
      | .exact p =>
        if base.isEmpty && p.page.isZero then some ⟨p.world, vsize p.world, true⟩ else none
      | .deferred why c frame =>
        if why == .unresolved then none
        else (mapBefore base frame).bind fun F => pointBefore tbl base fuel F c
    match c with
    | .pt p => some ⟨F.map.apply p, F.grow * vsize p + F.shift, F.exact⟩
    | .anchor n a =>
      match tbl.find? (keyOf n) with
      | some (.coord l) => loc l
      | some (.node l ..) => if a == .center then loc l else none
      | _ => none
    | .shift c v => (go c).map fun p => moved p v (vsize v) true
    | .polar c r t => (go c).map fun p =>
        let size := Scalar.ofRat 2 * kabs r
        match Scalar.unit? (K := K) t with
        | some u => moved p (vsmul r u) size true
        | none =>
          let u := NearTurn.unit t
          moved p (vsmul r (Scalar.ofRat u.1, Scalar.ofRat u.2)) size false
    | .between p q t =>
      match go p, go q with
      | some p, some q =>
        let s : K := Scalar.ofRat (1 + if t < 0 then -t else t)
        some ⟨vlerp p.at_ q.at_ t, s * (p.size + q.size), p.exact && q.exact⟩
      | _, _ => none
    | .corner p q =>
      match go p, go q with
      | some p, some q =>
        if base.isEmpty then some ⟨(p.at_.1, q.at_.2), p.size + q.size, p.exact && q.exact⟩
        else none
      | _, _ => none
    | .foot p q r =>
      match go p, go q, go r with
      | some p, some q, some r =>
        let n := vnormSq (vsub r.at_ q.at_)
        if Scalar.isZero n then none
        else
          -- the quotient multiplies the errors when the two points are near each other
          let size := p.size + q.size + r.size
          let worse := one + size * size / n
          some ⟨Geo.foot p.at_ q.at_ r.at_, size * worse * worse, p.exact && q.exact && r.exact⟩
      | _, _, _ => none
    | .lineMeet p q r s =>
      match go p, go q, go r, go s with
      | some p, some q, some r, some s =>
        let size := p.size + q.size + r.size + s.size
        let den := kabs (vcross (vsub q.at_ p.at_) (vsub s.at_ r.at_))
        (lineMeet? p.at_ q.at_ r.at_ s.at_).map fun m =>
          let worse := one + size * size / den
          ⟨m, size * worse * worse, p.exact && q.exact && r.exact && s.exact⟩
      | _, _, _, _ => none
    | .nudge .. | .border .. | .meet .. | .along .. => none

/-- The depth to which `Ctx.rightAngleNear` follows the coordinates and the names. -/
def Impl.nearDepth : Nat := 64

/-- Whether the coordinates `a`, `v`, `b` of the scope of `ctx` make a right angle at `v`, when one
of them is left to the renderer because the field does not hold a turn: `some false` when they do
not, `some true` when they do and no near turn is needed for it, and `none` when that is not
decided. The outermost similarities of the frame do not count, and a scope that a step takes to a
line or a point has no angle. -/
def Ctx.rightAngleNear (ctx : Ctx K) (tbl : Trie (PEntry K)) (a v b : Coord K) : Option Bool :=
  let full := fun (c : Coord K) => (c.run tbl ctx "").full
  let steps := ctx.frame.steps
  let own := if ctx.turned then shapeSteps steps else steps
  let base := steps.drop own.length
  let F := if ctx.turned then NearAff.ofSteps (mergeTurns own)
    else if ctx.why.isSome then none else some (NearAff.ofAff (ctx.aff.getD Aff.id))
  let flat := own.any fun s => ((Aff.ofStep? s).map fun m => Scalar.isZero m.det).getD false
  if flat then some true
  else F.bind fun F =>
    let point := fun (c : Coord K) => pointBefore tbl base nearDepth F (full c)
    match point a, point v, point b with
    | some a, some v, some b =>
      if a.exact && v.exact && b.exact then some (isRightAngle a.at_ v.at_ b.at_)
      else if notRight (vsub a.at_ v.at_) (vsub b.at_ v.at_) (a.size + v.size) (b.size + v.size)
      then some false else none
    | _, _, _ => none

/-- Whether the positions `a`, `v`, `b` of a right-angle mark make a right angle at `v`: `some
true` or `some false` when the field decides it, in the coordinates of the picture when no
position has an offset on the page, and on the page when the scale of the page is known
(`Ctx.pageScale`) and every offset is a constant; `none` when it depends on a measure, on a scale
that only the renderer gives, or on a location left to the renderer (`Ctx.rightAngleNear` then
decides more of the marks). In a floating field, where a computed foot is not exactly a foot, the
mark is not checked; the picture is floating there anyway. -/
def rightAngleCheck (scale : Option K) (a v b : SLoc K) : Option Bool :=
  if Scalar.floating K then some true
  else match worldPoints [a, v, b] with
  | .ok [x, y, z] => some (isRightAngle x y z)
  | _ =>
    match scale with
    | some s => match pagePoint? s a, pagePoint? s v, pagePoint? s b with
      | some x, some y, some z => some (isRightAngle x y z)
      | _, _, _ => none
    | none => none

/-- The problem of the element `at_` in a scope that the author transformed (`Ctx.ownScope`) when
one of its coordinates `cs`, or one of the outlines `outlines` that its path takes, names an element
that was resolved before the scope began, outside it: the name keeps its place, so the element
would not move with the scope, and it is `misused` (`scopeName`). A name of an element inside the
scope moves with it. -/
def Ctx.scopeNameProblems (ctx : Ctx K) (at_ : String) (cs : List (Coord K))
    (outlines : List String := []) : List Problem :=
  match ctx.ownScope with
  | none => []
  | some (_, before) =>
    if (cs.flatMap Coord.nameRefs ++ outlines).any (fun n => (ctx.lookup before n).isSome) then
      [.misused at_ scopeName]
    else []

/-- True if the locations are one exact position. -/
def Impl.onePoint : List (SLoc K) → Bool
  | .exact p :: ls => ls.all fun
    | .exact q => veq p.world q.world && p.page == q.page
    | _ => false
  | _ => false

/-- What is wrong when the path `p`, which the context resolves to `q`, draws nothing whatever its
style is: it has no line and no curve, all its points are one point, or it is an edge from a node
to itself. A line of no length whose ends are not `.butt` in its style `sty` is a dot. A scope
whose transformation takes the plane to a line or a point (a scaling by zero, the first picture of
a thing that grows) is not a fault of the path. -/
def Ctx.emptyPath (ctx : Ctx K) (p : Path (Coord K)) (q : Path (SLoc K)) (sty : StyleDelta) :
    Option String :=
  if ctx.mayVanish then none
  else match p, q with
  | .segs ss _, .segs qs _ =>
    let still := ss.all fun
      | .move _ | .close => true
      | _ => false
    let dotted := sty.stroked.getD true && (sty.cap.getD .butt) != .butt
    if still then some "the path has no line and no curve, so it draws nothing"
    else if !ctx.singular && !dotted && onePoint (qs.flatMap Seg.coords) then
      some "all points of the path are one point, so it draws nothing"
    else match ss with
      | [.move (.border a _), .line (.border b _)] | [.move (.border a _), .bend (.border b _) _] =>
        if a == b then some "an edge from a node to itself has no length (`loop` draws a loop)"
        else none
      | _ => none
  | _, _ => none

/-- What is wrong with a mark of geometry at the locations of `a` whatever they are: a side of an
angle, or the direction of a corner, that is a point (`Ctx.emptyPath` for the exception). -/
def Ctx.pointSide (ctx : Ctx K) (a : Annot (SLoc K)) : Option String :=
  if ctx.singular || ctx.mayVanish then none
  else match a with
  | .rightAngle a v b | .angle a v b _ =>
    if onePoint [a, v] || onePoint [b, v] then
      some "an angle has two sides, and a side of this one is a point"
    else none
  | .corner p q =>
    if onePoint [p, q] then some "the corner has no direction, because its two points are one point"
    else none

/-- The problems of the changes of its own style that the leaf `l` cannot show (`Leaf.idle`), when
it is drawn in the style `sty`. In the picture of a moment every line counts as drawn in part;
`Scene.neverDrawn` finds the changes of an end that no time of the scene shows. -/
def Ctx.idle (ctx : Ctx K) (id : String) (l : Leaf K) (sty : StyleDelta) : List Problem :=
  let sty := if ctx.moment then { sty with trim := some (0, 1 / 2) } else sty
  (l.idle sty).map (Problem.misused id)

/-- The state with the leaf `l`, element number `i` of its scope, added: its marks, its name and
its problems. `id` is the id of the element.

A node whose place is a location left to the renderer keeps the reason of the location: a marker
or a label put exactly at a border cut is a convention of drawing. A node placed by an anchor on
its own curved outline is `derived`. A box that fits around elements, in an element that was
itself transformed, is the problem `misused`: the elements decide the box. In a mirror image the
rays of an angle mark change places (`Annot.mirrored`), so the mark shows the same angle. A modifier
that does not apply is told once for the element, and so is each change of its own style that it
cannot show (`Leaf.idle`). -/
def St.addLeaf (ctx : Ctx K) (id : String) : Leaf K → St K → St K
  | .path name p style labels, st =>
    let q := resolvePath st.names ctx p
    let every := ["every path"]
    let sty : StyleDelta := ctx.styleOf style every
    let rounded := roundsCorners sty p
    let marked : List Reason := match (sty.decoration.map (·.kind) : Option DecorationKind) with
      | some (.markings ms) => ms.flatMap fun m => alongWhy q m.1 rounded
      | _ => []
    let marks := ctx.labelMarks id (fun l => alongWhy q l.pos rounded) 0 labels
      (ctx.mark id (.path q) style [] (pathWhy q ++ marked ++ partWhys sty (.path q)) every
        :: st.marks)
    ({ st with marks }.report (pathProblems st.names ctx id p ++
      ((ctx.emptyPath p q sty).map (Problem.degenerate id)).toList ++
      ctx.scopeNameProblems id p.coords p.names ++
      ctx.styleProblems id sty ++
      ctx.idle id (.path name p style labels) sty)).name
      ctx name id (.path q rounded)
  | .node name pos text a style labels parts, st =>
    let sty := ctx.styleOf style ["every node"]
    let box : BoxRef := ⟨st.nboxes, BoxSpec.ofStyle sty text⟩
    let shape := sty.shape.getD .plain
    let e := pos.run st.names ctx id
    let at_ := Coord.eval st.names ctx pos
    let center : SLoc K := match at_ with
      | .exact p =>
        match anchorOffset? ctx.shapes box.index shape a with
        | some off => .exact { p with page := p.page - off }
        | none => ctx.defer .derived e.full
      | l => l
    let marks := ctx.labelMarks id (fun _ => []) 0 labels
      (ctx.mark id (.node center box shape text a) style parts
        (partWhys sty (.node center box shape text a)) ["every node"] :: st.marks)
    ({ st with marks, boxes := box :: st.boxes, nboxes := st.nboxes + 1 }.report
      (e.problems ++ ctx.movedProblems id [pos] [center] ++
        ctx.scopeNameProblems id [pos] ++
        ctx.styleProblems id sty ++
        ctx.idle id (.node name pos text a style labels parts) sty)).name ctx name id
          (.node center box shape text)
  | .coord name c, st =>
    let l := Coord.eval st.names ctx c
    ((st.note id l.inexact).report (c.problems st.names ctx id ++
      ctx.movedProblems id [c] [l] ++ ctx.scopeNameProblems id [c])).name ctx name id
      (.coord l)
  | .fit name around sep style, st =>
    let found := around.map fun n => (n, ctx.lookup st.names n)
    let part := fun (n : String) => ctx.partOf st.names n
    let ids := found.map fun (n, r) => ((r.map (·.1)).orElse fun _ => part n).getD n
    let problems := found.filterMap fun (n, r) =>
      match r with
      | none => if (part n).isSome then none else some (ctx.missing id n)
      | some (_, .node ..) | some (_, .coord _) | some (_, .fit ..) | some (_, .path ..) => none
      | some (fid, _) => some (.wrongKind id fid "a node, a coordinate or a path")
    let problems := problems ++ (if ctx.moved.isFixed then [] else [.misused id movedOutline]) ++
      ctx.scopeNameProblems id [] around ++
      ctx.idle id (.fit name around sep style) (ctx.styleOf style ["every node"])
    let shape := (ctx.styleOf style ["every node"]).shape.getD .rect
    let why : List Reason := found.filterMap fun (n, r) =>
      match r with
      | none => (part n).map fun _ => .declared partWhy
      | some (_, .node c ..) | some (_, .coord c) => c.why?.map Reason.input
      | some (_, .fit _ w) => w
      | some (_, .path ..) => some .outline
      | _ => none
    ({ st with marks := ctx.mark id (.fit ids sep shape) style [] why ["every node"]
        :: st.marks }.report problems).name ctx name id (.fit ids why.head?)
  | .annot name a style, st =>
    let ls := a.map (Coord.eval st.names ctx)
    let b := if ctx.mirror then ls.mirrored else ls
    let check := match b, ctx.singular with
      | .rightAngle x v y, false =>
        match rightAngleCheck ctx.pageScale x v y, a with
        | none, .rightAngle c d e => ctx.rightAngleNear st.names c d e
        | told, _ => told
      | _, _ => some true
    let bad : List Problem := match ctx.pointSide b with
      | some what => [.degenerate id what]
      | none => if check == some false then [.falseMark id "a right angle"] else []
    let why : List Reason := if check.isNone then [.unchecked] else []
    ({ st with marks := ctx.mark id (.annot b) style [] why :: st.marks }.report
      (a.coords.flatMap (Coord.problems st.names ctx id) ++
        ctx.movedProblems id a.coords ls.coords ++ ctx.scopeNameProblems id a.coords ++
        bad ++ ctx.idle id (.annot name a style) (ctx.styleOf style))).name ctx name id .other
  | .raster name lo hi image, st =>
    let shape := Mark.ShapeOf.raster (Coord.eval st.names ctx lo) (Coord.eval st.names ctx hi) image
    ({ st with marks := ctx.mark id shape {} :: st.marks }.report
      (lo.problems st.names ctx id ++ hi.problems st.names ctx id ++
        ctx.movedProblems id [lo, hi] shape.locs ++
        ctx.scopeNameProblems id [lo, hi])).name ctx name id .other
  | .misused modifier l, st =>
    let st := St.addLeaf { ctx with mayVanish := true } id l st
    if st.problems.contains (.misused id modifier) then st else st.report [.misused id modifier]

/-- The steps of a scope before its last `origin` step, the coordinate of that step, which places
the scope, and the steps after it; `none` when there is no such step. -/
def splitOrigin :
    List (Xform.Step K) → Option (List (Xform.Step K) × Coord K × List (Xform.Step K))
  | [] => none
  | s :: ss =>
    match splitOrigin ss, s with
    | some (before, c, after), _ => some (s :: before, c, after)
    | none, .origin c => some ([], c, ss)
    | none, _ => none

/-- `splitOrigin` for the resolution of the scope. The steps after the `origin` step move the place
of the scope. A place given by a name is not moved by them: such steps are before the `origin` step
in the result, which is the same for translations, and other steps are a problem
(`Scope.stepProblems`). -/
def placing (ss : List (Xform.Step K)) :
    Option (List (Xform.Step K) × Coord K × List (Xform.Step K)) :=
  (splitOrigin ss).map fun (before, c, after) =>
    if c.hasName then (before ++ after, c, []) else (before, c, after)

/-- The steps that are not `origin` steps. -/
def Impl.noOrigin (ss : List (Xform.Step K)) : List (Xform.Step K) :=
  ss.filter fun
    | .origin _ => false
    | _ => true

/-- True if the step turns the plane over. -/
def Impl.stepMirror (s : Xform.Step K) : Bool := ((Aff.ofStep? s).map Aff.mirror).getD false

/-- The context with its coordinates under the steps `ss`, which are not `origin` steps. When the
field does not hold a turn among them, the map of the context stays, and the context knows only
whether the steps keep circles and whether they turn the plane over (`Ctx.turned`). -/
def Ctx.under (ctx : Ctx K) (ss : List (Xform.Step K)) : Ctx K :=
  match stepsAff ss none with
  | .ok none => { ctx with frame := ctx.frame.comp ⟨ss⟩ }
  | .ok (some n) =>
    { ctx with
      aff := match ctx.aff with
        | some m => some (m.comp n)
        | none => some n
      conformal := ctx.conformal && n.conformal
      mirror := ctx.mirror != n.mirror
      homothetic := ctx.homothetic && n.homothetic
      frame := ctx.frame.comp ⟨ss⟩ }
  | .error why =>
    { ctx with
      conformal := ctx.conformal && ss.all stepConformal
      mirror := ss.foldl (fun m s => m != stepMirror s) ctx.mirror
      homothetic := false
      frame := ctx.frame.comp ⟨ss⟩
      turned := true
      why := ctx.why.or (some why) }

/-- The context of the coordinates of the scope `s` in the context `ctx` around it, with nothing but
its transformation changed.

The steps before the `origin` step that places the scope are of the scope itself. Its coordinate is
in the coordinates of the steps after it (`placing`), so they move the place of the scope too. The
`origin` step keeps the linear part of all the steps: the origin of the scope goes to the
coordinate, moved by the translation of the steps before. A coordinate that is not an exact position
leaves every location in the scope to the renderer. -/
def Ctx.placed (ctx : Ctx K) (tbl : Trie (PEntry K)) (s : Scope K) : Ctx K :=
  match placing s.xform.steps with
  | none => ctx.under s.xform.steps
  | some (before, c, after) =>
    let around := if after.isEmpty then ctx else ctx.under (noOrigin after)
    let e := c.run tbl around ""
    let own := noOrigin before
    let inner := around.under own
    let frame := around.frame.comp ⟨own ++ [.origin e.full]⟩
    match Coord.eval tbl around c with
    | .exact p =>
      let local_ : Aff K := match stepsAff own none with
        | .ok (some n) => n
        | _ => Aff.id
      let at_ := vadd (around.lin (local_.apply origin)) p.world
      { inner with aff := some ((inner.aff.getD Aff.id).withOrigin at_), page := p.page, frame }
    | l => { inner with why := inner.why.or (l.why?.map Reason.input), frame }

/-- The context inside the scope `s`, which is element number `i` of the scope of `ctx` and has
the id `id`.

A scope that the author made transforms its coordinates: inside it a name of an element outside the
scope keeps its place, and an element that takes a location from such a name is `misused`
(`Ctx.ownScope`, `Ctx.scopeNameProblems`). A wrapper (`Scope.wrapper`) is the transformation of one
element: a location that the element takes from a name moves with it (`Ctx.moved`, `Ctx.named`), by
the map of the wrappers carried to the coordinates of the picture through the map of the scope
around. -/
def Ctx.enter (ctx : Ctx K) (tbl : Trie (PEntry K)) (s : Scope K) (i : Nat) (id : String) :
    Ctx K :=
  let inner := if s.xform.steps.isEmpty then ctx else ctx.placed tbl s
  let scopes := match nameKey? s.name with
    | some k => (id, Key.join ((ctx.scopes.head?.map (·.2)).getD []) k) :: ctx.scopes
    | none => ctx.scopes
  let moved : Moved K :=
    if !s.wrapper then .fixed
    else if s.xform.steps.isEmpty then ctx.moved
    else if inner.why.isSome then .lost
    else match inner.aff, ctx.base with
      | none, _ => .fixed
      | some a, none => .by_ a (inner.page - ctx.basePage)
      | some a, some b =>
        match b.inv? with
        | some bi => .by_ (a.comp bi) (inner.page - ctx.basePage)
        | none => .lost
  { inner with
    place := ctx.place.enter s.name i
    scopes
    style := s.style.over ctx.style
    styles := s.styles.map (fun (n, d) => (n, d.over ((ctx.styles.lookup n).getD {}))) ++ ctx.styles
    groups := if s.clip.isSome || s.opacity.isSome || s.change.isSome then ctx.groups ++ [id]
      else ctx.groups
    illustration := (s.illustration.or (s.change.map Change.why)).or ctx.illustration
    base := if s.wrapper then ctx.base else inner.aff
    basePage := if s.wrapper then ctx.basePage else inner.page
    moved
    meets := []
    ownScope := if !s.wrapper && !s.xform.steps.isEmpty then some (id, tbl) else ctx.ownScope }

/-- The state with the group of the scope `s` with the id `id` added, when the scope has a clip, an
opacity or a change: its clip path is resolved in the context `inner` of its elements. A name of an
element outside a scope that the author transformed keeps its place, so the clip path would not move
with the scope: it is `misused`, as in an element of the scope (`Ctx.scopeNameProblems`). -/
def St.addGroup (st : St K) (inner : Ctx K) (s : Scope K) (id : String) : St K :=
  match s.clip, s.opacity, s.change with
  | none, none, none => st
  | clip, opacity, change =>
    { st.report ((clip.map fun p => pathProblems st.names inner id p ++
        inner.scopeNameProblems id p.coords p.names).getD []) with
      groups := { id, clip := clip.map (resolvePath st.names inner),
                  clipInverse := s.clipInverse, opacity, change,
                  why := ((clip.map (resolvePath st.names inner)).map pathWhy).getD [] ++
                    (inner.why.filter fun w => !w.conventional).toList } :: st.groups }

/-- The context with the computed meeting points `ms`. -/
def Ctx.withMeets (ctx : Ctx K) (ms : List ((String × String) × Except Reason (List (K × K)))) :
    Ctx K := { ctx with meets := ms }

/-- The coordinates of a leaf that can ask for the meeting points of two paths: those of a named
coordinate, of the place of a node, of a mark of geometry and of the corners of an image. (The
coordinates of a path and the two rays of an angle mark compute their meeting points each time.) -/
def Leaf.meetCoords : Leaf K → List (Coord K)
  | .coord _ c => [c]
  | .node _ pos .. => [pos]
  | .annot _ (.angle _ v _ _) _ => [v]
  | .annot _ a _ => a.coords
  | .raster _ lo hi _ => [lo, hi]
  | .misused _ l => l.meetCoords
  | _ => []

/-- The state with the meeting points computed for each pair of paths that the coordinates `cs`
ask for and that the state does not have yet: each pair is computed once for the picture. -/
def St.cacheMeets (st : St K) (ctx : Ctx K) (cs : List (Coord K)) : St K :=
  { st with meets := (cs.flatMap Coord.meetPairs).foldl (fun ms (p, q) =>
      match ctx.lookup st.names p, ctx.lookup st.names q with
      | some (fp, .path pp false), some (fq, .path qq false) =>
        if (ms.lookup (fp, fq)).isSome then ms else ((fp, fq), meetResult pp qq) :: ms
      | _, _ => ms) st.meets }

/-- The problems of the steps of the scope `s` with the id `id`:

* a reflection in a line through one point;
* the problems of the coordinates of its `origin` steps (the last one places the scope,
  `splitOrigin`), which are written in the context `ctx` around the scope;
* a coordinate of an `origin` step that takes a location from a name, when a wrapper around the
  scope moves it (`Ctx.moved`), or when a step after it is not a translation. The renderer puts the
  scope at the named location as the name gives it, so no such map can move that location; the
  problem keeps the drawing and the plan the same. -/
def Scope.stepProblems (tbl : Trie (PEntry K)) (ctx : Ctx K) (s : Scope K) (id : String) :
    List Problem :=
  let flat := s.xform.steps.any fun
    | .reflect a b => veq a b
    | _ => false
  let cs := s.xform.steps.filterMap fun
    | .origin c => some c
    | _ => none
  let turnedAfter := match splitOrigin s.xform.steps with
    | some (_, c, after) => c.hasName && after.any fun
      | .shift _ => false
      | _ => true
    | none => false
  (if flat then [.degenerate id "a reflection in a line that goes through one point: a line needs \
    two points"] else []) ++
  if (cs.any (·.hasName) && !ctx.moved.isFixed) || turnedAfter then [.misused id movedOrigin]
  else cs.flatMap fun c => (c.run tbl ctx id).problems

/-- The problems of the scope `s` with the elements `body` and the id `id`, in the context `ctx`
around it and the context `inner` of its elements: the modifiers that do not apply to a scope; a
named style that refers to itself, or that is changed and that nothing in the scope uses; those of
its steps; and a property that its marks state and that the images of the points do not have. A
scope without elements can change a style that nothing uses. -/
def Scope.problems (tbl : Trie (PEntry K)) (ctx inner : Ctx K) (s : Scope K) (body : List (Elem K))
    (id : String) : List Problem :=
  let cycles := if s.styles.isEmpty then []
    else (StyleDelta.cyclic inner.styles).eraseDups.filter fun n =>
      !(StyleDelta.cyclic ctx.styles).contains n
  let unused := s.styles.filterMap fun (n, _) =>
    if !Elem.anyLeaf body || inner.style.use.contains n || inner.styles.any (·.2.use.contains n) ||
      Elem.anyUsesStyle n body then none
    else some s!"a change of the style {n} (no element in it uses this style)"
  let falseClaims := s.claims.filterMap fun c =>
    if inner.claimCheck c == some false then some (.falseMark id c.what) else none
  (s.misused ++ unused).map (.misused id) ++ cycles.map .styleCycle ++
    s.stepProblems tbl ctx id ++ falseClaims

/-- The reasons of the scope `s` in the context `inner` of its elements: `unchecked` when its marks
state a property that is not decided after its transformation (`Ctx.claimCheck`). -/
def Scope.notes (inner : Ctx K) (s : Scope K) : List Reason :=
  if s.claims.any fun c => (inner.claimCheck c).isNone then [.unchecked] else []

mutual

/-- The state with the element `e` added (element number `i` of its scope). -/
def Elem.resolveInto (ctx : Ctx K) (i : Nat) : Elem K → St K → St K
  | .leaf l, st =>
    let st := st.cacheMeets ctx l.meetCoords
    st.addLeaf (ctx.withMeets st.meets) (ctx.place.idOf l.name i) l
  | .scope s body, st =>
    let id := ctx.place.idOf s.name i
    match ctx.place.depth with
    | 0 => st.report [.tooDeep id]
    | _ + 1 =>
      let inner := ctx.enter st.names s i id
      Elem.resolveListInto inner 0 body
        ((((st.report (s.problems st.names ctx inner body id)).note id (s.notes inner)).name
          ctx s.name id .scope).addGroup inner s id)

/-- The state with the elements added, numbered from `i`. -/
def Elem.resolveListInto (ctx : Ctx K) (i : Nat) : List (Elem K) → St K → St K
  | [], st => st
  | e :: es, st => Elem.resolveListInto ctx (i + 1) es (Elem.resolveInto ctx i e st)

end

mutual

/-- The keys of the names of an element (element number `i` of its scope), added to `acc`. -/
def Elem.declareInto (scope : Key) (depth : Nat) : Elem K → Trie Unit → Trie Unit
  | .leaf l, acc =>
    match nameKey? l.name with
    | some k => acc.insert (Key.join scope k) ()
    | none => acc
  | .scope s body, acc =>
    match depth with
    | 0 => acc
    | depth + 1 =>
      match nameKey? s.name with
      | some k =>
        let fk := Key.join scope k
        Elem.declareListInto fk depth body (acc.insert fk ())
      | none => Elem.declareListInto scope depth body acc

/-- The keys of the names of the elements, added to `acc`. -/
def Elem.declareListInto (scope : Key) (depth : Nat) : List (Elem K) → Trie Unit → Trie Unit
  | [], acc => acc
  | e :: es, acc => Elem.declareListInto scope depth es (Elem.declareInto scope depth e acc)

end

end Resolve

end Picture

namespace Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type} [Scalar K]

/-- The length of a unit of the picture on the page, in points, when the picture fixes it (see
`Ctx.pageScale`): its `unit`; or, without a unit and with a view, the width of the page over the
width of the view, when that width is not zero. None when the renderer fits the picture to its
width, and when it scales the whole drawing (`scaleLengths`). -/
def pageScale? (pic : Picture K) : Option K :=
  if pic.scaleLengths then none
  else match pic.unit, pic.view with
    | some u, _ => some (Scalar.ofRat u)
    | none, some (lo, hi) =>
      let w := hi.1 - lo.1
      if Scalar.isZero w then none
      else
        let w' := if Scalar.pos w then w else -w
        some (Scalar.ofRat pic.width / w')
    | none, none => none

/-- The context at the top of the picture. -/
def rootCtx (pic : Picture K) : Ctx K :=
  { declared := Elem.declareListInto [] maxDepth pic.elems .nil, shapes := pic.shapes,
    pics := pic.pics.map (·.1), styles := pic.styles, pageScale := pic.pageScale?,
    mayVanish := pic.moment, moment := pic.moment }

/-- The problems of the baseline of the picture in the names `names`: a name that no element has,
and a name of an element that is not a node or a coordinate. -/
def baselineProblems (pic : Picture K) (names : Trie (PEntry K)) : List Problem :=
  if pic.baseline.isEmpty then []
  else match pic.rootCtx.lookup names pic.baseline with
    | none => [.unknownName "the baseline" pic.baseline]
    | some (_, .node ..) | some (_, .coord _) => []
    | some (fid, _) => [.wrongKind "the baseline" fid "a node or a coordinate"]

/-- The plan of the elements of the picture, without its small pictures. -/
def planCore (pic : Picture K) : Plan K :=
  let st := Elem.resolveListInto pic.rootCtx 0 pic.elems {}
  { marks := st.marks.reverse, names := st.names, groups := st.groups.reverse,
    problems := st.problems.reverse ++ (StyleDelta.cyclic pic.styles).map .styleCycle ++
      baselineProblems pic st.names,
    boxes := st.boxes.reverse, shapes := pic.shapes, notes := st.notes.reverse }

end Picture

namespace Picture

open Vec Geo Impl

/-- The problem with the id of its element under the name `pre` of a small picture. -/
def Problem.under (pre : String) : Problem → Problem
  | .unknownName a r => .unknownName (pre ++ a) r
  | .forwardReference a r => .forwardReference (pre ++ a) r
  | .duplicateName n => .duplicateName (pre ++ n)
  | .badName a n => .badName (pre ++ a) n
  | .misused a m => .misused (pre ++ a) m
  | .wrongKind a r e => .wrongKind (pre ++ a) r e
  | .falseMark a w => .falseMark (pre ++ a) w
  | .noMeet a p q k n => .noMeet (pre ++ a) p q k n
  | .degenerate a w => .degenerate (pre ++ a) w
  | .undefined a k n => .undefined (pre ++ a) k n
  | .styleCycle n => .styleCycle (pre ++ n)
  | .tooDeep a => .tooDeep (pre ++ a)

/-- The reason `raster` for a raster image. -/
def Mark.ShapeOf.rasterReason {P B K : Type} : Mark.ShapeOf P B K → List Reason
  | .raster .. => [.raster]
  | _ => []

/-- The reasons that a mark is floating: its declared reason, floating numbers, a transformation
of its scopes that the field does not hold, a raster, its own reasons (`MarkOf.why`, among them the
one of a line that is drawn in part, `partWhys`), and each
location left to the renderer for a reason that is not a convention of drawing. -/
def MarkOf.inexact {P B K : Type} [Scalar K] (mk : MarkOf P B K) : List Reason :=
  (mk.illustration.map Reason.declared).toList ++
  (if Scalar.floating K then [.floating] else []) ++
  ((mk.frameWhy.filter fun w => !w.conventional).toList) ++
  mk.shape.rasterReason ++
  mk.why ++
  mk.shape.locs.flatMap LocOf.inexact

/-- The reasons that the clip of a group is floating: its own reasons and those of the locations
of its clip path. -/
def GroupOf.inexact {P K : Type} (g : GroupOf P K) : List Reason :=
  g.why ++ ((g.clip.map fun p => p.coords.flatMap LocOf.inexact).getD [])

/-- The list without the elements that come again. -/
def Impl.dedup {α : Type} [BEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => dedup xs (if acc.contains x then acc else x :: acc)

/-- The id under which `ResolvedOf.inexact` lists a picture whose numbers are floating point
(`Scalar.floating`): no element has it, since a name does not start with `#` and a place
(`#3`) is a number. -/
def floatingFieldId : String := "#picture"

/-- The floating parts of a plan: the whole picture when its numbers are floating point
(`floatingFieldId`, with the reason `floating`, whatever marks it has), then each mark, each group
and each note that has a reason, with its reasons, each reason once. -/
def ResolvedOf.inexact {P B K : Type} [Scalar K] (r : ResolvedOf P B K) :
    List (String × List Reason) :=
  (if Scalar.floating K then [(floatingFieldId, [.floating])] else []) ++
  (r.marks.filterMap fun mk =>
    match mk.inexact with
    | [] => none
    | rs => some (mk.id, dedup rs [])) ++
  (r.groups.filterMap fun g =>
    match g.inexact with
    | [] => none
    | rs => some (g.id, dedup rs [])) ++
  (r.notes.filterMap fun n =>
    match n.2 with
    | [] => none
    | rs => some (n.1, dedup rs []))

end Picture

namespace Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type} [Scalar K]

/-- The problems and the floating parts of the small pictures of the picture, each resolved as a
picture over the rationals; the ids are under the name of the small picture and `/`. -/
def picsPlan (pics : List (String × PicDef)) : List Problem × List (String × List Reason) :=
  pics.foldr (fun (n, d) (ps, ns) =>
    let sub := ({ elems := d.body } : Picture Rat).planCore
    (sub.problems.map (Problem.under (n ++ "/")) ++ ps,
      sub.inexact.map (fun (i, rs) => (n ++ "/" ++ i, rs)) ++ ns)) ([], [])

/-- The plan of the picture: the picture resolved in one pass in its order, for every measure. It
is total. A reference to a name that no earlier element has is a problem, not a guess. The small
pictures of the picture are resolved too: their problems are problems of the picture, and their
floating parts are notes of the plan. -/
def plan (pic : Picture K) : Plan K :=
  let core := pic.planCore
  let small := picsPlan pic.pics
  { core with problems := core.problems ++ small.1, notes := core.notes ++ small.2 }

end Picture

namespace Picture

open Vec Geo Impl

/-- The dimensions of the boxes `boxes` as an assignment of the atoms of linear forms. -/
def boxEnv (boxes : Array NodeBox) (a : Nat) : Rat := (boxes.getD (a / 5) default).dim (a % 5)

/-- The position with its offset evaluated for the assignment `env`. -/
def SPos.apply {K : Type} (env : Nat → Rat) (p : SPos K) : Pos K := ⟨p.world, p.page.eval env⟩

/-- The plan with every offset evaluated and every box measured by the measure `m`. -/
def Plan.apply {K : Type} (plan : Plan K) (m : Measure) : Resolved K :=
  let env := boxEnv (plan.boxes.map fun b => nodeBox m b.spec).toArray
  plan.map (SPos.apply env) fun b => nodeBox m b.spec

/-- The assignment of the atoms that the measure `m` gives for the plan. -/
def Plan.env {K : Type} (plan : Plan K) (m : Measure) : Nat → Rat :=
  boxEnv (plan.boxes.map fun b => nodeBox m b.spec).toArray

end Picture

/-- The picture resolved by the measure `m`: its plan with the offsets evaluated and the boxes
measured. -/
def Picture.resolve {K : Type} [Picture.Scalar K] (pic : Picture K) (m : Picture.Measure) :
    Picture.Resolved K := pic.plan.apply m

end PILean
