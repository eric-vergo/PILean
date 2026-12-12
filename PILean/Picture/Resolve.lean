/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Basic
import PILean.Picture.Name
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
by the measure `m` and every box measured (`Plan.apply`). So a statement about a resolved picture
for every measure follows from a statement about its plan, which has no variable in it and which
the kernel decides.

A failure is never silent. A reference to a name that no earlier element has, a second element of
one name, a name that is not a name, a modifier on the wrong kind of element, a mark that the
coordinates contradict, an intersection that does not exist: each is a `Problem`, and the location
is deferred with the reason `unresolved`. A construction that the field cannot hold (a square
root, a direction, an intersection of curves) is deferred with its reason, and the picture lists
the part as floating (`Picture.inexact`).

## Main definitions

* `Measure`, `TextBox`, `NodeBox`, `BoxSpec`, `nodeBox`: text sizes and boxes of nodes.
* `Pos`, `SPos`, `Reason`, `LocOf`, `Loc`, `SLoc`: positions and locations.
* `Mark.ShapeOf`, `MarkOf`, `EntryOf`, `GroupOf`, `ResolvedOf`: the resolved picture, generic in
  the type of positions and of boxes. `Plan` and `Resolved` are its two forms.
* `Problem`: what can be wrong in a picture.
* `Aff`: an affine map, the composed transformation of scopes.
* `Where`: the place of an element in the scopes, which gives its id.
* `Coord.run`, `Coord.eval`: the location of a coordinate.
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
metrics. It is a parameter, so that a theorem about positions is a statement for every measure. -/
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
  /-- The text. -/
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
  { shape := st.shape.getD .plain, text, textSize := st.textSize, textWidth := st.textWidth,
    innerSep := st.innerSep, minSize := st.minSize }

/-- A rational bound above `√2 - 1`: with it, the circle of a node holds the box of its text. -/
def circleSlack : Rat := 41422 / 100000

/-- A rational bound above `√2`: with it, the ellipse of a node holds the box of its text. -/
def ellipseSlack : Rat := 14143 / 10000

/-- The box of a node by the measure `m`: the bounding box of its outline. A marker of a point is
a square of the theme's radius. The box of a text is its measured size with the inner separation
around it, not less than the least size. A circle has the radius `max + circleSlack * min` of the
half sizes of that box, an ellipse has `ellipseSlack` times them, and a diamond with the aspect
`a` has the half diagonals `w + a h` and `h + w / a`: each outline holds the box of the text, and
its size is rational. -/
def nodeBox (m : Measure) (s : BoxSpec) : NodeBox :=
  match s.shape with
  | .dot => { halfWidth := m.dotRadius, halfHeight := m.dotRadius }
  | .point => { halfWidth := 0, halfHeight := 0 }
  | shape =>
    let t := m.text s.text s.textSize s.textWidth
    let sep := s.innerSep.getD m.innerSep
    let w := max (t.width + 2 * sep) ((s.minSize.map (·.1)).getD 0) / 2
    let h := max (t.height + t.depth + 2 * sep) ((s.minSize.map (·.2)).getD 0) / 2
    let (bw, bh) : Rat × Rat := match shape with
      | .circle => let r := max w h + circleSlack * min w h; (r, r)
      | .ellipse => (ellipseSlack * w, ellipseSlack * h)
      | .diamond a => if a = 0 then (2 * w, 2 * h) else (w + a * h, h + w / a)
      | _ => (w, h)
    let axis := (t.height - t.depth) / 2
    { halfWidth := bw, halfHeight := bh, axis, mid := m.exHeight s.textSize / 2 - axis,
      textHalfWidth := t.width / 2 }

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
  /-- A position computed from a location that only the renderer gives (a border cut, an anchor on
  a curved outline, a point of a fitted box): no theorem can state it. -/
  | derived
  /-- A raster image. -/
  | raster
  /-- The author declared the part an illustration. -/
  | declared (why : String)
  /-- The picture has a problem here (`Picture.problems`). -/
  | unresolved
  deriving DecidableEq, Repr, Inhabited

/-- True if the reason is a convention of drawing that every picture has: the part still counts as
exact. The other reasons make the part floating (`Picture.inexact`). -/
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

/-- The reasons that a location is floating do not change when its position is mapped. -/
@[simp] theorem inexact_map (f : P → Q) (l : LocOf P K) : (l.map f).inexact = l.inexact := by
  cases l <;> rfl

/-- An exact position, mapped, is the exact mapped position. -/
@[simp] theorem map_exact (f : P → Q) (p : P) :
    (LocOf.exact p : LocOf P K).map f = .exact (f p) := rfl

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
  /-- The ids of the scopes with a clip or an opacity around the element, from the outside in. -/
  groups : List String := []
  /-- The declared reason, when a scope of the element is declared an illustration. -/
  illustration : Option String := none
  /-- The changes of style of named parts of a node's text. -/
  parts : List (String × StyleDelta) := []
  /-- The reasons that the mark is floating that are not reasons of its locations: an arc whose
  end the field does not hold, a box that fits around a floating element. -/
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
  /-- A named path. -/
  | path (p : Path (LocOf P K))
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
  | .path p => .path (p.map (LocOf.map f))
  | .fit a w => .fit a w
  | .other => .other
  | .scope => .scope

/-- A scope that clips its elements or draws them as one transparent whole. -/
structure GroupOf (P K : Type) where
  /-- The id of the scope. -/
  id : String
  /-- The clip path, resolved. -/
  clip : Option (Path (LocOf P K)) := none
  /-- True if the elements are clipped to the outside of the clip path. -/
  clipInverse : Bool := false
  /-- The opacity of the scope as a whole. -/
  opacity : Option Rat := none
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
  /-- A modifier was applied to an element that it does not apply to. -/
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
  | .misused a m => s!"{m} does not apply to {d a}"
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
        opacity := gr.opacity, why := gr.why },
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
  /-- The ids of the scopes with a clip or an opacity, from the outside in. -/
  groups : List String := []
  /-- The reason of a scope declared an illustration. -/
  illustration : Option String := none
  /-- The meeting points of pairs of named paths that are computed already, by the full ids of
  the two paths: a coordinate that asks for them does not compute them again. -/
  meets : List ((String × String) × Except Reason (List (K × K))) := []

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

/-- A location left to the renderer for the reason `why`, in the frame of the context. -/
def Ctx.defer (ctx : Ctx K) (why : Reason) (c : Coord K) : SLoc K := .deferred why c ctx.frame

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

/-- The evaluation of a coordinate in the names `tbl`, from the context `ctx`, for the element
`at_`. The kinds that need only the arithmetic of the field give exact positions. A kind that
needs a root, a direction or an intersection that the field does not hold gives a deferred
location with the reason. A name that `tbl` does not have gives a deferred location and a
problem. -/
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
        | some off, _ => ⟨.exact { p with page := p.page + off }, full, []⟩
        | none, .named an => ⟨ctx.defer .unresolved full, full, [.undefined at_ "anchor" an]⟩
        | none, _ => ⟨ctx.defer .outline full, full, []⟩
      | .node (.deferred why ..) .. => ⟨ctx.defer why full, full, []⟩
      | .coord l => ⟨l, full, []⟩
      | .fit _ why => ⟨ctx.defer (why.getD .fit) full, full, []⟩
      | _ => ⟨ctx.defer .unresolved full, full, [.wrongKind at_ fid "a node or a coordinate"]⟩
  | .border n c =>
    let sub := run tbl ctx at_ c
    match ctx.lookup tbl n with
    | none => ⟨ctx.defer .unresolved (.border n sub.full), .border n sub.full,
        ctx.missing at_ n :: sub.problems⟩
    | some (fid, e) =>
      let full := Coord.border fid sub.full
      match e with
      | .node (.deferred why ..) .. => ⟨ctx.defer (why.worst .border) full, full, sub.problems⟩
      | .node .. | .fit .. =>
        ⟨ctx.defer (((sub.loc.why?).getD .border).worst .border) full, full, sub.problems⟩
      | .coord l => ⟨l, full, sub.problems⟩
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
    ⟨ctx.lift2 full ea.loc eb.loc fun p q =>
        .exact ⟨(p.world.1, q.world.2), ⟨p.page.x, q.page.y⟩⟩,
      full, ea.problems ++ eb.problems⟩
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
      | .path pp, .path qq =>
        match (ctx.meets.lookup (fp, fq)).getD (meetResult pp qq) with
        | .ok xs =>
          match xs[k]? with
          | some x => ⟨.exact ⟨x, 0⟩, full, []⟩
          | none => ⟨ctx.defer .unresolved full, full, [.noMeet at_ fp fq k xs.length]⟩
        | .error why => ⟨ctx.defer why full, full, []⟩
      | .node .., _ | .fit .., _ | _, .node .. | _, .fit .. => ⟨ctx.defer .meet full, full, []⟩
      | _, _ => ⟨ctx.defer .unresolved full, full, [.wrongKind at_ (fp ++ ", " ++ fq) "a path"]⟩
    | none, _ => ⟨ctx.defer .unresolved (.meet p q k), .meet p q k, [ctx.missing at_ p]⟩
    | _, none => ⟨ctx.defer .unresolved (.meet p q k), .meet p q k, [ctx.missing at_ q]⟩
  | .along path t =>
    match ctx.lookup tbl path with
    | none => ⟨ctx.defer .unresolved (.along path t), .along path t, [ctx.missing at_ path]⟩
    | some (fid, e) =>
      let full := Coord.along fid t
      match e with
      | .path pp =>
        match worldPath pp with
        | .ok wp =>
          match wp.pointAt? t with
          | some x => ⟨.exact ⟨x, 0⟩, full, []⟩
          | none => ⟨ctx.defer .length full, full, []⟩
        | .error why => ⟨ctx.defer (if why == .meet then .length else why) full, full, []⟩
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
transformation
that is not a similarity makes an ellipse of a circle given by two world points, and leaves a
bend, an arc and a circle given otherwise to the renderer (`Reason.frame`); so does a
transformation that does not keep directions for a curve given by directions. -/
def resolveSeg (tbl : Trie (PEntry K)) (ctx : Ctx K) (s : Seg (Coord K)) : Seg (SLoc K) :=
  let ev := Coord.eval tbl ctx
  let framed (s : Seg (Coord K)) : Seg (SLoc K) :=
    s.map fun c => ctx.defer .frame (c.run tbl ctx "").full
  if ctx.why.isSome then s.map ev
  else match s with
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
          .ellipse (ev o) (ev c) (.exact (ctx.point (vadd po (vperp (vsub pc po)))))
        | _, _ => framed s
    | s => s.map ev

/-- The resolved path of an authored path, in the context: its coordinates evaluated, and the
outline of a named path put in its place. -/
def resolvePath (tbl : Trie (PEntry K)) (ctx : Ctx K) : Path (Coord K) → Path (SLoc K)
  | .segs ss r => .segs (ss.map (resolveSeg tbl ctx)) r
  | .ofName n =>
    match ctx.lookup tbl n with
    | some (_, .path p) => p
    | some (fid, _) => .ofName fid
    | none => .ofName n
  | .op o p q => .op o (resolvePath tbl ctx p) (resolvePath tbl ctx q)

/-- The problems of an authored path. -/
def pathProblems (tbl : Trie (PEntry K)) (ctx : Ctx K) (at_ : String) :
    Path (Coord K) → List Problem
  | .segs ss _ => ss.flatMap fun s => s.coords.flatMap (Coord.problems tbl ctx at_)
  | .ofName n =>
    match ctx.lookup tbl n with
    | some (_, .path _) | some (_, .node ..) | some (_, .fit ..) => []
    | some (fid, _) => [.wrongKind at_ fid "a path or a node"]
    | none => [ctx.missing at_ n]
  | .op _ p q => pathProblems tbl ctx at_ p ++ pathProblems tbl ctx at_ q

/-- The reasons that the segments `ss` are floating that are not reasons of their locations, from
the current point `cur` of a subpath that started at `start` (`none` when the point is not an
exact world point): an arc or a curve given by directions whose end or whose control points the
field does not hold (`turn`, `root`), and an arc that starts at a point that only the renderer
gives (`derived`). -/
def segsWhy : List (Seg (SLoc K)) → Option (K × K) → Option (K × K) → List Reason → List Reason
  | [], _, _, acc => acc.reverse
  | .move c :: ss, _, _, acc => segsWhy ss c.world? c.world? acc
  | .line c :: ss, _, start, acc | .hv c :: ss, _, start, acc | .vh c :: ss, _, start, acc
  | .quad _ c :: ss, _, start, acc | .cubic _ _ c :: ss, _, start, acc
  | .conic _ c _ :: ss, _, start, acc | .bend c _ :: ss, _, start, acc =>
    segsWhy ss c.world? start acc
  | .close :: ss, _, start, acc => segsWhy ss start start acc
  | .circle _ s _ :: ss, _, _, acc => segsWhy ss s.world? s.world? acc
  | .ellipse _ a _ :: ss, _, _, acc => segsWhy ss a.world? a.world? acc
  | .outIn c o i _ :: ss, cur, start, acc =>
    let turn : List Reason :=
      if (Scalar.unit? (K := K) o).isNone || (Scalar.unit? (K := K) i).isNone then [.turn] else []
    let root : List Reason := match cur, c.world? with
      | some a, some b => if (dist? a b).isNone then [.root] else []
      | none, some _ => [.derived]
      | _, none => []
    segsWhy ss c.world? start (root.reverse ++ turn.reverse ++ acc)
  | .arcBy o sweep :: ss, cur, start, acc =>
    match cur, o.world? with
    | some a, some c =>
      match rotate? sweep c a with
      | some e => segsWhy ss (some e) start acc
      | none => segsWhy ss none start (.turn :: acc)
    | none, some _ => segsWhy ss none start (.derived :: acc)
    | _, none => segsWhy ss none start acc
  | .arc o to _ :: ss, cur, start, acc =>
    match cur, o.world?, to.world? with
    | some a, some c, some t =>
      let r2 := radiusSq c a
      let t2 := radiusSq c t
      if keq r2 t2 then segsWhy ss (some t) start acc
      else if Scalar.isZero t2 then segsWhy ss none start (.root :: acc)
      else match Scalar.sqrt? (r2 / t2) with
        | some k => segsWhy ss (some (homothety c k t)) start acc
        | none => segsWhy ss none start (.root :: acc)
    | none, some _, some _ => segsWhy ss none start (.derived :: acc)
    | _, _, _ => segsWhy ss none start acc

/-- The reasons that a resolved path is floating that are not reasons of its locations. -/
def pathWhy : Path (SLoc K) → List Reason
  | .segs ss _ => segsWhy ss none none []
  | .ofName _ => []
  | .op _ p q => pathWhy p ++ pathWhy q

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
reverse order. -/
def Ctx.labelMarks (ctx : Ctx K) (id : String) : Nat → List Label → List (PMark K) →
    List (PMark K)
  | _, [], acc => acc
  | k, l :: ls, acc =>
    ctx.labelMarks id (k + 1) ls (ctx.mark (labelId id k) (.label id l) {} :: acc)

/-- True if the exact positions `a`, `v`, `b` (with no offset on the page) make a right angle at
`v`; true also when one of them is not such a position, which the renderer then draws as given,
and in a floating field, where a computed foot is not exactly a foot: there the mark is not
checked. -/
def rightAngleOk (a v b : SLoc K) : Bool :=
  Scalar.floating K ||
  match worldPoints [a, v, b] with
  | .ok [x, y, z] => isRightAngle x y z
  | _ => true

/-- The state with the leaf `l`, element number `i` of its scope, added: its marks, its name and
its problems. `id` is the id of the element. -/
def St.addLeaf (ctx : Ctx K) (id : String) : Leaf K → St K → St K
  | .path name p style labels, st =>
    let q := resolvePath st.names ctx p
    let every := ["every path"]
    let marks := ctx.labelMarks id 0 labels
      (ctx.mark id (.path q) style [] (pathWhy q) every :: st.marks)
    ({ st with marks }.report (pathProblems st.names ctx id p ++
      ctx.styleProblems id (ctx.styleOf style every))).name ctx name id (.path q)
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
      | .deferred why c frame => .deferred why.input c frame
    let marks := ctx.labelMarks id 0 labels
      (ctx.mark id (.node center box shape text a) style parts [] ["every node"] :: st.marks)
    ({ st with marks, boxes := box :: st.boxes, nboxes := st.nboxes + 1 }.report
      (e.problems ++ ctx.styleProblems id sty)).name ctx name id (.node center box shape text)
  | .coord name c, st =>
    let l := Coord.eval st.names ctx c
    ((st.note id l.inexact).report (c.problems st.names ctx id)).name ctx name id (.coord l)
  | .fit name around sep style, st =>
    let found := around.map fun n => (n, ctx.lookup st.names n)
    let ids := found.map fun (n, r) => (r.map (·.1)).getD n
    let problems := found.filterMap fun (n, r) =>
      match r with
      | none => some (ctx.missing id n)
      | some (_, .node ..) | some (_, .coord _) | some (_, .fit ..) => none
      | some (fid, _) => some (.wrongKind id fid "a node or a coordinate")
    let shape := (ctx.styleOf style ["every node"]).shape.getD .rect
    let why : List Reason := found.filterMap fun (_, r) =>
      match r with
      | some (_, .node c ..) | some (_, .coord c) => c.why?.map Reason.input
      | some (_, .fit _ w) => w
      | _ => none
    ({ st with marks := ctx.mark id (.fit ids sep shape) style [] why ["every node"]
        :: st.marks }.report problems).name ctx name id (.fit ids why.head?)
  | .annot name a style, st =>
    let b := a.map (Coord.eval st.names ctx)
    let bad := match b with
      | .rightAngle x v y => if rightAngleOk x v y then [] else [.falseMark id "a right angle"]
      | _ => []
    ({ st with marks := ctx.mark id (.annot b) style :: st.marks }.report
      (a.coords.flatMap (Coord.problems st.names ctx id) ++ bad)).name ctx name id .other
  | .raster name lo hi image, st =>
    let shape := Mark.ShapeOf.raster (Coord.eval st.names ctx lo) (Coord.eval st.names ctx hi) image
    ({ st with marks := ctx.mark id shape {} :: st.marks }.report
      (lo.problems st.names ctx id ++ hi.problems st.names ctx id)).name ctx name id .other
  | .misused modifier l, st => (St.addLeaf ctx id l st).report [.misused id modifier]

/-- The transformation of a scope, composed from its steps, after the map `m` (`none` for the
identity): the affine map of the steps, or the reason `turn` when the field does not hold a
rotation, and the coordinate of the last `origin` step. -/
def stepsAff : List (Xform.Step K) → Option (Aff K) → Option (Coord K) →
    Except Reason (Option (Aff K)) × Option (Coord K)
  | [], m, o => (.ok m, o)
  | .origin c :: ss, m, _ => stepsAff ss m (some c)
  | s :: ss, m, o =>
    match Aff.ofStep? s, m with
    | some n, some m => stepsAff ss (some (n.comp m)) o
    | some n, none => stepsAff ss (some n) o
    | none, _ => (.error .turn, o)

/-- The steps with the coordinate of each `origin` step given its full names. -/
def fullSteps (tbl : Trie (PEntry K)) (ctx : Ctx K) : List (Xform.Step K) → List (Xform.Step K)
  | [] => []
  | .origin c :: ss => .origin (c.run tbl ctx "").full :: fullSteps tbl ctx ss
  | s :: ss => s :: fullSteps tbl ctx ss

/-- The context inside the scope `s`, which is element number `i` of the scope of `ctx` and has
the id `id`. -/
def Ctx.enter (ctx : Ctx K) (tbl : Trie (PEntry K)) (s : Scope K) (i : Nat) (id : String) :
    Ctx K :=
  let (local?, org) := stepsAff s.xform.steps none none
  let local_ : Option (Aff K) := match local? with
    | .ok m => m
    | .error _ => none
  let turnWhy : Option Reason := match local? with
    | .ok _ => none
    | .error why => some why
  let at_ : Option (SLoc K) := org.map (Coord.eval tbl ctx)
  let originWhy : Option Reason := (at_.bind LocOf.why?).map Reason.input
  let composed : Option (Aff K) := match ctx.aff, local_ with
    | some m, some n => some (m.comp n)
    | some m, none => some m
    | none, n => n
  let (aff, page) : Option (Aff K) × Page := match at_ with
    | some (.exact p) =>
      let inner := local_.getD Aff.id
      (some ((composed.getD Aff.id).withOrigin (vadd (ctx.lin (inner.apply origin)) p.world)),
        p.page)
    | _ => (composed, ctx.page)
  let kind := local_.getD Aff.id
  let scopes := match nameKey? s.name with
    | some k => (id, Key.join ((ctx.scopes.head?.map (·.2)).getD []) k) :: ctx.scopes
    | none => ctx.scopes
  { place := ctx.place.enter s.name i
    scopes
    declared := ctx.declared
    shapes := ctx.shapes
    pics := ctx.pics
    style := s.style.over ctx.style
    styles := s.styles.map (fun (n, d) => (n, d.over ((ctx.styles.lookup n).getD {}))) ++ ctx.styles
    aff
    conformal := ctx.conformal && (local_.isNone || kind.conformal)
    mirror := ctx.mirror != (local_.isSome && kind.mirror)
    homothetic := ctx.homothetic && (local_.isNone || kind.homothetic)
    page
    frame := ctx.frame.comp ⟨fullSteps tbl ctx s.xform.steps⟩
    why := (ctx.why.or turnWhy).or originWhy
    groups := if s.clip.isSome || s.opacity.isSome then ctx.groups ++ [id] else ctx.groups
    illustration := s.illustration.or ctx.illustration }

/-- The state with the group of the scope `s` with the id `id` added, when the scope has a clip or
an opacity: its clip path is resolved in the context `inner` of its elements. -/
def St.addGroup (st : St K) (inner : Ctx K) (s : Scope K) (id : String) : St K :=
  match s.clip, s.opacity with
  | none, none => st
  | clip, opacity =>
    { st.report ((clip.map (pathProblems st.names inner id)).getD []) with
      groups := { id, clip := clip.map (resolvePath st.names inner),
                  clipInverse := s.clipInverse, opacity,
                  why := ((clip.map (resolvePath st.names inner)).map pathWhy).getD [] ++
                    (inner.why.filter fun w => !w.conventional).toList } :: st.groups }

/-- The context with the computed meeting points `ms`. -/
def Ctx.withMeets (ctx : Ctx K) (ms : List ((String × String) × Except Reason (List (K × K)))) :
    Ctx K := { ctx with meets := ms }

/-- The coordinates of a leaf that can ask for the meeting points of two paths: those of a named
coordinate, of the place of a node, of a mark of geometry and of the corners of an image. (The
coordinates of a path compute their meeting points each time.) -/
def Leaf.meetCoords : Leaf K → List (Coord K)
  | .coord _ c => [c]
  | .node _ pos .. => [pos]
  | .annot _ a _ => a.coords
  | .raster _ lo hi _ => [lo, hi]
  | .misused _ l => l.meetCoords
  | _ => []

/-- The state with the meeting points computed for each pair of paths that the coordinates `cs`
ask for and that the state does not have yet: each pair is computed once for the picture. -/
def St.cacheMeets (st : St K) (ctx : Ctx K) (cs : List (Coord K)) : St K :=
  { st with meets := (cs.flatMap Coord.meetPairs).foldl (fun ms (p, q) =>
      match ctx.lookup st.names p, ctx.lookup st.names q with
      | some (fp, .path pp), some (fq, .path qq) =>
        if (ms.lookup (fp, fq)).isSome then ms else ((fp, fq), meetResult pp qq) :: ms
      | _, _ => ms) st.meets }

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
      let cycles := if s.styles.isEmpty then []
        else (StyleDelta.cyclic inner.styles).eraseDups.filter fun n =>
          !(StyleDelta.cyclic ctx.styles).contains n
      Elem.resolveListInto inner 0 body
        (((st.report (s.misused.map (.misused id) ++ cycles.map .styleCycle)).name ctx s.name id
          .scope).addGroup inner s id)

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

/-- The context at the top of the picture. -/
def rootCtx (pic : Picture K) : Ctx K :=
  { declared := Elem.declareListInto [] maxDepth pic.elems .nil, shapes := pic.shapes,
    pics := pic.pics.map (·.1), styles := pic.styles }

/-- The state of the resolution after the first `n` elements of the picture. -/
def planUpTo (pic : Picture K) (n : Nat) : St K :=
  Elem.resolveListInto pic.rootCtx 0 (pic.elems.take n) {}

/-- The plan of the elements of the picture, without its small pictures. -/
def planCore (pic : Picture K) : Plan K :=
  let st := Elem.resolveListInto pic.rootCtx 0 pic.elems {}
  { marks := st.marks.reverse, names := st.names, groups := st.groups.reverse,
    problems := st.problems.reverse ++ (StyleDelta.cyclic pic.styles).map .styleCycle,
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

/-- The reason `raster` for a raster image: no theorem speaks about what it shows. -/
def Mark.ShapeOf.rasterReason {P B K : Type} : Mark.ShapeOf P B K → List Reason
  | .raster .. => [.raster]
  | _ => []

/-- The reasons that a mark is floating: its declared reason, floating numbers, a transformation
of its scopes that the field does not hold, a raster, its own reasons (`MarkOf.why`), and each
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

/-- The floating parts of a plan: each mark, each group and each note that has a reason, with its
reasons, each reason once. -/
def ResolvedOf.inexact {P B K : Type} [Scalar K] (r : ResolvedOf P B K) :
    List (String × List Reason) :=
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
  { core with problems := core.problems ++ (picsPlan pic.pics).1,
              notes := core.notes ++ (picsPlan pic.pics).2 }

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
