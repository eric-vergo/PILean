/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Build
import PILean.Picture.Resolve

/-!
# Panels: figures side by side on one canvas

A panel is a list of elements with a name and a box. `panel "name" x` makes one from any figure
`x` that has an instance of `ToPanel`; `Panel.row`, `Panel.column` and `Panel.inset` place panels
by their boxes; `Panel.add` draws elements over them, such as an arrow from one panel to another;
and `Panel.picture` ends the figure:

```
def fig : Picture Rat :=
  Panel.row [panel "left" [disk at(0, 0) 1 |>.named "c"],
             panel "right" [rect at(0, 0) at(2, 1) |>.named "r"]]
    |>.add [arrow "left.box-e" "right.box-w"]
    |>.picture
```

The result is a `Picture K` like any other: a panel in it is a scope with the name of the panel,
so the element `r` of the panel `right` is `right.r`.

## The box

The layout uses the boxes that the panels declare, which are exact, and not the sizes of the
texts, which are known only when the picture is drawn. So a place in a row does not depend on a
font. `Picture.crowded` (`PILean.Panel.Crowded`) tells which panels have ink that overlaps.

A panel with a name has nine named coordinates in front of its elements (`Panel.boxPoints`):
`box`, the center of its box, `box-n`, `box-e`, `box-s`, `box-w`, and the corners `box-ne`,
`box-se`, `box-sw`, `box-nw`. They draw nothing. An element of the panel with one of these names is
the problem `duplicateName`. A reference to a scope is a problem, so an arrow to a whole panel goes
to one of these points. A panel without a name, such as a row that is not an argument of `panel`,
adds no name, and has no such points.

The box of a list of elements (`Panel.boxOf`) is the box of the exact locations of its marks: a
circle or an ellipse counts as a rectangle that holds it; an arc, a bend and a curve by directions
count by their coordinates only; a named coordinate, a text and a location that is not an exact
world point do not count. An author who wants another box writes `{ panel "name" x with lo, hi }`.

## Main definitions

* `Panel`, `ToPanel`, `panel`.
* `Panel.boxOf`, `Panel.corner`, `Panel.boxPoints`, `Panel.elem`.
* `Panel.add`, `Panel.row`, `Panel.column`, `Panel.inset`, `Panel.scaled`, `Panel.picture`.
* `Panel.rowAt`: the places of the panels of a row.

-/

namespace PILean.Picture

open Vec

universe u

/-! ### Panels -/

/-- A figure with a box, to be placed beside others: elements in coordinates of their own, and the
corners of the box that the layout uses. -/
structure Panel (K : Type) where
  /-- The name: the name of element `a` of the panel is `name.a`. `""` is no name, and the
  elements then keep their names. -/
  name : String
  /-- The elements. -/
  body : List (Elem K)
  /-- The lower left corner of the box. -/
  lo : K × K
  /-- The upper right corner of the box. -/
  hi : K × K
  deriving DecidableEq, Repr

/-- The figures of the type `α` that can be a panel, in a picture over the numbers `K`. -/
class ToPanel (α : Type u) (K : outParam Type) where
  /-- The panel of a figure, with a name. -/
  toPanel : String → α → Panel K

/-- The panel `name` of the figure `x`: a list of elements, another panel, or a figure of a kind
with an instance of `ToPanel`. -/
def panel {α : Type u} {K : Type} [ToPanel α K] (name : String) (x : α) : Panel K :=
  ToPanel.toPanel name x

/-- A panel under another name. -/
instance {K : Type} : ToPanel (Panel K) K := ⟨fun name p => { p with name }⟩

/-- The element marked with the text `text` of a modifier that does not apply to it, or of a fault
(`Leaf.fault`): a problem of the picture. -/
def Elem.refuse {K : Type} (text : String) : Elem K → Elem K
  | .leaf l => .leaf (.misused text l)
  | .scope s body => scopeMisused text s body

namespace Panel

variable {K : Type} [Scalar K]

/-! ### The box of a list of elements -/

/-- The lesser of two numbers. -/
def Impl.least (a b : K) : K := if klt b a then b else a

/-- The greater of two numbers. -/
def Impl.greatest (a b : K) : K := if klt a b then b else a

/-- The absolute value of a number. -/
def Impl.size (a : K) : K := if Scalar.pos a then a else -a

/-- The box `b` made larger to hold the point `p`. -/
def Impl.hold (b : (K × K) × (K × K)) (p : K × K) : (K × K) × (K × K) :=
  ((Impl.least b.1.1 p.1, Impl.least b.1.2 p.2),
    (Impl.greatest b.2.1 p.1, Impl.greatest b.2.2 p.2))

/-- The least box that holds the points, as its lower left and its upper right corner; the origin
for no point. -/
def Impl.hull : List (K × K) → (K × K) × (K × K)
  | [] => (origin, origin)
  | p :: ps => ps.foldl Impl.hold (p, p)

/-- Two opposite corners of a box about `o` that holds the ellipse with the conjugate radii `u` and
`v`: its half sides are the sums of the sizes of the coordinates of `u` and `v`. The least box needs
a square root. -/
def Impl.spread (o u v : K × K) : List (K × K) :=
  let r := (Impl.size u.1 + Impl.size v.1, Impl.size u.2 + Impl.size v.2)
  [vsub o r, vadd o r]

/-- The points of a segment that count for a box: its exact world points, and for a circle or an
ellipse of such points two corners of a box that holds it. -/
def Impl.segBounds (s : Seg (SLoc K)) : List (K × K) :=
  s.coords.filterMap SLoc.world? ++
  match s with
  | .circle o c _ =>
    match o.world?, c.world? with
    | some o, some c => Impl.spread o (vsub c o) (vperp (vsub c o))
    | _, _ => []
  | .ellipse o a b =>
    match o.world?, a.world?, b.world? with
    | some o, some a, some b => Impl.spread o (vsub a o) (vsub b o)
    | _, _, _ => []
  | _ => []

/-- The points of a path that count for a box. -/
def Impl.pathBounds : Path (SLoc K) → List (K × K)
  | .segs ss _ => ss.flatMap Impl.segBounds
  | .ofName _ => []
  | .op _ p q => pathBounds p ++ pathBounds q

/-- The points of the shape of a mark that count for a box. -/
def Impl.shapeBounds {B : Type} : Mark.ShapeOf (SPos K) B K → List (K × K)
  | .path p => Impl.pathBounds p
  | s => s.locs.filterMap SLoc.world?

/-- The box of a list of elements, as its lower left and its upper right corner: the least box that
holds the exact world points of its marks, and a rectangle around each circle and each ellipse. The
box is the origin when no mark has such a point. -/
def boxOf (es : List (Elem K)) : (K × K) × (K × K) :=
  Impl.hull (({ elems := es } : Picture K).plan.marks.flatMap fun m => Impl.shapeBounds m.shape)

/-- A list of elements is a panel with the box `Panel.boxOf`. As a default instance of a priority
above that of the numerals, it gives the numerals of a list written in place,
`panel "a" [segment at(0, 0) at(1, 1)]`, the field of the picture. -/
@[default_instance 200]
instance : ToPanel (List (Elem K)) K where
  toPanel name body := let b := boxOf body; { name, body, lo := b.1, hi := b.2 }

/-! ### A panel as an element -/

/-- The width and the height of the box. -/
def size (p : Panel K) : K × K := vsub p.hi p.lo

/-- The point of the box at the fractions `sx` of its width and `sy` of its height. -/
def corner (p : Panel K) (sx sy : Rat) : K × K :=
  (p.lo.1 + Scalar.ofRat sx * p.size.1, p.lo.2 + Scalar.ofRat sy * p.size.2)

/-- The names of the points of a box, each with its fractions of the width and of the height. -/
def boxNames : List (String × Rat × Rat) :=
  [("box", 1 / 2, 1 / 2), ("box-n", 1 / 2, 1), ("box-e", 1, 1 / 2), ("box-s", 1 / 2, 0),
    ("box-w", 0, 1 / 2), ("box-ne", 1, 1), ("box-se", 1, 0), ("box-sw", 0, 0), ("box-nw", 0, 1)]

/-- The points of the box as named coordinates: `box`, the center, and the points of its border by
their directions, from `box-n` to `box-nw`. -/
def boxPoints (p : Panel K) : List (Elem K) :=
  boxNames.map fun (n, sx, sy) => coord n (.pt (p.corner sx sy))

/-- The panel as one element: the scope with its name, the points of its box and its elements. A
panel without a name is a scope without a name and without the points of the box. -/
def elem (p : Panel K) : Elem K :=
  if p.name.isEmpty then scope p.body else scope (p.boxPoints ++ p.body) |>.named p.name

omit [Scalar K] in
/-- The panel with the elements `es` drawn after its own. The box does not change. An element that
links two panels of a row or a column is added to the row or the column. -/
def add (p : Panel K) (es : List (Elem K)) : Panel K := { p with body := p.body ++ es }

/-- The steps that scale a box with the lower left corner `lo` by `k` and put that corner at `c`.
There is no step when nothing changes, so the elements can then name elements before the panel. -/
def Impl.placeSteps (lo c : K × K) (k : K) : List (Xform.Step K) :=
  if keq k (Scalar.ofRat 1) then
    if veq c lo then [] else [.shift (vsub c lo)]
  else [.shift (vneg lo), .scale k k, .shift c]

/-- The panel as one element, scaled by `k`, with the lower left corner of its box at `c`. -/
def placed (p : Panel K) (c : K × K) (k : K := Scalar.ofRat 1) : Elem K :=
  p.elem.xform ⟨Impl.placeSteps p.lo c k⟩

/-! ### Rows and columns -/

/-- The panels from the abscissa `x` on, each in the middle of the height `h`. -/
def Impl.rowFrom (gap : Rat) (h : K) : K → List (Panel K) → List (Elem K)
  | _, [] => []
  | x, p :: ps =>
    p.placed (x, Scalar.ofRat (1 / 2) * (h - p.size.2)) ::
      rowFrom gap h (x + p.size.1 + Scalar.ofRat gap) ps

/-- The abscissa of the left side of the box of panel `i` in a row. -/
def rowAt (ps : List (Panel K)) (gap : Rat) (i : Nat) : K :=
  (ps.take i).foldl (fun x p => x + p.size.1 + Scalar.ofRat gap) (Scalar.ofRat 0)

/-- The greatest height of the boxes: the height of a row. -/
def rowHeight (ps : List (Panel K)) : K :=
  ps.foldl (fun h p => Impl.greatest h p.size.2) (Scalar.ofRat 0)

/-- The panels from left to right, `gap` units of the picture between their boxes, each in the
middle of the height of the row. The row has no name (`panel` gives one), and the lower left corner
of its box is the origin. -/
def row (ps : List (Panel K)) (gap : Rat := 1) : Panel K where
  name := ""
  body := Impl.rowFrom gap (rowHeight ps) (Scalar.ofRat 0) ps
  lo := origin
  hi := (if ps.isEmpty then Scalar.ofRat 0 else rowAt ps gap ps.length - Scalar.ofRat gap,
    rowHeight ps)

/-- The panels from top to bottom, each in the middle of the width `w`, the last on the axis of the
abscissas, and the ordinate one gap above the first. -/
def Impl.columnFrom (gap : Rat) (w : K) : List (Panel K) → K × List (Elem K)
  | [] => (Scalar.ofRat 0, [])
  | p :: ps =>
    let (y, es) := columnFrom gap w ps
    (y + p.size.2 + Scalar.ofRat gap,
      p.placed (Scalar.ofRat (1 / 2) * (w - p.size.1), y) :: es)

/-- The greatest width of the boxes: the width of a column. -/
def columnWidth (ps : List (Panel K)) : K :=
  ps.foldl (fun w p => Impl.greatest w p.size.1) (Scalar.ofRat 0)

/-- The panels from top to bottom, `gap` units of the picture between their boxes, each in the
middle of the width of the column. The column has no name (`panel` gives one), and the lower left
corner of its box is the origin. -/
def column (ps : List (Panel K)) (gap : Rat := 1) : Panel K :=
  let (y, body) := Impl.columnFrom gap (columnWidth ps) ps
  { name := "", body, lo := origin
    hi := (columnWidth ps, if ps.isEmpty then Scalar.ofRat 0 else y - Scalar.ofRat gap) }

/-! ### Insets, scales and the picture -/

/-- The greatest scale at which a box of the size `s` is not larger than a box of the size `t`. A
side of `s` that is not positive has no part in it, and the scale is 1 when neither has. -/
def insetScale (s t : K × K) : K :=
  if Scalar.pos s.1 then
    if Scalar.pos s.2 then Impl.least (t.1 / s.1) (t.2 / s.2) else t.1 / s.1
  else if Scalar.pos s.2 then t.2 / s.2 else Scalar.ofRat 1

/-- The text in the problem `misused` of an inset whose box has no room for it. -/
def insetText : String :=
  Leaf.fault "its box for the inset has no size (give the lower left corner, then the upper right \
    one)"

/-- The text in the problem `misused` of a panel that is scaled by a number that is not positive. -/
def scaleText : String := Leaf.fault "it is scaled by a number that is not positive"

/-- The panel with `inner` drawn after its elements, scaled by one factor to fit the box from the
lower left corner `lo` to the upper right corner `hi`, and centered in it. Texts, line widths and
tips keep their sizes on the page. A box without room, such as one whose corners are in the other
order, is the problem `misused` (`Panel.insetText`). A scale below `Hide.minScale` is a feature that
can hide a mark (`Picture.hidden`): give the inner figure a smaller size instead. -/
def inset (p inner : Panel K) (lo hi : K × K) : Panel K :=
  let t := vsub hi lo
  let k := insetScale inner.size t
  let c := vadd lo (vsmul (Scalar.ofRat (1 / 2)) (vsub t (vsmul k inner.size)))
  let z : K := Scalar.ofRat 0
  let e := inner.placed c k
  p.add [if klt t.1 z || klt t.2 z || !Scalar.pos k then e.refuse insetText else e]

/-- The panel with its elements and its box scaled by the positive number `k` about the origin of
its coordinates. Texts, line widths and tips keep their sizes on the page. Another number is the
problem `misused` (`Panel.scaleText`). -/
def scaled (p : Panel K) (k : K) : Panel K :=
  let e := scope p.body |>.scale k
  { p with body := [if Scalar.pos k then e else e.refuse scaleText]
           lo := vsmul k p.lo, hi := vsmul k p.hi }

/-- The picture of the panel, `width` points wide. The names of the elements of a panel without a
name are at the top of the picture. -/
def picture (p : Panel K) (width : Rat := 360) (title : String := "") : Picture K :=
  { elems := if p.name.isEmpty then p.body else [p.elem], width, title }

end Panel

end PILean.Picture
