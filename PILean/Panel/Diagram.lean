/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.CommDiagram
import PILean.Panel.Basic

/-!
# Diagrams as panels

A `Diagram` (`PILean.Diagram.Basic`) is a list of marks with exact shapes. This module gives the
marks as elements of a picture, one element for each mark, so that a diagram of any kind is a panel
beside others:

```
def fig : Picture Rat :=
  Panel.row [panel "shape" ({ entries := [[1, 1, 2], [2, 3]] } : Tableau).figure.outlined,
             panel "tree" ({ n := 3, parent := fun c => [none, some 0, some 0].getD c none } :
               Forest).figure]
    |>.add [arrow "shape.t0-2" "tree.v0"]
    |>.picture
```

## What an element is

A mark becomes a leaf with the coordinates of the mark (`Shape.toLeaf`): a dot is a marker, a text
is a node, each other shape is a path. Two choices of the diagram are those of the core:
the side `auto` of a text is above and `autoToward v` is the side in the direction
`v`, and the lines of a double line are `Shape.doubleGap` points apart. The style of the leaf comes
from the ink of the mark (`Ink.look`):

* The accents and the first six series colors are the roles of the theme. The other six are the
  first six mixed with the ink.
* A tinted or opaque inside is on the layer `background`, so it lies under each line and each text.
  The tint of a circle is translucent, so that the circles of a Venn diagram are all seen.
* An arrowhead of an edge, which ends at the marker of a vertex, stops short of it.

The renderer of a `Diagram` looks for a free side for a text with the side `auto`. A picture does
not, so such a text can stand on an edge; a side in the data of the diagram avoids that.

The size of the page, the style, the radius of the markers and the length by which an arrow stops
short are floating-point fields of a `Diagram`, for its own renderer. No element depends on them. A
title and a description belong to the picture.

## Names

The name of an element comes from the part of its mark (`Part.key`): `v3` is vertex 3, `e0-2` the
edge from 0 to 2, `a1` arrow 1. When several marks have one part, the first has the name, and
another adds what it is: `-tip` for an arrowhead, `-tail` for a mark at the start of an arrow,
`-label` for a text, or a number. So `a1-label` is the label of arrow 1, and `guide-4` is the fifth
guide. The time is linear in the number of marks.

A dot or a text is a node, so an arrow can start or end at it: a vertex `v3`, an entry `t0-2`. Each
other mark is a path, and `Coord.along` is a point on it.

## What can hide a mark

A picture has the standing `linked` only when `Picture.hidden` is empty. Two features of a diagram
are on that list. Filled cells or circles that touch each other, as in a tinted Young diagram, a
Venn diagram or the table of a group, are the route `covers`, and `under` when the line of a cell is
on the inside of another in a color near its own; `Diagram.outlined` draws the same shapes without
the insides. A double line, as in a two-cell of a commutative diagram, covers what is under its
middle.

Some marks of a diagram draw one line twice: cells side by side have a side in common, and an
arrowhead of a commutative diagram is drawn on the end of its arrow. So `Picture.visibility`, which
draws the picture without a mark, can report such a mark although its lines are seen.

## Main definitions

* `Part.key`, `Diagram.names`: the names.
* `Shape.toLeaf`, `Ink.look`, `Mark.elem`, `Diagram.elems`: the elements.
* `Diagram.box`, the instance of `Picture.ToPanel`, `Diagram.outlined`.

-/

namespace PILean.Diagram

open PILean.Picture (Leaf Elem Coord StyleDelta Seg)

/-! ### Names -/

/-- The name of a part: letters for its kind, then its numbers with `-` between them. The name of an
arrow has its number and not its ends. -/
def Part.key : Part → String
  | .vertex i => s!"v{i}"
  | .edge i j => s!"e{i}-{j}"
  | .cell i j => s!"c{i}-{j}"
  | .entry i j => s!"t{i}-{j}"
  | .strand i => s!"s{i}"
  | .set k => s!"set{k}"
  | .member x m => s!"m{x}-{m}"
  | .step k => s!"step{k}"
  | .arrow k _ _ => s!"a{k}"
  | .twoCell k => s!"cell{k}"
  | .header a i => s!"h{a}-{i}"
  | .datum k n => s!"d{k}-{n}"
  | .curve j => s!"curve{j}"
  | .axis k => s!"axis{k}"
  | .note k => s!"note{k}"
  | .guide => "guide"

/-- What a mark is among the marks of its part. -/
inductive Impl.Role where
  /-- The first mark of the part, or one that is nothing of the below. -/
  | body
  /-- An arrowhead. -/
  | tip
  /-- A mark at the start of an arrow. -/
  | tail
  /-- A text. -/
  | label
  deriving DecidableEq, Repr

/-- The word of a role in a name. -/
def Impl.Role.word : Impl.Role → String
  | .body => ""
  | .tip => "-tip"
  | .tail => "-tail"
  | .label => "-label"

/-- The name of mark number `c`, from 0, with the role `r` of the part `p`. -/
def Impl.nameOf (p : Part) (r : Impl.Role) (c : Nat) : String :=
  p.key ++ r.word ++ if c = 0 then "" else s!"-{c}"

/-- What is known of the marks of a part that are named already. -/
structure Impl.Seen where
  /-- The number of the marks with the role `body`. -/
  body : Nat := 0
  /-- The number of the arrowheads. -/
  tip : Nat := 0
  /-- The number of the marks at the start of an arrow. -/
  tail : Nat := 0
  /-- The number of the texts. -/
  label : Nat := 0
  /-- The first point of the first mark, when that is a path. -/
  start : Option QPoint := none

/-- The number of the marks with the role `r`. -/
def Impl.Seen.count (s : Impl.Seen) : Impl.Role → Nat
  | .body => s.body
  | .tip => s.tip
  | .tail => s.tail
  | .label => s.label

/-- The marks `s` with one more of the role `r`. -/
def Impl.Seen.more (s : Impl.Seen) : Impl.Role → Impl.Seen
  | .body => { s with body := s.body + 1 }
  | .tip => { s with tip := s.tip + 1 }
  | .tail => { s with tail := s.tail + 1 }
  | .label => { s with label := s.label + 1 }

/-- The role of the mark `m` after the marks `s` of its part. -/
def Impl.Seen.role (s : Impl.Seen) (m : Mark) : Impl.Role :=
  if s.body = 0 then .body
  else match m.shape with
    | .text .. => .label
    | .arrow p _ => if s.start = some p then .tail else .tip
    | .curvedArrow _ => .tip
    | .polyline _ | .segment .. => if m.part.isArrow then .tail else .body
    | _ => .body

/-- The marks `s` of a part and one more, `m`. -/
def Impl.Seen.add (s : Impl.Seen) (m : Mark) : Impl.Seen :=
  { s.more (s.role m) with
    start := s.start.or (match m.shape with
      | .path ps _ => ps.head?
      | _ => none) }

/-- The marks of the part `p` that the table `t` knows. -/
def Impl.seen (t : Picture.Trie Impl.Seen) (p : Part) : Impl.Seen :=
  (t.find? (Picture.keyOf p.key)).getD {}

/-- The names of the marks, after those that the table `t` knows. -/
def Impl.namesFrom : Picture.Trie Impl.Seen → List Mark → List String
  | _, [] => []
  | t, m :: ms =>
    let s := Impl.seen t m.part
    let r := s.role m
    Impl.nameOf m.part r (s.count r) ::
      namesFrom (t.insert (Picture.keyOf m.part.key) (s.add m)) ms

/-- The names of the elements of the diagram, one for each mark, in order. -/
def Diagram.names (d : Diagram) : List String := Impl.namesFrom .nil d.marks

/-! ### Styles -/

/-- Series color `k`, of twelve, as an ink of the theme: the six series colors of the theme, then
the same colors mixed with the ink. -/
def seriesInk (k : Nat) : Picture.Ink :=
  if k % 12 < 6 then .series (k % 12) else .mix (.series (k % 12 - 6)) .ink (2 / 5)

/-- The color of the lines and the text of a mark; `none` is the ink. -/
def Ink.line? : Ink → Option Picture.Ink
  | .ink => none
  | .faint => some .faint
  | .accent k | .tint k | .solid k => some (.accent k)
  | .series k _ => some (seriesInk k)

/-- The inside of a rectangle or a circle, with its opacity. -/
def Ink.inside? : Ink → Option (Picture.Paint × Option Rat)
  | .tint k => some (.flat (.accent k), none)
  | .solid k => some (.flat (.accent k) true, none)
  | .series k true => some (.flat (seriesInk k) true, some (3 / 10))
  | _ => none

/-- The inside of a circle, with its opacity. The circles of a set system cross, so a tint is
translucent: the arcs of each circle are seen through the others. -/
def Ink.veil? : Ink → Option (Picture.Paint × Option Rat)
  | .tint k => some (.flat (.accent k) true, some (3 / 10))
  | k => k.inside?

/-- The style that the ink gives a mark of the part `p` with the shape `s`. An arrowhead of an edge
stops short of the marker of the vertex that it goes to. -/
def Ink.look (k : Ink) (p : Part) (s : Shape) : StyleDelta :=
  match s with
  | .text .. => { textInk := k.line? }
  | .rect .. =>
    match k.inside? with
    | some (paint, o) =>
      { stroke := k.line?, fill := some paint, fillOpacity := o, layer := some .background }
    | none => { stroke := k.line? }
  | .circle .. =>
    match k.veil? with
    | some (paint, o) =>
      { stroke := k.line?, fill := some paint, fillOpacity := o, layer := some .background }
    | none => { stroke := k.line? }
  | .arrow .. | .curvedArrow _ =>
    match p with
    | .edge .. => { stroke := k.line?, shorten := some (0, 7 / 2) }
    | _ => { stroke := k.line? }
  | _ => { stroke := k.line? }

/-- The ink without an inside. -/
def Ink.outlined : Ink → Ink
  | .tint k | .solid k => .accent k
  | .series k _ => .series k false
  | k => k

/-! ### Shapes as leaves -/

/-- The side on which a picture has a text: `auto` is above, and `autoToward v` is the side in the
direction `v`. -/
def Side.drawn : Side → Side
  | .auto => .above
  | .autoToward v => sideToward v
  | s => s

/-- The anchor of a text that stands on the side of a point: the anchor of its box that is at the
point, for the side `Side.drawn`. -/
def Side.anchor (s : Side) : Picture.Anchor :=
  match s.drawn with
  | .center => .center
  | .above | .auto | .autoToward _ => .south
  | .below => .north
  | .left => .east
  | .right => .west
  | .aboveLeft => .southEast
  | .aboveRight => .southWest
  | .belowLeft => .northEast
  | .belowRight => .northWest

/-- The distance of the lines of a double line, in points. -/
def Shape.doubleGap : Rat := 2

/-- The style `st` with the line of a stroke. -/
def Stroke.look (st : StyleDelta) : Stroke → StyleDelta
  | .solid => st
  | .dashed => { st with dash := some .dashed }
  | .double _ => { st with double := some Shape.doubleGap }

/-- The shape as a leaf of a picture with the name `n`, at the same exact points, with the style of
the shape on `st`. The body of an arrow has the named style `every edge`, as an edge of a picture
has. -/
def Shape.toLeaf (n : String) (s : Shape) (st : StyleDelta := {}) : Leaf Rat :=
  let st := { st with general := true }
  match s with
  | .dot p => .node n (.pt p) "" .center { st with shape := some .dot }
  | .segment p q => .path n (.segment (.pt p) (.pt q)) st
  | .arrow p q => .path n (.segment (.pt p) (.pt q)) { st with tips := some { head := [{}] } }
  | .curvedArrow ps =>
    .path n (.polyline (ps.map .pt)) { st with tips := some { head := [{}] }, join := some .round }
  | .polyline ps => .path n (.polyline (ps.map .pt)) { st with join := some .round }
  | .rect lo hi =>
    .path n (.polyline [.pt lo, .pt (hi.1, lo.2), .pt hi, .pt (lo.1, hi.2), .pt lo])
      { st with cap := some .square }
  | .circle c r => .path n (.circle (.pt c) (.pt (c.1 + r, c.2))) st
  | .text t p side => .node n (.pt p) t side.anchor st
  | .path ps k =>
    .path n (.polyline (ps.map .pt)) (k.look { st with use := ["every edge"], join := some .round })

/-! ### The elements and the panel -/

/-- The mark as an element with the name `n`. -/
def Mark.elem (m : Mark) (n : String) : Elem Rat :=
  .leaf (m.shape.toLeaf n (m.ink.look m.part m.shape))

/-- The points of a shape: those that its leaf is given by. -/
def Shape.points : Shape → List QPoint
  | .dot p | .text _ p _ => [p]
  | .segment p q | .arrow p q => [p, q]
  | .polyline ps | .curvedArrow ps | .path ps _ => ps
  | .rect lo hi => [lo, (hi.1, lo.2), hi, (lo.1, hi.2), lo]
  | .circle c r => [c, (c.1 + r, c.2)]

/-- Points whose box holds the shape: its points, and for a circle two opposite corners of the
square around it. -/
def Shape.bounds : Shape → List QPoint
  | .circle c r => [(c.1 - r, c.2 - r), (c.1 + r, c.2 + r)]
  | s => s.points

namespace Diagram

/-- The marks as elements of a picture, one for each mark, in order. -/
def elems (d : Diagram) : List (Elem Rat) := d.marks.zipWith Mark.elem d.names

/-- The box of the diagram, as its lower left and its upper right corner: the least box that holds
the points of the marks and the circles. The extent of a text is not in it. -/
def box (d : Diagram) : QPoint × QPoint :=
  Picture.Panel.Impl.hull (d.marks.flatMap (·.shape.bounds))

/-- The diagram without the insides of its cells and circles: the same parts and shapes, in the
colors of their lines. -/
def outlined (d : Diagram) : Diagram :=
  { d with marks := d.marks.map fun m => { m with ink := m.ink.outlined } }

end Diagram

/-- A diagram is a panel: its elements (`Diagram.elems`) and its box (`Diagram.box`), in the
coordinates of the diagram. -/
instance : Picture.ToPanel Diagram Rat where
  toPanel name d := let b := d.box; { name, body := d.elems, lo := b.1, hi := b.2 }

end PILean.Diagram
