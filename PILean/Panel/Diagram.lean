/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.CommDiagram
import PILean.Panel.Basic
import PILean.Picture.Faithful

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
is a node, each other shape is a path. Two choices of the diagram are those of the core
(`Shape.drawn`): the side `auto` of a text is above and `autoToward v` is the side in the direction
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
* `Shape.ofLeaf?`, `shapes?`: the shapes read back from elements.
* `Diagram.box`, the instance of `Picture.ToPanel`, `Diagram.outlined`.

## Main results

* `Shape.ofLeaf?_toLeaf`, `Diagram.shapes?_elems`: the elements read back are the shapes of the
  marks, in order, as `Shape.drawn` has them.
* `Diagram.plan_locs`: the marks of the resolved picture are at the points of the marks of the
  diagram, exactly, in order.
* `Part.key_eq_iff`, `Part.eq_of_key_eq`: two parts have one key only when they are the same, or
  are arrows of one number. The key of an arrow does not have its ends.
* `Diagram.names_nodup`: the names of a diagram are distinct.
* `Diagram.names_getElem?_of_first`: the first mark of a part has the key of the part as its name.
* `Diagram.box_holds`: the box holds the points of every mark.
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

/-- The part without the ends of an arrow. -/
def Part.withoutEnds : Part → Part
  | .arrow k _ _ => .arrow k 0 0
  | p => p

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

private theorem Impl.Seen.count_add (s : Impl.Seen) (m : Mark) (r : Impl.Role) :
    (s.add m).count r = if r = s.role m then s.count r + 1 else s.count r := by
  unfold Impl.Seen.add
  cases s.role m <;> cases r <;> rfl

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

/-- The side of the point on which a text with the anchor at the point stands. -/
def Side.ofAnchor? : Picture.Anchor → Option Side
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

/-- The shape as a picture has it: the side of a text is `Side.drawn`, and the gap of a double line
is `Shape.doubleGap`, in points. -/
def Shape.drawn : Shape → Shape
  | .text s p side => .text s p side.drawn
  | .path ps (.double _) => .path ps (.double Shape.doubleGap)
  | s => s

/-- The point of a coordinate, when it is a point. -/
def Impl.point? : Coord Rat → Option QPoint
  | .pt p => some p
  | _ => none

/-- The end of a segment that is a line to a point. -/
def Impl.lineTo? : Seg (Coord Rat) → Option QPoint
  | .line c => Impl.point? c
  | _ => none

/-- The points of an open polyline, when the segments are one. -/
def Impl.points? : List (Seg (Coord Rat)) → Option (List QPoint)
  | [] => some []
  | .move c :: ss => do
    let p ← Impl.point? c
    let ps ← ss.mapM Impl.lineTo?
    return p :: ps
  | _ => none

/-- The stroke of the body of an arrow with the style `st`. -/
def Stroke.ofLook (st : StyleDelta) : Stroke :=
  match st.double, st.dash with
  | some g, _ => .double g
  | none, some _ => .dashed
  | none, none => .solid

/-- The shape of a leaf, the inverse of `Shape.toLeaf`: `none` for a leaf that is no shape of a
diagram, for a coordinate that is not a point, for a rectangle with a corner at another place, and
for a leaf with a label. -/
def Shape.ofLeaf? : Leaf Rat → Option Shape
  | .node _ (.pt p) t a st [] [] =>
    match st.shape with
    | none => (Side.ofAnchor? a).map (.text t p)
    | some .dot => if t = "" ∧ a = .center then some (.dot p) else none
    | some _ => none
  | .path _ (.segs [.circle (.pt c) (.pt q) true] .nonzero) _ [] =>
    if q.2 = c.2 then some (.circle c (q.1 - c.1)) else none
  | .path _ (.segs ss .nonzero) st [] =>
    match Impl.points? ss with
    | none => none
    | some ps =>
      if st.use = ["every edge"] then some (.path ps (Stroke.ofLook st))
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
  | .leaf l :: es => do return (← Shape.ofLeaf? l) :: (← shapes? es)
  | .scope .. :: _ => none

/-- The point of the picture that a location is given by, when it is exact: the location is there or
at an offset on the page from it, as the center of the box of a text beside a point is. -/
def worldPoint? : Picture.SLoc Rat → Option QPoint
  | .exact p => some p.world
  | .deferred .. => none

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

/-! ### The shapes read back -/

/-- A style that sets nothing that tells the shapes of a diagram apart. -/
structure Impl.Plain (st : StyleDelta) : Prop where
  /-- It sets no named style. -/
  use : st.use = []
  /-- It sets no shape of a node. -/
  shape : st.shape = none
  /-- It sets no arrowheads. -/
  tips : st.tips = none
  /-- It sets no join of lines. -/
  join : st.join = none
  /-- It sets no cap of lines. -/
  cap : st.cap = none
  /-- It sets no dash pattern. -/
  dash : st.dash = none
  /-- It sets no double line. -/
  double : st.double = none

private theorem Impl.ofAnchor?_anchor (s : Side) : Side.ofAnchor? s.anchor = some s.drawn := by
  have h : s.drawn ≠ .auto ∧ ∀ v, s.drawn ≠ .autoToward v := by
    cases s <;> simp only [Side.drawn, sideToward] <;> (repeat' split) <;> simp
  unfold Side.anchor
  generalize s.drawn = d at h ⊢
  cases d <;> simp_all [Side.ofAnchor?]

private theorem Impl.plain_look (k : Ink) (p : Part) (s : Shape) : Impl.Plain (k.look p s) := by
  unfold Ink.look
  split <;> first | (constructor <;> rfl) | (split <;> constructor <;> rfl)

private theorem Impl.points?_polyline (ps : List QPoint) :
    ∃ ss, Picture.Path.polyline (ps.map Coord.pt) = .segs ss ∧ Impl.points? ss = some ps ∧
      ∀ c q b, ss ≠ [.circle c q b] := by
  cases ps with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons p ps =>
    refine ⟨_, rfl, ?_, by simp⟩
    have : ((ps.map Coord.pt).map Seg.line).mapM Impl.lineTo? = some ps := by
      induction ps with
      | nil => rfl
      | cons q ps ih =>
        rw [List.map_cons, List.map_cons, List.mapM_cons, ih]
        rfl
    rw [Impl.points?, this]
    rfl

private theorem Impl.ofLeaf?_segs (n : String) (ss : List (Seg (Coord Rat))) (st : StyleDelta)
    (h : ∀ c q b, ss ≠ [.circle c q b]) :
    Shape.ofLeaf? (.path n (.segs ss) st []) =
      match Impl.points? ss with
      | none => none
      | some ps =>
        if st.use = ["every edge"] then some (.path ps (Stroke.ofLook st))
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
            if p' = p ∧ q = (r.1, p.2) ∧ s = (p.1, r.2) ∧ st.cap = some .square then
              some (.rect p r)
            else none
          | _ => none := by
  unfold Shape.ofLeaf?
  split
  · next heq => cases heq
  · next heq => cases heq; exact absurd rfl (h _ _ _)
  · next heq => cases heq; rfl
  · next h1 h2 => exact absurd rfl (h2 _ _ _)

/-- The leaf of a shape in a style of a mark is read back as the shape. -/
theorem Impl.ofLeaf?_toLeaf (n : String) (s : Shape) (st : StyleDelta) (h : Impl.Plain st) :
    Shape.ofLeaf? (s.toLeaf n st) = some s.drawn := by
  cases s with
  | dot p => simp [Shape.toLeaf, Shape.ofLeaf?, Shape.drawn]
  | segment p q =>
    simp only [Shape.toLeaf, Picture.Path.segment]
    rw [Impl.ofLeaf?_segs _ _ _ (by simp)]
    simp [Impl.points?, Impl.lineTo?, Impl.point?, h.use, h.join, h.tips, Shape.drawn]
  | arrow p q =>
    simp only [Shape.toLeaf, Picture.Path.segment]
    rw [Impl.ofLeaf?_segs _ _ _ (by simp)]
    simp [Impl.points?, Impl.lineTo?, Impl.point?, h.use, h.join, Shape.drawn]
  | polyline ps =>
    obtain ⟨ss, h1, h2, h3⟩ := Impl.points?_polyline ps
    simp only [Shape.toLeaf, h1]
    rw [Impl.ofLeaf?_segs _ _ _ h3, h2]
    simp [h.use, h.tips, Shape.drawn]
  | curvedArrow ps =>
    obtain ⟨ss, h1, h2, h3⟩ := Impl.points?_polyline ps
    simp only [Shape.toLeaf, h1]
    rw [Impl.ofLeaf?_segs _ _ _ h3, h2]
    simp [h.use, Shape.drawn]
  | rect lo hi =>
    simp only [Shape.toLeaf, Picture.Path.polyline, List.map]
    rw [Impl.ofLeaf?_segs _ _ _ (by simp)]
    simp [Impl.points?, Impl.lineTo?, Impl.point?, h.use, h.join, Shape.drawn]
  | circle c r =>
    simp only [Shape.toLeaf, Picture.Path.circle, Shape.ofLeaf?, Shape.drawn, ite_true]
    congr 2
    grind
  | text t p side =>
    simp [Shape.toLeaf, Shape.ofLeaf?, h.shape, Shape.drawn, Impl.ofAnchor?_anchor]
  | path ps k =>
    obtain ⟨ss, h1, h2, h3⟩ := Impl.points?_polyline ps
    simp only [Shape.toLeaf, h1]
    rw [Impl.ofLeaf?_segs _ _ _ h3, h2]
    cases k <;> simp [Stroke.look, Stroke.ofLook, h.dash, h.double, Shape.drawn]

/-- A shape made a leaf is read back as the shape that a picture has. -/
theorem Shape.ofLeaf?_toLeaf (n : String) (s : Shape) :
    Shape.ofLeaf? (s.toLeaf n) = some s.drawn :=
  Impl.ofLeaf?_toLeaf n s {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp] private theorem Impl.length_namesFrom (ms : List Mark) (t : Picture.Trie Impl.Seen) :
    (Impl.namesFrom t ms).length = ms.length := by
  induction ms generalizing t with
  | nil => rfl
  | cons m ms ih => simp [Impl.namesFrom, ih]

namespace Diagram

/-- There is one name for each mark. -/
@[simp] theorem length_names (d : Diagram) : d.names.length = d.marks.length :=
  Impl.length_namesFrom ..

/-- Element `i` of the diagram is mark `i` with name `i`. -/
theorem elems_getElem? (d : Diagram) (i : Nat) :
    d.elems[i]? = (d.marks[i]?.bind fun m => d.names[i]?.map m.elem) := by
  rw [elems, List.getElem?_zipWith]
  cases d.marks[i]? <;> cases d.names[i]? <;> rfl

/-- The elements of the diagram are read back as the shapes of its marks, in order. -/
theorem shapes?_elems (d : Diagram) :
    shapes? d.elems = some (d.marks.map (·.shape.drawn)) := by
  have key : ∀ (ms : List Mark) (ns : List String), ns.length = ms.length →
      shapes? (ms.zipWith Mark.elem ns) = some (ms.map (·.shape.drawn)) := by
    intro ms
    induction ms with
    | nil => intro ns _; rfl
    | cons m ms ih =>
      intro ns h
      cases ns with
      | nil => cases h
      | cons n ns =>
        simp only [List.zipWith_cons_cons, Mark.elem, shapes?,
          Impl.ofLeaf?_toLeaf n m.shape _ (Impl.plain_look ..),
          ih ns (by simpa using h), List.map_cons]
        rfl
  exact key _ _ d.length_names

private theorem Impl.toLeaf_name (n : String) (s : Shape) (st : StyleDelta) :
    (s.toLeaf n st).name = n := by cases s <;> rfl

/-- The names of the elements are the names of the diagram, in order. -/
theorem elems_name (d : Diagram) : d.elems.map Elem.name = d.names := by
  have key : ∀ (ms : List Mark) (ns : List String), ns.length = ms.length →
      (ms.zipWith Mark.elem ns).map Elem.name = ns := by
    intro ms
    induction ms with
    | nil => intro ns h; simp_all
    | cons m ms ih =>
      intro ns h
      cases ns with
      | nil => cases h
      | cons n ns =>
        simp only [List.zipWith_cons_cons, List.map_cons, ih ns (by simpa using h)]
        rw [show (m.elem n).name = n from Impl.toLeaf_name ..]
  exact key _ _ d.length_names

/-- The box of the diagram holds the points that bound each mark. -/
theorem box_holds (d : Diagram) {m : Mark} (hm : m ∈ d.marks) {q : QPoint}
    (hq : q ∈ m.shape.bounds) : Picture.Panel.Holds d.box q :=
  Picture.Panel.Impl.holds_hull (List.mem_flatMap.2 ⟨m, hm, hq⟩)

/-- The diagram without insides has the same parts and shapes. -/
theorem outlined_marks (d : Diagram) :
    d.outlined.marks.map (fun m => (m.part, m.shape)) = d.marks.map fun m => (m.part, m.shape) := by
  simp [outlined]

end Diagram

/-! ### The names are distinct -/

/-- The letters of the key of a part. -/
def Impl.letters : Part → List Char
  | .vertex _ => ['v']
  | .edge .. => ['e']
  | .cell .. => ['c']
  | .entry .. => ['t']
  | .strand _ => ['s']
  | .set _ => ['s', 'e', 't']
  | .member .. => ['m']
  | .step _ => ['s', 't', 'e', 'p']
  | .arrow .. => ['a']
  | .twoCell _ => ['c', 'e', 'l', 'l']
  | .header .. => ['h']
  | .datum .. => ['d']
  | .curve _ => ['c', 'u', 'r', 'v', 'e']
  | .axis _ => ['a', 'x', 'i', 's']
  | .note _ => ['n', 'o', 't', 'e']
  | .guide => ['g', 'u', 'i', 'd', 'e']

/-- The numbers of the key of a part. -/
def Impl.numbers : Part → List Nat
  | .vertex i | .strand i | .set i | .step i | .arrow i _ _ | .twoCell i | .curve i | .axis i
  | .note i => [i]
  | .edge i j | .cell i j | .entry i j | .member i j | .header i j | .datum i j => [i, j]
  | .guide => []

/-- The digits of the numbers, with `-` between two of them. -/
def Impl.digits : List Nat → List Char
  | [] => []
  | [n] => Nat.toDigits 10 n
  | n :: m :: ns => Nat.toDigits 10 n ++ '-' :: digits (m :: ns)

/-- The end of a name: the word of its role, and its number. -/
def Impl.suffix (r : Impl.Role) (c : Nat) : List Char :=
  r.word.toList ++ if c = 0 then [] else '-' :: Nat.toDigits 10 c

private theorem Impl.key_toList (p : Part) :
    p.key.toList = Impl.letters p ++ Impl.digits (Impl.numbers p) := by
  cases p <;> simp [Part.key, Impl.letters, Impl.numbers, Impl.digits, toString]

private theorem Impl.nameOf_toList (p : Part) (r : Impl.Role) (c : Nat) :
    (Impl.nameOf p r c).toList =
      Impl.letters p ++ (Impl.digits (Impl.numbers p) ++ Impl.suffix r c) := by
  unfold Impl.nameOf Impl.suffix
  split <;> simp [Impl.key_toList, toString]

/-- Two lists that start with characters of a class and go on outside it are equal only part by
part. -/
theorem Impl.append_inj_of_class (f : Char → Bool) {x y u v : List Char} (hx : ∀ c ∈ x, f c = true)
    (hy : ∀ c ∈ y, f c = true) (hu : ∀ c ∈ u.head?, f c = false) (hv : ∀ c ∈ v.head?, f c = false)
    (h : x ++ u = y ++ v) : x = y ∧ u = v := by
  have stop {w : List Char} (hw : ∀ c ∈ w.head?, f c = false) : w.takeWhile f = [] := by
    cases w with
    | nil => rfl
    | cons c w => simp [hw c rfl]
  have h1 := congrArg (List.takeWhile f) h
  rw [List.takeWhile_append_of_pos hx, List.takeWhile_append_of_pos hy, stop hu, stop hv,
    List.append_nil, List.append_nil] at h1
  subst h1
  exact ⟨rfl, List.append_cancel_left h⟩

private theorem Impl.toDigits_inj {a b : Nat} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) :
    a = b := by
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), h, Nat.ofDigitChars_ten_toDigits]

private theorem Impl.isDigit_of_mem {n : Nat} :
    ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun _ =>
  Nat.isDigit_of_mem_toDigits (by decide) (by decide)

private theorem Impl.toDigits_append_inj {a b : Nat} {u v : List Char}
    (hu : ∀ c ∈ u.head?, c.isDigit = false) (hv : ∀ c ∈ v.head?, c.isDigit = false)
    (h : Nat.toDigits 10 a ++ u = Nat.toDigits 10 b ++ v) : a = b ∧ u = v :=
  let ⟨h1, h2⟩ := Impl.append_inj_of_class Char.isDigit isDigit_of_mem isDigit_of_mem hu hv h
  ⟨Impl.toDigits_inj h1, h2⟩

private theorem Impl.digits_append_inj {u v : List Char} (hu : ∀ c ∈ u.head?, c.isDigit = false)
    (hv : ∀ c ∈ v.head?, c.isDigit = false) : ∀ {ns ms : List Nat}, ns.length = ms.length →
      Impl.digits ns ++ u = Impl.digits ms ++ v → ns = ms ∧ u = v
  | [], [], _, h => ⟨rfl, h⟩
  | [_], [_], _, h => by
    obtain ⟨h1, h⟩ := Impl.toDigits_append_inj hu hv h
    exact ⟨by rw [h1], h⟩
  | n :: n' :: ns, m :: m' :: ms, hl, h => by
    simp only [Impl.digits, List.append_assoc, List.cons_append] at h
    obtain ⟨h0, h⟩ := Impl.toDigits_append_inj (by simp) (by simp) h
    obtain ⟨h1, h2⟩ := Impl.digits_append_inj hu hv (by simpa using hl) (List.cons.inj h).2
    exact ⟨by rw [h0, h1], h2⟩

private theorem Impl.head_digits_append {ns : List Nat} {u : List Char}
    (hu : ∀ c ∈ u.head?, c.isAlpha = false) :
    ∀ c ∈ (Impl.digits ns ++ u).head?, c.isAlpha = false := by
  have key (n : Nat) (w : List Char) : ∀ c ∈ (Nat.toDigits 10 n ++ w).head?, c.isAlpha = false := by
    intro c hc
    cases hd : Nat.toDigits 10 n with
    | nil => exact absurd hd Nat.toDigits_ne_nil
    | cons d ds =>
      rw [hd] at hc
      obtain rfl : d = c := by simpa using hc
      have := Impl.isDigit_of_mem (n := n) d (by rw [hd]; exact List.mem_cons_self ..)
      simp only [Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        UInt32.le_iff_toNat_le, ge_iff_le] at this ⊢
      simp at this ⊢
      omega
  match ns with
  | [] => exact hu
  | [n] => exact key n u
  | n :: m :: ns => simpa [Impl.digits] using key n ('-' :: (Impl.digits (m :: ns) ++ u))

private theorem Impl.letters_alpha (p : Part) : ∀ c ∈ Impl.letters p, c.isAlpha = true := by
  cases p <;> simp [Impl.letters] <;> decide

private theorem Impl.of_letters_eq {p q : Part} (h : Impl.letters p = Impl.letters q) :
    (Impl.numbers p).length = (Impl.numbers q).length ∧
      (Impl.numbers p = Impl.numbers q → p.withoutEnds = q.withoutEnds) := by
  cases p <;> cases q <;> simp_all [Impl.letters, Impl.numbers, Part.withoutEnds]

private theorem Impl.head_suffix (r : Impl.Role) (c : Nat) :
    ∀ x ∈ (Impl.suffix r c).head?, x = '-' := by
  unfold Impl.suffix
  cases r <;> split <;> simp [Impl.Role.word]

private theorem Impl.suffix_inj {r r' : Impl.Role} {c c' : Nat}
    (h : Impl.suffix r c = Impl.suffix r' c') :
    r = r' ∧ c = c' := by
  have number (n : Nat) (x : Char) (w : List Char) (hx : x.isDigit = false) :
      Nat.toDigits 10 n ≠ x :: w := fun h => by
    have := Impl.isDigit_of_mem (n := n) x (by rw [h]; exact List.mem_cons_self ..)
    rw [hx] at this; cases this
  have ht (n : Nat) (w : List Char) := number n 't' w (by decide)
  have hl (n : Nat) (w : List Char) := number n 'l' w (by decide)
  unfold Impl.suffix at h
  cases r <;> cases r' <;> split at h <;> split at h <;>
    simp_all [Impl.Role.word, fun n w => (ht n w).symm, fun n w => (hl n w).symm] <;>
    first
      | exact Impl.toDigits_inj h
      | exact absurd h (ht _ _)
      | exact absurd h (hl _ _)
      | exact absurd h.symm (ht _ _)
      | exact absurd h.symm (hl _ _)

/-- A name tells the part, without the ends of an arrow, the role and the number. -/
theorem Impl.nameOf_inj {p q : Part} {r r' : Impl.Role} {c c' : Nat}
    (h : Impl.nameOf p r c = Impl.nameOf q r' c') :
    p.withoutEnds = q.withoutEnds ∧ r = r' ∧ c = c' := by
  have h := congrArg String.toList h
  rw [Impl.nameOf_toList, Impl.nameOf_toList] at h
  have alpha (r : Impl.Role) (c : Nat) : ∀ x ∈ (Impl.suffix r c).head?, x.isAlpha = false :=
    fun x hx => by rw [Impl.head_suffix r c x hx]; decide
  have digit (r : Impl.Role) (c : Nat) : ∀ x ∈ (Impl.suffix r c).head?, x.isDigit = false :=
    fun x hx => by rw [Impl.head_suffix r c x hx]; decide
  obtain ⟨h1, h2⟩ := Impl.append_inj_of_class Char.isAlpha (Impl.letters_alpha p)
    (Impl.letters_alpha q) (Impl.head_digits_append (alpha r c))
    (Impl.head_digits_append (alpha r' c')) h
  obtain ⟨h3, h4⟩ := Impl.of_letters_eq h1
  obtain ⟨h5, h6⟩ := Impl.digits_append_inj (digit r c) (digit r' c') h3 h2
  exact ⟨h4 h5, Impl.suffix_inj h6⟩

private theorem Impl.key_withoutEnds (p : Part) : p.withoutEnds.key = p.key := by cases p <;> rfl

/-- Two parts have one key exactly when they are the same part, or arrows of one number. -/
theorem Part.key_eq_iff {p q : Part} : p.key = q.key ↔ p.withoutEnds = q.withoutEnds := by
  constructor
  · intro h
    exact (Impl.nameOf_inj (r := .body) (r' := .body) (c := 0) (c' := 0)
      (by simp only [Impl.nameOf, h])).1
  · intro h
    rw [← Impl.key_withoutEnds p, h, Impl.key_withoutEnds]

/-- A part that is not an arrow is known from its key. -/
theorem Part.eq_of_key_eq {p q : Part} (h : p.key = q.key) (hp : p.isArrow = false) : p = q := by
  have := Part.key_eq_iff.1 h
  cases p <;> cases q <;> simp_all [Part.withoutEnds, Part.isArrow]

/-- Every name of the marks after those of the table is of a number that the table does not have. -/
theorem Impl.of_mem_namesFrom : ∀ (ms : List Mark) (t : Picture.Trie Impl.Seen) {n : String},
    n ∈ Impl.namesFrom t ms →
      ∃ p r c, n = Impl.nameOf p r c ∧ (Impl.seen t p).count r ≤ c
  | [], _, _, h => by cases h
  | m :: ms, t, n, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, _, _, rfl, Nat.le_refl _⟩
    · obtain ⟨p, r, c, h1, h2⟩ := Impl.of_mem_namesFrom ms _ h
      refine ⟨p, r, c, h1, Nat.le_trans ?_ h2⟩
      by_cases hk : Picture.keyOf m.part.key = Picture.keyOf p.key
      · simp only [Impl.seen, hk, Picture.Trie.find?_insert_self, Option.getD_some,
          Impl.Seen.count_add]
        split
        · exact Nat.le_succ _
        · exact Nat.le_refl _
      · simp only [Impl.seen, Picture.Trie.find?_insert_of_ne _ _ hk]
        exact Nat.le_refl _

private theorem Impl.nodup_namesFrom : ∀ (ms : List Mark) (t : Picture.Trie Impl.Seen),
    (Impl.namesFrom t ms).Nodup
  | [], _ => List.nodup_nil
  | m :: ms, t => by
    refine List.nodup_cons.2 ⟨fun h => ?_, Impl.nodup_namesFrom ms _⟩
    obtain ⟨p, r, c, h1, h2⟩ := Impl.of_mem_namesFrom ms _ h
    obtain ⟨hp, hr, hc⟩ := Impl.nameOf_inj h1
    have hk : m.part.key = p.key := Part.key_eq_iff.2 hp
    subst hr hc
    simp only [Impl.seen, hk, Picture.Trie.find?_insert_self, Option.getD_some, Impl.Seen.count_add,
      ite_true] at h2
    omega

/-- The names of the elements of a diagram are distinct. -/
theorem Diagram.names_nodup (d : Diagram) : d.names.Nodup := Impl.nodup_namesFrom ..

/-! ### The first mark of a part -/

private theorem Impl.byteBits_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : Picture.byteBits a = Picture.byteBits b) : a = b := by
  have value (n : Nat) (hn : n < 256) :
      (Picture.byteBits n).foldr (fun x acc => 2 * acc + x.toNat) 0 = n := by
    have : ∀ n : Fin 256,
        (Picture.byteBits n.val).foldr (fun x acc => 2 * acc + x.toNat) 0 = n.val := by
      decide +kernel
    exact this ⟨n, hn⟩
  rw [← value a ha, h, value b hb]

private theorem Impl.bytesKey_inj : ∀ {xs ys : List Nat}, (∀ x ∈ xs, x < 256) →
    (∀ y ∈ ys, y < 256) →
    Picture.bytesKey xs = Picture.bytesKey ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [Picture.bytesKey, Picture.byteBits] at h
  | _ :: _, [], _, _, h => by simp [Picture.bytesKey, Picture.byteBits] at h
  | x :: xs, y :: ys, hx, hy, h => by
    obtain ⟨h1, h2⟩ := List.append_inj h rfl
    rw [Impl.byteBits_inj (hx x (by simp)) (hy y (by simp)) h1,
      Impl.bytesKey_inj (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha])) h2]

/-- Two names have one key only when they are the same. -/
theorem Impl.keyOf_inj {s t : String} (h : Picture.keyOf s = Picture.keyOf t) : s = t := by
  have small (s : String) : ∀ x ∈ Picture.nameBytes s, x < 256 := fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact b.toNat_lt
  have h := Impl.bytesKey_inj (small s) (small t) h
  have h : s.toByteArray.data.toList = t.toByteArray.data.toList :=
    List.map_inj_right (fun _ _ => UInt8.toNat_inj.1) |>.1 h
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 h))

private theorem Impl.namesFrom_getElem?_of_first :
    ∀ (ms : List Mark) (t : Picture.Trie Impl.Seen) (i : Nat)
    {m : Mark}, ms[i]? = some m → t.find? (Picture.keyOf m.part.key) = none →
      (∀ m' ∈ ms.take i, m'.part.key ≠ m.part.key) →
        (Impl.namesFrom t ms)[i]? = some m.part.key
  | [], _, _, _, h, _, _ => by simp at h
  | m' :: ms, t, 0, m, h, ht, _ => by
    obtain rfl : m' = m := by simpa using h
    simp [Impl.namesFrom, Impl.seen, ht, Impl.Seen.role, Impl.Seen.count, Impl.nameOf,
      Impl.Role.word]
  | m' :: ms, t, i + 1, m, h, ht, hf => by
    simp only [Impl.namesFrom, List.getElem?_cons_succ] at h ⊢
    refine Impl.namesFrom_getElem?_of_first ms _ i h ?_ fun a ha => hf a (by simp [ha])
    rw [Picture.Trie.find?_insert_of_ne _ _ fun e => hf m' (by simp) (Impl.keyOf_inj e)]
    exact ht

/-- The first mark of a part has the key of the part as its name. -/
theorem Diagram.names_getElem?_of_first (d : Diagram) (i : Nat) {m : Mark}
    (h : d.marks[i]? = some m) (hf : ∀ m' ∈ d.marks.take i, m'.part.key ≠ m.part.key) :
    d.names[i]? = some m.part.key :=
  Impl.namesFrom_getElem?_of_first _ _ _ h (Picture.Trie.find?_nil _) hf

/-! ### The resolved picture -/

private theorem Impl.digits_ascii (c : Char) (h : c.isDigit = true) :
    c.toNat ≤ 127 ∧ c.toNat ≠ 46 ∧ c.toNat ≠ 35 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le,
    ge_iff_le] at h
  simp at h
  omega

/-- The characters of a name are ASCII, and none is a separator of names. -/
theorem Impl.nameOf_ascii (p : Part) (r : Impl.Role) (c : Nat) :
    ∀ x ∈ (Impl.nameOf p r c).toList,
      x.toNat ≤ 127 ∧ x.toNat ≠ Picture.sepByte ∧ x.toNat ≠ Picture.posByte := by
  have dash : ('-' : Char).toNat ≤ 127 ∧ ('-' : Char).toNat ≠ 46 ∧
      ('-' : Char).toNat ≠ 35 := by decide
  have number (n : Nat) : ∀ x ∈ Nat.toDigits 10 n,
      x.toNat ≤ 127 ∧ x.toNat ≠ 46 ∧ x.toNat ≠ 35 := fun x hx =>
    Impl.digits_ascii x (Impl.isDigit_of_mem x hx)
  have numbers : ∀ ns : List Nat, ∀ x ∈ Impl.digits ns,
      x.toNat ≤ 127 ∧ x.toNat ≠ 46 ∧ x.toNat ≠ 35 := by
    intro ns
    induction ns with
    | nil => simp [Impl.digits]
    | cons n ns ih =>
      cases ns with
      | nil => exact number n
      | cons m ns =>
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact number n x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact dash
          · exact ih x hx
  have letters : ∀ x ∈ Impl.letters p,
      x.toNat ≤ 127 ∧ x.toNat ≠ 46 ∧ x.toNat ≠ 35 := by
    cases p <;> simp [Impl.letters]
  have word : ∀ x ∈ r.word.toList,
      x.toNat ≤ 127 ∧ x.toNat ≠ 46 ∧ x.toNat ≠ 35 := by
    cases r <;> simp [Impl.Role.word]
  intro x hx
  rw [Impl.nameOf_toList, Impl.suffix] at hx
  simp only [List.mem_append] at hx
  rcases hx with hx | hx | hx | hx
  · exact letters x hx
  · exact numbers _ x hx
  · exact word x hx
  · split at hx
    · cases hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact dash
      · exact number _ x hx

/-- The bytes of a string of ASCII characters are their numbers. -/
theorem Impl.nameBytes_ascii {s : String} (h : ∀ x ∈ s.toList, x.toNat ≤ 127) :
    Picture.nameBytes s = s.toList.map (·.toNat) := by
  have key : ∀ cs : List Char, (∀ x ∈ cs, x.toNat ≤ 127) →
      (cs.flatMap String.utf8EncodeChar).map (·.toNat) = cs.map (·.toNat) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h
      have hc := h c (by simp)
      have : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := ite_eq_left hc
      rw [List.flatMap_cons, List.map_append, ih fun x hx => h x (by simp [hx]), this]
      simp
      omega
  rw [Picture.nameBytes, ← String.utf8Encode_toList, ← key _ h]
  simp [List.utf8Encode]

/-- Each name is one that an author can give to an element. -/
theorem Impl.validSegment_nameOf (p : Part) (r : Impl.Role) (c : Nat) :
    Picture.validSegment (Impl.nameOf p r c) = true := by
  have ascii := Impl.nameOf_ascii p r c
  have seg : ∀ bs : List Nat, (∀ b ∈ bs, b ≠ Picture.sepByte) →
      (Picture.segKey? bs).isSome = true := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro h
      simp [Picture.segKey?, h b (by simp), ih fun x hx => h x (by simp [hx])]
  unfold Picture.validSegment Picture.nameKey?
  rw [Impl.nameBytes_ascii fun x hx => (ascii x hx).1]
  have ne : (Impl.nameOf p r c).toList ≠ [] := by
    rw [Impl.nameOf_toList]
    cases p <;> simp [Impl.letters]
  cases hs : (Impl.nameOf p r c).toList with
  | nil => exact absurd hs ne
  | cons x xs =>
    rw [hs] at ascii
    have hx := ascii x (by simp)
    simp only [List.map_cons, hx.2.2, ite_false]
    refine seg _ fun b hb => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show b ∈ (x :: xs).map (·.toNat) from hb)
    exact (ascii y hy).2.1

/-- Each name of a diagram is one that an author can give to an element: it has no dot. -/
theorem Diagram.validSegment_of_mem_names (d : Diagram) {n : String} (h : n ∈ d.names) :
    Picture.validSegment n = true := by
  obtain ⟨p, r, c, rfl, _⟩ := Impl.of_mem_namesFrom _ _ h
  exact Impl.validSegment_nameOf p r c

namespace Impl

open Picture

/-- A name that is free, at the top of a picture, is added, and is no problem. -/
theorem name_fresh (S : St Rat) (ctx : Ctx Rat) (hc : ctx.scopes = []) {n : String} (id : String)
    (e : PEntry Rat) (hn : validSegment n = true) (hf : S.names.find? (keyOf n) = none) :
    S.name ctx n id e = { S with names := S.names.insert (keyOf n) e } := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hn
  obtain rfl := nameKey?_eq hk
  simp [St.name, hk, hc, Key.join, hf]

private theorem report_nil (S : St Rat) : S.report [] = S := rfl

/-- A path of points, at the top of a picture, has no problem and is at its points. -/
theorem path_points (tbl : Trie (PEntry Rat)) (ctx : Ctx Rat) (hw : ctx.why = none)
    (ha : ctx.aff = none) (hm : ctx.moved = .fixed) (id : String) {ss : List (Seg (Coord Rat))}
    {pts : List QPoint} (hp : ss.flatMap Seg.coords = pts.map .pt)
    (hs : ∀ s ∈ ss, resolveSeg tbl ctx s = s.map (Coord.eval tbl ctx)) (r : FillRule) :
    pathProblems tbl ctx id (.segs ss r) = [] ∧
      (resolvePath tbl ctx (.segs ss r)).coords.map worldPoint? = pts.map some := by
  have none (c : Coord Rat) (hc : c ∈ ss.flatMap Seg.coords) :
      Coord.problems tbl ctx id c = [] := by
    rw [hp] at hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hc
    rfl
  constructor
  · refine List.flatMap_eq_nil_iff.2 fun s h => List.append_eq_nil_iff.2 ⟨?_, ?_⟩
    · exact List.flatMap_eq_nil_iff.2 fun c hc => none c (List.mem_flatMap.2 ⟨s, h, hc⟩)
    · simp [Ctx.movedProblems, hm, Moved.isFixed]
  · have : ss.map (resolveSeg tbl ctx) = ss.map (Seg.map (Coord.eval tbl ctx)) :=
      List.map_congr_left hs
    have : (resolvePath tbl ctx (.segs ss r)).coords =
        (ss.flatMap Seg.coords).map (Coord.eval tbl ctx) := by
      rw [resolvePath, this]
      exact Path.coords_map (Coord.eval tbl ctx) (.segs ss r)
    rw [this, hp, List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp [Coord.eval_pt tbl ctx hw, worldPoint?, Ctx.point, ha]

/-- A mark is filled with a flat color or not at all. -/
theorem look_fill (k : Ink) (p : Part) (s : Shape) :
    (k.look p s).fill = none ∨ ∃ i solid, (k.look p s).fill = some (.flat i solid) := by
  have inside : k.inside? = none ∨ ∃ i solid o, k.inside? = some (.flat i solid, o) := by
    unfold Ink.inside?
    split <;> simp
  have veil : k.veil? = none ∨ ∃ i solid o, k.veil? = some (.flat i solid, o) := by
    unfold Ink.veil?
    split
    · simp
    · exact inside
  unfold Ink.look
  split
  · exact .inl rfl
  · rcases inside with h | ⟨i, solid, o, h⟩
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr ⟨i, solid, rfl⟩
  · rcases veil with h | ⟨i, solid, o, h⟩
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr ⟨i, solid, rfl⟩
  · split <;> exact .inl rfl
  · split <;> exact .inl rfl
  · exact .inl rfl

/-- The style of a mark has nothing that a picture has to define. -/
theorem styleProblems_look (ctx : Ctx Rat) (hc : ctx.style = {}) (hs : ctx.styles = [])
    (id : String) (m : Mark) (d : StyleDelta) (every : List String)
    (h1 : d.fill = (m.ink.look m.part m.shape).fill) (h2 : d.decoration = none)
    (h3 : ∀ n, d.shape ≠ some (.named n)) :
    ctx.styleProblems id (ctx.styleOf d every) = [] := by
  have e : ctx.styleOf d every = { d with use := every ++ d.use } := by
    simp [Ctx.styleOf, hc, hs, StyleDelta.expand]
  have f : ∀ n i, d.fill ≠ some (.pattern (.tile n) i) := by
    intro n i
    rw [h1]
    rcases look_fill m.ink m.part m.shape with h | ⟨_, _, h⟩ <;> simp [h]
  rw [e]
  unfold Ctx.styleProblems
  simp only [h2, Option.map_none, List.append_nil]

/-- The leaf of a mark, at the top of a picture without named styles, adds one mark at the points of
its shape, its name, and no problem. -/
theorem addLeaf_toLeaf (ctx : Ctx Rat) (hw : ctx.why = none) (ha : ctx.aff = none)
    (hm : ctx.moved = .fixed) (ho : ctx.ownScope = none) (hc : ctx.conformal = true)
    (hi : ctx.mirror = false) (hs : ctx.scopes = []) (hy : ctx.style = {}) (hz : ctx.styles = [])
    (id n : String) (m : Mark) (S : St Rat) (hn : validSegment n = true)
    (hf : S.names.find? (keyOf n) = none) :
    ∃ (k : PMark Rat) (e : PEntry Rat),
      let S' := S.addLeaf ctx id (m.shape.toLeaf n (m.ink.look m.part m.shape))
      S'.marks = k :: S.marks ∧ S'.problems = S.problems ∧
        S'.names = S.names.insert (keyOf n) e ∧
        k.shape.locs.map worldPoint? = m.shape.points.map some := by
  have path (p : Picture.Path (Coord Rat)) (ss : List (Seg (Coord Rat))) (st : StyleDelta)
      (h0 : p = .segs ss)
      (h1 : st.fill = (m.ink.look m.part m.shape).fill) (h2 : st.decoration = none)
      (h3 : ∀ n, st.shape ≠ some (.named n))
      (hp : ss.flatMap Seg.coords = m.shape.points.map .pt)
      (hg : ∀ s ∈ ss, resolveSeg S.names ctx s = s.map (Coord.eval S.names ctx)) :
      ∃ (k : PMark Rat) (e : PEntry Rat),
        let S' := S.addLeaf ctx id (.path n p st [])
        S'.marks = k :: S.marks ∧ S'.problems = S.problems ∧
          S'.names = S.names.insert (keyOf n) e ∧
          k.shape.locs.map worldPoint? = m.shape.points.map some := by
    subst h0
    obtain ⟨p1, p2⟩ := path_points S.names ctx hw ha hm id hp hg .nonzero
    simp only [St.addLeaf, p1, styleProblems_look ctx hy hz id m st _ h1 h2 h3,
      Ctx.scopeNameProblems, ho, List.append_nil, report_nil]
    rw [name_fresh (hc := hs) (hn := hn)]
    · exact ⟨_, _, rfl, rfl, rfl, p2⟩
    · exact hf
  have node (p : QPoint) (t : String) (a : Anchor) (st : StyleDelta)
      (h1 : st.fill = (m.ink.look m.part m.shape).fill) (h2 : st.decoration = none)
      (h3 : st.shape = none ∨ st.shape = some .dot ∧ a = .center)
      (h4 : ∃ side : Side, a = side.anchor) (hp : m.shape.points = [p]) :
      ∃ (k : PMark Rat) (e : PEntry Rat),
        let S' := S.addLeaf ctx id (.node n (.pt p) t a st [] [])
        S'.marks = k :: S.marks ∧ S'.problems = S.problems ∧
          S'.names = S.names.insert (keyOf n) e ∧
          k.shape.locs.map worldPoint? = m.shape.points.map some := by
    have h5 : ∀ n, st.shape ≠ some (.named n) := by rcases h3 with h | h <;> simp [h]
    have off (j : Nat) : ∃ o, anchorOffset? ctx.shapes j ((ctx.styleOf st ["every node"]).shape.getD
        .plain) a = some o := by
      have e : (ctx.styleOf st ["every node"]).shape = st.shape := by
        simp [Ctx.styleOf, hy, hz, StyleDelta.expand]
      rw [e]
      rcases h3 with h | ⟨h, rfl⟩
      · obtain ⟨side, rfl⟩ := h4
        rw [h]
        unfold Side.anchor
        split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨o, off⟩ := off S.nboxes
    have run : (Coord.pt p).run S.names ctx id = ⟨.exact ⟨p, ctx.page⟩, .pt p, []⟩ := by
      simp [Coord.run, Ctx.point, ha]
    have eval : (Coord.pt p).eval S.names ctx = .exact ⟨p, ctx.page⟩ := by
      simp [Coord.eval_pt S.names ctx hw, Ctx.point, ha]
    simp only [St.addLeaf, run, eval, off, styleProblems_look ctx hy hz id m st _ h1 h2 h5,
      Ctx.scopeNameProblems, ho, Ctx.movedProblems, hm, Moved.isFixed, ite_true, List.append_nil,
      report_nil]
    rw [name_fresh (hc := hs) (hn := hn)]
    · exact ⟨_, _, rfl, rfl, rfl, by rw [hp]; rfl⟩
    · exact hf
  have ev (s : Seg (Coord Rat)) (h : (∃ c, s = .move c) ∨ (∃ c, s = .line c)) :
      resolveSeg S.names ctx s = s.map (Coord.eval S.names ctx) := by
    rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp [resolveSeg]
  have line : ∀ (ps : List QPoint), ∃ ss, Path.polyline (ps.map Coord.pt) = .segs ss ∧
      ss.flatMap Seg.coords = ps.map .pt ∧
      ∀ s ∈ ss, resolveSeg S.names ctx s = s.map (Coord.eval S.names ctx) := by
    intro ps
    cases ps with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons p ps =>
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [Seg.coords, List.flatMap_map]
        induction ps <;> simp_all
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ev _ (.inl ⟨_, rfl⟩)
        · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hs
          exact ev _ (.inr ⟨_, rfl⟩)
  have d1 : (m.ink.look m.part m.shape).decoration = none := by
    unfold Ink.look; split <;> first | rfl | (split <;> rfl)
  have d2 := (plain_look m.ink m.part m.shape).shape
  rcases m with ⟨part, s, k⟩
  dsimp only at path node d1 d2 ⊢
  cases s with
  | dot p => exact node p "" .center _ rfl d1 (.inr ⟨rfl, rfl⟩) ⟨.center, rfl⟩ rfl
  | text t p side => exact node p t side.anchor _ rfl d1 (.inl d2) ⟨side, rfl⟩ rfl
  | segment p q =>
    obtain ⟨ss, h1, h2, h3⟩ := line [p, q]
    exact path _ ss _ h1 rfl d1 (by simp [d2]) h2 h3
  | arrow p q =>
    obtain ⟨ss, h1, h2, h3⟩ := line [p, q]
    exact path _ ss _ h1 rfl d1 (by simp [d2]) h2 h3
  | polyline ps =>
    obtain ⟨ss, h1, h2, h3⟩ := line ps
    exact path _ ss _ h1 rfl d1 (by simp [d2]) h2 h3
  | curvedArrow ps =>
    obtain ⟨ss, h1, h2, h3⟩ := line ps
    exact path _ ss _ h1 rfl d1 (by simp [d2]) h2 h3
  | rect lo hi =>
    obtain ⟨ss, h1, h2, h3⟩ := line [lo, (hi.1, lo.2), hi, (lo.1, hi.2), lo]
    exact path _ ss _ h1 rfl d1 (by simp [d2]) h2 h3
  | circle c r =>
    exact path _ [.circle (.pt c) (.pt (c.1 + r, c.2))] _ rfl rfl d1 (by simp [d2]) rfl (by
      intro s hs
      obtain rfl := List.mem_singleton.1 hs
      simp [resolveSeg, hw, hc, hi, Seg.map])
  | path ps st =>
    obtain ⟨ss, h1, h2, h3⟩ := line ps
    exact path _ ss _ h1 (by cases st <;> rfl)
      (by cases st <;> exact d1) (by cases st <;> simp [Stroke.look, d2]) h2 h3

/-- The marks of a diagram, resolved one after the other at the top of a picture without named
styles, add a mark each, at the points of its shape, and no problem. -/
theorem resolve_elems (pic : Picture Rat) (hz : pic.styles = []) :
    ∀ (ms : List Mark) (ns : List String) (i : Nat) (S : St Rat), ns.length = ms.length →
      ns.Nodup → (∀ n ∈ ns, validSegment n = true ∧ S.names.find? (keyOf n) = none) →
      let S' := Elem.resolveListInto pic.rootCtx i (ms.zipWith Mark.elem ns) S
      S'.problems = S.problems ∧
        S'.marks.reverse.map (fun k => k.shape.locs.map worldPoint?) =
          S.marks.reverse.map (fun k => k.shape.locs.map worldPoint?) ++
            ms.map fun m => m.shape.points.map some
  | [], ns, i, S, _, _, _ => by simp [Elem.resolveListInto]
  | m :: ms, [], _, _, h, _, _ => by cases h
  | m :: ms, n :: ns, i, S, hl, hd, hn => by
    obtain ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    obtain ⟨v, f⟩ := hn n (by simp)
    let S1 := S.cacheMeets pic.rootCtx
      (m.shape.toLeaf n (m.ink.look m.part m.shape)).meetCoords
    obtain ⟨k, e, h1, h2, h3, h4⟩ := addLeaf_toLeaf (pic.rootCtx.withMeets S1.meets) rfl rfl rfl rfl
      rfl rfl rfl rfl hz (pic.rootCtx.place.idOf
        (m.shape.toLeaf n (m.ink.look m.part m.shape)).name i) n m S1 v f
    have ih := resolve_elems pic hz ms ns (i + 1)
      (Elem.resolveInto pic.rootCtx i (m.elem n) S) (by simpa using hl) hd2 fun n' hn' => by
        refine ⟨(hn n' (by simp [hn'])).1, ?_⟩
        simp only [Mark.elem, Elem.resolveInto]
        have ne : keyOf n ≠ keyOf n' := fun h => hd1 (by rw [keyOf_inj h]; exact hn')
        rw [h3, Trie.find?_insert_of_ne _ _ ne]
        exact (hn n' (by simp [hn'])).2
    simp only [List.zipWith_cons_cons, Elem.resolveListInto]
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
    · simp only [Mark.elem, Elem.resolveInto]
      exact h2
    · simp only [Mark.elem, Elem.resolveInto]
      rw [h1]
      simp [S1, h4, St.cacheMeets]

end Impl

namespace Diagram

/-- The marks of the picture of the elements of a diagram, resolved, are at the points of the marks
of the diagram, exactly, in order. A text beside a point has the point, and its box is at an offset
on the page. -/
theorem plan_locs (d : Diagram) :
    ({ elems := d.elems } : Picture Rat).plan.marks.map (·.shape.locs.map worldPoint?) =
      d.marks.map (·.shape.points.map some) := by
  have h := (Impl.resolve_elems { elems := d.elems } rfl d.marks d.names 0 {} d.length_names
    d.names_nodup fun n h => ⟨d.validSegment_of_mem_names h, Picture.Trie.find?_nil _⟩).2
  exact h

/-- The elements of a diagram, as a picture, have no problem: each name is a name and is of one
element, and each coordinate is a point. -/
theorem elems_problems (d : Diagram) : ({ elems := d.elems } : Picture Rat).problems = [] := by
  have h := (Impl.resolve_elems { elems := d.elems } rfl d.marks d.names 0 {} d.length_names
    d.names_nodup fun n h => ⟨d.validSegment_of_mem_names h, Picture.Trie.find?_nil _⟩).1
  have h : (Picture.Elem.resolveListInto (Picture.rootCtx { elems := d.elems }) 0 d.elems
    {}).problems = [] := h
  simp [Picture.problems, Picture.plan, Picture.planCore, h, Picture.picsPlan,
    Picture.baselineProblems, StyleDelta.cyclic]

end Diagram

end PILean.Diagram
