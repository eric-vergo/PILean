/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Quiver
import PILean.Panel.CommRoute
import PILean.Panel.CommText

/-!
# Commutative diagrams as panels

`panel "cd" D` makes a panel of a `Diagram.CommDiagram` or of a `Diagram.FinQuiver`, with the nodes
and the edges of the picture core. An arrow ends at the measured box of its object, and other
elements can stand beside the diagram and refer to its parts:

```
def square : Diagram.CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 1), (1, 1), (0, 0), (1, 0)]
  arrows := [{ src := 0, tgt := 1, label := "f" }, { src := 0, tgt := 2, label := "g" },
    { src := 1, tgt := 3, label := "h" }, { src := 2, tgt := 3, label := "k", swap := true }]
  paths := [(0, [0, 2], [1, 3])]

def fig : Picture Rat :=
  panel "cd" (square.panelWith { styles := [(2, { dash := .dashed })], corners := [(0, 3)] })
    |>.picture (width := 120)
```

The objects, the ends and the labels of the arrows, the 2-cells and the commutation claims are those
of the `CommDiagram`. `CDOptions` says how they are drawn, and it cannot change which object an
arrow joins: so a statement about the maps of the diagram (`FinMaps.Commutes`, or the realization in
a category of the package `pilean-mathlib`) is about the diagram that is drawn.

## The styles of an arrow

A `CDStyle` puts together marks that are chosen apart: what stands at each end (`CDEnd`), one, two
or three shafts (`CDShaft`), a dash pattern, a wave, a path (`CDPath`), a shift, and more labels.
`{ source := .tail, target := .twoHeads, dash := .dashed }` is a dashed `↣` with two heads. An arrow
without a style of its own has the style of its data (`CDStyle.ofArrow`), and a style that says
nothing of the path or of the ink keeps those of the data.

Two and three shafts are lines of their own beside each other, and not one wide line with a line of
the color of the page in it, which could hide what is under it.

An arrow with `over := true` goes over the arrows before it that it crosses, and over the later ones
that are not marked so: each of these has a gap there. A label on its arrow (`CDSide.on`) stands in
a gap too. A gap is a true cut: the arrow is drawn in pieces, and nothing is painted over. So near
to an object that no end of the arrow would be left, two arrows cross without a gap;
`CommDiagram.crossings` lists every crossing and says which have one.

## Names

| Element | Name |
|---|---|
| object `i` | `v0`, `v1`, … |
| arrow `k` | `a0`, …; the pieces after a first gap are `a0-1`, `a0-2`, … |
| a tip that is an element of its own | `a0-tip` at the target, `a0-tail` at the source; a second one adds `-1` |
| a label in a gap, or of an arrow that is not drawn | `a0-label`, `a0-label-1`, … |
| 2-cell `k` | `cell0`, …, with the same endings |
| corner mark `k` | `corner0`, … |

## What is exact

Each object is at `unit` times its position. A straight arrow is cut at the boxes of its objects by
the core, and its gaps and labels are at exact points of the segment between the two centers. A bent
arrow that is cut is drawn through exact points of the curve between the centers. An arrow by the
directions of turns is exact at the quarter turns only (`Scalar.unit?`), and `Picture.inexact` lists
it otherwise; when it is cut, its control points are rational numbers that are rounded.

Shifts, gaps, the distance between two shafts and the size of a loop are lengths on the page. They
do not grow with the picture, and they do not turn with a scope: turn a diagram that has only single
straight arrows, and move or scale any.

## Main definitions

* `CDEnd`, `CDShaft`, `CDSide`, `CDLabel`, `CDPath`, `CDStyle`, `CDStyle.ofArrow`
* `CDCell`, `CDOptions`, `CommDiagram.panelWith`, `CommDiagram.panel`
* `CommDiagram.onArrow`: a point of an arrow, for an element beside the diagram.
* `FinMaps.CDStylesHold`: the marks of the styles are true of the maps.

The statements about the panel are in `PILean.Panel.CommProofs`; rows and columns that size
themselves are in `PILean.Panel.CommGrid`.
-/

namespace PILean.Diagram

open Picture (Elem Coord Seg Tip Tips TipHalf StyleDelta)

/-! ### Styles -/

/-- What stands at an end of an arrow. -/
inductive CDEnd where
  /-- Nothing. -/
  | none
  /-- A tip that points out of the arrow: `→` at the target, `←` at the source. -/
  | head
  /-- Two such tips: `↠` at the target. -/
  | twoHeads
  /-- A tip that points into the arrow: the tail of `↣` at the source. -/
  | tail
  /-- A hook, on the left of the direction from the source to the target, or on its right. -/
  | hook (right : Bool := false)
  /-- A bar across the arrow: `↦` at the source. -/
  | bar
  /-- The half of a tip on the left of the direction from the source to the target, or on its
  right: `⇀` and `⇁` at the target. -/
  | harpoon (right : Bool := false)
  deriving DecidableEq, Repr, Inhabited

/-- The number of the shafts of an arrow. -/
inductive CDShaft where
  /-- One line. -/
  | single
  /-- Two lines: `⇒`, and `=` without a tip. -/
  | double
  /-- Three lines: `⇛`. -/
  | triple
  deriving DecidableEq, Repr, Inhabited

/-- Where a label of an arrow stands. -/
inductive CDSide where
  /-- On the left of the direction from the source to the target; outside a loop. -/
  | left
  /-- On the right. -/
  | right
  /-- On the arrow, in a gap (`description` in tikz-cd). A loop has no gap. -/
  | on
  /-- On the arrow, without a gap (`marking` in tikz-cd). -/
  | over
  deriving DecidableEq, Repr, Inhabited

/-- The other side of an arrow. -/
def CDSide.flip : CDSide → CDSide
  | .left => .right | .right => .left | s => s

/-- A label of an arrow. -/
structure CDLabel where
  /-- The text, as mathematics; a text with a dollar sign is set as it is. -/
  text : String
  /-- Where it stands. -/
  side : CDSide := .left
  /-- How far along the arrow it stands, from 0 at the source to 1 at the target: `1 / 4` is
  `near start` in tikz-cd, `7 / 8` is `very near end`. -/
  pos : Rat := 1 / 2
  /-- True if the text turns with the arrow. A text in a gap does not turn. -/
  sloped : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The path of an arrow. Points are in the unit of the positions of the diagram. -/
inductive CDPath where
  /-- The path of the data: straight, bent, or a loop. A 2-cell is straight. -/
  | auto
  /-- A straight line. -/
  | straight
  /-- Bent to the left by the fraction `by_` of its length; to the right for a negative one. -/
  | bend (by_ : Rat)
  /-- A curve that leaves in the direction of the turn `out` and arrives from the direction of the
  turn `in_`, with control points at `loose` times the usual distance. -/
  | outIn (out in_ : Rat) (loose : Rat := 1)
  /-- The cubic curve with the control points `c1` and `c2`. -/
  | curve (c1 c2 : QPoint)
  /-- Straight lines through the points `ps`, with corners of the radius `rounded` points. -/
  | through (ps : List QPoint) (rounded : Rat := 6)
  /-- A loop on the side `side` of the source, `size` times 28 points high. -/
  | loop (side : Picture.Side := .above) (size : Rat := 1)
  deriving DecidableEq, Repr, Inhabited

/-- How an arrow is drawn: marks that are chosen apart. -/
structure CDStyle where
  /-- What stands at the source. -/
  source : CDEnd := .none
  /-- What stands at the target. -/
  target : CDEnd := .head
  /-- The number of shafts. -/
  shaft : CDShaft := .single
  /-- The dash pattern. -/
  dash : Picture.Dash := .solid
  /-- True for a wavy shaft. -/
  squiggly : Bool := false
  /-- True for an arrow that is not drawn: only its labels are. -/
  phantom : Bool := false
  /-- The path. A loop is for an arrow from an object to itself, and such an arrow is always a loop:
  where the style does not fit the ends, the path is that of the data. -/
  path : CDPath := .auto
  /-- The distance in points by which the arrow is moved to its left; to its right for a negative
  one. `none` puts straight arrows between the same two objects side by side. -/
  shift : Option Rat := none
  /-- The lengths in points cut from the source and from the target. -/
  shorten : Rat × Rat := (0, 0)
  /-- The anchor of the source at which the arrow starts; `none` is the border toward the target. -/
  sourceAnchor : Option Picture.Anchor := none
  /-- The anchor of the target at which the arrow ends. -/
  targetAnchor : Option Picture.Anchor := none
  /-- True if the arrow goes over the arrows that it crosses (`crossing over` in tikz-cd). -/
  over : Bool := false
  /-- The ink of the lines; `none` is that of the data. -/
  ink : Option Picture.Ink := none
  /-- The place of the label that the data gives the arrow; `none` is the left, or the right when
  the data says `swap`. The text of this place is not used. -/
  label : Option CDLabel := none
  /-- More labels. -/
  labels : List CDLabel := []
  deriving DecidableEq, Repr, Inhabited

namespace CDStyle

/-- `↣`. -/
def mono : CDStyle := { source := .tail }

/-- `↠`. -/
def epi : CDStyle := { target := .twoHeads }

/-- `↪`, with the hook on the left, or on the right. -/
def inclusion (right : Bool := false) : CDStyle := { source := .hook right }

/-- `↦`. -/
def mapsTo : CDStyle := { source := .bar }

/-- `=`. -/
def equality : CDStyle := { shaft := .double, target := .none }

/-- `⇒`. -/
def implies : CDStyle := { shaft := .double }

/-- A line without a tip. -/
def line : CDStyle := { target := .none }

/-- An arrow that is not drawn: only its labels are. -/
def invisible : CDStyle := { phantom := true }

/-- The ink of an old diagram as an ink of the picture core. The picture core has six colors of
series, and a number above takes them again from the first. -/
def inkOf : Ink → Option Picture.Ink
  | .ink => none
  | .faint => some .faint
  | .accent k | .tint k | .solid k => some (.accent k)
  | .series k _ => some (.series k)

/-- The style that the data of an arrow gives: the marks of its `ArrowStyle`, its bend and its ink.
A loop is above its object, or below for a negative bend, and grows with the bend. -/
def ofArrow (a : CDArrow) : CDStyle :=
  let base : CDStyle := match a.style with
    | .plain => {}
    | .iso => { labels := [{ text := "\\cong", side := if a.swap then .left else .right }] }
    | .dashed => { dash := .dashed }
    | .mono => mono
    | .epi => epi
    | .inclusion => inclusion
    | .mapsTo => mapsTo
    | .equality => equality
    | .line => line
  { base with
    ink := inkOf a.ink
    path :=
      if a.src = a.tgt then
        .loop (if a.bend < 0 then .below else .above) ((2 + qabs a.bend) / 2)
      else if a.bend = 0 then .straight
      else .bend ((a.bend : Rat) / 8) }

/-- True for the path of a loop. -/
def _root_.PILean.Diagram.CDPath.isLoop : CDPath → Bool
  | .loop .. => true
  | _ => false

/-- The style `st` for the arrow `a`, with the path and the ink of the data where the style leaves
them out, or where its path does not fit the ends of the arrow. -/
def fit (st : CDStyle) (a : CDArrow) : CDStyle :=
  { st with
    path := if st.path = .auto ∨ st.path.isLoop ≠ (a.src == a.tgt) then (ofArrow a).path
      else st.path
    ink := st.ink.or (ofArrow a).ink }

end CDStyle

/-- How a 2-cell is drawn. -/
structure CDCell where
  /-- The style of its arrow. -/
  style : CDStyle := .implies
  /-- How far along the first arrow it starts, from 0 to 1. -/
  source : Rat := 1 / 2
  /-- How far along the second arrow it ends. -/
  target : Rat := 1 / 2
  /-- The part of the way from the one place to the other that is drawn. -/
  span : Rat × Rat := (1 / 4, 3 / 4)
  deriving DecidableEq, Repr, Inhabited

/-- How a commutative diagram is drawn as a panel. -/
structure CDOptions where
  /-- The units of the picture to one unit of the positions. -/
  unit : Rat := 3 / 2
  /-- The styles of arrows, by the numbers of the arrows. Another arrow has the style of its data
  (`CDStyle.ofArrow`). -/
  styles : List (Nat × CDStyle) := []
  /-- The styles of 2-cells, by their numbers. -/
  cells : List (Nat × CDCell) := []
  /-- The corner marks of pullbacks and pushouts: the object that has the mark, and the object
  that it is open toward. -/
  corners : List (Nat × Nat) := []
  /-- The room in points on each side of an arrow that goes over another. -/
  clearance : Rat := 3
  /-- The points to one unit of the picture, as far as they are known: how much room there is on an
  arrow for a gap is computed with them. No position depends on them. -/
  scale : Rat := 28
  /-- The distance in points between straight arrows that join the same two objects. -/
  parallel : Rat := 6
  /-- The size in points of the labels of the arrows. -/
  labelSize : Rat := 8
  deriving DecidableEq, Repr, Inhabited

/-! ### Names and texts -/

/-- The name of object `i` in a panel. -/
def cdObject (i : Nat) : String := s!"v{i}"

/-- The name of arrow `k` in a panel. -/
def cdArrow (k : Nat) : String := s!"a{k}"

/-- The name of 2-cell `k` in a panel. -/
def cdCell (k : Nat) : String := s!"cell{k}"

/-- The name `base`, with the number `j` after it when it is not zero. -/
def Impl.numbered (base : String) (j : Nat) : String := if j = 0 then base else s!"{base}-{j}"

/-- A label of a diagram as LaTeX: mathematics, unless it has a dollar sign. -/
def cdText (s : String) : String :=
  if s.isEmpty || s.toList.contains '$' then s else "$" ++ s ++ "$"

/-! ### The drawing of one arrow -/

/-- The distance in points from the middle of an arrow to its outer shafts. -/
def CDShaft.half : CDShaft → Rat
  | .single => 0 | .double => 7 / 5 | .triple => 12 / 5

/-- The distances of the shafts from the middle, to the left. The first shaft has the labels. -/
def CDShaft.rails : CDShaft → List Rat
  | .single => [0] | .double => [7 / 5, -7 / 5] | .triple => [0, 12 / 5, -12 / 5]

/-- The half of a tip that is drawn. The tips at the source are set on the path turned around. -/
def Impl.tipHalf (right atSource : Bool) : TipHalf := if right == atSource then .left else .right

/-- The tips of an end, from the end inward: of the usual size, or as wide as the shafts need. -/
def CDEnd.tips (e : CDEnd) (shaft : CDShaft) (atSource : Bool) : List Tip :=
  let tip : Tip := match shaft with
    | .single => {}
    | .double => { kind := .implies, fit := .quick }
    | .triple => { kind := .implies, width := some (28 / 5), fit := .quick }
  let across : Option Rat := match shaft with
    | .single => Option.none | .double => some 7 | .triple => some 9
  match e with
  | .none => []
  | .head | .tail => [tip]
  | .twoHeads => [tip, tip]
  | .hook right => [{ kind := .hooks, half := Impl.tipHalf right atSource, fit := .quick }]
  | .bar => [{ kind := .bar, width := across, fit := .quick }]
  | .harpoon right => [{ tip with half := Impl.tipHalf right atSource }]

/-- How far from the end two or three shafts stop, so that they meet the barbs of the tip. -/
def CDEnd.back (e : CDEnd) (shaft : CDShaft) : Rat :=
  match shaft, e with
  | .single, _ | _, .none | _, .tail | _, .bar => 0
  | _, .hook _ => 2
  | .double, _ => 9 / 4
  | .triple, _ => 13 / 5

/-- The length in points of the tip that a tail draws. -/
def CDShaft.tailLength : CDShaft → Rat
  | .single => 12 / 5 | .double => 4 | .triple => 9 / 2

/-- A place inside an arrow where something happens. -/
inductive Impl.Stop where
  /-- A gap, from `back` points before the place to `ahead` points after it. -/
  | gap (u back ahead : Rat)
  /-- A gap for the node with the name `node`. -/
  | text (u : Rat) (node : String)
  /-- A place that the drawn curve goes through exactly. -/
  | joint (u : Rat)
  deriving DecidableEq, Repr

/-- The parameter of a stop. -/
def Impl.Stop.param : Stop → Rat
  | .gap u .. | .text u _ | .joint u => u

/-- The list `ss` with the stop `s` put in its order. -/
def Impl.Stop.insert (s : Stop) : List Stop → List Stop
  | [] => [s]
  | t :: ss => if s.param ≤ t.param then s :: t :: ss else t :: insert s ss

/-- The stops in the order of their parameters. -/
def Impl.Stop.sort (ss : List Stop) : List Stop := ss.foldr insert []

/-- A piece of an arrow between two gaps: where it starts and ends (`none` is the end of the arrow),
and the parameters that it goes through exactly. -/
structure Impl.Piece where
  /-- The gap before the piece. -/
  first : Option Stop
  /-- The parameters of the joints. -/
  joints : List Rat
  /-- The gap after the piece. -/
  last : Option Stop

/-- The pieces of an arrow with the stops `ss` in order, after the gap `first` and the joints `js`
(the last one first). -/
def Impl.pieces (first : Option Stop) (js : List Rat) : List Stop → List Piece
  | [] => [⟨first, js.reverse, none⟩]
  | .joint u :: ss => pieces first (u :: js) ss
  | s :: ss => ⟨first, js.reverse, some s⟩ :: pieces (some s) [] ss

/-- The coordinate `c` moved by `d` points on the page. -/
def Impl.nudged (c : Coord Rat) (d : QPoint) : Coord Rat := if d = (0, 0) then c else .nudge c d

/-- An arrow or a 2-cell, ready to be drawn. -/
structure Impl.Wire where
  /-- The name. -/
  name : String
  /-- The route between the centers of the objects; empty for a loop. -/
  route : Route
  /-- The names of the objects at the source and at the target; `none` for a point. -/
  source : Option String
  /-- See `source`. -/
  target : Option String
  /-- The style. -/
  style : CDStyle
  /-- The labels. -/
  labels : List CDLabel
  /-- The move to the left, in points. -/
  shift : Rat
  /-- The distances in points from the centers of the two objects to their borders, estimated. -/
  room : Rat × Rat := (0, 0)

/-- The distance from the center of a box of the size `size` to its border in the direction `d`. -/
def Impl.reach (size : Rat × Rat) (d : QPoint) : Rat :=
  exitParam (size.1 / 2, size.2 / 2) (Route.unit d)

namespace Impl.Wire

/-- True for a straight arrow between two objects. -/
def direct (w : Wire) : Bool :=
  w.style.path = .straight && w.source.isSome && w.target.isSome

/-- The point at the parameter `u` of the route. On a straight arrow it is given by the objects, so
that it follows them. -/
def place (w : Wire) (u : Rat) : Coord Rat :=
  match w.direct, w.source, w.target with
  | true, some s, some t => .between (.anchor s) (.anchor t) u
  | _, _, _ => .pt (w.route.at_ u)

/-- The coordinate of an end of the arrow at the object `o`, or at the point `p`: the anchor `a` of
the object, or its border toward `c`. -/
def endAt (o : Option String) (a : Option Picture.Anchor) (p : QPoint) (c : Coord Rat) :
    Coord Rat :=
  match o, a with
  | none, _ => .pt p
  | some n, some a => .anchor n a
  | some n, none => .border n c

/-- The segment to `c` with the control points `mid`. -/
def segTo (mid : List (Coord Rat)) (c : Coord Rat) : Seg (Coord Rat) :=
  match mid with
  | [] => .line c
  | [a] => .quad a c
  | a :: b :: _ => .cubic a b c

/-- The curves of a route with the page offsets `off` of the points after the first, each as its
control points and its end. -/
def chunks : Route → List QPoint → List (List (Coord Rat) × Coord Rat)
  | [], _ => []
  | cs :: r, off =>
    let ps := cs.drop 1
    let at_ := (ps.zip off).map fun (p, d) => nudged (.pt p) d
    (at_.dropLast, at_.getLastD (.pt (0, 0))) :: chunks r (off.drop ps.length)

/-- The part of the route that the piece `pc` draws, through its joints. -/
def partOf (w : Wire) (pc : Piece) : Route :=
  let lo := (pc.first.map Stop.param).getD 0
  let hi := (pc.last.map Stop.param).getD w.route.length
  let us := lo :: pc.joints ++ [hi]
  (us.zip us.tail).flatMap fun (u, v) => w.route.part u v

/-- An end of a piece. `inward` is the direction of the piece from there, `off` the move of the
whole arrow there, `rail` the move of the shaft in it, `cut` a length cut from the end of the arrow,
and `toward` the next point of the piece. -/
def pieceEnd (w : Wire) (s : Option Stop) (o : Option String) (a : Option Picture.Anchor)
    (p inward off rail : QPoint) (cut : Rat) (toward : Coord Rat) (first : Bool) : Coord Rat :=
  match s with
  | some (.text _ n) => nudged (.border n (nudged toward off)) rail
  | some (.gap u back ahead) =>
    nudged (w.place u) (qadd (qadd off rail) (qscale (if first then ahead else back) inward))
  | some (.joint u) => nudged (w.place u) (qadd off rail)
  | none => nudged (endAt o a p toward) (qadd (qadd off rail) (qscale cut inward))

/-- The ends of the piece `pc` in the shaft `rail` points to the left of the middle, with the
lengths `cut` cut from the ends of the arrow, and the direction of the piece at each end, inward. -/
def ends (w : Wire) (pc : Piece) (rail : Rat) (cut : Rat × Rat) :
    (Coord Rat × QPoint) × (Coord Rat × QPoint) :=
  let ps := (w.partOf pc).points
  let off := Route.offsets w.shift ps
  let all := Route.offsets (w.shift + rail) ps
  let own := (all.zip off).map fun (a, b) => qsub a b
  let d := Route.unit (Route.firstLeg ps)
  let e := Route.unit (Route.firstLeg ps.reverse)
  let chord := match w.style.path with
    | .auto | .straight | .bend _ => true
    | _ => false
  let whole := pc.first.isNone && pc.last.isNone && pc.joints.isEmpty
  -- the way to the other object, on a straight arrow and on a bent arrow that is not cut
  let aim (o : Option String) (p : QPoint) : Coord Rat := match o with
    | some n => if w.direct || (chord && whole) then .anchor n else .pt p
    | none => .pt p
  let angle (t : Rat) (a : Option Picture.Anchor) : Option Picture.Anchor :=
    if whole then a.or (some (.angle t)) else a
  let (sa, ta) := match w.style.path with
    | .outIn o i _ => (angle o w.style.sourceAnchor, angle i w.style.targetAnchor)
    | _ => (w.style.sourceAnchor, w.style.targetAnchor)
  ((w.pieceEnd pc.first w.source sa (ps.headD (0, 0)) d (off.headD (0, 0)) (own.headD (0, 0))
      cut.1 (aim w.target (ps.getD 1 (0, 0))) true, d),
    (w.pieceEnd pc.last w.target ta (ps.getLastD (0, 0)) e (off.getLastD (0, 0))
      (own.getLastD (0, 0)) cut.2 (aim w.source (ps.getD (ps.length - 2) (0, 0))) false, e))

/-- The segments after the start of the piece `pc` in the shaft `rail`, to its end `c`. An arrow
that is bent or given by directions is one segment of the core when it is not cut. -/
def body (w : Wire) (pc : Piece) (rail : Rat) (c : Coord Rat) : List (Seg (Coord Rat)) :=
  let r := w.partOf pc
  let whole := pc.first.isNone && pc.last.isNone && pc.joints.isEmpty
  match whole, w.style.path with
  | true, .bend t => [.bend c t]
  | true, .outIn o i l => [.outIn c o i l]
  | _, _ =>
    let cs := chunks r ((Route.offsets (w.shift + rail) r.points).drop 1)
    cs.dropLast.map (fun (mid, e) => segTo mid e) ++ [segTo (cs.getLastD ([], .pt (0, 0))).1 c]

/-- The page offsets of the points of a loop on the side `side`, from the object: near its border,
the two control points, and near its border again. The loop goes clockwise. -/
def loopPoints (side : Picture.Side) (size : Rat) : List QPoint :=
  let v := (if side = .center ∨ side = .auto then Picture.Side.above else side).dir
  let t := side.turn
  let p (k : Rat) : QPoint := (28 * size * v.1 - 14 * k * v.2, 28 * size * v.2 + 14 * k * v.1)
  [qscale 5 (Route.ofTurn (t + 1 / 24)), p size, p (-size), qscale 5 (Route.ofTurn (t - 1 / 24))]

/-- The ends of a loop at the object `n` in the shaft `rail`, and its directions there, inward. -/
def loopEnds (w : Wire) (n : String) (side : Picture.Side) (size rail : Rat) (cut : Rat × Rat) :
    (Coord Rat × QPoint) × (Coord Rat × QPoint) :=
  let ps := loopPoints side size
  let off := Route.offsets (w.shift + rail) ps
  let d := Route.unit (Route.firstLeg ps)
  let e := Route.unit (Route.firstLeg ps.reverse)
  let t := side.turn
  ((nudged (.anchor n (w.style.sourceAnchor.getD (.angle (t + 1 / 24))))
      (qadd (off.headD (0, 0)) (qscale cut.1 d)), d),
    (nudged (.anchor n (w.style.targetAnchor.getD (.angle (t - 1 / 24))))
      (qadd (off.getLastD (0, 0)) (qscale cut.2 e)), e))

/-- The segment of a loop to its end `c`. -/
def loopBody (w : Wire) (n : String) (side : Picture.Side) (size rail : Rat) (c : Coord Rat) :
    Seg (Coord Rat) :=
  let ps := loopPoints side size
  let off := Route.offsets (w.shift + rail) ps
  let t := side.turn
  .cubic (.nudge (.anchor n (.angle (t + 1 / 24))) (qadd (ps.getD 1 (0, 0)) (off.getD 1 (0, 0))))
    (.nudge (.anchor n (.angle (t - 1 / 24))) (qadd (ps.getD 2 (0, 0)) (off.getD 2 (0, 0)))) c

/-- The lengths that a shaft stops before the two ends of the arrow. The middle one of three goes to
the barbs of the tips. -/
def cuts (w : Wire) (rail : Rat) : Rat × Rat :=
  let st := w.style
  let back (e : CDEnd) : Rat :=
    if rail = 0 ∧ e.back st.shaft ≠ 0 then 2 / 5 else e.back st.shaft
  if st.shaft = .single then st.shorten
  else (st.shorten.1 + back st.source, st.shorten.2 + back st.target)

/-- The change of style of the lines of an arrow. -/
def lineStyle (w : Wire) (labelSize : Rat) : StyleDelta :=
  { use := ["every edge"], stroke := w.style.ink
    dash := if w.style.dash = .solid then none else some w.style.dash
    decoration := if w.style.squiggly then
      some { kind := .snake, amplitude := 3 / 2, segment := 6, pre := 3, post := 5 } else none
    rounded := match w.style.path with
      | .through _ r => if r = 0 then none else some r
      | _ => none
    textSize := some labelSize }

/-- The labels of a piece of the arrow from the parameter `lo` to `hi` that are beside it, each with
its fraction of the piece. The last piece has a label at its end. -/
def labelsIn (w : Wire) (lo hi : Rat) (whole last : Bool) : List Picture.Label :=
  let m : Rat := max 1 (w.route.length : Rat)
  w.labels.filterMap fun l =>
    let u := l.pos * m
    let side : Option Picture.Side := match l.side with
      | .left => some .left | .right => some .right | .over => some .center
      | .on => if w.route.isEmpty then some .center else none
    match side with
    | none => none
    | some side =>
      if whole ∨ (lo ≤ u ∧ (u < hi ∨ last)) then
        let extra : Rat := match w.style.shaft, side with
          | .single, _ | _, .center | .double, .left => 0
          | .double, _ => 14 / 5
          | .triple, _ => 12 / 5
        some { text := cdText l.text, side, sloped := l.sloped
               pos := if whole then l.pos else (u - lo) / (hi - lo)
               distance := if extra = 0 then none else some (3 + extra) }
      else none

/-- The tips of the end `e` that are elements of their own: a tail, which points into the arrow, and
each tip of two or three shafts. Each is a short line that ends in the tip. The end of the arrow is
at `c`, and `d` is the direction into the arrow there. -/
def stub (w : Wire) (name : String) (c : Coord Rat) (d : QPoint) (e : CDEnd) (atSource : Bool)
    (labelSize : Rat) : List (Elem Rat) :=
  let one := w.style.shaft = .single
  if e = .none || (one && e != .tail) then []
  else
    let n := w.style.shaft.tailLength
    -- where each line starts and ends, in points from the end of the arrow
    let lines : List (Rat × Rat) := match e with
      | .tail => [(if one then 0 else n - 1 / 2, n)]
      | .twoHeads => [(1 / 2, 0), (4, 7 / 2)]
      | _ => [(1 / 2, 0)]
    lines.zipIdx.map fun ((a, b), j) =>
      .leaf (.path (numbered name j)
        (.segs [.move (.nudge c (qscale a d)), .line (.nudge c (qscale b d))])
        { w.lineStyle labelSize with
          dash := none, decoration := none, rounded := none
          tips := some { head := ((e.tips w.style.shaft atSource).take 1).map fun t =>
            { t with fit := .quick } } })

/-- The path `name` with the segments `ss`, the labels `ls` and tips at the ends of the arrow that
it has. -/
def shaftElem (w : Wire) (name : String) (ss : List (Seg (Coord Rat))) (ls : List Picture.Label)
    (first last : Bool) (labelSize : Rat) : Elem Rat :=
  let st := w.style
  let tips (e : CDEnd) (on atSource : Bool) : List Tip :=
    if on && st.shaft = .single && e != .tail then e.tips .single atSource else []
  .leaf (.path name (.segs ss)
    { w.lineStyle labelSize with
      tips := some { tail := tips st.source first true, head := tips st.target last false } } ls)

/-- Piece number `j` of the arrow: the path of its shafts. -/
def pieceElem (w : Wire) (labelSize : Rat) (pc : Piece) (j : Nat) : Elem Rat :=
  let whole := pc.first.isNone && pc.last.isNone
  let lo := (pc.first.map Stop.param).getD 0
  let hi := (pc.last.map Stop.param).getD w.route.length
  w.shaftElem (numbered w.name j)
    (w.style.shaft.rails.flatMap fun rail =>
      let e := w.ends pc rail (w.cuts rail)
      .move e.1.1 :: w.body pc rail e.2.1)
    (w.labelsIn lo hi whole pc.last.isNone) pc.first.isNone pc.last.isNone labelSize

/-- The labels that are nodes: those in a gap, and all those of an arrow that is not drawn. Each
with its place in the list of the labels. -/
def nodeLabels (w : Wire) : List CDLabel :=
  if w.style.phantom then w.labels
  else if w.route.isEmpty then [] else w.labels.filter (·.side == .on)

/-- The labels that are nodes, as elements, at points of the route. -/
def textElems (w : Wire) (labelSize : Rat) : List (Elem Rat) :=
  w.nodeLabels.zipIdx.map fun (l, j) =>
    let u := l.pos * w.route.length
    let off := (Route.offsets w.shift [(0, 0), w.route.dir u]).headD (0, 0)
    .leaf (.node (numbered (w.name ++ "-label") j) (nudged (w.place u) off) (cdText l.text) .center
      { textSize := some labelSize, innerSep := some 2 })

/-- The stops of the labels in gaps. -/
def textStops (w : Wire) : List Stop :=
  w.nodeLabels.zipIdx.map fun (l, j) =>
    .text (l.pos * w.route.length) (numbered (w.name ++ "-label") j)

/-- A stop with the part of the arrow that it takes, in points from the center of the source. -/
abbrev Span := Stop × Rat × Rat

/-- The stops `acc`, the last one first, with the stop `s` after them. Two gaps with no room between
them are one gap, and a gap or a joint with no room beside a label is left out: the gap of the label
is there. -/
def push (s : Span) : List Span → List Span
  | [] => [s]
  | p :: acc =>
    if p.2.2 + 4 ≤ s.2.1 then s :: p :: acc
    else match p.1, s.1 with
      | .joint _, _ => push s acc
      | _, .joint _ => p :: acc
      | .gap u back ahead, .gap .. =>
        let more := max 0 (s.2.2 - p.2.2)
        (.gap u back (ahead + more), p.2.1, p.2.2 + more) :: acc
      | .text .., .gap .. => p :: acc
      | .gap .., .text .. => push s acc
      | .text .., .text .. => s :: p :: acc

/-- The stops `ss`, in order, that there is room for at `scale` points to a unit, with their spans.
A gap leaves at least 6 points of the arrow at each end, for its tips: nearer to an object, two
arrows cross without a gap. -/
def spans (w : Wire) (scale : Rat) (ss : List Stop) : List Span :=
  let total := w.route.lengthTo w.route.length * scale
  let all : List Span := ss.map fun s =>
    let l := w.route.lengthTo s.param * scale
    match s with
    | .gap _ back ahead => (s, l - back, l + ahead)
    | .joint _ => (s, l, l)
    | .text u n =>
      let size := (w.nodeLabels.zipIdx.findSome? fun (x, j) =>
        if numbered (w.name ++ "-label") j = n then some (cdTextSize (cdText x.text))
        else none).getD (0, 0)
      let half := reach (size.1 * (4 / 5), size.2 * (4 / 5)) (w.route.dir u)
      (s, l - half, l + half)
  let fits (s : Span) : Bool :=
    match s.1 with
    | .text .. => true
    | .gap .. => w.room.1 + w.style.shorten.1 + 6 ≤ s.2.1 &&
        s.2.2 + 6 ≤ total - w.room.2 - w.style.shorten.2
    | .joint _ => w.room.1 + 2 ≤ s.2.1 && s.2.2 + 2 ≤ total - w.room.2
  ((all.filter fits).foldl (fun acc s => push s acc) []).reverse

/-- The stops of an arrow with the labels in gaps and the stops `ss`, in order, as far as there is
room for them. -/
def stops (w : Wire) (scale : Rat) (ss : List Stop) : List Stop :=
  match Stop.sort (w.textStops ++ ss) with
  | [] => []
  | ss => (w.spans scale ss).map (·.1)

/-- The elements of an arrow with the stops `ss`, those that there is room for at `scale` points to
a unit: its labels in gaps, its pieces, and the tips that are elements of their own. -/
def elems (w : Wire) (labelSize scale : Rat) (ss : List Stop) : List (Elem Rat) :=
  if w.style.phantom then w.textElems labelSize
  else
    let st := w.style
    match st.path, w.source with
    | .loop side size, some n =>
      let e := w.loopEnds n side size 0 st.shorten
      [w.shaftElem w.name (st.shaft.rails.flatMap fun rail =>
          let e := w.loopEnds n side size rail (w.cuts rail)
          [.move e.1.1, w.loopBody n side size rail e.2.1])
        (w.labelsIn 0 1 true true) true true labelSize] ++
        w.stub (w.name ++ "-tail") e.1.1 e.1.2 st.source true labelSize ++
        w.stub (w.name ++ "-tip") e.2.1 e.2.2 st.target false labelSize
    | _, _ =>
      let ps := pieces none [] (w.stops scale ss)
      let a := (w.ends (ps.headD ⟨none, [], none⟩) 0 st.shorten).1
      let b := (w.ends (ps.getLastD ⟨none, [], none⟩) 0 st.shorten).2
      w.textElems labelSize ++ (ps.zipIdx.map fun (pc, j) => w.pieceElem labelSize pc j) ++
        w.stub (w.name ++ "-tail") a.1 a.2 st.source true labelSize ++
        w.stub (w.name ++ "-tip") b.1 b.2 st.target false labelSize

/-- The gaps that the arrow `w` has where the arrow `over` goes over it, with `room` points on each
side of `over`. The gap is longer where the two meet at a small angle, up to three times. -/
def gaps (w over : Wire) (room : Rat) : List Stop :=
  (w.route.meets over.route).map fun (u, v) =>
    let d := Route.unit (w.route.dir u)
    let e := Route.unit (over.route.dir v)
    let sin := Route.cross e d
    let sin := if 0 ≤ sin then max sin (1 / 3) else min sin (-1 / 3)
    let half := (room + over.style.shaft.half +
      w.style.shaft.half * qabs (Route.dot d e)) / qabs sin
    -- the two arrows are moved across themselves, so the place moves along `w`
    let along := (over.shift - w.shift * Route.dot d e) / sin
    .gap u (half - along) (half + along)

/-- The places of the arrow `w`, where it is curved, at which it goes over the arrow `under`. -/
def joints (w under : Wire) : List Stop :=
  if w.route.all (·.length == 2) then []
  else (under.route.meets w.route).map fun (_, v) => .joint v

end Impl.Wire

/-! ### The panel of a diagram -/

namespace CommDiagram

/-- The style that arrow `k` is drawn with. -/
def styleOf (D : CommDiagram) (o : CDOptions) (k : Nat) : CDStyle :=
  match D.arrows[k]? with
  | some a => ((o.styles.lookup k).getD (.ofArrow a)).fit a
  | none => {}

/-- The place of object `i` in the panel. -/
def place (D : CommDiagram) (o : CDOptions) (i : Nat) : QPoint :=
  qscale o.unit (D.pos.getD i (0, 0))

/-- The route from `a` to `b` of the path `p` of a diagram with the unit `unit`. -/
def route (unit : Rat) (a b : QPoint) : CDPath → Route
  | .auto | .straight => .straight a b
  | .bend t => .bend a b t
  | .outIn o i l => .outIn a b o i l
  | .curve c1 c2 => [[a, qscale unit c1, qscale unit c2, b]]
  | .through ps _ => .through (a :: ps.map (qscale unit) ++ [b])
  | .loop .. => []

/-- How far arrow `k` is moved to its left, in points: its own shift, or the place of a straight
arrow among those that join the same two objects. The first arrow is the leftmost one, seen from the
object with the lower number. -/
def shiftOf (D : CommDiagram) (o : CDOptions) (k : Nat) (a : CDArrow) : Rat :=
  let st := D.styleOf o k
  match st.shift with
  | some s => s
  | none =>
    let free (st : CDStyle) : Bool := st.path = .straight && st.shift.isNone && !st.phantom
    if !free st || a.src = a.tgt then 0
    else
      let group := (D.arrows.zipIdx.filter fun (b, j) =>
        ((b.src = a.src ∧ b.tgt = a.tgt) ∨ (b.src = a.tgt ∧ b.tgt = a.src)) ∧
          free (D.styleOf o j)).map (·.2)
      let s := (((group.length : Rat) - 1) / 2 - (group.idxOf k : Rat)) * o.parallel
      if a.src ≤ a.tgt then s else -s

/-- The labels of arrow `a` in the style `st`: that of the data, when it has one, and those of the
style. -/
def labelsOf (st : CDStyle) (a : CDArrow) : List CDLabel :=
  (if a.label.isEmpty then []
    else
      let l : CDLabel := st.label.getD { text := "", side := if a.swap then .right else .left }
      -- a loop has its label outside
      let l := if st.label.isNone ∧ a.src = a.tgt then { l with side := .left } else l
      [{ l with text := a.label }]) ++ st.labels

/-- Arrow `k`, ready to be drawn. -/
def Impl.wire (D : CommDiagram) (o : CDOptions) (k : Nat) (a : CDArrow) : Diagram.Impl.Wire :=
  let st := D.styleOf o k
  let r := route o.unit (D.place o a.src) (D.place o a.tgt) st.path
  let reach (i : Nat) (d : QPoint) := Diagram.Impl.reach (cdTextSize (cdText (D.objectLabel i))) d
  { name := cdArrow k, route := r, room := (reach a.src (r.dir 0), reach a.tgt (r.dir r.length))
    source := some (cdObject a.src), target := some (cdObject a.tgt), style := st
    labels := labelsOf st a, shift := D.shiftOf o k a }

/-- True if arrow `j` goes over arrow `i`, in the styles `t` and `s`: it is marked so, and `i` is
not, or comes before. -/
def goesOver (j : Nat) (t : CDStyle) (i : Nat) (s : CDStyle) : Bool :=
  t.over && (!s.over || i < j) && i != j && !t.phantom && !s.phantom

/-- The gaps of arrow `i`, drawn as `w`, and the places where it goes over others. -/
def Impl.stops (o : CDOptions) (ws : List (Diagram.Impl.Wire × Nat)) (w : Diagram.Impl.Wire)
    (i : Nat) : List Diagram.Impl.Stop :=
  ws.flatMap fun (v, j) =>
    (if goesOver j v.style i w.style then w.gaps v o.clearance else []) ++
      if goesOver i w.style j v.style then w.joints v else []

/-- The crossings as data: `(j, i, b)` for each place where arrow `j` goes over arrow `i`, and `b`
is true if arrow `i` has a gap there. It has none where an object is so near that no end of the
arrow would be left. -/
def crossings (D : CommDiagram) (o : CDOptions := {}) : List (Nat × Nat × Bool) :=
  let ws := D.arrows.zipIdx.map fun (a, k) => (Impl.wire D o k a, k)
  ws.flatMap fun (w, i) =>
    let spans := w.spans o.scale (Diagram.Impl.Stop.sort (w.textStops ++ Impl.stops o ws w i))
    ws.flatMap fun (v, j) =>
      if goesOver j v.style i w.style then
        (w.gaps v o.clearance).map fun s =>
          let l := w.route.lengthTo s.param * o.scale
          (j, i, spans.any fun t => !(t.1 matches .joint _) && t.2.1 ≤ l && l ≤ t.2.2)
      else []

/-- The objects as elements. -/
def objectElems (D : CommDiagram) (o : CDOptions) : List (Elem Rat) :=
  (List.range D.n).map fun i =>
    .leaf (.node (cdObject i) (.pt (D.place o i)) (cdText (D.objectLabel i)))

/-- The arrows as elements. -/
def arrowElems (D : CommDiagram) (o : CDOptions) : List (Elem Rat) :=
  let ws := D.arrows.zipIdx.map fun (a, k) => (Impl.wire D o k a, k)
  D.arrows.zipIdx.flatMap fun (a, k) =>
    let w := Impl.wire D o k a
    w.elems o.labelSize o.scale (Impl.stops o ws w k)

/-- The point of arrow `k` at the fraction `t`; that of its object for a loop. -/
def arrowPoint (D : CommDiagram) (o : CDOptions) (k : Nat) (t : Rat) : QPoint :=
  match D.arrows[k]? with
  | none => (0, 0)
  | some a =>
    let r := (Impl.wire D o k a).route
    if r.isEmpty then D.place o a.src else r.at_ (t * r.length)

/-- The point at the fraction `t` of arrow `k` in the panel with the name `panel`, for an element
after the panel: on a straight arrow by its objects, and elsewhere the exact point of its curve in
the coordinates of the diagram, which is right for a panel that is not moved. -/
def onArrow (D : CommDiagram) (k : Nat) (t : Rat := 1 / 2) (panel : String := "")
    (o : CDOptions := {}) : Coord Rat :=
  let named (n : String) : String := if panel.isEmpty then n else panel ++ "." ++ n
  match D.arrows[k]? with
  | some a =>
    if (D.styleOf o k).path = .straight then
      .between (.anchor (named (cdObject a.src))) (.anchor (named (cdObject a.tgt))) t
    else .pt (D.arrowPoint o k t)
  | none => .anchor (named (cdArrow k))

/-- 2-cell `k`, ready to be drawn between points of its two arrows. -/
def Impl.cellWire (D : CommDiagram) (o : CDOptions) (k : Nat) (c : TwoCell) : Diagram.Impl.Wire :=
  let cell := (o.cells.lookup k).getD {}
  let p := D.arrowPoint o c.src cell.source
  let q := D.arrowPoint o c.tgt cell.target
  let st := if cell.style.path.isLoop then { cell.style with path := .straight } else cell.style
  { name := cdCell k, source := none, target := none, style := st, shift := st.shift.getD 0
    route :=
      route o.unit (qalong p (qsub q p) cell.span.1) (qalong p (qsub q p) cell.span.2) st.path
    labels := labelsOf st { src := 0, tgt := 1, label := c.label } }

/-- The 2-cells as elements. -/
def cellElems (D : CommDiagram) (o : CDOptions) : List (Elem Rat) :=
  D.twoCells.zipIdx.flatMap fun (c, k) => (Impl.cellWire D o k c).elems o.labelSize o.scale []

/-- The corner marks as elements. -/
def cornerElems (o : CDOptions) : List (Elem Rat) :=
  o.corners.zipIdx.map fun ((i, j), k) =>
    .leaf (.annot s!"corner{k}" (.corner (.anchor (cdObject i)) (.anchor (cdObject j))))

/-- The diagram as a panel, drawn with the options `o`: the objects, then the arrows, the 2-cells
and the corner marks. The box of the panel is that of the centers of the objects. -/
def panelWith (D : CommDiagram) (o : CDOptions := {}) : Picture.Panel Rat :=
  let ps := (List.range D.n).map (D.place o)
  let p := ps.headD (0, 0)
  { name := "", body := D.objectElems o ++ D.arrowElems o ++ D.cellElems o ++ cornerElems o
    lo := ps.foldl (fun a p => (min a.1 p.1, min a.2 p.2)) p
    hi := ps.foldl (fun a p => (max a.1 p.1, max a.2 p.2)) p }

/-- The diagram as a panel, `unit` units of the picture to a step of its grid, with the styles of
its data. -/
def panel (D : CommDiagram) (unit : Rat := 3 / 2) : Picture.Panel Rat := D.panelWith { unit }

end CommDiagram

/-- A commutative diagram is a panel, with the styles of its data. -/
instance : Picture.ToPanel CommDiagram Rat := ⟨fun name D => { D.panel with name }⟩

/-- A quiver is the panel of its diagram. -/
instance : Picture.ToPanel FinQuiver Rat := ⟨fun name Q => { Q.toCommDiagram.panel with name }⟩

/-! ### The styles and the maps -/

/-- The text of a label without what does not change its drawing as one symbol: spaces, dollar signs
and braces. -/
def Impl.symbolOf (s : String) : String :=
  String.ofList (s.toList.filter fun c => !(c.isWhitespace || c == '$' || c == '{' || c == '}'))

/-- True if the marks of the styles that the panel is drawn with are true of the maps:

* An arrow with a tail or a hook at its source is injective.
* An arrow with two heads at its target is surjective.
* An arrow with a label `\cong`, `≅`, `\simeq` or `≃` is bijective, also when the label is written
  with dollar signs, braces or spaces.
* An arrow with two or three shafts and nothing at its ends is the identity of an object to an
  object of the same size.

An arrow with several marks has the properties of all of them. An arrow that is not drawn has none.
-/
def FinMaps.CDStylesHold (R : FinMaps) (D : CommDiagram) (o : CDOptions := {}) : Bool :=
  D.arrows.zipIdx.all fun (a, k) =>
    let st := D.styleOf o k
    let f := R.fn.getD k #[]
    let inj := (List.range f.size).all fun x => (List.range f.size).all fun y =>
      x == y || f.getD x 0 != f.getD y 0
    let surj := (List.range (R.size a.tgt)).all fun y => f.contains y
    let same := R.size a.src == R.size a.tgt && (List.range f.size).all fun x => f.getD x 0 == x
    let iso := (CommDiagram.labelsOf st a).any fun l =>
      ["\\cong", "≅", "\\simeq", "≃"].contains (Impl.symbolOf l.text)
    st.phantom ||
      ((!(st.source matches .tail | .hook _) || inj) && (st.target != .twoHeads || surj) &&
        (!iso || (inj && surj)) &&
        (st.shaft = .single || st.source != .none || st.target != .none || same))

end PILean.Diagram
