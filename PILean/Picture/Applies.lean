/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Basic

/-!
# The changes of style that an element cannot show

A change of style that was made to an element itself, and that cannot change how this element is
drawn, is a problem of the picture: hatching of a text without an outline, an arrow tip on a closed
path, the size of a text on a line. `StyleDelta.idle` tells which fields of a change have no effect
on an element that has the parts `Takes`.

Only the element's own change is tested. A change that an element inherits from a scope or from a
style of the picture is for all the elements there, and each takes what it can show. So does an
element whose style the library completes: an object of a scene that is painted, a shape of a
drawing, an arrow of a diagram (`StyleDelta.general`).

## Main definitions

* `Takes`: what a style can change in an element.
* `Leaf.takes`: what a style can change in a leaf.
* `StyleDelta.idle`: the fields of a change that have no effect, in words.
* `Leaf.idle`: the changes of a leaf that have no effect, in words.
* `Elem.usesStyle`: whether an element uses a named style.
* `Elem.anyLeaf`: whether there is an element other than an empty scope.
-/

namespace PILean.Picture

/-- What a style can change in an element. -/
structure Takes where
  /-- The element has a line. -/
  line : Bool := false
  /-- The element has a region that can be filled. -/
  region : Bool := false
  /-- The line has a corner, or another point where two of its pieces meet. -/
  joint : Bool := false
  /-- The line has a corner between two straight pieces. -/
  corner : Bool := false
  /-- The line has an end that is drawn: it is open, or it is dashed. -/
  end_ : Bool := false
  /-- The line has a start where an arrow tip can be. -/
  tail : Bool := false
  /-- The line has an end where an arrow tip can be. -/
  head : Bool := false
  /-- The line has an open part, which can be made shorter. -/
  open_ : Bool := false
  /-- The element has a text of its own. -/
  text : Bool := false
  /-- The element is a node whose box the style can change. -/
  box : Bool := false
  /-- The size of a text changes the box of the element, although it has no text. -/
  sized : Bool := false
  /-- The element is a node. -/
  node : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The straight and the curved pieces of the segments of a path, for each of its subpaths: whether
each piece is straight, in order, and whether the subpath is closed. -/
def Impl.subpaths {C : Type} : List (Seg C) → List Bool → List (List Bool × Bool)
  | [], acc => if acc.isEmpty then [] else [(acc.reverse, false)]
  | s :: ss, acc =>
    let before := if acc.isEmpty then [] else [(acc.reverse, false)]
    match s with
    | .move _ => before ++ subpaths ss []
    | .line _ => subpaths ss (true :: acc)
    | .hv _ | .vh _ => subpaths ss (true :: true :: acc)
    | .circle .. | .ellipse .. => before ++ ([false], true) :: subpaths ss []
    | .close => (if acc.isEmpty then [] else [((true :: acc).reverse, true)]) ++ subpaths ss []
    | _ => subpaths ss (false :: acc)

/-- True if two straight pieces follow each other in the list. -/
def Impl.straightPair : List Bool → Bool
  | a :: b :: rest => (a && b) || straightPair (b :: rest)
  | _ => false

/-- What a style can change in the line and the region of a path. A path that takes the outline of a
named element can be open or closed, and can have corners; the region of a Boolean operation is
closed. -/
def Path.takes {C : Type} : Path C → Takes
  | .segs ss _ =>
    let subs := Impl.subpaths ss []
    { line := true
      region := subs.any fun s => s.1.length > 1 || s.1.contains false
      joint := subs.any fun s => s.1.length > 1
      corner := subs.any fun s => Impl.straightPair s.1
      end_ := subs.any fun s => !s.2
      tail := (subs.head?.map fun s => !s.2).getD true
      head := (subs.getLast?.map fun s => !s.2).getD true
      open_ := subs.any fun s => !s.2 }
  | .ofName _ =>
    { line := true, region := true, joint := true, corner := true, end_ := true, tail := true,
      head := true, open_ := true }
  | .op .. => { line := true, region := true, joint := true, corner := true }

/-- What a style can change in the outline of a node. -/
def NodeShape.takes : NodeShape → Takes
  | .plain | .point => {}
  | .dot => { region := true }
  | .circle | .ellipse => { line := true, region := true }
  | _ => { line := true, region := true, joint := true, corner := true }

/-- True if the decoration sets a text along its path. -/
def Decoration.hasText (d : Decoration) : Bool :=
  match d.kind with
  | .text _ => true
  | .markings ms => ms.any fun
    | (_, .text _) => true
    | _ => false
  | _ => false

/-- True if the style draws only a part of each line (`StyleDelta.trim`): the part starts after the
start of the line or ends before its end. -/
def StyleDelta.drawsPart (sty : StyleDelta) : Bool :=
  sty.trim.any fun (a, b) => 0 < a || b < 1

/-- What a style can change in a leaf that is drawn in the style `sty`. A line that is dashed has
ends, and a line with a decoration has corners and ends. A line of which a part is drawn has the
ends of this part, also when its path is closed; the outline of a node takes no arrow tip there and
is not made shorter. -/
def Leaf.takes {K : Type} (sty : StyleDelta) : Leaf K → Takes
  | .path _ p _ _ =>
    let t := p.takes
    let part := t.line && sty.drawsPart
    styled { t with
      text := (sty.decoration.map (·.hasText)).getD false
      tail := t.tail || part, head := t.head || part, open_ := t.open_ || part }
  | .node _ _ t _ _ _ _ =>
    let shape := sty.shape.getD .plain
    let box := shape != .dot && shape != .point
    { styled shape.takes with node := true, text := !t.isEmpty, box, sized := box }
  | .fit .. => { styled (sty.shape.getD .rect).takes with node := true }
  | .annot _ a _ => styled <| match a with
    | .angle .. => { line := true, region := true, end_ := true }
    | _ => { line := true, region := true, joint := true, corner := true, end_ := true }
  | .misused _ l => l.takes sty
  | _ => {}
where
  /-- The parts under the dashes, the decoration and the `trim` of the style. -/
  styled (t : Takes) : Takes :=
    let deco := t.line && sty.decoration.isSome
    { t with
      joint := t.joint || deco
      end_ := t.end_ || deco || (t.line && (sty.dash.isSome || sty.drawsPart)) }

/-- The names of the styles of a theme that set the width of a line and nothing else. -/
def Impl.widthStyles : List String :=
  ["ultra thin", "very thin", "thin", "semithick", "thick", "very thick", "ultra thick"]

/-- The fields of the change `own` of an element that have no effect on it, in words. `sty` is the
whole style of the element, with the changes of its scopes and the styles of the picture, and `t` is
what a style can change in the element. A style of the theme named in `own` is told only when it is
one of the line widths; the picture has to say itself that a path has a fill. A change that was made
for elements of every kind has none (`StyleDelta.general`). -/
def StyleDelta.idle (own sty : StyleDelta) (t : Takes) : List String :=
  if own.general then [] else
  -- a marker is filled with the ink of a line, when it has no fill of its own
  let marker := t.region && !t.line
  let line := t.line && sty.stroked.getD true
  let filled := t.region && (marker || (sty.fill.getD .none) != .none)
  let test (bad : Bool) (what : String) : List String := if bad then [what] else []
  test (own.stroke.isSome && !(line || (marker && sty.fill.isNone))) "the ink of a line" ++
  test (own.stroked.isSome && !t.line) "the switch that leaves out a line" ++
  test (own.strokeOpacity.isSome && !line) "the opacity of a line" ++
  test ((own.width.isSome || own.use.any Impl.widthStyles.contains) && !line)
    "the width of a line" ++
  test (own.cap.isSome && !(line && t.end_))
    "the shape of the ends of a line (this line has no end: it is closed and has no dashes, and \
      `trim` does not draw a part of it)" ++
  test ((own.join.isSome || own.miterLimit.isSome) && !(line && t.joint))
    "the shape of the corners of a line" ++
  test (own.dash.isSome && !line) "a dash pattern" ++
  test ((own.double.isSome || own.doubleInk.isSome) && !line) "a double line" ++
  test (own.halo.isSome && !line) "a halo" ++
  test (own.decoration.isSome && !line) "a decoration" ++
  test (own.fill.isSome && !t.region) "a fill" ++
  test (own.fillRule.isSome && !(filled && t.line && !t.node)) "a fill rule" ++
  test (own.fillOpacity.isSome && !filled) "the opacity of a fill" ++
  test (own.shadow.isSome && !(t.line || t.region)) "a shadow" ++
  test (own.rounded.isSome && !t.corner) "rounded corners" ++
  test ((own.tips.map fun a => (!a.tail.isEmpty && !(line && t.tail)) ||
    (!a.head.isEmpty && !(line && t.head))).getD false)
    "an arrow tip (it needs a line with an open end; a closed path has ends when `trim` draws a \
      part of it)" ++
  test (own.shorten.isSome && !(line && t.open_))
    "a shorter line (it needs a line with open ends; a closed path has ends when `trim` draws a \
      part of it)" ++
  test (own.trim.isSome && !line) "a part of a line" ++
  test (own.textSize.isSome && !(t.text || t.sized))
    "the size of a text (a label takes the text style of the scope around its element)" ++
  test ((own.textInk.isSome || own.textOpacity.isSome) && !t.text)
    "the ink of a text (a label takes the text style of the scope around its element)" ++
  test (own.textWidth.isSome && !(t.text && t.node)) "the width of the lines of a text" ++
  test (own.textAlign.isSome && !(t.text && t.node && sty.textWidth.isSome))
    "the alignment of the lines of a text (it needs a width of the lines)" ++
  test ((own.innerSep.isSome || own.minSize.isSome) && !t.box) "the size of a box" ++
  test ((own.shape.isSome || own.outerSep.isSome) && !t.node) "the outline of a node"

/-- The fields of the change of style of a part of a text that have no effect, in words: the ink and
the opacity of a part can be changed. -/
def Impl.idlePart (d : StyleDelta) : List String :=
  if { d with textInk := none, textOpacity := none, opacity := none } = {} then []
  else ["a change of a part of a text that is not its ink or its opacity"]

/-- The change of style of a leaf itself. -/
def Leaf.ownStyle {K : Type} : Leaf K → StyleDelta
  | .path _ _ st _ | .node _ _ _ _ st _ _ | .fit _ _ _ st | .annot _ _ st => st
  | .misused _ l => l.ownStyle
  | _ => {}

/-- The changes of the leaf that have no effect, in words, when it is drawn in the style `sty`. -/
def Leaf.idle {K : Type} (sty : StyleDelta) : Leaf K → List String
  | .misused _ l => l.idle sty
  | l => l.ownStyle.idle sty (l.takes sty) ++
    match l with
    | .node _ _ _ _ _ _ parts => parts.flatMap fun p => Impl.idlePart p.2
    | _ => []

mutual

/-- True if a leaf in the element is drawn in the named style `n`, or if a change of style in it
names `n`. -/
def Elem.usesStyle {K : Type} (n : String) : Elem K → Bool
  | .leaf l => leaf l
  | .scope s body => s.style.use.contains n || s.styles.any (·.2.use.contains n) ||
    Elem.anyUsesStyle n body
where
  /-- The same for a leaf. -/
  leaf : Leaf K → Bool
    | .path _ _ st _ => n == "every path" || st.use.contains n
    | .node _ _ _ _ st _ parts => n == "every node" || st.use.contains n ||
      parts.any (·.2.use.contains n)
    | .fit _ _ _ st => n == "every node" || st.use.contains n
    | .annot _ _ st => st.use.contains n
    | .misused _ l => leaf l
    | _ => false

/-- True if one of the elements uses the named style `n` (`Elem.usesStyle`). -/
def Elem.anyUsesStyle {K : Type} (n : String) : List (Elem K) → Bool
  | [] => false
  | e :: es => e.usesStyle n || Elem.anyUsesStyle n es

end

mutual

/-- True if the element is a leaf, or a scope with a leaf at some depth. -/
def Elem.hasLeaf {K : Type} : Elem K → Bool
  | .leaf _ => true
  | .scope _ body => Elem.anyLeaf body

/-- True if one of the elements has a leaf (`Elem.hasLeaf`). -/
def Elem.anyLeaf {K : Type} : List (Elem K) → Bool
  | [] => false
  | e :: es => e.hasLeaf || Elem.anyLeaf es

end

end PILean.Picture
