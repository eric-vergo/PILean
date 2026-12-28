/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILeanTest.PictureSamples

/-!
# Checks of the picture core

The checks of `PILean.Picture`: one for each problem that a picture can have and for each reason
that a part can be floating, the exact geometry and its orders, the read-backs, random pictures,
and hostile sizes.

## Main definitions

* `stub`: a measure for the checks, six points for each character.
* `randomPicture`: a picture from a seed, with unique names and references to earlier elements.
* `partChecks`, `reviewChecks`, `survivorChecks`, `interfaceChecks`, `ruleChecks`, `checks`: the checks,
  by   name. `ioChecks`: the checks that take a time.

## Changes to the library that the checks catch

Each line is one change to a function of `PILean/Picture/` for which a check of this module fails.

* circleCircle?: the right point first: a check
* lineCircle?: the far point first: a check
* Where.idOf: a named element takes the positional scope: a check
* resolveSeg: a mirror image keeps the side of a bend: a check
* St.name: the last element of a name takes it: a check
* rightAngleCheck: every mark is accepted: a check
* MarkOf.inexact: the locations are not looked at: a check
* Lin.insert: an atom met again is dropped: a check
* anchorOffset?: north is below: a check
* Piece.holds: an arc holds every point of its circle: a check
* diskDisk?: the arcs of the lens are the far arcs: a check
* clipPairs: a vertex on the left is dropped: a check
* QSqrt division: the conjugate is forgotten: a check
* nodeBox: a circle has the radius of the larger half size: a check
* Resolved.box?: the box of a node is its center: a check
* pointAlong: the fraction is of the last piece: a check
* Elem.resolveInto: the depth of scopes is not limited: a check
* stepsAff: a turn that the field does not hold is the identity: a check
* FloatField.unit: the series stops at the second term: a check
* R01 meetsOfPieces: pieces of the first path in reverse order: a check
* R03 QSqrt pos: zero is positive: a check
* R04 QSqrt sqrt?: the root is not made nonnegative: a check
* R05 Ctx.enter: scope maps composed in the wrong order: a check
* R06 stepsAff: steps composed in the wrong order: a check
* R07 lookupIn: the top is looked at before the scopes: a check
* R08 Reason.conventional: mixed is a convention: a check
* R09 rasterReason: a raster is not floating: a check
* R10 boxOffset: the vertical offset uses the half width: a check
* R11 Coord between: page offsets weighted the wrong way: a check
* R12 leftOf: to the right: a check
* R13 aboveOf: below: a check
* R14 Boolean.leftOf: orientation reversed: a check
* R15 convexInter: a clockwise clip polygon is not turned: a check
* R16 drawOrder: the order inside a layer is reversed: a check
* R17 reportRev: a problem is reported each time: a check
* R18 maxDepth is 255: a check
* R19 Coord between: the ends are swapped: a check
* R20 resolveSeg: a mirror image keeps the sense of an arc: a check
* R21 resolveSeg: a mirror image keeps the sweep of arcBy: a check
* R22 Ctx.enter: two mirrors stay a mirror: a check
* R23 Coord corner: the coordinates are swapped: a check
* R25 circumcenter: a sign in the ordinate: a check
* R26 lineMeet?: the parameter of the other line: a check
* R27 tangentPoints?: the right point first: a check
* R28 QSqrt 3 unit: a sixth of a turn is a twelfth: a check
* R29 Aff.ofStep? reflect: a sign: a check
* R30 Ctx.enter: a placed scope loses the page offset of its point: a check
* R31 Coord.eval: a location in a floating scope stays exact: a check
* R32 dedupPoints: a point found twice is given twice: a check
* R33 Piece.holds: a segment has no far end: a check
* R34 anchorOffset?: base is above the center: a check
* R36 Ctx.styleOf: the scope wins over the element: a check
* R37 Ctx.enter: the outer scope wins over the inner: a check
* R38 diskDisk? xor: second lobe arc sense: a check
* R39 diskDisk?: nested the other way: a check
* R40 QSqrt 2 unit: three eighths is one eighth: a check
* R41 Ctx.lin: a vector is not transformed: a check
* R42 worldPoints: a conventional deferral is passed on as itself: a check
* R43 Coord border on a deferred node: reason dropped to border: a check
* R44 Coord anchor on a deferred node: outline: a check
* R45 piecesGo hv: the corner is vertical first: a check
* R46 Elem.findAt: a scope's elements are not searched: a check
* R48 St.name: a duplicate is not reported: a check
* R49 clamp01 removed: a check
* N01 lift1: a convention carries over to what is computed from it: a check
* N02 GroupOf.inexact: the clip path is not looked at: a check
* N03 ResolvedOf.inexact: the notes are not counted: a check
* N04 segsWhy: an arc by a turn that the field lacks has no reason: a check
* N05 fit: the reasons of what it fits are dropped: a check
* N06 picsPlan: small pictures have no floating parts: a check
* N07 node mark: the anchor is the center: a check
* N08 piecesGo arcBy: a long arc keeps the current point: a check
* N09 resolveSeg: a circle keeps its sense in a mirror image: a check
* N10 convexInter: a clip polygon without an inside clips nothing: a check
* N11 onElement: a wrapper is not passed through: a check
* N12 label on a scope is dropped: a check
* N13 clipWith: a clip after a move joins the moved scope: a check
* N14 nodeStyle on a path is applied: a check
* N15 Elem.modifyAt: a leaf is not changed: a check
* N16 scope origin: a convention carries over: a check
* V01 Coord.run meet: the computed points of the other order are read: a check
* V04 meetResult: a root that the field lacks is told as a meet of curves: a check
* V05 meetCoords: the place of a node is not looked at: a check
* V06 meetPairs: a meet inside another coordinate is not seen: a check
* Ctx.missing: a forward reference is an unknown name: a check
* U01 foot?: a line through one point has a foot: a check
* U02 reflectLine?: a line through one point has a mirror image: a check
* U03 circumcenter?: three points on a line have a center: a check
* U04 orthocenter?: three points on a line have an orthocenter: a check
* T01 lookupIn: the scope is chosen by what comes before the reference: a check
* T02 Ctx.missing: a positional id is a reference: a check
* T03 styleProblems: an unknown tile is accepted: a check
* T04 styleProblems: an unknown node shape is accepted: a check
* T05 an unknown named anchor is an outline anchor: a check
* T06 a style cycle of a scope is not reported: a check
* T07 the box of a node does not see the style of every node: a check
* T08 a path does not take the style of every path: a check
* T09 an edge does not take the style of every edge: a check
* T10 quadPoint: the last step at another parameter: a check
* T11 Path.disk about a coordinate has the radius zero: a check
* T12 fill draws a line: a check
* T13 a numeral of QSqrt has a root part: a check
* T14 modifyPart does not change a part that is there: a check
* T15 a problem is told with the id alone: a check
* T16 ResolvedOf.meets?: the order of the second path: a check
* T17 a name does not reach a leaf that is marked misused: a check
* T18 noStroke does nothing: a check
* T19 the stroke opacity of the element is lost: a check
* T21 cubicPoint: the first curve twice: a check
* W01 a node at a point that the renderer gives is derived: a check
* W02 a scope placed at a conventional location is exact: a check
* W03 the clip of a scope does not see a floating frame: a check
* W04 a floating named coordinate has no note: a check
* W05 fit around a conventional location is not derived: a check
* W06 fit of a floating fit is exact: a check
* W07 an arc that starts at a renderer point has no reason: a check
* W08 an arc toward a point at another radius needs no root: a check
* W09 outIn: one turn that the field lacks has no reason: a check
* W10 pathWhy: the second operand of an operation is not looked at: a check
* W11 the anchor of a floating fit is a convention: a check
* W12 small pictures: problems are dropped: a check
* W13 lookupIn: a later element of the scope lets the outer name through: a check
* W14 scopeMisused records nothing: a check
* W15 clipWith: a second clip replaces the first: a check
* W16 circle piece order ignores its sense: a check
* W17 along on a mirrored circle goes counterclockwise: a check
* W18 rightAngle is checked in a floating field: a check
* W19 a group with a floating clip is not listed: a check
* W20 the arc of a clip path is not looked at: a check
* X01 Ctx.named: a named end does not move with its element: a check
* X02 Ctx.named: the offset on the page of a placed element is lost: a check
* X03 Ctx.named: a border cut of a moved element is no problem: a check
* X04 Ctx.named: a named end under a turn that the field lacks is no problem: a check
* X05 Ctx.enter: a scope of the author moves the names: a check
* X06 Ctx.enter: the map of the scope around is not taken out: a check
* X07 Ctx.enter: a wrapper is taken as a scope of the author by the wrapper inside: a check
* X08 Aff.inv?: a sign of the inverse: a check
* X09 Aff.inv?: the constant of the inverse: a check
* X10 segStep hv: a corner from a cut has no reason: a check
* X11 segStep hv: only the start is looked at: a check
* X12 segStep hv: only the end is looked at: a check
* X13 segStep quad: a control point at a cut has no reason: a check
* X14 segStep cubic: the first control point is not looked at: a check
* X15 segStep cubic: the second control point is not looked at: a check
* X16 segStep cubic: every curve is a bent edge: a check
* X18 segStep circle: the center is not looked at: a check
* X19 segStep circle: the point is not looked at: a check
* X20 segStep ellipse: the center is not looked at: a check
* X21 segStep ellipse: the first radius is not looked at: a check
* X22 segStep ellipse: the second radius is not looked at: a check
* X23 segStep arcBy: a center that the renderer gives has no reason: a check
* X24 segStep arc: a start that the renderer gives has no reason: a check
* X25 segStep arc: the center is not looked at: a check
* X26 segStep arc: the point toward is not looked at: a check
* X27 centerWhy: a center with an offset on the page has no reason: a check
* X28 usedWhy: a point that the renderer gives has no reason: a check
* X29 segStep outIn: a curve from a lost point has no reason: a check
* X30 alongWhy: a label on a floating segment has no reason: a check
* X32 alongWhy: a label on an attached edge that is floating has no reason: a check
* X33 alongWhy: every fraction of a bent segment is exact: a check
* X34 alongWhy: the field is not asked for the point: a check
* X35 addLeaf path: the markings are not looked at: a check
* X36 addLeaf path: the labels are not looked at: a check
* X37 labelMarks: the reasons of a label are dropped: a check
* X38 movedProblems: never a problem: a check
* X39 hasName: a point by a direction from a name has no name: a check
* X40 pathProblems: the outline of a named element in a moved element is no problem: a check
* X41 addLeaf fit: a fitted box in a moved element is no problem: a check
* X42 addLeaf misused: a modifier given twice is told twice: a check
* X43 baselineProblems: an unknown baseline is no problem: a check
* X44 baselineProblems: a baseline that is a path is no problem: a check
* X45 Coord.run anchor: a named anchor of a deferred node is not checked: a check
* X46 convexInter: a subject without an inside is clipped: a check
* X47 Ctx.enter: a wrapper without a transformation stops the move: a check
* X48 Ctx.enter: a turn that the field lacks leaves the names in place: a check
* X50 attached: only the start is looked at: a check
* X51 attached: only the end is looked at: a check
* X52 Ctx.enter: the page offset of the scope around is not taken out: a check
* X53 Ctx.enter: the page offset follows wrappers: a check
* X54 plan: the baseline is not looked at: a check
* X55 ctrlWhy: a nudged control point outside an edge has no reason: a check
* X56 movedProblems: a location with a problem already told is told again: a check
* X57 Ctx.named: a named end with a problem already told is told again: a check
-/

namespace PILeanTest.PictureChecks

open PILean PILean.Picture PILean.Picture.Geo PILean.Picture.Vec PILean.Picture.Impl
  PILeanTest.PictureSamples

/-- A measure for the checks: six points for each character. -/
def stub : Measure := ⟨fun s _ _ => ⟨6 * s.length, 7, 2⟩, 3, 2, fun _ => 4⟩

/-- Another measure, to check that what is exact does not depend on the measure. -/
def stub' : Measure := ⟨fun s _ _ => ⟨11 * s.length + 1, 9, 3⟩, 5, 3, fun _ => 5⟩

/-- The sample pictures by name. -/
def samples : List (String × Picture Rat) :=
  [("triangle", triangle), ("pullback", pullback), ("automaton", automaton),
    ("parabola", parabola), ("rosette", rosette), ("lens", lens)]

/-- The problems of the elements `es` as a picture over the rationals. -/
def problemsOf (es : List (Elem Rat)) : List Problem := ({ elems := es } : Picture Rat).problems

/-- The reasons of the floating parts of the elements `es` as a picture over `K`. -/
def reasonsIn (K : Type) [Scalar K] (es : List (Elem K)) : List (List Reason) :=
  (({ elems := es } : Picture K).inexact).map (·.2)

/-- The reasons of the floating parts of the elements `es` as a picture over the rationals. -/
def reasonsOf (es : List (Elem Rat)) : List (List Reason) := reasonsIn Rat es

/-! ### Literal points

`at(x, y)` is the light form of a world point where a coordinate is expected. A plain pair is not
accepted there (Lean reads its numerals as natural numbers before it knows the field), and a
floating number is not a number of an exact picture. -/

example : Elem Rat := segment at(0, 0) at(1, 1 / 2)

example : True := by
  fail_if_success (have : Elem Rat := segment (0, 0) (1, 1 / 2))
  trivial

example : True := by
  fail_if_success (have : Elem Rat := segment at((3 : Float), 0) at(1, 1))
  trivial

/-- The second coordinate of `at(1, 1 / 2)` in a picture over the rationals is one half: the
division is of the field, not of the natural numbers. -/
example : (at(1, 1 / 2) : Coord Rat) = .pt (1, 1 / 2) ∧ (1 / 2 : Rat) ≠ 0 := by decide +kernel

/-! ### Random pictures -/

/-- The next state of a linear congruential generator. -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Elements number `i` and after of a random picture with `n` elements, from the state `s`:
named nodes at grid points or beside an earlier node, arrows between earlier nodes, markers,
segments, and scopes turned a quarter turn. Every reference is to an earlier element. -/
def randomElems (n : Nat) : Nat → Nat → Nat → List (Elem Rat) → List (Elem Rat)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, i, s, acc =>
    let s1 := next s
    let s2 := next s1
    let a : Rat := ((s1 / 2 ^ 20 % 17 : Nat) : Rat)
    let b : Rat := ((s2 / 2 ^ 20 % 13 : Nat) : Rat) / 2
    let nodes := (i + 2) / 3
    let ref := s!"n{(s2 / 2 ^ 30) % (max nodes 1)}"
    let e : Elem Rat :=
      if i % 3 == 0 then
        if nodes == 0 || s1 / 2 ^ 40 % 2 == 0 then node s!"n{nodes}" "x" |>.pos at(a, b)
        else node s!"n{nodes}" "xy" |>.rightOf ref (a + 1)
      else match s1 / 2 ^ 40 % 5 with
        | 0 => arrow ref at(a, b) |>.label "f"
        | 1 => dot at(a, b) |>.label "p"
        | 2 => segment at(a, b - 7) ref |>.dashed
        | 3 => scope [segment at(-1, 0) at(a, b), dot at(a, b)] |>.rotate (1 / 4) |>.named s!"g{i}"
        | _ => coord s!"c{i}" (.between ref at(a, b) (1 / 3))
    randomElems n fuel (i + 1) s2 (e :: acc)

/-- A random picture with `n` elements from the seed `seed`. -/
def randomPicture (seed n : Nat) : Picture Rat := { elems := randomElems n n 0 (next seed) [] }

/-- The number of marks that the elements draw: one for each path, node, fit, mark of geometry
and raster, and one for each label; none for a named coordinate. -/
def drawables : List (Elem Rat) → Nat
  | [] => 0
  | .leaf (.path _ _ _ ls) :: es => 1 + ls.length + drawables es
  | .leaf (.node _ _ _ _ _ ls _) :: es => 1 + ls.length + drawables es
  | .leaf (.coord ..) :: es => drawables es
  | .leaf _ :: es => 1 + drawables es
  | .scope _ body :: es => drawables body + drawables es

/-- True if the list has no element twice. -/
def distinct (xs : List String) : Bool :=
  let sorted := xs.toArray.qsort (· < ·)
  (List.range (sorted.size - 1)).all fun i => sorted[i]! != sorted[i + 1]!

/-- The properties of the random picture of a seed: it has no problem; its ids are distinct; its
marks have its ids, for two measures; it has as many marks as drawables; its floating parts do
not depend on what comes after them. -/
def randomOk (seed : Nat) : Bool :=
  let pic := randomPicture seed 40
  let more : Picture Rat :=
    { elems := pic.elems ++ [raster at(0, 0) at(1, 1) ⟨1, 1, ⟨#[0, 0, 0, 255]⟩⟩,
        dot at(1, 2) |>.illustration "a sketch"] }
  pic.problems.isEmpty && distinct pic.ids &&
    (pic.marks stub).map (·.id) == pic.ids && (pic.marks stub').map (·.id) == pic.ids &&
    pic.ids.length == drawables pic.elems &&
    more.inexact.take pic.inexact.length == pic.inexact &&
    more.inexact.length == pic.inexact.length + 2 &&
    (pic.marks stub).map (·.inexact) == (pic.marks stub').map (·.inexact)

/-! ### Hostile sizes -/

/-- A picture with `n` nodes in a row, each placed from the one before it, and a marker beside
each. -/
def longPicture (n : Nat) : Picture Rat :=
  { elems := (List.range n).flatMap fun i =>
      [ (if i == 0 then node "n0" "x" else node s!"n{i}" "x" |>.rightOf s!"n{i - 1}"),
        dot s!"n{i}" ] }

/-- A marker inside `n` scopes, each in the one before it. -/
def deepPicture (n : Nat) : Picture Rat :=
  { elems := [(List.range n).foldl (fun e _ => scope [e]) (dot at(0, 0))] }

/-! ### The checks -/

/-- The ids of the floating parts of the elements `es` as a picture over the rationals. -/
def floatingIds (es : List (Elem Rat)) : List String :=
  (({ elems := es } : Picture Rat).inexact).map (·.1)

/-- The checks that came from the review of the picture core: each failed before its fix. -/
def reviewChecks : Array (String × Bool) :=
  #[("review: a clip path with a coordinate that the field does not hold is a floating part",
      reasonsOf [segment at(0, 0) at(1, 1) |>.clip (Path.start at(0, 0)
        |>.lineTo (.polar at(0, 0) 1 (deg 30)) |>.lineTo at(0, 1) |>.close)] == [[.turn]]),
    ("review: a named coordinate that is floating, and a box that fits around it, are floating",
      floatingIds [coord "X" (.polar at(0, 0) 1 (deg 30)), coord "Y" at(0, 0),
        fit "box" ["X", "Y"]] == ["box", "X"]),
    ("review: an arc whose end the field does not hold is a floating part",
      reasonsOf [draw (Path.start at(1, 0) |>.arcBy at(0, 0) (deg 30) |>.lineTo at(0, 0) |>.close),
        draw (Path.start at(1, 0) |>.arcTo at(0, 0) at(1, 1) |>.lineTo at(0, 0)),
        draw (Path.start at(1, 0) |>.outInTo at(2, 2) (deg 30) (deg 200)),
        draw (Path.start at(1, 0) |>.arcBy at(0, 0) (deg 90) |>.arcTo at(0, 0) at(-2, 0))] ==
        [[.turn], [.root], [.turn, .root]]),
    ("review: a small picture of the picture is resolved: its problems and floating parts count",
      let pic : Picture Rat :=
        { pics := [("tile", { body := [segment at(0, 0) "nowhere" |>.rotate (deg 31)] })],
          elems := [rect at(0, 0) at(1, 1) |>.pattern (.tile "tile")] }
      pic.problems == [.unknownName "tile/#0.#0" "nowhere"] &&
        pic.inexact.map (·.1) == ["tile/#0.#0"]),
    ("review: a scope placed at a point of a curved border is floating, with its reason",
      reasonsOf [state "A" "a", scope [segment at(0, 0) at(1, 0)]
        |>.placedAt (anchor "A" .northEast)] == [[.derived]] &&
        problemsOf [state "A" "a", scope [segment at(0, 0) at(1, 0)]
          |>.placedAt (anchor "A" .northEast)] == []),
    ("review: what is computed from a border cut is floating; the cut as an end of an edge is not",
      floatingIds [state "A" "a", node "B" "b" |>.pos at(3, 1),
        node "M" "m" |>.pos (.between (.border "A" "B") (.border "B" "A") (1 / 3)),
        coord "Q" (.shift (.polar (anchor "A" (.angle (deg 30))) 2 (deg 90)) (1, 0)),
        circle "Q" "M", fit "F" ["M", "Q"], node "Z" "z" |>.beside "F" .right 5,
        coord "foot" (.foot "Q" "A" "B"), dot "foot", arrow "A" "B", loop "A"] ==
        ["M", "#4", "F", "Z", "#8", "Q", "foot"]),
    ("review: a node whose place is left to the renderer keeps the anchor that is placed",
      (({ elems := [state "A" "a", node "B" "b" |>.beside "A" .aboveRight 10] }
        : Picture Rat).plan.mark? "B").map (fun mk => match mk.shape with
          | .node (.deferred why c _) _ _ _ a => (why, c, a) == (Reason.outline,
              Coord.nudge (.anchor "A" .northEast) (10, 10), Anchor.southWest)
          | _ => false) == some true),
    ("review: an arc of a turn and a half ends a half turn on, and the next line starts there",
      let pic : Picture Rat := { elems :=
        [draw (Path.start at(1, 0) |>.arcBy at(0, 0) (3 / 2) |>.lineTo at(-1, 5)) |>.named "a",
          segment at(-5, 1) at(5, 1) |>.named "h", coord "X" (.meet "a" "h"),
          coord "Y" (.meet "a" "h" 1)] }
      pic.plan.center? "X" == some (.exact ⟨(0, 1), 0⟩) &&
        pic.plan.center? "Y" == some (.exact ⟨(-1, 1), 0⟩) && pic.problems == []),
    ("review: a circle in a mirror image goes the other way round",
      let pic : Picture Rat := { elems :=
        [circle at(0, 0) at(1, 0) |>.named "c", coord "Q" (.along "c" (1 / 4)),
          scope [circle at(0, 0) at(1, 0) |>.named "c2", coord "Q2" (.along "c2" (1 / 4)),
            segment at(-2, 0) at(2, 0) |>.named "l", coord "M" (.meet "c2" "l" 1)]
            |>.reflect (0, 0) (1, 0) |>.named "s"] }
      pic.plan.center? "Q" == some (.exact ⟨(0, 1), 0⟩) &&
        pic.plan.center? "s.Q2" == some (.exact ⟨(0, -1), 0⟩) &&
        pic.plan.center? "s.M" == some (.exact ⟨(-1, 0), 0⟩)),
    ("review: a clip polygon without an inside gives the empty intersection",
      let sq : List QPoint := [(0, 0), (4, 0), (4, 4), (0, 4)]
      Boolean.convexInter sq [] == [] && Boolean.convexInter sq [(0, 0), (1, 1)] == [] &&
        Boolean.convexInter sq [(0, 0), (1, 1), (2, 2)] == [] &&
        !isConvex [((0, 0) : QPoint), (1, 1), (2, 2)] && !isConvex [((0, 0) : QPoint), (1, 1)] &&
        isConvex sq),
    ("review: a modifier of an element reaches the element inside a moved or clipped wrapper",
      let pic : Picture Rat := { elems :=
        [node "P" "p", node "A" "a" |>.shift (1, 0) |>.rightOf "P" 2 |>.label "x" |>.pin "y",
          node "x" "x" |>.shape .rect |>.shift (1, 0) |>.named "B" |>.dashed] }
      pic.problems == [] && pic.plan.center? "A" == some (.exact ⟨(3, 0), 0⟩) &&
        pic.plan.center? "B" == some (.exact ⟨(1, 0), 0⟩) &&
        pic.ids == ["P", "A", "A.#l0", "A.#l1", "B"] &&
        (pic.plan.mark? "B").bind (·.style.dash) == some (.dashed)),
    ("review: a modifier that does not apply is a problem, on a leaf and on a scope",
      problemsOf [node "A" "a" |>.shift (1, 0) |>.bend] == [.misused "A" "bend"] &&
        problemsOf [scope [dot at(0, 0), dot at(1, 0)] |>.label "x"] == [.misused "#0" "a label"] &&
        problemsOf [scope [dot at(0, 0), dot at(1, 0)] |>.pin "x" |>.mirror |>.bend
          |>.pos at(0, 0) |>.part "a" {} |>.named "s"] ==
          [.misused "s" "a pin", .misused "s" "mirror", .misused "s" "bend",
            .misused "s" "a position", .misused "s" "a part"] &&
        problemsOf [scope [node "A" "a", node "B" "b"] |>.rightOf "A" |>.beside "A" |>.initial] ==
          [.misused "#0" "a position", .misused "#0" "a pin"] &&
        problemsOf [segment at(0, 0) at(1, 0) |>.innerSep 3 |>.shape .circle] ==
          [.misused "#0" "the style of a node"] &&
        problemsOf [dot at(0, 0) |>.tips {} |>.shorten 1 1] ==
          [.misused "#0" "the style of a path"]),
    ("review: a move after a clip moves the clip region; a clip after a move does not",
      let clipOf (e : Elem Rat) : List (Option (SLoc Rat)) :=
        (({ elems := [e] } : Picture Rat).plan.groups.map fun g =>
          (g.clip.bind fun c => c.coords.head?))
      let r := Path.rect at(0, 0) at(1, 1)
      clipOf (dot at(0, 0) |>.clip r |>.shift (5, 0)) == [some (.exact ⟨(5, 0), 0⟩)] &&
        clipOf (dot at(0, 0) |>.shift (5, 0) |>.clip r) == [some (.exact ⟨(0, 0), 0⟩)] &&
        clipOf (scope [dot at(0, 0)] |>.shift (5, 0) |>.clip r) == [some (.exact ⟨(0, 0), 0⟩)] &&
        clipOf (scope [dot at(0, 0)] |>.clip r |>.shift (5, 0)) == [some (.exact ⟨(5, 0), 0⟩)])]

/-- The plan center of the id `id` of the elements `es` as a picture over the rationals. -/
def centerOf (es : List (Elem Rat)) (id : String) : Option (SLoc Rat) :=
  ({ elems := es } : Picture Rat).plan.center? id

/-- The shapes of the marks of the elements `es` as a picture over the rationals. -/
def shapesOf (es : List (Elem Rat)) : List (Mark.ShapeOf (SPos Rat) BoxRef Rat) :=
  (({ elems := es } : Picture Rat).plan.marks).map (·.shape)

/-- The strokes and the line widths of the marks of a picture. -/
def strokesOf (pic : Picture Rat) : List (Option Ink × Option Rat) :=
  pic.plan.marks.map fun mk => (mk.style.stroke, mk.style.width)

/-- The bytes of the segments, joined with the separator. -/
def joinBytes : List (List Nat) → List Nat
  | [] => []
  | [s] => s
  | s :: t :: ss => s ++ sepByte :: joinBytes (t :: ss)

/-- Checks that fix what a change to the picture core could alter without another check failing:
each is there because a mutation of the library survived without it. -/
def survivorChecks : Array (String × Bool) :=
  let p0 : QPoint := (0, 0)
  #[("picture scope: the steps of a scope apply in order, and an inner scope before an outer one",
      centerOf [scope [coord "c" at(1, 0)] |>.rotate (1 / 4) |>.shift (2, 0) |>.named "s"] "s.c" ==
          some (.exact ⟨(2, 1), 0⟩) &&
        centerOf [scope [scope [coord "c" at(1, 0)] |>.scaleXY 2 1 |>.named "i"]
          |>.rotate (1 / 4) |>.named "o"] "o.i.c" == some (.exact ⟨(0, 2), 0⟩)),
    ("picture scope: two mirrors are no mirror, and a vector is carried by the scope",
      shapesOf [scope [scope [draw (Path.start at(0, 0) |>.bendTo at(4, 0) (1 / 5))]
          |>.reflect (0, 0) (1, 0)] |>.reflect (0, 0) (1, 0)] ==
          [.path (.segs [.move (.exact ⟨(0, 0), 0⟩), .bend (.exact ⟨(4, 0), 0⟩) (1 / 5)])] &&
        centerOf [scope [coord "c" (.shift at(0, 0) (1, 0))] |>.rotate (1 / 4) |>.named "s"] "s.c"
          == some (.exact ⟨(0, 1), 0⟩)),
    ("picture scope: a mirror image turns an arc and a sweep the other way",
      shapesOf [draw (Path.start at(1, 0) |>.arcTo at(0, 0) at(0, 1) |>.arcBy at(0, 0) (1 / 4))
          |>.reflect (0, 0) (1, 0)] ==
        [.path (.segs [.move (.exact ⟨(1, 0), 0⟩),
          .arc (.exact ⟨(0, 0), 0⟩) (.exact ⟨(0, -1), 0⟩) false,
          .arcBy (.exact ⟨(0, 0), 0⟩) (-1 / 4)])]),
    ("picture scope: a scope placed at an anchor has the offset on the page of the anchor",
      centerOf [node "A" "a" |>.pos at(2, 3), scope [coord "c" at(1, 0)]
          |>.placedAt (anchor "A" .north) |>.named "s"] "s.c" ==
        some (.exact ⟨(3, 3), ⟨0, ⟨0, [(1, 1)]⟩⟩⟩)),
    ("picture scope: a location in a scope that the field does not hold is left to the renderer",
      (shapesOf [dot at(1, 0) |>.rotate (deg 45)]).map (fun sh => sh.locs.map (·.why?)) ==
        [[some .turn]]),
    ("picture names: the name in the scope of the reference comes before the name at the top",
      centerOf [node "A" "top", scope [node "A" "in" |>.pos at(5, 5), coord "c" "A"]
        |>.named "w"] "w.c" == some (.exact ⟨(5, 5), 0⟩)),
    ("picture style: element, then inner scope, then outer scope, then named style",
      let named : List (String × StyleDelta) :=
        [("s", { stroke := some (.accent 9), width := some 3 })]
      let nested : List (Elem Rat) :=
        [scope [scope [dot at(0, 0) |>.stroke (.accent 3), dot at(1, 0), dot at(2, 0) |>.use "s"]
          |>.stroke (.accent 2)] |>.stroke (.accent 1) |>.width 7]
      strokesOf { styles := named, elems := nested } ==
        [(some (.accent 3), some 7), (some (.accent 2), some 7), (some (.accent 2), some 7)] &&
        strokesOf { styles := named,
                    elems := [dot at(2, 0) |>.use "s", dot at(2, 0) |>.use "s" |>.width 1] } ==
        [(some (.accent 9), some 3), (some (.accent 9), some 1)]),
    ("picture coordinates: the point between two points, with its offset on the page",
      centerOf [coord "c" (.between at(0, 0) at(4, 0) (1 / 4))] "c" == some (.exact ⟨(1, 0), 0⟩) &&
        centerOf [node "A" "a", node "B" "b" |>.pos at(4, 0),
          coord "c" (.between (anchor "A" .north) "B" (1 / 4))] "c" ==
          some (.exact ⟨(1, 0), ⟨0, ⟨0, [(1, 3 / 4)]⟩⟩⟩) &&
        centerOf [coord "c" (.corner at(1, 2) at(3, 4))] "c" == some (.exact ⟨(1, 4), 0⟩)),
    ("picture placement: left of, above and below a node",
      let es : List (Elem Rat) := [node "A" "a", node "L" "l" |>.leftOf "A" 2,
        node "U" "u" |>.aboveOf "A" 3, node "D" "d" |>.belowOf "A"]
      centerOf es "L" == some (.exact ⟨(-2, 0), 0⟩) && centerOf es "U" == some (.exact ⟨(0, 3), 0⟩)
        && centerOf es "D" == some (.exact ⟨(0, -1), 0⟩)),
    ("picture anchors: the base of the text is below the center of a tall text",
      (pullback.resolve stub).anchor? "C" .base ==
        some { world := (2, -1), page := (0, -5 / 2) }),
    ("picture geometry: a horizontal-then-vertical line, the far end of a segment, fractions kept",
      (Path.segs [.move ((0 : Rat), (0 : Rat)), .hv (2, 2)]).meets?
          (.segs [.move (1, -1), .line (1, 1)]) == some [(1, 0)] &&
        (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (1, 0)]).meets?
          (.segs [.move (2, -1), .line (2, 1)]) == some [] &&
        (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (4, 0)]).pointAt? 2 == some (4, 0) &&
        (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (4, 0)]).pointAt? (-1) == some (0, 0) &&
        circumcenter ((1, 1) : QPoint) (7, 1) (5, 6) == (4, 27 / 10)),
    ("picture scalar: zero is not positive, and the directions of a sixth and three eighths",
      !Scalar.pos (⟨0, 0⟩ : Exact.QSqrt 2) && Scalar.pos (⟨-1, 1⟩ : Exact.QSqrt 2) &&
        (Scalar.unit? (1 / 6) : Option (Exact.QSqrt 3 × Exact.QSqrt 3)) ==
          some (⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩) &&
        (Scalar.unit? (3 / 8) : Option (Exact.QSqrt 2 × Exact.QSqrt 2)) ==
          some (⟨0, -1 / 2⟩, ⟨0, 1 / 2⟩)),
    ("picture Boolean: a clockwise clip polygon, the two lobes of an exclusion, nested disks",
      Boolean.convexInter [p0, (4, 0), (4, 4), (0, 4)] [(2, 6), (6, 6), (6, 2), (2, 2)] ==
          Boolean.convexInter [p0, (4, 0), (4, 4), (0, 4)] [(2, 2), (6, 2), (6, 6), (2, 6)] &&
        Boolean.diskDisk? .xor p0 (5, 0) (6, 0) (11, 0) ==
          some (.segs [.move (3, 4), .arc (0, 0) (3, -4) true, .arc (6, 0) (3, 4) false, .close,
            .move (3, -4), .arc (6, 0) (3, 4) true, .arc (0, 0) (3, -4) false, .close]) &&
        Boolean.diskDisk? .inter p0 (5, 0) (1, 0) (2, 0) == some (.segs [.circle (1, 0) (2, 0)]) &&
        Boolean.diskDisk? .union p0 (5, 0) (1, 0) (2, 0) == some (.segs [.circle (0, 0) (5, 0)]) &&
        Boolean.diskDisk? .inter (1, 0) (2, 0) p0 (5, 0) == some (.segs [.circle (1, 0) (2, 0)])),
    ("picture reason: an edge to a floating node, and an anchor of a floating node, are floating",
      reasonsOf [node "A" "a", node "B" "b" |>.pos (.polar at(0, 0) 3 (deg 30)), arrow "A" "B",
          coord "N" (anchor "B" .north)] == [[.turn], [.turn], [.turn]] &&
        reasonsOf [node "B" "b" |>.pos (.polar at(0, 0) 3 (deg 30)),
          segment (.border "B" at(9, 9)) at(1, 1)] == [[.turn], [.turn]] &&
        reasonsOf [node "A" "a", node "B" "b" |>.pos at(4, 0),
          coord "f" (.foot (.border "A" "B") at(0, 1) at(4, 1))] == [[.derived]]),
    ("picture names: the bytes of an id are the bytes of its segments joined with the separator",
      nameBytes (joinId "w" "outline") == joinBytes [nameBytes "w", nameBytes "outline"] &&
        nameBytes (joinId (joinId "été" "#3") "x") ==
          joinBytes [nameBytes "été", nameBytes "#3", nameBytes "x"] &&
        nameBytes (joinId "" "A") == joinBytes [nameBytes "A"] &&
        nameBytes (labelId "w.A" 2) == joinBytes [nameBytes "w", nameBytes "A", nameBytes "#l2"]
        && nameBytes (({} : Where).idOf "" 7) == nameBytes "#7"),
    ("picture floating field: a mark of a right angle is not checked in floating point",
      let A : Float × Float := (0.1, 0.7)
      let B : Float × Float := (3.3, 1.9)
      let C : Float × Float := (1.7, 4.1)
      ({ elems := [rightAngle (.pt C) (.pt (foot C A B)) (.pt B)] } : Picture Float).problems
        == []),
    ("picture limit: 256 scopes are resolved, 257 are not",
      (deepPicture 256).problems.isEmpty && (deepPicture 257).problems.length == 1),
    ("picture order: inside a layer, the drawing order is the order of the picture",
      (({ elems := [dot at(0, 0) |>.named "a", dot at(0, 0) |>.named "b" |>.onLayer .background,
          dot at(0, 0) |>.named "c", dot at(0, 0) |>.named "d" |>.onLayer .background,
          dot at(0, 0) |>.named "e" |>.onLayer .foreground, dot at(0, 0) |>.named "f"] }
        : Picture Rat).drawOrder stub).map (·.id) == ["b", "d", "a", "c", "f", "e"])]

/-- The checks of the interface, of the problems that were silent, of the lookup rule and of the
data that the range needs: each failed, or did not compile, before its change. -/
def interfaceChecks : Array (String × Bool) :=
  let q2 : Picture (Exact.QSqrt 2) :=
    { elems := [node "P" "p", node "A" "a" |>.rightOf "P" 2,
        segment at(0, 0) at(1, 1 / 2) |>.rotate (deg 45), draw (Path.disk at(0, 0) 1.5)] }
  let lensPlan := lens.plan
  #[("interface: numerals are numbers of a picture over ℚ(√2)",
      q2.problems == [] && q2.inexact == [] &&
        q2.plan.center? "A" == some (.exact ⟨(⟨2, 0⟩, ⟨0, 0⟩), 0⟩)),
    ("interface: a disk about a named node, a region without a line, a move and a nudge",
      problemsOf [node "A" "a", draw (Path.disk "A" 5), disk "A" 2] == [] &&
        ({ elems := [node "A" "a", draw (Path.disk "A" 5) |>.named "d"] }
          : Picture Rat).plan.pathOf? "d" ==
          some (.segs [.circle (.exact ⟨(0, 0), 0⟩) (.exact ⟨(5, 0), 0⟩)]) &&
        ((({ elems := [fill (Path.rect at(0, 0) at(1, 1)), rect at(0, 0) at(1, 1) |>.noStroke,
            rect at(0, 0) at(1, 1) |>.strokeOpacity (1 / 2)] } : Picture Rat).plan.marks).map
          fun mk => (mk.style.stroked, mk.style.width, mk.style.strokeOpacity)) ==
          [(some false, none, none), (some false, none, none), (none, none, some (1 / 2))] &&
        centerOf [coord "c" (.nudge (.shift at(1, 1) (2, 0)) (3, 4))] "c" ==
          some (.exact ⟨(3, 1), ⟨⟨3, []⟩, ⟨4, []⟩⟩⟩)),
    ("interface: a problem is told with the kind, the name and the text of its element",
      ({ elems := [node "A" "$a$", arrow "A" "B" |>.label "$f$", dot at(0, 0) |>.bend] }
        : Picture Rat).problemTexts ==
        ["the path #1 (\"$f$\") refers to B, which no element names",
          "bend does not apply to the node #2"]),
    ("silent no more: a small picture, a node shape and an anchor that the picture does not have",
      problemsOf [rect at(0, 0) at(1, 1) |>.pattern (.tile "nosuch")] ==
          [.undefined "#0" "small picture" "nosuch"] &&
        problemsOf [node "A" "a" |>.shape (.named "blob")] ==
          [.undefined "A" "node shape" "blob"] &&
        problemsOf [node "N" "n", coord "c" (anchor "N" (.named "typo"))] ==
          [.undefined "c" "anchor" "typo"] &&
        problemsOf [dot at(0, 0) |>.decorate { kind := .markings [(1 / 2, .pic "none")] }
          |>.named "d"] == [.misused "d" "the style of a path"]),
    ("silent no more: a named style that a scope makes refer to itself",
      let used : Elem Rat := segment at(0, 0) at(1, 0) |>.use "a"
      problemsOf [used.restyle "a" { use := ["a"] }] == [.styleCycle "a"] &&
        problemsOf [used.restyle "a" { use := ["thick"] }] == []),
    ("lookup: a reference means the same element wherever it stands in its scope",
      problemsOf [node "A" "top", scope [coord "c" "A", node "A" "in" |>.pos at(5, 5)]
          |>.named "w"] == [.forwardReference "w.c" "A"] &&
        centerOf [node "A" "top", scope [node "A" "in" |>.pos at(5, 5), coord "c" "A"]
          |>.named "w"] "w.c" == some (.exact ⟨(5, 5), 0⟩) &&
        centerOf [node "A" "top" |>.pos at(1, 1), scope [coord "c" "A"] |>.named "w"] "w.c" ==
          some (.exact ⟨(1, 1), 0⟩) &&
        problemsOf [dot at(0, 0), dot "#0"] == [.badName "#1" "#0"]),
    ("data: the styles of every node, every path and every edge, of the picture and of a scope",
      let pic : Picture Rat :=
        { styles := [("every node", { shape := some .circle }),
            ("every path", { width := some 2 }), ("every edge", { stroke := some (.accent 4) })]
          elems := [node "A" "a", segment at(0, 0) at(1, 0), edge "A" at(9, 0),
            scope [node "B" "b", node "C" "c" |>.shape .ellipse]
              |>.restyle "every node" { shape := some .rect }] }
      pic.problems == [] &&
        (pic.plan.marks.map fun mk => (mk.style.shape, mk.style.width, mk.style.stroke)) ==
          [(some .circle, none, none), (none, some 2, none), (none, some 2, some (.accent 4)),
            (some .rect, none, none), (some .ellipse, none, none)] &&
        (pic.plan.marks.head?.map fun mk => match mk.shape with
          | .node _ b sh .. => (sh, b.spec.shape) == (NodeShape.circle, NodeShape.circle)
          | _ => false) == some true),
    ("data: the point of a Bézier curve at a parameter, and all the meeting points of two paths",
      Geo.quadPoint ((0, 0) : QPoint) (1, 2) (2, 0) (1 / 2) == (1, 1) &&
        Geo.cubicPoint ((0, 0) : QPoint) (0, 3) (3, 3) (3, 0) (1 / 2) == (3 / 2, 9 / 4) &&
        Geo.cubicPoint ((0, 0) : QPoint) (0, 3) (3, 3) (3, 0) 0 == (0, 0) &&
        lensPlan.meets? "a" "b" == some [(3, 4), (3, -4)] && lensPlan.meets? "a" "X" == none &&
        ({ elems := [circle at(0, 0) at(5, 0) |>.named "c",
            polygon [at(-3, -4), at(3, -4), at(3, 4), at(-3, 4)] |>.named "s"] }
          : Picture Rat).plan.meets? "c" "s" == some [(3, 4), (-3, 4), (-3, -4), (3, -4)]),
    ("meets: the meeting points of a pair of paths are computed once, and each use reads them",
      let es : List (Elem Rat) :=
        [draw (Path.disk at(0, 0) 5) |>.named "a", draw (Path.disk at(6, 0) 5) |>.named "b",
          coord "X" (.meet "a" "b"), coord "Y" (.meet "a" "b" 1),
          scope [coord "Z" (.between (.meet "a" "b") (.meet "b" "a" 1) (1 / 2))] |>.named "s",
          node "N" "n" |>.pos (.meet "a" "b" 1),
          circle at(0, 0) at(5, 0) |>.named "c",
          polygon [at(-3, -4), at(3, -4), at(3, 4), at(-3, 4)] |>.named "q",
          node "P" "p" |>.pos (.meet "c" "q"),
          coord "Q" (.between (.meet "q" "c") (.meet "c" "q") 0)]
      let st := Elem.resolveListInto ({ elems := es } : Picture Rat).rootCtx 0 es {}
      st.meets.map (·.1) == [("q", "c"), ("c", "q"), ("b", "a"), ("a", "b")] &&
        centerOf es "P" == some (.exact ⟨(3, 4), 0⟩) &&
        centerOf es "Q" == some (.exact ⟨(-3, -4), 0⟩) &&
        (st.meets.lookup ("a", "b")).map (fun r => match r with
          | .ok xs => xs
          | .error _ => []) == some [(3, 4), (3, -4)] &&
        centerOf es "X" == some (.exact ⟨(3, 4), 0⟩) &&
        centerOf es "Y" == some (.exact ⟨(3, -4), 0⟩) &&
        centerOf es "s.Z" == some (.exact ⟨(3, 0), 0⟩) &&
        centerOf es "N" == some (.exact ⟨(3, -4), 0⟩) && problemsOf es == []),
    ("geometry: a construction without a result gives no point",
      Geo.circumcenter? ((0, 0) : QPoint) (1, 1) (2, 2) == none &&
        Geo.circumcenter? ((0, 0) : QPoint) (6, 0) (4, 5) == some (3, 17 / 10) &&
        Geo.orthocenter? ((0, 0) : QPoint) (1, 1) (2, 2) == none &&
        Geo.foot? ((1, 1) : QPoint) (0, 0) (0, 0) == none &&
        Geo.foot? ((4, 5) : QPoint) (0, 0) (6, 0) == some (4, 0) &&
        Geo.reflectLine? ((4, 5) : QPoint) (0, 0) (0, 0) == none &&
        Geo.reflectLine? ((4, 5) : QPoint) (0, 0) (6, 0) == some (4, -5)),
    ("data: a part of the text of a node is reached by the id of the node and its name",
      let pic : Picture Rat := { elems := [node "A" "$x + y$" |>.part "x" { opacity := some 1 }] }
      let red : StyleDelta := { stroke := some (.accent 1) }
      ((pic.modifyPart "A" "x" fun d => red.over d).find? "A") ==
          some (node "A" "$x + y$" |>.part "x" { opacity := some 1, stroke := some (.accent 1) })
        && ((pic.modifyPart "A" "y" fun d => red.over d).find? "A") ==
          some (node "A" "$x + y$" |>.part "x" { opacity := some 1 } |>.part "y" red) &&
        pic.partIds == ["A.x"])]

/-- The checks of the parts that resolution is made from: linear forms, the table of names, changes
of style, square roots, and the construction of points. -/
def partChecks : Array (String × Bool) :=
  let env : Nat → Rat := fun a => 7 * a + 3 / 2
  let x : Lin := Lin.ofRat 2 + Lin.atom 1 + Lin.smul 3 (Lin.atom 4)
  let y : Lin := Lin.ofRat (1 / 2) - Lin.smul 3 (Lin.atom 4) + Lin.atom 2
  let p : Page := ⟨x, y⟩
  let q : Page := ⟨y, x⟩
  let a : StyleDelta := { stroke := some (.accent 1) }
  let b : StyleDelta := { stroke := some (.accent 2), width := some 3 }
  let c : StyleDelta := { width := some 4, opacity := some (1 / 2) }
  let keys := ["A", "B", "AB", "été", ""].map keyOf
  let t := keys.foldl (fun t k => t.insert k k.length) (Trie.nil : Trie Nat)
  let A : QPoint := (1, 2)
  let B : QPoint := (7, 5)
  let P : QPoint := (2, 9)
  let F := foot P A B
  #[("parts: the value of a sum, a difference, a multiple and an opposite of linear forms",
      (x + y).eval env == x.eval env + y.eval env && (x - y).eval env == x.eval env - y.eval env &&
        (Lin.smul (2 / 3) x).eval env == 2 / 3 * x.eval env && (-x).eval env == -x.eval env &&
        (x - x) == 0 && x.eval env == 2 + env 1 + 3 * env 4 &&
        (p + q).eval env == ((p.eval env).1 + (q.eval env).1, (p.eval env).2 + (q.eval env).2) &&
        (p - q).eval env == ((p.eval env).1 - (q.eval env).1, (p.eval env).2 - (q.eval env).2)),
    ("parts: the table of names gives the value of each key, and a first value stays",
      keys.all (fun k => t.find? k == some k.length) && t.find? (keyOf "BA") == none &&
        (t.insert (keyOf "B") 99).find? (keyOf "B") == some 99 &&
        (t.insertNew (keyOf "B") 99) == t && (t.insertNew (keyOf "C") 9).find? (keyOf "C") == some 9
        && (t.map (· + 1)).find? (keyOf "A") == some ((keyOf "A").length + 1)),
    ("parts: a change of style wins over its base, the empty change changes nothing",
      a.over b == { stroke := some (.accent 1), width := some 3 } && a.over {} == a &&
        ({} : StyleDelta).over a == a && (a.over b).over c == a.over (b.over c)),
    ("parts: square roots of whole numbers and of rationals",
      (List.range 200).all (fun n => natSqrt n * natSqrt n ≤ n &&
        n < (natSqrt n + 1) * (natSqrt n + 1)) && ratSqrt? (49 / 4) == some (7 / 2) &&
        ratSqrt? 2 == none && ratSqrt? (-1) == none && deg 90 == 1 / 4),
    ("parts: a foot, a reflection, a point between, and the point where two lines meet",
      vcross (vsub B A) (vsub F A) == 0 && vdot (vsub P F) (vsub B A) == 0 &&
        vsub (reflectLine P A B) F == vsub F P && vsub (reflectPoint P A) A == vsub A P &&
        between A B 0 == A && between A B 1 == B &&
        (lineMeet? A B P (0, 0)).any fun m =>
          vcross (vsub B A) (vsub m A) == 0 && vcross P m == 0),
    ("parts: a line and a circle, and two circles, meet in at most two points",
      (lineCircle? ((-9, 0) : QPoint) (9, 0) (0, 0) 25) == some [(-5, 0), (5, 0)] &&
        (lineCircle? ((-9, 5) : QPoint) (9, 5) (0, 0) 25) == some [(0, 5)] &&
        (lineCircle? ((-9, 6) : QPoint) (9, 6) (0, 0) 25) == some [] &&
        (circleCircle? ((0, 0) : QPoint) 25 (6, 0) 25) == some [(3, 4), (3, -4)]),
    ("parts: a node keeps the anchor that is placed at its point",
      (({ elems := [node "A" "a" |>.pos at(1, 2) .southEast] } : Picture Rat).plan.mark? "A").map
        (fun mk => match mk.shape with
          | .node (.exact p) _ _ _ an => p.world == (1, 2) && an == Anchor.southEast
          | _ => false) == some true)]

/-- The checks of the rule of conventions, of positions along a path, of transformations of an
element with named ends, and of the floating parts that had no check. -/
def ruleChecks : Array (String × Bool) :=
  let ab : List (Elem Rat) := [node "A" "a", node "B" "b" |>.pos at(4, 0)]
  let cs : List (Elem Rat) := [coord "a" at(0, 0), coord "b" at(2, 0)]
  let cut : Coord Rat := .border "A" "B"
  let cutB : Coord Rat := .border "B" "A"
  let far : Coord Rat := .polar at(0, 0) 1 (deg 30)
  let sq : Path (Coord Rat) := Path.rect at(0, 0) at(1, 1)
  let moved := "a transformation (a named end is not an exact position)"
  let outline := "a transformation (the element takes its outline from named elements)"
  #[("rule: what is computed from a point that the renderer gives is floating",
      ([draw (Path.start at(1, 0) |>.arcBy cut (1 / 4) |>.lineTo at(5, 5)),
        draw (Path.start at(1, 0) |>.arcTo at(0, 0) cut),
        draw (Path.start at(1, 0) |>.arcTo cut at(0, 3)),
        circle cut at(1, 0), circle at(1, 0) cut, ellipse at(0, 0) cut at(0, 1),
        ellipse cut at(1, 0) at(0, 1), ellipse at(0, 0) at(1, 0) cut,
        draw (Path.start at(0, 3) |>.quadTo cut at(3, 3)),
        draw (Path.start at(0, 3) |>.cubicTo cut at(1, 1) at(3, 3)),
        draw (Path.start at(0, 3) |>.cubicTo at(1, 1) cut at(3, 3)),
        draw (Path.start at(0, 3) |>.conicTo cut at(3, 3) 1),
        draw (Path.start cut |>.hvTo at(3, 3)), draw (Path.start at(3, 3) |>.hvTo cut),
        draw (Path.start cut |>.vhTo at(3, 3)), draw (Path.start at(3, 3) |>.vhTo cut),
        draw (Path.start at(3, 3) |>.lineTo cut |>.arcBy at(3, 2) (1 / 4)),
        draw (Path.start at(3, 3) |>.lineTo cut |>.arcTo at(3, 2) at(5, 2)),
        draw (Path.start at(0, 3) |>.cubicTo (.nudge cut (3, 0)) at(1, 1) at(3, 3)),
        draw (Path.start cut |>.cubicTo at(1, 1) (.border "B" at(9, 9)) cutB),
        node "C" "c" |>.shape .circle |>.pos at(0, 0) (.angle (1 / 8))].map fun e =>
          reasonsOf (ab ++ [e])).all (· == [[.derived]])),
    ("rule: an end of an edge, a marker and a label at a point that the renderer gives stay",
      ([segment cut cutB, arrow "A" "B" |>.bend, polyline [cut, at(2, 3), cutB],
        polygon [cut, at(2, 3), at(1, 3)], dot cut, dot (.nudge cut (3, 0)),
        node "L" "l" |>.pos cut, node "L" "l" |>.pos cut .north, loop "A",
        draw (Path.start cut |>.outInTo at(3, 3) 0 (1 / 2)),
        draw (Path.start at(3, 3) |>.outInTo cut 0 (1 / 2)),
        draw (Path.start cut |>.outInTo cutB (1 / 4) (1 / 4)),
        draw (Path.start cut |>.lineTo at(3, 3) |>.arcBy at(3, 2) (1 / 4)),
        draw (Path.start (.nudge cut (3, 0)) |>.cubicTo at(1, 1) (.nudge cutB (0, 3)) cutB),
        draw (Path.start cut |>.quadTo at(1, 1) cutB),
        arrow "A" "B" |>.label "f", arrow "A" "B" |>.bend |>.label "f"].map fun e =>
          reasonsOf (ab ++ [e])).all (· == []) &&
        reasonsOf [draw (Path.start at(1, 0) |>.arcBy (.nudge at(0, 0) (3, 0)) (1 / 4)),
          draw (Path.start at(1, 0) |>.arcTo (.nudge at(0, 0) (3, 0)) at(0, 1)),
          draw (Path.start at(1, 0) |>.arcTo at(0, 0) (.nudge at(0, 1) (3, 0))),
          draw (Path.start at(1, 0) |>.arcBy at(0, 0) (deg 30) |>.outInTo at(2, 2) 0 (1 / 4))] ==
          [[.mixed], [.mixed], [.mixed], [.turn, .derived]] &&
        reasonsOf [state "Q" "q", node "S" "s" |>.beside "Q" .aboveRight 10] == [] &&
        reasonsOf [node "Q" "q", state "S" "s" |>.beside "Q" .aboveRight 10] == [[.derived]] &&
        (({ elems := ab ++ [dot cut] } : Picture Rat).plan.mark? "#2").map (fun mk =>
          match mk.shape with
          | .node (.deferred why ..) .. => why == .border
          | _ => false) == some true),
    ("rule: a point between two cuts, and what is put there or fits around it, are floating",
      floatingIds (ab ++ [coord "M" (.between cut cutB (1 / 2)), dot "M", coord "X" cut,
        fit "box" ["X"], fit "g" ["box"], dot (.anchor "box" .north),
        coord "F" far, fit "h" ["F"], fit "k" ["h"], dot (.anchor "h" .north)]) ==
        ["#3", "box", "g", "#7", "h", "k", "#11", "M", "F"] &&
        reasonsOf [coord "F" far, fit "h" ["F"], dot (.anchor "h" .north)] ==
          [[.turn], [.turn], [.turn]]),
    ("along: a position at a fraction of a path is exact on a line, and floating by a length",
      floatingIds (ab ++ [arrow "A" "B" |>.bend |>.label "f" .auto (1 / 4),
        segment at(0, 0) at(1, 1) |>.label "g" .auto (1 / 3),
        circle at(0, 0) at(1, 0) |>.label "h" .auto (1 / 4),
        circle at(0, 0) at(1, 0) |>.label "h" .auto (1 / 3),
        polyline [at(0, 0), at(1, 1), at(2, 0)] |>.label "x" .auto (1 / 3),
        polyline [at(0, 0), at(3, 4), at(6, 0)] |>.label "x" .auto (1 / 3),
        draw (Path.start at(0, 0) |>.quadTo at(1, 1) at(2, 0))
          |>.decorate { kind := .markings [(1 / 3, .tick)] },
        segment at(0, 0) at(2, 0) |>.decorate { kind := .markings [(1 / 3, .tick)] },
        polyline [cut, at(2, 3), cutB] |>.label "y" .auto (1 / 3),
        arrow "A" "B" |>.label "f" .auto (1 / 3) |>.label "g" .auto (2 / 3),
        segment at(0, 0) far |>.label "z",
        draw (Path.start at(0, 0) |>.bendTo at(2, 0)) |>.label "m",
        draw (Path.start at(0, 0) |>.bendTo at(2, 0)) |>.label "m" .auto (1 / 4),
        loop "A" |>.label "l", arrow "A" at(3, 3) |>.bend |>.label "n" .auto (1 / 4),
        arrow at(3, 3) "A" |>.bend |>.label "n" .auto (1 / 4),
        segment at(0, 0) at(2, 0) |>.decorate { kind := .markings [(1 / 3, .tick)] }
          |>.clip sq]) ==
        ["#5.#l0", "#6.#l0", "#8", "#12", "#12.#l0", "#14.#l0"] &&
        reasonsOf (ab ++ [draw (Path.start cut |>.lineTo far |>.lineTo at(1, 1)) |>.label "w"]) ==
          [[.turn], [.turn]] &&
        reasonsOf [draw (Path.start at(0, 0) |>.bendTo at(2, 0)) |>.label "m" .auto (1 / 4),
          segment at(0, 0) far |>.label "z",
          draw (Path.start at(0, 0) |>.quadTo at(1, 1) far)
            |>.decorate { kind := .markings [(1 / 3, .tick)] }] ==
          [[.length], [.turn], [.turn], [.turn]]),
    ("transform: a transformation of an element moves its ends that are given by names",
      shapesOf (cs ++ [segment "a" "b" |>.shift (0, 5)]) ==
          shapesOf (cs ++ [segment at(0, 5) at(2, 5)]) &&
        shapesOf (cs ++ [segment "b" at(1, 0) |>.rotate (1 / 4)]) ==
          shapesOf (cs ++ [segment at(0, 2) at(0, 1)]) &&
        shapesOf (cs ++ [segment "b" at(1, 0) |>.scale 2 |>.shift (0, 1)]) ==
          shapesOf (cs ++ [segment at(4, 1) at(2, 1)]) &&
        shapesOf (cs ++ [segment "b" at(1, 0) |>.shift (0, 1) |>.scale 2]) ==
          shapesOf (cs ++ [segment at(4, 2) at(2, 2)]) &&
        shapesOf [coord "a" at(2, 2), scope [segment "a" at(1, 0) |>.shift (0, 5)] |>.scale 2] ==
          shapesOf [coord "a" at(2, 2), segment at(2, 12) at(2, 10)] &&
        shapesOf [coord "a" at(2, 2), scope [segment "a" at(1, 0) |>.rotate (1 / 4)]
            |>.scaleXY 2 1 |>.shift (1, 0)] ==
          shapesOf [coord "a" at(2, 2), segment at(-3, 1 / 2) at(1, 1)] &&
        shapesOf (cs ++ [segment "b" at(1, 0) |>.shift (0, 1) |>.clip sq |>.scale 2]) ==
          shapesOf (cs ++ [segment at(4, 2) at(2, 2)]) &&
        shapesOf (cs ++ [segment "a" "b" |>.clip sq |>.clip sq |>.shift (0, 5)]) ==
          shapesOf (cs ++ [segment at(0, 5) at(2, 5)]) &&
        shapesOf [coord "a" at(2, 2), scope [segment "a" at(1, 0) |>.shift (0, 5)]
            |>.rotate (1 / 4)] ==
          shapesOf [coord "a" at(2, 2), segment at(-3, 2) at(-5, 1)] &&
        centerOf (ab ++ cs ++ [node "X" "x" |>.pos "b" |>.placedAt (.anchor "A" .north)]) "X" ==
          centerOf (ab ++ cs ++ [node "X" "x" |>.pos (.shift (.anchor "A" .north) (2, 0))]) "X" &&
        centerOf (ab ++ cs ++ [scope [node "X" "x" |>.pos "b" |>.shift (0, 1)]
          |>.placedAt (.anchor "A" .north)]) "X" == some (.exact ⟨(2, 1), 0⟩) &&
        centerOf (ab ++ cs ++ [scope [node "X" "x" |>.pos "b" |>.clip sq |>.shift (0, 1)]
          |>.placedAt (.anchor "A" .north)]) "X" == some (.exact ⟨(2, 1), 0⟩) &&
        centerOf (ab ++ cs ++ [node "X" "x" |>.pos "b" |>.shift (0, 1) |>.clip sq
            |>.placedAt (.anchor "A" .north)]) "X" ==
          centerOf (ab ++ cs ++ [node "X" "x" |>.pos (.shift (.anchor "A" .north) (2, 1))]) "X" &&
        centerOf (ab ++ [node "X" "x" |>.rightOf "B" |>.shift (0, 1)]) "X" ==
          some (.exact ⟨(5, 1), 0⟩) &&
        centerOf (cs ++ [node "X" "x" |>.pos "b" |>.placedAt at(1, 1)]) "X" ==
          some (.exact ⟨(3, 1), 0⟩) &&
        centerOf (ab ++ [node "D" "" |>.pos (.anchor "A" .north) |>.shift (1, 0)]) "D" ==
          centerOf (ab ++ [node "D" "" |>.pos (.shift (.anchor "A" .north) (1, 0))]) "D" &&
        problemsOf (ab ++ cs ++ [segment "a" "b" |>.shift (0, 5),
          node "X" "x" |>.rightOf "B" |>.shift (0, 1)]) == []),
    ("transform: the meeting point and the point along a named path move with the element",
      let ls : List (Elem Rat) :=
        [segment at(0, 0) at(2, 0) |>.named "l", segment at(1, -1) at(1, 1) |>.named "m"]
      shapesOf (ls ++ [segment (.along "l" (1 / 4)) (.meet "l" "m") |>.shift (0, 5)]) ==
          shapesOf (ls ++ [segment at(1 / 2, 5) at(1, 5)]) &&
        problemsOf (ls ++ [segment (.along "l" (1 / 4)) (.meet "l" "m") |>.shift (0, 5)]) == []),
    ("transform: the clip of an element moves with it, its named ends too",
      (({ elems := cs ++ [segment "a" "b" |>.clip (Path.rect "a" at(1, 1)) |>.shift (0, 5)] }
          : Picture Rat).plan.groups.map (·.clip)) ==
        (({ elems := cs ++ [segment "a" "b" |>.clip (Path.rect at(0, 0) at(1, 1))
          |>.shift (0, 5)] } : Picture Rat).plan.groups.map (·.clip)) &&
        shapesOf (cs ++ [segment "a" "b" |>.clip sq |>.shift (0, 5)]) ==
          shapesOf (cs ++ [segment at(0, 5) at(2, 5)])),
    ("transform: an end that the renderer gives cannot be moved: a problem, told once",
      problemsOf (ab ++ [arrow "A" "B" |>.shift (0, 5)]) == [.misused "#2.#0" moved] &&
        reasonsOf (ab ++ [arrow "A" "B" |>.shift (0, 5)]) == [[.unresolved]] &&
        reasonsOf (cs ++ [segment "a" "b" |>.rotate (deg 30)]) == [[.turn, .unresolved]] &&
        problemsOf [coord "c" "nowhere", segment "c" at(1, 1) |>.shift (0, 5)] ==
          [.unknownName "c" "nowhere"] &&
        problemsOf (ab ++ [segment (.anchor "A" (.angle (1 / 8))) at(1, 1) |>.scale 2]) ==
          [.misused "#2.#0" moved] &&
        problemsOf (ab ++ [coord "F" far, segment "F" at(1, 1) |>.shift (0, 5)]) ==
          [.misused "#3.#0" moved] &&
        problemsOf (cs ++ [segment "a" "b" |>.rotate (deg 30)]) == [.misused "#2.#0" moved] &&
        problemsOf (cs ++ [segment at(0, 0) at(1, 1) |>.rotate (deg 30)]) == [] &&
        problemsOf (cs ++ [segment "a" "nowhere" |>.shift (0, 5)]) ==
          [.unknownName "#2.#0" "nowhere"] &&
        problemsOf (cs ++ [segment (.polar "a" 1 (deg 30)) at(1, 1) |>.shift (0, 5)]) ==
          [.misused "#2.#0" moved] &&
        problemsOf (cs ++ [segment "a" far |>.shift (0, 5)]) == [] &&
        problemsOf (cs ++ [segment "a" "b" |>.bend |>.scaleXY 2 1]) == [.misused "#2.#0" moved] &&
        problemsOf (cs ++ [segment "a" "b" |>.bend |>.scale 2]) == [] &&
        problemsOf (cs ++ [node "X" "x" |>.shape .circle |>.pos "a" (.angle (1 / 8))
          |>.shift (0, 1)]) == [.misused "X" moved] &&
        problemsOf (cs ++ [node "X" "x" |>.shape .circle |>.pos at(0, 0) (.angle (1 / 8))
          |>.shift (0, 1)]) == [] &&
        problemsOf (ab ++ [fit "f" ["A", "B"] |>.shift (0, 1)]) == [.misused "f" outline] &&
        problemsOf (ab ++ [fit "f" ["A", "B"] |>.clip sq]) == [] &&
        problemsOf [circle at(0, 0) at(1, 0) |>.named "c", fill (.ofName "c") |>.shift (1, 0)] ==
          [.misused "#1.#0" outline] &&
        problemsOf [circle at(0, 0) at(1, 0) |>.named "c", fill (.ofName "c") |>.clip sq] == []),
    ("transform: in a scope that the author made and transformed, an element that takes a \
        location from a name outside the scope is misused; a name of the scope moves with it",
      let outside := fun (ps : List Problem) => ps.any fun p => match p with
        | .misused _ m => m == Impl.scopeName
        | _ => false
      outside (problemsOf (cs ++ [scope [segment "a" "b"] |>.shift (0, 5)])) &&
        outside (problemsOf (cs ++ [scope [scope [segment "a" "b"]] |>.clip sq |>.shift (0, 5)])) &&
        outside (problemsOf (ab ++ [scope [arrow "A" "B", fit "f" ["A", "B"]] |>.shift (0, 5)])) &&
        problemsOf [scope [coord "a" at(0, 0), coord "b" at(2, 0), segment "a" "b"] |>.named "s"
          |>.shift (0, 5)] == [] &&
        shapesOf [scope [coord "a" at(0, 0), coord "b" at(2, 0), segment "a" "b"] |>.named "s"
          |>.shift (0, 5)] == shapesOf [segment at(0, 5) at(2, 5)]),
    ("floating: the clip of a scope whose transformation the field does not hold",
      floatingIds [scope [segment at(0, 0) at(1, 1)] |>.clip sq |>.rotate (deg 31)] ==
        ["#0.#0", "#0"] &&
        floatingIds [scope [segment at(0, 0) at(1, 1)] |>.clip sq |>.rotate (1 / 4)] == [] &&
        floatingIds [circle at(0, 0) at(1, 0) |>.named "c",
          scope [segment at(0, 0) at(1, 1)] |>.clip (.ofName "c") |>.rotate (deg 31)] ==
          ["#1.#0", "#1"] &&
        floatingIds [circle at(0, 0) at(1, 0) |>.named "c",
          scope [segment at(0, 0) at(1, 1)] |>.clip (.ofName "c") |>.rotate (1 / 4)] == []),
    ("floating: an arc of a clip path, a curve with one unknown direction, a second operand",
      reasonsOf [segment at(0, 0) at(1, 1) |>.clip (Path.start at(1, 0)
          |>.arcBy at(0, 0) (deg 30) |>.lineTo at(0, 0) |>.close)] == [[.turn]] &&
        reasonsOf [draw (Path.start at(0, 0) |>.outInTo at(3, 4) (deg 30) (1 / 4)),
          draw (Path.start at(0, 0) |>.outInTo at(3, 4) (1 / 4) (deg 30)),
          draw (Path.start at(0, 0) |>.outInTo at(3, 4) (1 / 4) (1 / 2)),
          draw (sq ∪ (Path.start at(1, 0) |>.arcBy at(0, 0) (deg 30))),
          draw ((Path.start at(1, 0) |>.arcBy at(0, 0) (deg 30)) ∩ sq)] ==
          [[.turn], [.turn], [.turn], [.turn]] &&
        floatingIds [coord "X" far] == ["X"]),
    ("clip: a second clip of a scope is a second group around the first",
      (({ elems := [scope [dot at(0, 0)] |>.clip sq |>.clip (Path.rect at(0, 0) at(2, 2))] }
        : Picture Rat).plan.groups.map fun g => (g.id, g.clip.map (·.coords.length))) ==
        [("#0", some 4), ("#0.#0", some 4)] &&
        (({ elems := [scope [dot at(0, 0)] |>.clip sq |>.clip (Path.rect at(0, 0) at(2, 2))] }
          : Picture Rat).plan.groups.map fun g => g.clip.map (·.coords.getLast?)) ==
          [some (some (.exact ⟨(0, 2), 0⟩)), some (some (.exact ⟨(0, 1), 0⟩))]),
    ("meets: on a circle in a mirror image the meeting points come in the order of its sense",
      ({ elems := [scope [circle at(0, 0) at(5, 0) |>.named "c",
          polygon [at(-3, -4), at(3, -4), at(3, 4), at(-3, 4)] |>.named "q"]
            |>.reflect (0, 0) (1, 0) |>.named "s"] }
        : Picture Rat).plan.meets? "s.c" "s.q" == some [(3, -4), (-3, -4), (-3, 4), (3, 4)]),
    ("silent no more: a baseline that no element names, and an anchor that a shape does not have",
      ({ elems := ab, baseline := "nosuch" } : Picture Rat).problems ==
          [.unknownName "the baseline" "nosuch"] &&
        ({ elems := ab ++ [segment "A" "B" |>.named "p"], baseline := "p" }
          : Picture Rat).problems == [.wrongKind "the baseline" "p" "a node or a coordinate"] &&
        ({ elems := ab, baseline := "B" } : Picture Rat).problems == [] &&
        ({ elems := ab, baseline := "" } : Picture Rat).problems == [] &&
        problemsOf (ab ++ [node "N" "n" |>.pos cut, dot (.anchor "N" (.named "q"))]) ==
          [.undefined "#3" "anchor" "q"]),
    ("a modifier that does not apply, given twice, is told once",
      problemsOf [draw sq |>.pos at(0, 0) |>.pos at(1, 1)] == [.misused "#0" "a position"] &&
        problemsOf [draw sq |>.pos at(0, 0) |>.pin "p"] ==
          [.misused "#0" "a position", .misused "#0" "a pin"] &&
        problemsOf [scope [] |>.pos at(0, 0) |>.pos at(1, 1)] == [.misused "#0" "a position"]),
    ("page: the sum of two linear forms adds the coefficients of an atom that both have",
      Lin.atom 3 + Lin.atom 3 == ⟨0, [(3, 2)]⟩ &&
        Lin.atom 3 + Lin.atom 1 == ⟨0, [(1, 1), (3, 1)]⟩ &&
        Lin.atom 3 + Lin.smul (-1) (Lin.atom 3) == ⟨0, []⟩ &&
        Lin.atom 2 + (⟨5, [(1, 1), (2, 1), (4, 1)]⟩ : Lin) == ⟨5, [(1, 1), (2, 2), (4, 1)]⟩ &&
        (Lin.atom 2 + Lin.atom 2 + Lin.atom 7).eval (fun a => (a : Rat)) == 11),
    ("boolean: a polygon without an inside has the empty intersection with every polygon",
      let big : List QPoint := [(0, 0), (4, 0), (4, 4), (0, 4)]
      Boolean.convexInter [((0, 0) : QPoint), (1, 1)] big == [] &&
        Boolean.convexInter [((0, 0) : QPoint), (1, 1), (2, 2)] big == [] &&
        Boolean.convexInter [((1, 1) : QPoint), (2, 1), (2, 2)] big == [(1, 1), (2, 1), (2, 2)])]

/-- The checks. -/
def checks : Array (String × Bool) :=
  let p : QPoint := (0, 0)
  let q : QPoint := (4, 0)
  let r : QPoint := (4, 3)
  let unit : Path (Coord Rat) := Path.disk at(0, 0) 1
  let unit2 : Path (Coord (Exact.QSqrt 2)) := Path.disk at(0, 0) 1
  let image : Pixels := ⟨1, 1, ⟨#[0, 0, 0, 255]⟩⟩
  dataChecks ++ reviewChecks ++ survivorChecks ++ interfaceChecks ++ ruleChecks ++ partChecks ++
  (samples.map fun (name, pic) =>
    (s!"picture: {name} resolves without a problem or a floating part, and its marks have its ids",
      pic.problems.isEmpty && pic.inexact.isEmpty && (pic.marks stub).map (·.id) == pic.ids &&
        !pic.ids.isEmpty)).toArray ++
  #[("picture problem: a name that no element has",
      problemsOf [node "A" "A", arrow "A" "B"] == [.unknownName "#1" "B"]),
    ("picture problem: a name that only a later element has",
      problemsOf [arrow "A" "B", node "A" "A", node "B" "B"] ==
        [.forwardReference "#0" "A", .forwardReference "#0" "B"]),
    ("picture problem: a second element of one name, and the first keeps the name",
      problemsOf [node "A" "A", node "A" "B" |>.pos at(1, 1)] == [.duplicateName "A"] &&
        ({ elems := [node "A" "A", node "A" "B" |>.pos at(1, 1)] } : Picture Rat).plan.center? "A"
          == some (.exact ⟨(0, 0), 0⟩)),
    ("picture problem: a text that is not a name",
      problemsOf [node "a.b" "x"] == [.badName "#0" "a.b"] &&
        problemsOf [node "#x" "x"] == [.badName "#0" "#x"] &&
        problemsOf [segment "" at(0, 0)] == [.badName "#0" ""]),
    ("picture problem: a modifier that does not apply",
      problemsOf [dot p |>.bend] == [.misused "#0" "bend"] &&
        problemsOf [coord "c" p |>.dashed] == [.misused "c" "a style"]),
    ("picture problem: a reference to an element of the wrong kind",
      problemsOf [segment p q |>.named "s", dot "s"] ==
        [.wrongKind "#1" "s" "a node or a coordinate"]),
    ("picture problem: a false right-angle mark is refused, a true one is not",
      problemsOf [rightAngle p q r] == [] &&
        problemsOf [rightAngle q p r] == [.falseMark "#0" "a right angle"]),
    ("picture problem: an intersection that does not exist",
      problemsOf [draw (Path.disk at(0, 0) 5) |>.named "a",
          draw (Path.disk at(6, 0) 5) |>.named "b",
          coord "X" (.meet "a" "b" 2)] == [.noMeet "X" "a" "b" 2 2]),
    ("picture problem: parallel lines have no meeting point, and a line needs two points",
      problemsOf [coord "X" (.lineMeet p q at(0, 1) at(4, 1))] ==
          [.degenerate "X" "the lines are parallel"] &&
        problemsOf [coord "X" (.foot r p p)] == [.degenerate "X" "a line needs two points"]),
    ("picture problem: a named style that refers to itself",
      ({ elems := [], styles := [("a", { use := ["b"] }), ("b", { use := ["a"] }),
          ("c", { use := ["thick"] })] } : Picture Rat).problems ==
        [.styleCycle "a", .styleCycle "b"]),
    ("picture problem: a scope nested too deep is reported, and the picture is resolved",
      (deepPicture (maxDepth + 5)).problems.length == 1 &&
        (deepPicture maxDepth).problems.isEmpty && (deepPicture maxDepth).ids.length == 1),
    ("picture reason: a square root that the rationals do not hold; the field ℚ(√2) holds it",
      reasonsOf [draw unit |>.named "c", segment at(-1, -1) at(1, 1) |>.named "l",
          dot (.meet "c" "l")] == [[.root]] &&
        reasonsIn (Exact.QSqrt 2) [draw unit2 |>.named "c",
          segment (.pt (⟨-1, 0⟩, ⟨-1, 0⟩)) (.pt (⟨1, 0⟩, ⟨1, 0⟩)) |>.named "l",
          dot (.meet "c" "l")] == []),
    ("picture reason: an eighth of a turn is not rational; the field ℚ(√2) holds it",
      reasonsOf [dot at(1, 0) |>.rotate (deg 45)] == [[.turn]] &&
        reasonsIn (Exact.QSqrt 2) [dot (.pt (⟨1, 0⟩, ⟨0, 0⟩)) |>.rotate (deg 45)] == [] &&
        reasonsOf [dot (.polar p 1 (deg 30))] == [[.turn]] &&
        reasonsOf [dot (.polar p 1 (deg 90))] == []),
    ("picture reason: an intersection with a Bézier curve is floating",
      reasonsOf [draw (Path.start p |>.quadTo q r) |>.named "c", segment p r |>.named "l",
          dot (.meet "c" "l")] == [[.meet]]),
    ("picture reason: a position by the length of a curve is floating; on a segment it is exact",
      reasonsOf [draw (Path.start p |>.quadTo q r) |>.named "c", dot (.along "c" (1 / 2))] ==
          [[.length]] &&
        reasonsOf [segment p r |>.named "l", dot (.along "l" (1 / 2))] == [] &&
        ({ elems := [segment p r |>.named "l", coord "M" (.along "l" (1 / 2))] }
          : Picture Rat).plan.center? "M" == some (.exact ⟨(2, 3 / 2), 0⟩)),
    ("picture reason: a position on a path with rounded corners is on the line that is drawn, and \
        floating, also for a marking; a label is at the place on the path itself",
      let corner (r : Rat) : List (Elem Rat) :=
        [polyline [at(-2, 0), at(0, 0), at(0, 2)] |>.rounded r |>.named "l" |>.label "a",
          dot (.along "l" (1 / 2)) |>.named "d"]
      let marked (r : Rat) : List (Elem Rat) :=
        [polyline [at(-2, 0), at(0, 0), at(0, 2)] |>.rounded r |>.mapStyle fun s =>
          { s with decoration := some { kind := .markings [(1 / 2, .tick 4)] } }]
      -- the places of the label and of the dot on the page
      let places (r : Rat) : List Point :=
        let d := ({ elems := corner r } : Picture Rat).drawing {}
        d.items.toList.filterMap fun it =>
          if it.path then none
          else it.center.or (it.outline.bounds.map fun b => ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩)
      let moved := ((places 0).zip (places 30)).map fun (p, q) => q - p
      reasonsOf (corner 0) == [] && reasonsOf (corner 30) == [[.length]] &&
        reasonsOf (marked 0) == [] && reasonsOf (marked 30) == [[.length]] &&
        match moved with
        | [a, d] => a == ⟨0, 0⟩ && d.x < -5 && 5 < d.y
        | _ => false),
    ("picture reason: a raster, a declared illustration and floating numbers",
      reasonsOf [raster p q image] == [[.raster]] &&
        reasonsOf [dot p |>.illustration "a sketch"] == [[.declared "a sketch"]] &&
        reasonsIn Float [dot (.pt (0, 0))] == [[.floating], [.floating]] &&
        reasonsIn Float [coord "A" (.pt (1 / 3, 0))] == [[.floating]]),
    ("picture reason: an arc under a map that is not a similarity, and a foot between offsets",
      reasonsOf [draw (Path.start q |>.arcTo p r) |>.scaleXY 2 1] == [[.frame]] &&
        reasonsOf [draw (Path.start q |>.arcTo p r) |>.scale 2] == [] &&
        reasonsOf [node "A" "A", dot (.foot (anchor "A" .north) p q)] == [[.mixed]]),
    ("picture: an end of an arrow cut at the border of a node is not a floating part",
      reasonsOf [node "A" "A", node "B" "B" |>.rightOf "A", arrow "A" "B"] == []),
    ("picture: a name in a scope is under the scope's name, and is found from inside",
      problemsOf [scope [node "A" "A", arrow "A" at(9, 0)] |>.named "s", dot "s.A"] == [] &&
        problemsOf [scope [node "A" "A"] |>.named "s", dot "A"] == [.unknownName "#1" "A"]),
    ("picture: a reference to an element in a turned scope gives the turned position",
      ({ elems := [scope [coord "c" at(1, 0)] |>.rotate (1 / 4) |>.named "s",
          coord "d" (.shift "s.c" (1, 0))] } : Picture Rat).plan.center? "d" ==
        some (.exact ⟨(1, 1), 0⟩)),
    ("picture: a scope placed at a coordinate has its origin there",
      ({ elems := [node "A" "A" |>.pos at(2, 3), scope [coord "c" at(1, 0)] |>.placedAt "A"
          |>.named "s"] } : Picture Rat).plan.center? "s.c" == some (.exact ⟨(3, 3), 0⟩)),
    ("picture: a circle under a map that is not a similarity is an exact ellipse",
      (({ elems := [draw unit |>.scaleXY 2 1 |>.named "e"] } : Picture Rat).plan.marks.map
        (·.shape)) == [.path (.segs [.ellipse (.exact ⟨(0, 0), 0⟩) (.exact ⟨(2, 0), 0⟩)
          (.exact ⟨(0, 1), 0⟩)])]),
    ("picture: a mirror image turns a bend the other way",
      (({ elems := [draw (Path.start p |>.bendTo q (1 / 5)) |>.reflect (0, 0) (1, 0)] }
        : Picture Rat).plan.marks.map (·.shape)) ==
        [.path (.segs [.move (.exact ⟨(0, 0), 0⟩), .bend (.exact ⟨(4, 0), 0⟩) (-1 / 5)])]),
    ("picture: a named style changed in a scope changes that scope's elements only",
      ((rosette.resolve stub).mark? "w.outline").bind (·.style.stroke) == some (.accent 1) &&
        ((rosette.resolve stub).mark? "e.outline").bind (·.style.stroke) == some (.accent 0)),
    ("picture: the background layer is drawn first, and the drawing order is the marks",
      ((rosette.drawOrder stub).map (·.id)).head? == some "#4" &&
        (rosette.drawOrder stub).length == (rosette.marks stub).length),
    ("picture: an anchor of a node is its center moved on the page by its box",
      (pullback.resolve stub).anchor? "C" .north ==
          some { world := (2, -1), page := (0, 15 / 2) } &&
        (pullback.resolve stub).anchor? "C" .north ==
          (pullback.plan.anchor? "C" .north).map (SPos.apply (pullback.plan.env stub))),
    ("picture: the box of a node is its measured box, and of a polygon the box of its vertices",
      (pullback.resolve stub).box? "C" ==
          some ({ world := (2, -1), page := (-12, -15 / 2) },
            { world := (2, -1), page := (12, 15 / 2) }) &&
        (({ elems := [polygon [p, q, r] |>.named "t"] } : Picture Rat).resolve stub).box? "t" ==
          some ({ world := (0, 0) }, { world := (4, 3) }) &&
        (({ elems := [draw unit |>.named "c"] } : Picture Rat).resolve stub).box? "c" == none),
    ("picture: the circle of a state holds the box of its text",
      let b := nodeBox stub { shape := .circle, text := "abcd" }
      let w : Rat := 15
      let h : Rat := 15 / 2
      b.halfWidth == b.halfHeight && b.halfWidth * b.halfWidth ≥ w * w + h * h),
    ("picture: the map to the page of a picture with a view is exact",
      (({ elems := [], view := some ((0, 0), (4, 3)) } : Picture Rat).viewTransform?.map
          fun t => (t.apply (0, 3), t.apply (4, 0), t.apply (2, 1))) ==
        some ((0, 0), (360, 270), (180, 180)) &&
        ({ elems := [] } : Picture Rat).viewTransform?.isNone),
    ("picture: pictures are compared by value",
      decide (pullback = pullback) && decide (pullback ≠ automaton)),
    ("picture: an element is found and changed by its id, and a change of style keeps the ids",
      (pullback.find? "C").map (·.name) == some "C" &&
        (rosette.find? "w.outline").map (·.name) == some "outline" &&
        (pullback.find? "#4").isSome && (pullback.find? "Z").isNone &&
        (pullback.modify "C" (·.dashed)).ids == pullback.ids &&
        (pullback.modify "C" (·.dashed)) != pullback &&
        ((pullback.modify "C" (·.dashed)).find? "C") == (pullback.find? "C").map (·.dashed) &&
        (pullback.replace "C" (node "D" "$D$")).ids.contains "D"),
    ("picture: a named element keeps its id in a scope without a name",
      ({ elems := [scope [node "A" "A"], scope [scope [dot "A" |>.named "d"]]] }
        : Picture Rat).ids == ["A", "d"]),
    ("picture geometry: the meeting points of two circles, the left one first",
      circleCircle? ((0, 0) : QPoint) 25 (6, 0) 25 == some [(3, 4), (3, -4)] &&
        circleCircle? ((6, 0) : QPoint) 25 (0, 0) 25 == some [(3, -4), (3, 4)] &&
        circleCircle? ((0, 0) : QPoint) 1 (2, 0) 1 == some [(1, 0)] &&
        circleCircle? ((0, 0) : QPoint) 1 (3, 0) 1 == some [] &&
        circleCircle? ((0, 0) : QPoint) 1 (1, 0) 1 == none),
    ("picture geometry: the meeting points of a line and a circle, in the direction of the line",
      lineCircle? ((-10, 0) : QPoint) (10, 0) (0, 0) 25 == some [(-5, 0), (5, 0)] &&
        lineCircle? ((10, 0) : QPoint) (-10, 0) (0, 0) 25 == some [(5, 0), (-5, 0)] &&
        lineCircle? ((0, 5) : QPoint) (1, 5) (0, 0) 25 == some [(0, 5)] &&
        lineCircle? ((0, 6) : QPoint) (1, 6) (0, 0) 25 == some [] &&
        lineCircle? ((0, 0) : QPoint) (1, 1) (0, 0) 1 == none),
    ("picture geometry: tangent points, feet, reflections, centers and turns",
      tangentPoints? ((5, 0) : QPoint) (0, 0) 9 == some [(9 / 5, 12 / 5), (9 / 5, -12 / 5)] &&
        foot ((4, 5) : QPoint) (0, 0) (6, 0) == (4, 0) &&
        reflectLine ((4, 5) : QPoint) (0, 0) (6, 0) == (4, -5) &&
        reflectPoint ((4, 5) : QPoint) (1, 1) == (-2, -3) &&
        homothety ((1, 1) : QPoint) 2 (4, 5) == (7, 9) &&
        circumcenter ((0, 0) : QPoint) (6, 0) (4, 5) == (3, 17 / 10) &&
        centroid ((0, 0) : QPoint) (6, 0) (3, 9) == (3, 3) &&
        orthocenter ((0, 0) : QPoint) (6, 0) (4, 5) == (4, 8 / 5) &&
        lineMeet? ((0, 0) : QPoint) (2, 2) (0, 2) (2, 0) == some (1, 1) &&
        lineMeet? ((0, 0) : QPoint) (2, 2) (0, 1) (2, 3) == none &&
        quarterTurn 1 ((1, 1) : QPoint) (2, 1) == (1, 2) &&
        rotate? (1 / 2) ((1, 1) : QPoint) (2, 1) == some (0, 1) &&
        rotate? (1 / 8) ((0, 0) : QPoint) (1, 0) == none &&
        rotate? (1 / 8) (((⟨0, 0⟩, ⟨0, 0⟩) : Exact.QSqrt 2 × Exact.QSqrt 2)) (⟨1, 0⟩, ⟨0, 0⟩) ==
          some (⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩)),
    ("picture geometry: the meeting points of two paths are in the order of the first path",
      let a : Path QPoint := .segs [.circle (0, 0) (5, 0)]
      let sq : Path QPoint :=
        .segs [.move (-3, -4), .line (3, -4), .line (3, 4), .line (-3, 4), .close]
      a.meets? sq == some [(3, 4), (-3, 4), (-3, -4), (3, -4)] &&
        sq.meets? a == some [(-3, -4), (3, -4), (3, 4), (-3, 4)] &&
        (Path.segs [.move ((5 : Rat), (0 : Rat)), .arc (0, 0) (0, 5) true]).meets? sq ==
          some [(3, 4)] &&
        (Path.segs [.move ((5 : Rat), (0 : Rat)), .arc (0, 0) (0, 5) false]).meets? sq ==
          some [(3, -4), (-3, -4), (-3, 4)]),
    ("picture geometry: exact lengths, and points at a fraction of a length",
      (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (3, 4), .line (3, 0)]).lengths? ==
          some [⟨9, []⟩] &&
        (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (1, 1)]).lengths? == none &&
        (Path.segs [.circle ((0 : Rat), (0 : Rat)) (5, 0), .move (0, 0), .line (0, 2)]).lengths? ==
          some [⟨0, [(5, 1)]⟩, ⟨2, []⟩] &&
        (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (3, 4), .line (3, 0)]).pointAt? (2 / 3) ==
          some (3, 3) &&
        (Path.segs [.move ((0 : Rat), (0 : Rat)), .line (3, 4), .line (3, 0), .close]).pointAt?
          (7 / 12) == some (3, 2) &&
        (Path.segs [.circle ((0 : Rat), (0 : Rat)) (5, 0)]).pointAt? (1 / 4) == some (0, 5) &&
        (Path.segs [.circle ((0 : Rat), (0 : Rat)) (5, 0)]).pointAt? (1 / 8) == none),
    ("picture scalar: square roots and directions of the fields",
      ratSqrt? (25 / 36) == some (5 / 6) && ratSqrt? 2 == none && ratSqrt? (-4) == none &&
        natSqrt 1000000 == 1000 && natSqrt 999999 == 999 &&
        Scalar.sqrt? (⟨3, 2⟩ : Exact.QSqrt 2) == some ⟨1, 1⟩ &&
        Scalar.sqrt? (⟨8, 0⟩ : Exact.QSqrt 2) == some ⟨0, 2⟩ &&
        Scalar.sqrt? (⟨3, 0⟩ : Exact.QSqrt 2) == none &&
        ((⟨1, 1⟩ : Exact.QSqrt 2) / ⟨1, 1⟩) == ⟨1, 0⟩ &&
        (Scalar.unit? (deg 30) : Option (Exact.QSqrt 3 × Exact.QSqrt 3)) ==
          some (⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩) &&
        (Scalar.unit? (deg 30) : Option (Rat × Rat)) == none && deg 22.5 == 1 / 16),
    ("picture scalar: the floating directions are within 2⁻⁵⁰ of the unit circle",
      (List.range 97).all fun k =>
        match (Scalar.unit? ((k : Rat) / 97 - 1 / 3) : Option (Float × Float)) with
        | some (c, s) => (c * c + s * s - 1).abs < 1e-15
        | none => false),
    ("picture names: the ids of a valid name and of an element without a name",
      validSegment "q0" && !validSegment "" && !validSegment "a.b" && !validSegment "#1" &&
        validSegment "été" && joinId "" "A" == "A" && joinId "w" "outline" == "w.outline" &&
        positional 3 == "#3" && keyOf "w.outline" == Key.join (keyOf "w") (keyOf "outline") &&
        nameKey? "q0" == some (keyOf "q0")),
    ("picture Boolean: the lens of two disks is two arcs between the two meeting points",
      Boolean.diskDisk? .inter ((0, 0) : QPoint) (5, 0) (6, 0) (11, 0) ==
        some (.segs [.move (3, -4), .arc (0, 0) (3, 4) true, .arc (6, 0) (3, -4) true, .close])),
    ("picture Boolean: the intersection of two convex polygons, by exact clipping",
      Boolean.convexInter [((0, 0) : QPoint), (4, 0), (4, 4), (0, 4)]
          [(2, 2), (6, 2), (6, 6), (2, 6)] == [(2, 2), (4, 2), (4, 4), (2, 4)] &&
        Boolean.convexInter [((0, 0) : QPoint), (4, 0), (0, 4)] [(5, 5), (6, 5), (6, 6)] == []),
    ("picture: the modifiers of styles, nodes, paths and scopes apply without a problem",
      let all : List (Elem Rat) :=
        [ node "A" "A" |>.shape (.rounded 2) |>.innerSep 4 |>.outerSep 1 |>.minSize 20 10
            |>.textSize 9 |>.textInk .faint |>.textWidth 60 .center
            |>.part "x" { textInk := some (.accent 2) } |>.pin "note" .below |>.shadow,
          node "B" "B" |>.shape (.diamond 2) |>.aboveOf "A" |>.leftOf "A" 3,
          polygon [p, q, r] |>.tint |>.pattern (.bricks) |>.shade (.ball .ink) |>.evenOdd
            |>.rounded 2 |>.cap .round |>.join .miter (some 4) |>.opacity (1 / 2)
            |>.fillOpacity (1 / 4) |>.double |>.halo |>.dotted |>.dash (.dashDot .loose)
            |>.width 2 |>.thin |>.stroke (.mix .ink .page (1 / 3)),
          segment p q |>.tips { tail := [{ kind := .bar }], head := [{ kind := .stealth },
              { kind := .stealth, reversed := true, half := .left }] }
            |>.shorten 2 3 |>.trim 0 (1 / 2)
            |>.decorate { kind := .markings [(1 / 2, .tip {})], pre := 2 },
          edge "A" "B" |>.label "e" .right (sloped := true),
          grid (0, 0) (2, 2) (2, 2) |>.faint,
          ellipse p q at(0, 2) |>.shift (1, 1) |>.scale 2 |>.reflect (0, 0) (1, 1)
            |>.matrix 1 0 1 1 |>.clipOut (Path.rect p r) |>.groupOpacity (1 / 2)
            |>.named "g",
          angleMark q p r 2,
          disk at(1, 1) 2 |>.onLayer .foreground ]
      problemsOf all == [] &&
        (({ elems := all } : Picture Rat).plan.groups.map (·.clipInverse)) == [true]),
    ("picture property: random pictures resolve without a problem, with distinct ids",
      (List.range 60).all randomOk),
    ("picture hostile: a picture of 100,000 elements is resolved",
      let pic := longPicture 50000
      pic.problems.isEmpty && (pic.marks stub).length == 100000 && pic.ids.length == 100000 &&
        pic.inexact.isEmpty &&
        (pic.resolve stub).center? "n49999" == some (.exact { world := (49999, 0) }) &&
        (pic.find? "n49999").isSome && (pic.modify "n49999" (·.dashed)).ids.length == 100000),
    ("picture hostile: a nest of 10,000 scopes is resolved to the depth of the limit",
      let pic := deepPicture 10000
      pic.problems.length == 1 && (pic.marks stub).isEmpty && pic.ids.isEmpty &&
        (pic.find? "#0").isSome && (pic.modify "#0" (·.dashed)).elems.length == 1)]

/-- The checks that take a time: a picture of 100,000 elements is resolved in less than twenty
seconds. The size is read at run time, so that the compiler does not resolve the picture before
the clock starts. -/
def ioChecks : IO (Array (String × Bool)) := do
  let extra := if (← IO.getEnv "PILEAN_PICTURE_EXTRA").isSome then 1 else 0
  let t0 ← IO.monoMsNow
  let pic := longPicture (50000 + extra)
  let n := (pic.marks stub).length + pic.problems.length + pic.inexact.length
  let t1 ← if n == 100000 then IO.monoMsNow else pure (t0 + 1000000)
  IO.println s!"picture: 100,000 elements resolved in {t1 - t0} ms"
  return #[("picture hostile: 100,000 elements are resolved in less than twenty seconds",
    n == 100000 && t1 - t0 < 20000)]

end PILeanTest.PictureChecks
