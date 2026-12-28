/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Link

/-!
# Covering spaces

Four pictures of a covering space over its base, with the projection as an arrow down the page:

* `RoseCover`: a finite covering of a wedge of circles, given by a permutation of the sheets for
  each circle. It is the graph with an edge from `x` to `σ x` for each sheet `x` and each circle
  with the permutation `σ`.
* `circleCover n`: the connected covering of the circle with `n` sheets, as a curve that goes `n`
  times round.
* `drawHelix n`: the line over the circle, with `n` turns of the helix.
* `drawEvenlyCovered n`: a disk of the base with the `n` disks over it.

For a `RoseCover` the edges that are drawn are the lifts (`RoseCover.lifts`). The kernel decides
whether the data is a covering, whether it is connected, and which permutations of the sheets are
deck transformations, so whether it is regular. `circleCover n` is one closed
curve with exact stops over eight points of the circle. The other two pictures are illustrations of
their covering: only the number of their sheets or turns is data.

## Main definitions

* `RoseCover`, `RoseCover.IsCovering`, `connected`, `deck`, `regular`, `euler`, `rank`, `draw`,
  `drawSheetNames`, `tipsEarly`, `circleNames`.
* `RoseCover.isClear`, `RoseCover.autoBend`: no lift goes through the dot of a third sheet, and the
  bend that the drawing chooses for this.
* `circleCover`, `drawCircleCover`, `drawHelix`, `drawEvenlyCovered`.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

namespace Cubic

/-- Twelve directions of the length 1. -/
def directions : List QPoint :=
  [(1, 0), (0, 1), (-1, 0), (0, -1), (3 / 5, 4 / 5), (4 / 5, 3 / 5), (-3 / 5, 4 / 5),
    (-4 / 5, 3 / 5), (3 / 5, -4 / 5), (4 / 5, -3 / 5), (-3 / 5, -4 / 5), (-4 / 5, -3 / 5)]

/-- True if a line at the distance `r` from `p` has the four control points on its far side. -/
def beyond (z : Cubic) (p : QPoint) (r : Rat) : Bool :=
  directions.any fun u => r ≤ vdot u (vsub z.a p) && r ≤ vdot u (vsub z.c p) &&
    (r ≤ vdot u (vsub z.d p) && r ≤ vdot u (vsub z.b p))

/-- True if the parts of the curve, halved at most `n` times, are beyond a line at the distance `r`
from `p`. -/
def farFrom : Nat → Cubic → QPoint → Rat → Bool
  | 0, z, p, r => z.beyond p r
  | n + 1, z, p, r => z.beyond p r ||
    withReduced z.halves fun (y, z) => farFrom n y p r && farFrom n z p r

end Cubic

/-- A covering of a wedge of circles with the sheets `0, …, sheets - 1`: for each circle the list of
the ends of its lifts, so that the lift from the sheet `x` ends in the sheet number `x` of the
list. -/
structure RoseCover where
  /-- The number of sheets. -/
  sheets : Nat
  /-- The permutation of the sheets for each circle. -/
  perms : List (List Nat)
  /-- The places of the sheets in the picture. A sheet without a place is on a circle. -/
  points : List QPoint := []
  deriving DecidableEq, Repr, Inhabited

namespace RoseCover

/-- The end of the lift of the circle number `g` that starts in the sheet `x`. -/
def next (c : RoseCover) (g x : Nat) : Nat := (c.perms.getD g []).getD x 0

/-- The data is a covering: each list is a permutation of the sheets. -/
def IsCovering (c : RoseCover) : Prop :=
  0 < c.sheets ∧ ∀ p ∈ c.perms, p.length = c.sheets ∧ ∀ x ∈ List.range c.sheets, p.count x = 1

instance (c : RoseCover) : Decidable c.IsCovering :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ ∈ _, _ ∧ ∀ _ ∈ _, _))

/-- The edges of the covering graph: the number of the circle, the start and the end. -/
def lifts (c : RoseCover) : List (Nat × Nat × Nat) :=
  (List.range c.perms.length).flatMap fun g =>
    (List.range c.sheets).map fun x => (g, x, c.next g x)

/-- The images of the pairs `(x, y)` under all circles, in turn, added to the pairs when their first
number is new. -/
def spread (c : RoseCover) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  (ps.flatMap fun (x, y) =>
    (List.range c.perms.length).map fun g => (c.next g x, c.next g y)).foldl (init := ps)
      fun acc p => if (acc.map (·.1)).contains p.1 then acc else acc ++ [p]

/-- The map of the sheets that takes the sheet 0 to `y` and goes along the lifts, on the sheets that
the lifts reach from 0. -/
def along (c : RoseCover) (y : Nat) : List (Nat × Nat) :=
  (List.range c.sheets).foldl (fun ps _ => c.spread ps) [(0, y)]

/-- True if the covering space is connected: the lifts reach each sheet from the sheet 0. -/
def connected (c : RoseCover) : Bool := (c.along 0).length == c.sheets

/-- The deck transformations of a connected covering, as lists of the images of the sheets: the maps
that go along the lifts. -/
def deck (c : RoseCover) : List (List Nat) :=
  (List.range c.sheets).filterMap fun y =>
    let f := c.along y
    let image := (List.range c.sheets).map fun x => (f.lookup x).getD c.sheets
    let good := (List.range c.perms.length).all fun g => (List.range c.sheets).all fun x =>
      image.getD (c.next g x) c.sheets == c.next g (image.getD x c.sheets)
    if good then some image else none

/-- True if the covering is regular: it is connected and has as many deck transformations as
sheets. -/
def regular (c : RoseCover) : Bool := c.connected && c.deck.length == c.sheets

/-- The Euler characteristic of the covering graph: its vertices less its edges. -/
def euler (c : RoseCover) : Int := c.sheets - c.lifts.length

/-- The rank of the fundamental group of the covering graph, a free group, when the graph is
connected. -/
def rank (c : RoseCover) : Int := 1 - c.euler

/-! ### The drawing -/

/-- The place of the sheet `x`: on a circle of the radius `8 / 5`, the sheet 0 at the top, and the
others clockwise. The one sheet of a trivial covering is in the middle. `points` can give another
place. -/
def placeOf (c : RoseCover) (x : Nat) : QPoint :=
  c.points[x]?.getD <| if c.sheets ≤ 1 then (0, 0)
  else vsmul (8 / 5) (circlePoint (1 / 4 - (x : Rat) / c.sheets))

/-- A loop at `p` that goes out in the direction of the turn `t`. -/
def loopAt (p : QPoint) (t : Rat) : Cubic :=
  ⟨p, vadd p (vsmul (8 / 5) (circlePoint (t - 1 / 8))),
    vadd p (vsmul (8 / 5) (circlePoint (t + 1 / 8))), p⟩

/-- How far the lifts of the circle `g` are bent, as a multiple of the bend of the first circle:
`1, -1 / 2, 2, -3 / 2, 3, …`. A positive number is a bend to the left. -/
def bendFactor (g : Nat) : Rat := (if g % 2 = 0 then (g : Rat) + 2 else -(g : Rat)) / 2

/-- The curve of the lift of the circle `g` from the sheet `x`. A lift to another sheet is bent, to
the left for an even circle and to the right for an odd one, by an amount of its own:
for the first circle its height is `bend` times the distance of the two sheets.
The lifts that end where they start are loops side by side. -/
def liftCurve (c : RoseCover) (g x : Nat) (bend : Rat := 1 / 5) : Cubic :=
  let y := c.next g x
  let p := c.placeOf x
  let q := c.placeOf y
  if x = y then
    -- the loops at one sheet share the outer side
    let loops := (List.range c.perms.length).filter fun h => c.next h x = x
    let k := loops.idxOf g
    let n := loops.length
    let out : Rat := if c.sheets ≤ 1 then (k : Rat) / n
      else 1 / 4 - (x : Rat) / c.sheets + ((k : Rat) - ((n : Rat) - 1) / 2) / max 5 n
    loopAt p out
  else
    let w := vsub q p
    let m := vadd (midpoint p q) (vsmul (2 * bend * bendFactor g) (-w.2, w.1))
    ⟨p, vadd p (vsmul (2 / 3) (vsub m p)), vadd q (vsmul (2 / 3) (vsub m q)), q⟩

/-- True if the points `at_ z` of the curves are at least a quarter of a unit apart. That is the
length of a tip in a picture with a unit of 28 points. Two curves between the same two points in
opposite directions are not compared, because their tips are side by side. -/
def tipsApart (zs : List Cubic) (at_ : Cubic → QPoint) : Bool :=
  withReduced (zs.map fun z => (z.a, z.b, at_ z)) fun ps => decide <| ps.Pairwise fun p q =>
    p.1 = q.2.1 ∧ p.2.1 = q.1 ∨ 1 / 16 ≤ vnormSq (vsub p.2.2 q.2.2)

/-- True if the lifts of the circle `g` have their tips at the middle of their first half: the
middles of the lifts are nearly at one place, and those of the first halves are not. For example,
the lifts of a fourth circle that permutes three sheets in a cycle can all go through the middle of
the drawing. -/
def tipsEarly (c : RoseCover) (g : Nat) (bend : Rat := 1 / 5) : Bool :=
  let zs := (List.range c.sheets).map fun x => c.liftCurve g x bend
  !tipsApart zs (·.mid) && tipsApart zs (·.halves.1.mid)

/-- The places of the tips of all lifts: the middle of a lift, or that of its first half
(`tipsEarly`). -/
def tipPoints (c : RoseCover) (bend : Rat) : List QPoint :=
  let early := (List.range c.perms.length).filter (c.tipsEarly · bend)
  c.lifts.map fun (g, x, _) =>
    if early.contains g then (c.liftCurve g x bend).halves.1.mid else (c.liftCurve g x bend).mid

/-- A test that no lift goes through the dot of a third sheet: each lift stays away from the sheets
that are not its ends (`Cubic.farFrom`), and the tips are apart from each other and from the sheets.
The test can fail for a drawing in which the lifts stay away, because it halves a curve only six
times. It ends at the first lift that is near to a third sheet.

The names of the sheets are not a part of the test. With places of your own (`points`), the name of
a sheet with a loop can stand at the dot of another sheet, and `isClear` does not see this. -/
def isClear (c : RoseCover) (bend : Rat) : Bool :=
  withReduced ((List.range c.sheets).map fun z => (z, c.placeOf z)) fun places =>
    (c.lifts.all fun l => withReduced (c.liftCurve l.1 l.2.1 bend) fun y =>
      places.all fun z => z.1 == l.2.1 || (z.1 == l.2.2 || y.farFrom 6 z.2 (1 / 12))) &&
    withReduced (c.tipPoints bend) fun tips =>
      decide (tips.Pairwise fun p q => 1 / 144 ≤ vnormSq (vsub p q)) &&
        tips.all fun p => places.all fun z => decide (1 / 144 ≤ vnormSq (vsub p z.2))

/-- The bends that the drawing tries, in this order: the usual one, larger and smaller ones to the
same side, and then some to the other side. -/
def bends : List Rat :=
  [1 / 5, 2 / 5, 3 / 10, 1 / 10, 1 / 2, 1 / 4, 3 / 20, 7 / 20, 9 / 20, 3 / 5, 7 / 10, 1 / 20,
    -1 / 10, -1 / 5, -3 / 10, -1 / 2]

/-- The automatic bend: the first one of `bends` for which no lift goes through the dot of a third
sheet (`isClear`), and `1 / 5` when there is none. -/
def autoBend (c : RoseCover) : Rat := (bends.find? c.isClear).getD (1 / 5)

/-- The name of the circle `g` in LaTeX: the letters from `a` to `z`, and then `a_{27}`, `a_{28}`
and so on. -/
def circleName (g : Nat) : String :=
  if g < 26 then (Char.ofNat (97 + g)).toString else s!"a_\{{g + 1}}"

/-- The names of all circles of the wedge (`circleName`). -/
def circleNames (c : RoseCover) : List String := (List.range c.perms.length).map circleName

section Draw

variable {K : Type} [Scalar K]

/-- An edge of a graph with a tip at its middle, in the ink. `mark` changes the line and not the
tip. With another curve `on` the tip is at the middle of that one. -/
def edgeWithTip (z : Cubic) (ink : Option Ink) (mark : Elem K → Elem K := id) (on : Cubic := z) :
    List (Elem K) :=
  [LinkDiagram.inked ink (mark (Picture.draw (Cubic.path [z]))),
    LinkDiagram.inked ink (LinkDiagram.tipOn on)]

/-- The element `e` of the covering; when the data is not a covering (`IsCovering`), a problem of
the picture in place of it. -/
def reported (c : RoseCover) (e : Elem K) : Elem K :=
  if c.IsCovering then e
  else .leaf (.misused ": the covering: each list of `perms` must be a permutation of the numbers \
      of the sheets, and there must be a sheet"
    (.path "" (.segment (.pt origin) (.pt (Scalar.ofRat 1, Scalar.ofRat 0))) {}))

/-- The covering graph as an element of a picture, with the middle of its circle of sheets at the
origin. The lifts of a circle have one color, `palette` in turn; when there are more circles than
inks, the lines of the second round of the palette are dashed and those of the third one dotted.
`bend` says how far the lifts are bent (`liftCurve`); without it no lift goes through the dot of a
third sheet, if one of `bends` allows that (`autoBend`). When none does, the bend is `1 / 5` and
`isClear` fails: the covering is still drawn, and a lift can go through the dot of a third
sheet. A bend that you give is kept. The tips are at the middle of the lifts, or nearer to their
start when the middles are nearly at one place (`tipsEarly`). Data that is not a covering
(`IsCovering`) is a problem of the picture. -/
def drawCover (c : RoseCover) (palette : List Ink := strandInks) (bend : Rat := c.autoBend) :
    Elem K := c.reported <|
  let early := (List.range c.perms.length).filter (c.tipsEarly · bend)
  let edges := withReduced (c.lifts, early) fun (lifts, early) => lifts.flatMap fun (g, x, _) =>
    let z := c.liftCurve g x bend
    edgeWithTip z (LinkDiagram.inkOf palette g) (LinkDiagram.inRound palette g)
      (if early.contains g then z.halves.1 else z)
  let dots := (List.range c.sheets).map fun x => spot (c.placeOf x)
  scope (edges ++ dots)

/-- The direction of the circle `g` in the drawing of the wedge, as a turn. The first circle is at
the left, and the others follow counterclockwise. The wedge is turned by half a step when a circle
would point straight up, where the arrow of the projection ends. -/
def baseTurn (c : RoseCover) (g : Nat) : Rat :=
  let n := c.perms.length
  1 / 2 + (g : Rat) / n + if n % 4 = 0 then (1 : Rat) / (2 * n) else 0

/-- The wedge of circles as an element of a picture, with the point at the origin and the names of
the circles beside them. Without `names` they are `a`, `b`, `c` and so on (`circleName`). A circle
after the end of a list that you give has no name. -/
def drawBase (c : RoseCover) (names : List String := c.circleNames)
    (palette : List Ink := strandInks) : Elem K :=
  let n := c.perms.length
  let parts := (List.range n).flatMap fun (g : Nat) =>
    let t := c.baseTurn g
    let ink := LinkDiagram.inkOf palette g
    let u := circlePoint t
    let text : Elem K := node "" s!"${names.getD g ""}$"
      |>.pos (withReduced (vsmul (9 / 10) u, vsmul 9 u) fun (p, out) => .nudge (pt p) out)
    edgeWithTip (loopAt (0, 0) t) ink (LinkDiagram.inRound palette g) ++
      [match ink with | some i => text.textInk i | none => text]
  scope (parts ++ [dot (pt (0, 0))])

/-- The arrow of the projection, from the height `y` down to the height `y'`, with its name. -/
def projection (y y' : Rat) (name : String := "$p$") : Elem K :=
  line (0, y) (0, y') |>.tips { head := [{}] } |>.label name

/-- The direction in which the name of the sheet `x` stands beside the sheet: away from the middle
of the drawing. -/
def nameTurn (c : RoseCover) (x : Nat) : QPoint :=
  let p := c.placeOf x
  let size := max (max p.1 (-p.1)) (max p.2 (-p.2))
  if size = 0 then (0, 1)
  else if c.points[x]?.isSome then vsmul (1 / size) p
  else circlePoint (1 / 4 - (x : Rat) / c.sheets)

/-- The side of its name at which the sheet `x` is. -/
def nameSide (c : RoseCover) (x : Nat) : Anchor :=
  let u := c.nameTurn x
  if 1 / 2 < u.1 then .west else if u.1 < -1 / 2 then .east else if 0 < u.2 then .south else .north

/-- The names of the sheets, each on the outer side of its sheet, and `9 / 10` of a unit or more
further out when a lift is a loop there. On the circle of sheets that the drawing chooses, this is
beyond the loops. With places of your own (`points`), a loop can go in another direction than the
name, and the name of a sheet with a loop can stand at the dot of another sheet; `isClear` does not
test this. A name is a text of LaTeX, such as `$x_1$`. A sheet after the end of the list has no
name. -/
def drawSheetNames (c : RoseCover) (names : List String) : Elem K :=
  scope <| (names.take c.sheets).zipIdx.map fun (name, x) =>
    let u := c.nameTurn x
    let loops := (List.range c.perms.length).any fun g => c.next g x = x
    let q := if loops then vadd (c.placeOf x) (vsmul (9 / 10) u) else c.placeOf x
    node "" name |>.pos (withReduced (q, vsmul 6 u) fun (q, out) => .nudge (pt q) out)
      (c.nameSide x)

/-- The covering over its base, with the projection between them. The parameters are those of
`drawCover` and `drawBase`, and `sheetNames` are the names of the sheets (`drawSheetNames`). Data
that is not a covering (`IsCovering`) is a problem of the picture.

The drawing does not refuse data whose lifts go through the dot of a third sheet. That happens with
a `bend` or with `points` that you give, and when none of `bends` is good, for example with many
sheets or many circles. The test for it is `c.isClear c.autoBend`, or `c.isClear bend` with your
own bend. -/
def draw (c : RoseCover) (names : List String := c.circleNames)
    (palette : List Ink := strandInks) (bend : Rat := c.autoBend)
    (sheetNames : List String := []) : Elem K := c.reported <|
  -- the lowest point of a sheet or of the middle of a lift
  let low := c.lifts.foldl (init := 0) fun y (g, x, _) =>
    let z := c.liftCurve g x bend
    min y (min z.a.2 z.mid.2)
  -- a name below a sheet needs room above the arrow
  let below := (List.range (min sheetNames.length c.sheets)).any fun x => c.nameSide x == .north
  let low := if below then low - 3 / 4 else low
  -- five circles or more have a name near the arrow, so the wedge is lower
  let base := low - if c.perms.length ≤ 4 then 21 / 10 else 27 / 10
  withReduced (low, base) fun (low, base) => scope <| [c.drawCover palette bend,
    projection (low - 2 / 5) (low - 6 / 5),
    (c.drawBase names palette).shift (Scalar.ofRat 0, Scalar.ofRat base)] ++
      if sheetNames.isEmpty then [] else [c.drawSheetNames sheetNames]

end Draw

end RoseCover

/-! ### Coverings of the circle -/

/-- The distance from the center of the curve of `circleCover n` at the fraction `a` of its length,
for `a` from 0 to 1. It is the same at `a` and at `1 - a`. -/
def circleCoverRadius (n : Nat) (a : Rat) : Rat :=
  let width : Rat := if n ≤ 1 then 0 else (2 / 5) * n
  width + 9 / 10 + width * (circlePoint (min a (1 - a))).1

/-- The connected covering of the circle with `n` sheets, as a closed curve in the plane that goes
`n` times round a center. It has `n - 1` crossings, at the left and at the right of the center. The
stop number `k` is over the point at `k / 8` of the way round the circle. -/
def circleCover (n : Nat) : LinkDiagram :=
  let width : Rat := if n ≤ 1 then 0 else (2 / 5) * n
  .ofLoop <| (List.range (8 * n)).map fun (k : Nat) =>
    let a : Rat := (k : Rat) / (8 * n)
    let r := circleCoverRadius n a
    let u := circlePoint ((k % 8 : Nat) / 8)
    let level : Level := if k % 4 ≠ 0 ∨ k = 0 ∨ k = 4 * n then .plain
      else if a < 1 / 2 then .over else .under
    ⟨vsmul r u, level, some (vadd (vsmul (-width * (circlePoint a).2 / n) u)
      (vsmul r (-u.2, u.1)))⟩

section Draw

variable {K : Type} [Scalar K]

/-- An ellipse with the middle `c`, as a closed path. -/
def ellipseAt (c : QPoint) (rx ry : Rat) : Picture.Path (Coord K) :=
  Cubic.path (Cubic.half c (rx, 0) (0, ry) ++ Cubic.half c (-rx, 0) (0, -ry)) true

/-- The connected covering of the circle with `n` sheets over the circle, seen from the side: the
curve that goes `n` times round, the projection, and the circle. A point of the circle and the `n`
points over it are marked. -/
def drawCircleCover (n : Nat) (gap : Rat := 7 / 2) : Elem K :=
  let radius : Rat := if n ≤ 1 then 9 / 10 else (2 / 5) * n + 9 / 10
  let flat : Rat := 2 / 5
  -- the points over the lowest point of the circle
  let heights := (List.range n).map fun (k : Nat) =>
    -(flat * circleCoverRadius n ((8 * (k : Rat) + 6) / (8 * n)))
  let low := heights.foldl min 0
  let base := low - 7 / 5 - flat * radius
  scope ([(circleCover n).draw gap |>.scaleXY (Scalar.ofRat 1) (Scalar.ofRat flat)] ++
    heights.map (fun y => spot (0, y) |>.accent 1) ++
    [RoseCover.projection (low - 3 / 10) (base + flat * radius + 3 / 10),
      Picture.draw (ellipseAt (0, base) radius (flat * radius)) |>.width (7 / 5),
      spot (0, base - flat * radius) |>.accent 1])

/-- The half height of the circle seen from the side, which has the half width 1. Near `3 / 20` the
helix that is seen from this side has cusps at the left, and above it has loops; with this smaller
number its turns are round. -/
def helixTilt : Rat := 1 / 12

/-- The curve over the quarter number `k` of a helix: quarters are counted from the right end, and
each turn goes up by 1. -/
def helixQuarter (k : Nat) : Cubic :=
  let tilt := helixTilt
  let u := quarterTurns k (1, 0)
  let v := quarterTurns (k + 1) (1, 0)
  let flat := fun (p : QPoint) => ((p.1, tilt * p.2) : QPoint)
  let z := Cubic.quarter (0, 0) (flat u) (flat v)
  let up := fun (p : QPoint) (s : Rat) => ((p.1, p.2 + ((k : Rat) + s) / 4) : QPoint)
  ⟨up z.a 0, up z.c (1 / 3), up z.d (2 / 3), up z.b 1⟩

/-- The line over the circle: a helix with `turns` turns, the projection, and the circle. The parts
of the helix and of the circle behind are faint. A point of the circle and the points over it are
marked. -/
def drawHelix (turns : Nat) : Elem K :=
  let tilt := helixTilt
  -- the quarters 2 and 3 of each turn are in front
  let quarters := (List.range (4 * turns)).map fun k =>
    let e : Elem K := Picture.draw (Cubic.path [helixQuarter k])
    if k % 4 < 2 then e.faint else e
  let points := (List.range turns).map fun (k : Nat) =>
    spot (0, (k : Rat) + 3 / 4 - tilt) |>.accent 1
  let more : List (Elem K) := [line (1, -1 / 20) (1, -7 / 20) |>.dotted,
    line (1, (turns : Rat) + 1 / 20) (1, (turns : Rat) + 7 / 20) |>.dotted]
  let base : Rat := -9 / 5
  .scope { style := { width := some (7 / 5) } }
    (quarters ++ more ++ points ++
      [RoseCover.projection (-1 / 4) (base + 2 / 5) |>.width (4 / 5),
        Picture.draw (Cubic.path (Cubic.half (0, base) (1, 0) (0, tilt))) |>.faint,
        Picture.draw (Cubic.path (Cubic.half (0, base) (-1, 0) (0, -tilt))),
        spot (0, base - tilt) |>.accent 1])

/-- A disk `U` of the base that is evenly covered by `n` disks: the disks over it in a stack, the
projection, and the disk, with a point and the points over it. -/
def drawEvenlyCovered (n : Nat) : Elem K :=
  let disk := fun (y : Rat) => (Picture.draw (ellipseAt (0, y) (6 / 5) (3 / 10)) |>.tint : Elem K)
  let point := fun (y : Rat) => (spot (0, y) |>.accent 1 : Elem K)
  let name := fun (s : String) (y : Rat) =>
    (node "" s |>.pos (withReduced y fun y => .nudge (pt (6 / 5, y)) (8, 0)) .west : Elem K)
  let sheets := (List.range n).flatMap fun (k : Nat) =>
    let y := (17 / 20) * (k : Rat)
    [disk y, point y, name s!"$\\tilde U_{k + 1}$" y]
  let base : Rat := -9 / 5
  scope (sheets ++ [RoseCover.projection (-2 / 5) (base + 2 / 5), disk base, point base,
    name "$U$" base])

end Draw

end PILean.Topology
