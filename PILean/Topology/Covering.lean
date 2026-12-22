/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Braid
import PILean.Topology.Surface

/-!
# Covering spaces

Four pictures of a covering space over its base, with the projection as an arrow down the page:

* `RoseCover`: a finite covering of a wedge of circles, given by a permutation of the sheets for
  each circle. It is the graph with an edge from `x` to `σ x` for each sheet `x` and each circle
  with the permutation `σ`.
* `circleCover n`: the connected covering of the circle with `n` sheets, as a curve that goes `n`
  times round.
* `helixCover n`: the line over the circle, with `n` turns of the helix.
* `evenlyCovered n`: a disk of the base with the `n` disks over it.

For a `RoseCover` the edges that are drawn are the lifts (`RoseCover.mem_lifts`). The kernel decides
whether the data is a covering, whether it is connected, and which permutations of the sheets are
deck transformations, so whether it is regular. The curve of `circleCover n` is a closed braid whose
permutation is a cycle of length `n`. The other two pictures are illustrations of their covering:
only the number of their sheets or turns is data.

## Main definitions

* `RoseCover`, `RoseCover.IsCovering`, `connected`, `deck`, `regular`, `euler`, `rank`, `draw`.
* `circleWord`, `circleCover`, `drawCircleCover`, `drawHelix`, `drawEvenlyCovered`.

## Main results

* `RoseCover.mem_lifts`: the edges of the graph.
* `RoseCover.lifts_length`: each circle has one edge for each sheet.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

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

/-- There is an edge from `x` to `y` over the circle `g` exactly when the permutation of `g` takes
`x` to `y`. -/
theorem mem_lifts (c : RoseCover) (g x y : Nat) :
    (g, x, y) ∈ c.lifts ↔ g < c.perms.length ∧ x < c.sheets ∧ c.next g x = y := by
  simp only [lifts, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨g', hg, x', hx, rfl, rfl, rfl⟩
    exact ⟨hg, hx, rfl⟩
  · rintro ⟨hg, hx, h⟩
    exact ⟨g, hg, x, hx, rfl, rfl, h⟩

/-- Each circle has one lift from each sheet. -/
theorem lifts_length (c : RoseCover) : c.lifts.length = c.perms.length * c.sheets := by
  have h : ∀ n : Nat, ((List.range n).map fun _ => c.sheets).sum = n * c.sheets := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; grind
  simp [lifts, List.length_flatMap, h]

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

/-- The curve of the lift of the circle `g` from the sheet `x`. A lift to another sheet is bent, to
the left for an even circle and to the right for an odd one, by an amount of its own: for the first
circle its height is `bend` times the distance of the two sheets. -/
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
      else 1 / 4 - (x : Rat) / c.sheets + ((k : Rat) - ((n : Rat) - 1) / 2) / 5
    loopAt p out
  else
    let w := vsub q p
    let amount : Rat := (if g % 2 = 0 then 1 else -1) * (if g % 2 = 0 then bend else bend / 2) *
      (1 + (g / 2 : Nat))
    let m := vadd (midpoint p q) (vsmul (2 * amount) (-w.2, w.1))
    ⟨p, vadd p (vsmul (2 / 3) (vsub m p)), vadd q (vsmul (2 / 3) (vsub m q)), q⟩

section Draw

variable {K : Type} [Scalar K]

/-- An edge of a graph with a tip at its middle. -/
def edgeWithTip (z : Cubic) (ink : Option Ink) : List (Elem K) :=
  [LinkDiagram.inked ink (Picture.draw (Cubic.path [z])),
    LinkDiagram.inked ink (LinkDiagram.tipOn z)]

/-- The covering graph as an element of a picture, with the middle of its circle of sheets at the
origin. The lifts of a circle have one color, `palette` in turn, and `bend` says
how far they are bent (`liftCurve`). -/
def drawCover (c : RoseCover) (palette : List Ink := strandInks) (bend : Rat := 1 / 5) : Elem K :=
  let edges := c.lifts.flatMap fun (g, x, _) =>
    edgeWithTip (c.liftCurve g x bend) (LinkDiagram.inkOf palette g)
  let dots := (List.range c.sheets).map fun x => dot (pt (c.placeOf x))
  scope (edges ++ dots)

/-- The wedge of circles as an element of a picture, with the point at the origin and the names of
the circles beside them. -/
def drawBase (c : RoseCover) (names : List String := ["a", "b", "c", "d"])
    (palette : List Ink := strandInks) : Elem K :=
  let n := c.perms.length
  let parts := (List.range n).flatMap fun (g : Nat) =>
    let t : Rat := 1 / 2 + (g : Rat) / n
    let ink := LinkDiagram.inkOf palette g
    let u := circlePoint t
    let text : Elem K := node "" s!"${names.getD g ""}$"
      |>.pos (.nudge (pt (vsmul (11 / 10) u)) (vsmul 9 u))
    edgeWithTip (loopAt (0, 0) t) ink ++ [match ink with | some i => text.textInk i | none => text]
  scope (parts ++ [dot (pt (0, 0))])

/-- The arrow of the projection, from the height `y` down to the height `y'`, with its name. -/
def projection (y y' : Rat) (name : String := "$p$") : Elem K :=
  segment (pt (0, y)) (pt (0, y')) |>.tips { head := [{}] } |>.label name

/-- The covering over its base, with the projection between them. -/
def draw (c : RoseCover) (names : List String := ["a", "b", "c", "d"])
    (palette : List Ink := strandInks) (bend : Rat := 1 / 5) : Elem K :=
  scope [c.drawCover palette bend, projection (-14 / 5) (-18 / 5),
    (c.drawBase names palette).shift (Scalar.ofRat 0, Scalar.ofRat (-9 / 2))]

end Draw

end RoseCover

/-! ### Coverings of the circle -/

/-- The braid `σ₁ ⋯ σₙ₋₁`, whose permutation is a cycle of length `n`. -/
def circleWord (n : Nat) : BraidWord n := torusWord n 1

/-- The connected covering of the circle with `n` sheets, as a closed curve in the plane that goes
`n` times round a center, with `n - 1` crossings, all on the left side. -/
def circleCover (n : Nat) : LinkDiagram :=
  let w := circleWord n
  let m := 2 * n
  let letters := w.letters.map some
  w.ringOf (letters ++ List.replicate (m - letters.length) none) (3 / 2)
    (3 / 4 - (letters.length : Rat) / (2 * m))

section Draw

variable {K : Type} [Scalar K]

/-- An ellipse with the middle `c`, as a closed path. -/
def ellipseAt (c : QPoint) (rx ry : Rat) : Picture.Path (Coord K) :=
  Cubic.path (Cubic.half c (rx, 0) (0, ry) ++ Cubic.half c (-rx, 0) (0, -ry)) true

/-- The connected covering of the circle with `n` sheets over the circle, seen from the side: the
curve that goes `n` times round, the projection, and the circle. A point of the circle and the `n`
points over it are marked. -/
def drawCircleCover (n : Nat) (gap : Rat := 7 / 2) : Elem K :=
  let r : Rat := 3 / 2 + ((n : Rat) - 1) / 2
  let flat : Rat := 2 / 5
  let low := -(flat * (3 / 2 + n))
  let base := low - 9 / 5
  let points := (List.range n).map fun (k : Nat) =>
    dot (pt (0, -(flat * (3 / 2 + (k : Rat))))) |>.accent 1
  scope ([(circleCover n).draw gap
      |>.scaleXY (Scalar.ofRat 1) (Scalar.ofRat flat)] ++ points ++
    [RoseCover.projection (low - 1 / 5) (base + flat * r + 1 / 5),
      Picture.draw (ellipseAt (0, base) r (flat * r)) |>.width (7 / 5),
      dot (pt (0, base - flat * r)) |>.accent 1])

/-- The curve over the quarter number `k` of a helix: quarters are counted from the right end, and
each turn goes up by 1. -/
def helixQuarter (k : Nat) : Cubic :=
  let tilt : Rat := 3 / 20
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
  let tilt : Rat := 3 / 20
  -- the quarters 2 and 3 of each turn are in front
  let quarters := (List.range (4 * turns)).map fun k =>
    let e : Elem K := Picture.draw (Cubic.path [helixQuarter k])
    if k % 4 < 2 then e.faint else e
  let points := (List.range turns).map fun (k : Nat) =>
    dot (pt (0, (k : Rat) + 3 / 4 - tilt)) |>.accent 1
  let more : List (Elem K) := [segment (pt (1, -1 / 20)) (pt (1, -7 / 20)) |>.dotted,
    segment (pt (1, (turns : Rat) + 1 / 20)) (pt (1, (turns : Rat) + 7 / 20)) |>.dotted]
  let base : Rat := -9 / 5
  .scope { style := { width := some (7 / 5) } }
    (quarters ++ more ++ points ++
      [RoseCover.projection (-1 / 4) (base + 2 / 5) |>.width (4 / 5),
        Picture.draw (Cubic.path (Cubic.half (0, base) (1, 0) (0, tilt))) |>.faint,
        Picture.draw (Cubic.path (Cubic.half (0, base) (-1, 0) (0, -tilt))),
        dot (pt (0, base - tilt)) |>.accent 1])

/-- A disk `U` of the base that is evenly covered by `n` disks: the disks over it in a stack, the
projection, and the disk, with a point and the points over it. -/
def drawEvenlyCovered (n : Nat) : Elem K :=
  let disk := fun (y : Rat) => (Picture.draw (ellipseAt (0, y) (6 / 5) (3 / 10)) |>.tint : Elem K)
  let point := fun (y : Rat) => (dot (pt (0, y)) |>.accent 1 : Elem K)
  let name := fun (s : String) (y : Rat) =>
    (node "" s |>.pos (.nudge (pt (6 / 5, y)) (8, 0)) .west : Elem K)
  let sheets := (List.range n).flatMap fun (k : Nat) =>
    let y := (17 / 20) * (k : Rat)
    [disk y, point y, name s!"$\\tilde U_{k + 1}$" y]
  let base : Rat := -9 / 5
  scope (sheets ++ [RoseCover.projection (-2 / 5) (base + 2 / 5), disk base, point base,
    name "$U$" base])

end Draw

end PILean.Topology
