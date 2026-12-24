/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Basic
import PILean.Topology.Laurent

/-!
# Diagrams of knots, links and tangles

A `LinkDiagram` is a list of strands in the plane, closed or open. A strand is given by the points
that it goes through, its stops. At a crossing two strands (or one strand two times) stop at the
same point, one of them `over` and the other one `under`:

```
def trefoil : LinkDiagram := ⟨[.loop
  [over 0 (3/2), thru 2 1, under (5/4) (-1/2), …]]⟩
```

Between two stops the strand is a smooth curve. Its direction at a stop is that of the circle
through the stop and its two neighbors, unless the stop gives one. The strand under a crossing is
cut near it, so each drawn line goes from one undercrossing to the next: the lines are the arcs of
the diagram, and no color of the page is painted over anything.

## What is exact

The stops, the directions, the control points of the curves, the crossings with their signs, the
arcs, the linking numbers, the Gauss code and the Jones polynomial are computed in the rationals
and the integers, and the kernel decides statements about them.

That the curves cross at the given crossings alone is not part of the data. `strayMeetings` looks
for other meetings: it halves the exact curves and separates their control points by lines, so an
empty result shows that there is none away from the ends of the pieces. It is run by tests. The
width of a cut and the look of a line are drawing.

## Main definitions

* `Stop`, `over`, `under`, `thru`; `Strand`, `Strand.loop`, `Strand.arc`; `LinkDiagram`.
* `Strand.passes`, `Strand.curves`, `LinkDiagram.arcs`: the geometry.
* `Crossing`, `LinkDiagram.crossings`, `writhe`, `linking`, `gauss`: the crossings.
* `LinkDiagram.problems`: what is wrong with the data.
* `LinkDiagram.mirror`, `LinkDiagram.bracket`, `LinkDiagram.jones`.
* `LinkDiagram.draw`: the diagram as an element of a picture.
* `LinkDiagram.drawColored`: the diagram with an ink for each arc.

## Main results

* `LinkDiagram.mem_crossings`: a crossing is where a strand goes over and a strand goes under.
* `LinkDiagram.mirror_mirror`, `Crossing.sign_swap`: the mirror image, and its signs.
* `Strand.arcs_curves`: the arcs have the curves of the strand, all of
  them and no other, in order.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

/-! ### Stops and strands -/

/-- How a strand goes through a stop. -/
inductive Level where
  /-- No crossing. -/
  | plain
  /-- Over the other strand of a crossing. -/
  | over
  /-- Under the other strand of a crossing. -/
  | under
  deriving DecidableEq, Repr, Inhabited

/-- The level in the mirror image. -/
def Level.swap : Level → Level
  | .plain => .plain | .over => .under | .under => .over

/-- A point that a strand goes through. -/
structure Stop where
  /-- The point. -/
  at_ : QPoint
  /-- The level: `over` and `under` at a crossing. -/
  level : Level := .plain
  /-- The direction of the strand; `none` for that of the circle through the stop and its two
  neighbors. -/
  dir : Option QPoint := none
  deriving DecidableEq, Repr, Inhabited

/-- A stop at `(x, y)` where the strand goes over. -/
def over (x y : Rat) (dir : Option QPoint := none) : Stop := ⟨(x, y), .over, dir⟩

/-- A stop at `(x, y)` where the strand goes under. -/
def under (x y : Rat) (dir : Option QPoint := none) : Stop := ⟨(x, y), .under, dir⟩

/-- A stop at `(x, y)` without a crossing. -/
def thru (x y : Rat) (dir : Option QPoint := none) : Stop := ⟨(x, y), .plain, dir⟩

/-- A strand: the points that it goes through, in order. -/
structure Strand where
  /-- The stops. -/
  stops : List Stop
  /-- True if the strand is closed: it goes from the last stop to the first one. -/
  closed : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- The closed strand through the stops. -/
def Strand.loop (stops : List Stop) : Strand := ⟨stops, true⟩

/-- The open strand through the stops. -/
def Strand.arc (stops : List Stop) : Strand := ⟨stops, false⟩

/-- A strand at one of its stops, with its direction there. -/
structure Pass where
  /-- The point. -/
  at_ : QPoint
  /-- The level. -/
  level : Level
  /-- The direction. -/
  dir : QPoint
  deriving DecidableEq, Repr, Inhabited

namespace Strand

/-- The direction of the strand at the stop number `i`. -/
def dirAt (s : Strand) (i : Nat) : QPoint :=
  let n := s.stops.length
  let stop := fun k => s.stops.getD k default
  let inner := fun k => (stop k).dir.getD
    (circleTangent (stop ((k + n - 1) % n)).at_ (stop k).at_ (stop ((k + 1) % n)).at_)
  let toward := fun k j => (stop k).dir.getD <|
    if n ≤ 2 then vsub (stop j).at_ (stop k).at_
    else mirrorTangent (stop k).at_ (stop j).at_ (inner j)
  if s.closed then inner i
  else if i = 0 then toward 0 1
  else if i + 1 = n then
    (stop i).dir.getD (if n ≤ 2 then vsub (stop i).at_ (stop 0).at_
      else vneg (mirrorTangent (stop i).at_ (stop (i - 1)).at_ (vneg (inner (i - 1)))))
  else inner i

/-- The strand at each of its stops. -/
def passes (s : Strand) : List Pass :=
  (List.range s.stops.length).map fun i =>
    let p := s.stops.getD i default
    ⟨p.at_, p.level, s.dirAt i⟩

/-- The mirror image: over and under change places. -/
def mirror (s : Strand) : Strand :=
  { s with stops := s.stops.map fun p => { p with level := p.level.swap } }

/-- The strand in the opposite direction. -/
def reverse (s : Strand) : Strand :=
  { s with stops := s.stops.reverse.map fun p => { p with dir := p.dir.map vneg } }

end Strand

/-! ### Arcs -/

/-- The smooth curve from one stop to the next. -/
def Pass.to (p q : Pass) : Cubic := smooth p.at_ p.dir q.at_ q.dir

/-- The curves through the passes, in order. -/
def curvesOf : List Pass → List Cubic
  | p :: q :: ps => p.to q :: curvesOf (q :: ps)
  | _ => []

/-- The passes cut at each undercrossing between the ends. The pass at a cut ends one part and
starts the next one. -/
def splitUnder : List Pass → List (List Pass)
  | [] => []
  | [p] => [[p]]
  | p :: q :: ps =>
    match splitUnder (q :: ps) with
    | [] => [[p]]
    | part :: parts =>
      if q.level = .under ∧ !ps.isEmpty then [p, q] :: part :: parts else (p :: part) :: parts

/-- An arc of a diagram: the part of a strand from one undercrossing to the next. -/
structure Arc where
  /-- The number of the strand. -/
  strand : Nat
  /-- The passes. -/
  passes : List Pass
  /-- True if the arc is a whole closed strand without an undercrossing. -/
  closed : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : Reduce Level where
  reduce l f := match l with
    | .plain => f .plain
    | .over => f .over
    | .under => f .under
  reduce_eq l f := by cases l <;> rfl

instance : Reduce Stop where
  reduce p f := match p with
    | ⟨z, l, d⟩ => withReduced (z, l, d) fun (z, l, d) => f ⟨z, l, d⟩
  reduce_eq p f := by simp

instance : Reduce Strand where
  reduce s f := match s with
    | ⟨ps, c⟩ => withReduced (ps, c) fun (ps, c) => f ⟨ps, c⟩
  reduce_eq s f := by simp

instance : Reduce Pass where
  reduce p f := match p with
    | ⟨z, l, d⟩ => withReduced (z, l, d) fun (z, l, d) => f ⟨z, l, d⟩
  reduce_eq p f := by simp

instance : Reduce Arc where
  reduce a f := match a with
    | ⟨k, ps, c⟩ => withReduced (k, ps, c) fun (k, ps, c) => f ⟨k, ps, c⟩
  reduce_eq a f := by simp

/-- The curves of the arc. -/
def Arc.curves (a : Arc) : List Cubic := curvesOf a.passes

/-- The passes of a closed strand once around, from its first undercrossing back to it; from its
first stop when it goes under nothing. -/
def Strand.around (s : Strand) : List Pass :=
  let ps := s.passes
  let before := ps.takeWhile (·.level != .under)
  let after := ps.dropWhile (·.level != .under)
  let turned := after ++ before
  turned ++ turned.take 1

/-- The arcs of the strand number `k`. -/
def Strand.arcs (s : Strand) (k : Nat) : List Arc :=
  if s.closed then
    if s.passes.any (·.level = .under) then (splitUnder s.around).map (⟨k, ·, false⟩)
    else [⟨k, s.around, true⟩]
  else (splitUnder s.passes).map (⟨k, ·, false⟩)

/-- The curves of a strand, once around. -/
def Strand.curves (s : Strand) : List Cubic := curvesOf (if s.closed then s.around else s.passes)

/-- A list of passes that is not empty is split into at least one part. -/
theorem splitUnder_ne_nil : (ps : List Pass) → ps ≠ [] → splitUnder ps ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [splitUnder]
  | p :: q :: ps, _ => by
    simp only [splitUnder]
    split
    · simp
    · split <;> simp

/-- The first part of the cut passes starts with the first pass. -/
theorem splitUnder_head (p : Pass) (ps : List Pass) :
    ∃ rest parts, splitUnder (p :: ps) = (p :: rest) :: parts := by
  cases ps with
  | nil => exact ⟨[], [], rfl⟩
  | cons q ps =>
    simp only [splitUnder]
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

/-- Cutting at the undercrossings loses no curve and adds none. -/
theorem splitUnder_curves : (ps : List Pass) → (splitUnder ps).flatMap curvesOf = curvesOf ps
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
    have ih := splitUnder_curves (q :: ps)
    obtain ⟨rest, parts, h⟩ := splitUnder_head q ps
    simp only [splitUnder, h, List.flatMap_cons] at ih ⊢
    split
    · simp only [List.flatMap_cons, curvesOf, List.cons_append, List.nil_append]
      rw [ih]
    · simp only [List.flatMap_cons, curvesOf, List.cons_append]
      rw [ih]

/-- The arcs of a strand have the curves of the strand, all of them and no other, in order. -/
theorem Strand.arcs_curves (s : Strand) (k : Nat) :
    (s.arcs k).flatMap Arc.curves = s.curves := by
  simp only [Strand.arcs, Strand.curves]
  split
  · split
    · simp only [List.flatMap_map]
      exact splitUnder_curves _
    · simp [Arc.curves]
  · simp only [List.flatMap_map]
    exact splitUnder_curves _

/-! ### Diagrams and crossings -/

/-- A diagram of a knot, a link or a tangle: its strands. -/
structure LinkDiagram where
  /-- The strands: the components of a link, or the open strands of a tangle. -/
  strands : List Strand
  deriving DecidableEq, Repr, Inhabited

instance : Reduce LinkDiagram where
  reduce d f := withReduced d.strands fun ss => f ⟨ss⟩
  reduce_eq d f := by simp

/-- A crossing: the point, and the strand and the direction above and below. -/
structure Crossing where
  /-- The point. -/
  at_ : QPoint
  /-- The number of the strand that goes over. -/
  overStrand : Nat
  /-- The direction of the strand that goes over. -/
  overDir : QPoint
  /-- The number of the strand that goes under. -/
  underStrand : Nat
  /-- The direction of the strand that goes under. -/
  underDir : QPoint
  deriving DecidableEq, Repr, Inhabited

namespace Crossing

/-- The sign of a crossing: `1` when the strand under goes from the right of the strand over to its
left, `-1` when it goes from the left to the right, and `0` when the two directions are parallel. -/
def sign (c : Crossing) : Int :=
  if 0 < vcross c.overDir c.underDir then 1 else if vcross c.overDir c.underDir < 0 then -1 else 0

/-- The crossing with over and under exchanged. -/
def swap (c : Crossing) : Crossing := ⟨c.at_, c.underStrand, c.underDir, c.overStrand, c.overDir⟩

/-- The exchange of over and under changes the sign. -/
theorem sign_swap (c : Crossing) : c.swap.sign = -c.sign := by
  simp only [sign, swap, vcross]
  grind

end Crossing

namespace LinkDiagram

/-- The knot, or the link of one component, through the stops. -/
def ofLoop (stops : List Stop) : LinkDiagram := ⟨[.loop stops]⟩

/-- The passes of all strands, each with the number of its strand. -/
def allPasses (d : LinkDiagram) : List (Nat × Pass) :=
  (List.range d.strands.length).flatMap fun k =>
    (d.strands.getD k default).passes.map (k, ·)

/-- The crossings, in the order of the undercrossings along the strands. -/
def crossings (d : LinkDiagram) : List Crossing :=
  (d.allPasses.filter (·.2.level = .under)).flatMap fun (j, u) =>
    (d.allPasses.filter fun (_, o) => o.level = .over ∧ o.at_ = u.at_).map fun (i, o) =>
      ⟨u.at_, i, o.dir, j, u.dir⟩

/-- A crossing is a point where one pass goes over and one pass goes under. -/
theorem mem_crossings (d : LinkDiagram) (c : Crossing) :
    c ∈ d.crossings ↔ (c.overStrand, ⟨c.at_, .over, c.overDir⟩) ∈ d.allPasses ∧
      (c.underStrand, ⟨c.at_, .under, c.underDir⟩) ∈ d.allPasses := by
  simp only [crossings, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, ⟨p, l, u⟩⟩, ⟨hu, hl⟩, ⟨i, ⟨p', l', o⟩⟩, ⟨ho, hl', hp⟩, rfl⟩
    simp only at hl hl' hp
    subst hl hl' hp
    exact ⟨ho, hu⟩
  · rintro ⟨ho, hu⟩
    exact ⟨_, ⟨hu, rfl⟩, _, ⟨ho, rfl, rfl⟩, rfl⟩

/-- The number of crossings of the diagram. -/
def crossingNumber (d : LinkDiagram) : Nat := d.crossings.length

/-- The signs of the crossings. -/
def signs (d : LinkDiagram) : List Int := d.crossings.map (·.sign)

/-- The writhe: the sum of the signs of the crossings. -/
def writhe (d : LinkDiagram) : Int := d.signs.sum

/-- The linking number of the strands `i` and `j`: half the sum of the signs of their crossings
with each other. -/
def linking (d : LinkDiagram) (i j : Nat) : Rat :=
  let between := d.crossings.filter fun c =>
    (c.overStrand = i ∧ c.underStrand = j) ∨ (c.overStrand = j ∧ c.underStrand = i)
  ((between.map (·.sign)).sum : Rat) / 2

/-- The Gauss code: for each strand the numbers of its crossings in order, from 1, positive where it
goes over and negative where it goes under. -/
def gauss (d : LinkDiagram) : List (List Int) :=
  let points := d.crossings.map (·.at_)
  d.strands.map fun s => (s.passes.filter (·.level != .plain)).map fun p =>
    let k : Int := (points.idxOf p.at_ : Nat) + 1
    if p.level = .over then k else -k

/-- True if each strand goes over and under in turn. -/
def alternating (d : LinkDiagram) : Bool :=
  d.strands.all fun s =>
    let ls := (s.passes.filter (·.level != .plain)).map (·.level)
    let next := if s.closed then ls.drop 1 ++ ls.take 1 else ls.drop 1
    (ls.zip next).all fun (a, b) => a != b

/-- The mirror image: over and under change places at each crossing. -/
def mirror (d : LinkDiagram) : LinkDiagram := ⟨d.strands.map Strand.mirror⟩

/-- The diagram with the strand number `i` in the opposite direction. -/
def reverse (d : LinkDiagram) (i : Nat) : LinkDiagram := ⟨d.strands.modify i Strand.reverse⟩

/-- The mirror image of the mirror image is the diagram. -/
theorem mirror_mirror (d : LinkDiagram) : d.mirror.mirror = d := by
  have hl : ∀ l : Level, l.swap.swap = l := fun l => by cases l <;> rfl
  simp [mirror, Strand.mirror, Function.comp_def, hl]

/-- The arcs of the diagram, strand by strand. -/
def arcs (d : LinkDiagram) : List Arc :=
  (List.range d.strands.length).flatMap fun k => (d.strands.getD k default).arcs k

/-- What is wrong with the data of the diagram; empty for a diagram.

* A closed strand has fewer than three stops, or an open one fewer than two.
* Two consecutive stops are the same point, or a stop has no direction.
* A stop with a level does not have exactly one other stop at its point, of the other level, or the
  two directions are parallel.
* A stop without a level is at the point of another stop. -/
def problems (d : LinkDiagram) : List String :=
  let all := d.allPasses
  let short := (List.range d.strands.length).filterMap fun k =>
    let s := d.strands.getD k default
    if s.stops.length < (if s.closed then 3 else 2) then some s!"strand {k} has too few stops"
    else none
  let still := all.filterMap fun (k, p) =>
    if p.dir = (0, 0) then some s!"strand {k} has no direction at {p.at_}" else none
  let alone := all.filterMap fun (k, p) =>
    let here := (all.filter fun q => q.2.at_ = p.at_).map (·.2.level)
    let good := if p.level = .plain then here.length = 1
      else here.length = 2 ∧ here.contains p.level.swap
    if good then none else some s!"strand {k} does not cross one strand at {p.at_}"
  let flat := d.crossings.filterMap fun c =>
    if c.sign = 0 then some s!"the strands at {c.at_} are parallel" else none
  short ++ still ++ alone ++ flat

/-! ### The Kauffman bracket and the Jones polynomial -/

/-- A crossing as the numbers of the four edges around it, counterclockwise from the edge on which
the strand under comes in. -/
abbrev Corner := Nat × Nat × Nat × Nat

/-- The edges of the diagram between its crossings: the four edges at each crossing, the two end
edges of each open strand, and the number of closed strands without a crossing. With `cut`, the
first strand is taken as open, cut at its first stop. -/
def planar (d : LinkDiagram) (cut : Bool := false) : List Corner × List (Nat × Nat) × Nat :=
  let step := fun (acc : Nat × List (Pass × Nat × Nat) × List (Nat × Nat) × Nat) (k : Nat) =>
    let (first, passes, ends, loops) := acc
    let s := d.strands.getD k default
    let ps := s.passes.filter (·.level != .plain)
    let m := ps.length
    if s.closed && !(cut && k == 0) then
      if m = 0 then (first, passes, ends, loops + 1)
      else
        let here := (List.range m).map fun i =>
          (ps.getD i default, first + (i + m - 1) % m, first + i)
        (first + m, passes ++ here, ends, loops)
    else
      let here := (List.range m).map fun i => (ps.getD i default, first + i, first + i + 1)
      (first + m + 1, passes ++ here, ends ++ [(first, first + m)], loops)
  let (_, passes, ends, loops) := (List.range d.strands.length).foldl step (0, [], [], 0)
  let corners := (passes.filter (·.1.level = .under)).flatMap fun (u, uin, uout) =>
    (passes.filter fun (o, _) => o.level = .over ∧ o.at_ = u.at_).map fun (o, oin, oout) =>
      if 0 < vcross o.dir u.dir then (uin, oout, uout, oin) else (uin, oin, uout, oout)
  (corners, ends, loops)

/-- Pairs of ends that a state of a tangle joins. -/
abbrev Joins := List (Nat × Nat)

/-- The pair with its lower number first. -/
def ordered (p : Nat × Nat) : Nat × Nat := if p.1 ≤ p.2 then p else (p.2, p.1)

/-- The pair put at its place in a sorted list. -/
def insertPair (p : Nat × Nat) : Joins → Joins
  | [] => [p]
  | q :: qs => if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then p :: q :: qs else q :: insertPair p qs

/-- The pair of `js` with the end `a`, as the other end, and the list without it. -/
def takeEnd (a : Nat) : Joins → Option (Nat × Joins)
  | [] => none
  | (x, y) :: js =>
    if x = a then some (y, js) else if y = a then some (x, js)
    else (takeEnd a js).map fun (z, rest) => (z, (x, y) :: rest)

/-- The joins with the edges `a` and `b` joined, and true if that closes a loop. -/
def join (a b : Nat) (js : Joins) : Joins × Bool :=
  if a = b then (js, true)
  else
    let (x, js) := (takeEnd a js).getD (a, js)
    if x = b then (js, true)
    else
      let (y, js) := (takeEnd b js).getD (b, js)
      (insertPair (ordered (x, y)) js, false)

/-- The factor of a loop: `-A² - A⁻²`. -/
def loopFactor : Laurent := ⟨[(-2, -1), (2, -1)]⟩

/-- The states with the polynomial `p` added to the state `js`. -/
def addState (js : Joins) (p : Laurent) : List (Joins × Laurent) → List (Joins × Laurent)
  | [] => [(js, p)]
  | (ks, q) :: rest => if ks = js then (ks, q + p) :: rest else (ks, q) :: addState js p rest

/-- The states after one more crossing: its two smoothings, with the factors `A` and `A⁻¹`. -/
def smoothCorner (states : List (Joins × Laurent)) (c : Corner) : List (Joins × Laurent) :=
  let (i, j, k, l) := c
  states.foldl (init := []) fun out (js, p) =>
    let one := fun (e : Int) (a b a' b' : Nat) (out : List (Joins × Laurent)) =>
      let (js1, l1) := join a b js
      let (js2, l2) := join a' b' js1
      let p := p.mapExponents (· + e)
      let p := if l1 then p * loopFactor else p
      let p := if l2 then p * loopFactor else p
      addState js2 p out
    one (-1) i l j k (one 1 i j k l out)

/-- The Kauffman bracket of the tangle: for each way to join the ends, its polynomial in `A`. The
ends of the open strand number `k` are `2 k` and `2 k + 1`, and a loop has the factor
`-A² - A⁻²`. The ways are sorted. -/
def tangleBracket (d : LinkDiagram) (cut : Bool := false) : List (Joins × Laurent) :=
  let (corners, ends, loops) := d.planar cut
  let start := (List.range loops).foldl (fun p _ => p * loopFactor) (1 : Laurent)
  -- each end is an edge of its own, joined to the first or the last edge of its strand
  let top := 1 + ends.foldl (fun m e => max m (max e.1 e.2)) 0
  let free := (List.range ends.length).flatMap fun k =>
    let (a, b) := ends.getD k default
    [(a, top + 2 * k), (b, top + 2 * k + 1)]
  let states := corners.foldl smoothCorner [([], start)]
  let closed := states.map fun (js, p) =>
    let js := free.foldl (fun js (a, b) => (join a b js).1) js
    (js.map fun (a, b) => (a - top, b - top), p)
  closed.foldl (fun out (js, p) => insertState js p out) []
where
  /-- The numbers of the ends, in order. -/
  key (js : Joins) : List Nat := js.flatMap fun (a, b) => [a, b]
  /-- The state put at its place in the sorted list. -/
  insertState (js : Joins) (p : Laurent) : List (Joins × Laurent) → List (Joins × Laurent)
    | [] => if p = 0 then [] else [(js, p)]
    | (ks, q) :: rest =>
      if p = 0 then (ks, q) :: rest
      else if key js < key ks then (js, p) :: (ks, q) :: rest
      else (ks, q) :: insertState js p rest

/-- The Kauffman bracket of a link diagram, a polynomial in `A`, with the value 1 for a circle. The
first strand is cut open, so that the factor of its loop is not counted. -/
def bracket (d : LinkDiagram) : Laurent :=
  ((d.tangleBracket true).head?.map (·.2)).getD 0

/-- The Jones polynomial of a link diagram, as a polynomial in the square root of `t`: the exponent
`2 k` stands for `t ^ k`. It is `(-A³)` to the power of minus the writhe times the bracket, at
`t = A⁻⁴`. The unknot has the value 1, and the trefoil with positive crossings
`t + t³ - t⁴`. -/
def jones (d : LinkDiagram) : Laurent :=
  let w := d.writhe
  let sign := if w % 2 = 0 then 1 else -1
  (d.bracket * .monomial (-3 * w) sign).mapExponents fun e => -e / 2

/-- The determinant of a link: the absolute value of its Jones polynomial at `t = -1`. -/
def determinant (d : LinkDiagram) : Nat :=
  -- at `t = -1` the square root of `t` is a unit `i`: split the terms by the exponent modulo 4
  let part := fun (r : Int) => (d.jones.terms.foldl (init := (0 : Int)) fun s t =>
    if t.1 % 4 = r then s + t.2 else if t.1 % 4 = (r + 2) % 4 then s - t.2 else s)
  (part 0).natAbs + (part 1).natAbs

/-! ### Meetings away from the crossings -/

/-- True if the curves can have a common point that is not an end of both: they are halved `depth`
times, and two parts without a common end are not separated (`Cubic.apart`). False means that there
is no such point, except within the last halves at a common end. -/
def canMeet : Nat → Cubic → Cubic → Bool
  | 0, p, q => !(p.apart q || p.a = q.a || p.a = q.b || p.b = q.a || p.b = q.b)
  | n + 1, p, q =>
    if p.apart q then false
    else
      let (p1, p2) := p.halves
      let (q1, q2) := q.halves
      canMeet n p1 q1 || canMeet n p1 q2 || canMeet n p2 q1 || canMeet n p2 q2

/-- The pairs of curves of the diagram, by their numbers, that can meet away from the stops. -/
def strayMeetings (d : LinkDiagram) (depth : Nat := 6) : List (Nat × Nat) :=
  let zs := d.strands.flatMap Strand.curves
  let n := zs.length
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j && canMeet depth (zs.getD i default) (zs.getD j default) then some (i, j) else none

/-! ### The drawing -/

/-- The length that is cut from a line at an undercrossing, in points: `gap`, and more where the
strands cross at a small angle, up to 5 points. -/
def cutAt (d : LinkDiagram) (gap : Rat) (p : QPoint) : Rat :=
  match d.crossings.find? (·.at_ = p) with
  | none => gap
  | some c =>
    let s := approxSqrt
      (vcross c.overDir c.underDir * vcross c.overDir c.underDir /
        (vnormSq c.overDir * vnormSq c.underDir))
    min 5 (gap / max s (1 / 2))

section Draw

variable {K : Type} [Scalar K]

/-- The path of an arc. -/
def _root_.PILean.Topology.Arc.path (a : Arc) : Picture.Path (Coord K) :=
  Cubic.path a.curves a.closed

/-- The arc as a line, cut near the undercrossings at its ends. -/
def _root_.PILean.Topology.Arc.draw (a : Arc) (d : LinkDiagram) (gap : Rat) : Elem K :=
  let e : Elem K := Picture.draw a.path
  let cutIf := fun (p : Option Pass) => match p with
    | some p => if p.level = .under then d.cutAt gap p.at_ else 0
    | none => 0
  if a.closed then e
  else
    withReduced (cutIf a.passes.head?, cutIf a.passes.getLast?) fun (start, stop) =>
      if start = 0 ∧ stop = 0 then e else e.shorten start stop

/-- A mark of the direction of the strand: a tip at the middle of the curve `z`. -/
def tipOn (z : Cubic) : Elem K :=
  let step := vsmul (1 / 64) z.midDir
  line (vsub z.mid step) (vadd z.mid step)
    |>.tips { head := [{ kind := .stealth, length := some 7, width := some 5 }] }

/-- The curve of the arcs that takes the mark of the direction: the one whose ends are farthest
apart, where a curve that ends at an undercrossing counts half. -/
def longest (as : List Arc) : Option Cubic :=
  let size := fun (z : Cubic) => vnormSq (vsub z.b z.a)
  let sized := as.flatMap fun a =>
    let n := a.curves.length
    (List.range n).map fun i =>
      let z := a.curves.getD i default
      (if 0 < i ∧ i + 1 < n then size z else size z / 4, z)
  (sized.foldl (init := none) fun best x => match best with
    | none => some x
    | some b => if b.1 < x.1 then some x else some b).map (·.2)

/-- The ink of the strand number `k`: the colors of `palette` in turn, or none for an empty one. -/
def inkOf (palette : List Ink) (k : Nat) : Option Ink := palette[k % palette.length]?

/-- The element with the ink, when there is one. -/
def inked (i : Option Ink) (e : Elem K) : Elem K := match i with
  | some i => e.stroke i
  | none => e

/-- The line number `k` of a list whose colors are those of `palette` in turn, with a mark that
tells it from the lines with the same color before it: the first round of the palette is solid, the
second one dashed and the third one dotted, and then the marks repeat. With one ink or none, the
color tells no lines apart, and all lines are solid. -/
def inRound (palette : List Ink) (k : Nat) (e : Elem K) : Elem K :=
  if palette.length ≤ 1 then e
  else match k / palette.length % 3 with
    | 0 => e
    | 1 => e.dashed
    | _ => e.dotted

/-- The diagram as an element of a picture: a line for each arc, cut near its undercrossings.

* `gap` is the length in points that is cut at an undercrossing.
* `palette` has the inks of the strands, in turn; with none, the lines take the ink of the scope.
* `arrows` puts a mark of the direction on each strand. -/
def draw (d : LinkDiagram) (gap : Rat := 7 / 2) (palette : List Ink := [])
    (arrows : Bool := false) : Elem K :=
  withReduced d fun d => withReduced d.arcs fun as =>
    let lines := as.map fun a => inked (inkOf palette a.strand) (a.draw d gap)
    let tips := if arrows then
        (List.range d.strands.length).filterMap fun k =>
          (longest ((d.strands.getD k default).arcs k)).map fun z =>
            inked (inkOf palette k) (tipOn z)
      else []
    .scope { style := { width := some (7 / 5), join := some .round } } (lines ++ tips)

/-- The diagram with an ink for each arc: arc number `i` of `d.arcs` has the ink `inks i`. This is how
a coloring of a diagram is drawn. `gap` is as in `LinkDiagram.draw`. -/
def drawColored (d : LinkDiagram) (inks : Nat → Ink) (gap : Rat := 7 / 2) : Elem K :=
  withReduced d fun d => withReduced d.arcs fun as =>
    .scope { style := { width := some (7 / 5), join := some .round } }
      ((List.range as.length).map fun i =>
        inked (some (inks i)) ((as.getD i default).draw d gap))

/-- The inks that tell strands apart: the accents and the ink of the text. -/
def _root_.PILean.Topology.strandInks : List Ink := [.accent 0, .accent 1, .accent 2, .ink]

end Draw

end LinkDiagram

end PILean.Topology
