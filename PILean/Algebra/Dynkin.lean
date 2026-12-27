/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Basic
import PILean.Algebra.Cartan
import PILean.Topology.Basic

/-!
# Dynkin diagrams

`Cartan.draw` draws the Dynkin diagram of a Cartan matrix, and `DynkinType.draw` the diagram of a
type:

```
Dynkin.E 8 |>.draw
(Dynkin.E 8).affine.draw (labels := .marks)
Cartan.draw ⟨[[2, -2], [-1, 2]]⟩
```

What is drawn between two vertices is `Cartan.bonds`. An arrow points to the shorter root. The
vertices of a connected part whose type is known (`Cartan.type?`) have the usual places
(`DynkinType.place`). Another tree is drawn along a longest path, and the rest with its vertices on
a circle.

Data that is not of a Dynkin diagram is refused: a matrix that is not a Cartan matrix
(`Cartan.problems`) and a name that is not the name of a type (`DynkinType.valid`) are a problem of
the picture, which is then not written.

`M.picture` and `t.picture` are the pictures with 34 points to the unit, the usual size. `M.draw`
and `t.draw` are elements, for which a picture of your own needs `unit := some 34`.

The circles, the places and the ends of the lines are rational, one unit between two neighbors. The
places and the shape of the arrows are conventions of the drawing.

## Main definitions

* `DynkinType.place`, `Cartan.places`: the places of the vertices.
* `DynkinLabels`: what is written at the vertices.
* `Cartan.stops`, `Cartan.pairPlace`, `Cartan.diagramPlaces`: the places of the numbers of a wide
  line, and the diagram enlarged for them.
* `Cartan.picture`, `DynkinType.picture`: the picture of the diagram alone.
* `Cartan.draw`, `DynkinType.draw`: the diagram as an element of a picture, with a coordinate at
  each vertex when it has a name.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-! ### Places -/

/-- The place of the vertex number `i` (from 0) of a type. -/
def DynkinType.place (t : DynkinType) (i : Nat) : QPoint :=
  let n := t.rank
  let onLine : QPoint := (i, 0)
  -- the branches of a fork are vectors of the length 1
  let leftFork : QPoint := if i = 0 then (1 / 5, -3 / 5) else (1 / 5, 3 / 5)
  let eShape := fun (k : Nat) => (if k = 0 then (0, 0) else if k = 1 then (2, 1)
    else ((k : Rat) - 1, 0) : QPoint)
  match t.twist, t.family with
  | 0, .D => if i + 2 < n then onLine
      else ((n : Rat) - 3 + 4 / 5, if i + 2 = n then 3 / 5 else -3 / 5)
  | 0, .E => eShape i
  | 1, .A => if n = 1 then onLine else
    if i = 0 then (((n : Rat) - 1) / 2, 1) else ((i : Rat) - 1, 0)
  | 1, .B => if n = 2 then ((if i = 0 then 0 else if i = 1 then 2 else 1), 0)
      else if i ≤ 1 then leftFork else ((i : Rat) - 1, 0)
  | 1, .D => if i ≤ 1 then leftFork else if i + 1 < n then ((i : Rat) - 1, 0)
      else ((n : Rat) - 3 + 4 / 5, if i + 1 = n then 3 / 5 else -3 / 5)
  | 1, .E => if i = 0 then (if n = 6 then (2, 2) else if n = 7 then (-1, 0) else ((n : Rat) - 1, 0))
      else eShape (i - 1)
  | 2, .A => if n % 2 = 0 then onLine else if i ≤ 1 then leftFork else ((i : Rat) - 1, 0)
  | _, _ => onLine

namespace Cartan

/-- The longest of the paths, the first one of several. -/
def longest (ps : List (List Nat)) : List Nat :=
  ps.foldl (fun best p => if best.length < p.length then p else best) []

/-- The paths without a repeated vertex that go on from `v`, away from `avoid`, one for each end. -/
def pathsFrom (M : Cartan) : Nat → List Nat → Nat → List (List Nat)
  | 0, _, v => [[v]]
  | fuel + 1, avoid, v =>
    match (M.neighbors v).filter (!avoid.contains ·) with
    | [] => [[v]]
    | next => next.flatMap fun w => (pathsFrom M fuel (v :: avoid) w).map (v :: ·)

/-- The places of the vertices of a tree: a longest path on a line, and the branches from it up and
down. It is `none` when a branch has a branch, when a vertex of the line has more than two, or when
two vertices would have one place. -/
def treePlaces? (M : Cartan) : Option (List QPoint) :=
  let n := M.size
  if M.bonds.length + 1 ≠ n then none
  else
    let line := longest ((List.range n).flatMap (M.pathsFrom n []))
    let branches : List (Nat × QPoint × Nat) := line.zipIdx.flatMap fun (v, k) =>
      ((M.neighbors v).filter (!line.contains ·)).zipIdx.flatMap fun (w, s) =>
        (longest (M.pathsFrom n [v] w)).zipIdx.map fun (u, d) =>
          (u, ((k : Rat), if s = 0 then (d : Rat) + 1 else -(d : Rat) - 1), s)
    let spine : List (Nat × QPoint × Nat) := line.zipIdx.map fun (v, k) => (v, ((k : Rat), 0), 0)
    let all := spine ++ branches
    let ps : List QPoint := all.map (·.2.1)
    if all.length = n ∧ ps.Nodup ∧ (∀ x ∈ all, x.2.2 < 2) then
      (List.range n).mapM fun v => (all.find? (·.1 = v)).map (·.2.1)
    else none

/-- The places of `n` vertices on a circle, counterclockwise from the lower left. Neighbors are
about one unit apart. The points are rational and exactly on the circle. -/
def ringPlaces (n : Nat) : List QPoint :=
  let r : Rat := max (1 / 2) ((n : Rat) * (4 / 25))
  (List.range n).map fun (i : Nat) => vsmul r (circlePoint ((i : Rat) / n - 1 / 4 - 1 / (2 * n)))

/-- The places of the vertices of a connected matrix. -/
def connectedPlaces (M : Cartan) : List QPoint :=
  match M.type? with
  | some (t, σ) => (List.range M.size).map fun v => t.place (σ.idxOf v)
  | none => (M.treePlaces?).getD (ringPlaces M.size)

/-- The least and the greatest abscissa of points. -/
def extent (ps : List QPoint) : Rat × Rat :=
  match ps with
  | [] => (0, 0)
  | p :: ps => ps.foldl (fun (a, b) q => (min a q.1, max b q.1)) (p.1, p.1)

/-- The places of the vertices, by their numbers. The connected parts are in a row, one unit apart,
and the first one starts at the abscissa 0. -/
def places (M : Cartan) : List QPoint :=
  let (placed, _) := M.components.foldl (init := (([], 0) : List (Nat × QPoint) × Rat))
    fun (done, x) c =>
      let ps := (M.part c).connectedPlaces
      let (a, b) := extent ps
      (done ++ List.zipWith (fun v (p : QPoint) => (v, (p.1 - a + x, p.2))) c ps, x + b - a + 1)
  (List.range M.size).map fun v => (placed.lookup v).getD (0, 0)

end Cartan

/-! ### The drawing -/

/-- What is written at the vertices of a Dynkin diagram. -/
inductive DynkinLabels where
  /-- The numbers: from 1 for a finite type, and from 0 for an affine type. -/
  | numbers
  /-- The simple roots `αᵢ` with these numbers. -/
  | roots
  /-- The marks of an affine diagram: the coefficients of the null root (`Cartan.marks?`). A diagram
  that is not affine has no marks, and nothing is written. -/
  | marks
  /-- These formulas, vertex by vertex. -/
  | these (fs : List String)
  /-- Nothing. -/
  | none
  deriving DecidableEq, Repr, Inhabited

namespace Cartan

/-- The radius of the circle of a vertex, in units of the distance of two neighbors. -/
def radius : Rat := 1 / 9

/-- The unit vector from `p` to `q`, with rational coordinates; it is exact when the distance is
rational, and else its relative error is below `1 / 4096`. -/
def direction (p q : QPoint) : QPoint :=
  let d := vsub q p
  let s := vnormSq d
  vsmul (1 / (ratSqrt? s).getD (approxSqrt s)) d

/-- The offsets of `n` parallel lines from the line of the centers, in radii of a vertex. -/
def offsets (n : Nat) : List Rat :=
  let step : Rat := if n ≤ 2 then 10 / 13 else if n = 3 then 3 / 5 else 1 / 2
  (List.range n).map fun (k : Nat) => step * ((k : Rat) - ((n : Rat) - 1) / 2)

/-- The parallel lines of a bond between the circles at `p` and at `q`. -/
def bondLines (n : Nat) (p q : QPoint) : List (QPoint × QPoint) :=
  let u := direction p q
  (offsets n).map fun o =>
    let c := (ratSqrt? (1 - o * o)).getD (approxSqrt (1 - o * o))
    let side := vsmul (radius * o) (vperp u)
    (vadd p (vadd (vsmul (radius * c) u) side), vsub (vadd q side) (vsmul (radius * c) u))

/-- The two lines of an arrow head with the point `at_` and the direction `u`. -/
def chevron (at_ u : QPoint) : List QPoint :=
  let back := vsub at_ (vsmul (3 / 20) u)
  [vadd back (vsmul (4 / 25) (vperp u)), at_, vsub back (vsmul (4 / 25) (vperp u))]

/-- The heads of the arrows of a bond from `p` to `q`. -/
def heads (b : BondSign) (p q : QPoint) : List (List QPoint) :=
  let u := direction p q
  let m := midpoint p q
  match b with
  | .line | .pair .. => []
  | .toSecond _ => [chevron (vadd m (vsmul (2 / 25) u)) u]
  | .toFirst _ => [chevron (vsub m (vsmul (2 / 25) u)) (vneg u)]
  | .both => [chevron (vsub m (vsmul (7 / 25) u)) (vneg u), chevron (vadd m (vsmul (7 / 25) u)) u]

/-- The side of the vertex at `p` for its label: below, above, on the right or on the left, the
first one that is free of the directions `ds` of the bonds there. -/
def labelSide (ds : List QPoint) : Side :=
  let sides : List Side := [.below, .above, .right, .left]
  let free := fun (limit : Rat) (s : Side) => ds.all fun d => vdot d s.dir < limit
  ((sides.find? (free (2 / 5))).orElse fun _ => sides.find? (free (7 / 10))).getD .below

/-! ### The places of the numbers -/

/-- The square of the distance of two points. -/
def distSq (p q : QPoint) : Rat := (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)

/-- The point at the part `t` of the way from `p` to `q`: for `t` from 0 to 1 the points of the
segment. -/
def onBond (p q : QPoint) (t : Rat) : QPoint := vadd p (vsmul t (vsub q p))

/-- The square of the distance of the point `x` to the segment from `p` to `q`. -/
def bondDistSq (p q x : QPoint) : Rat :=
  let d := vsub q p
  distSq x (onBond p q (max 0 (min 1 (vdot (vsub x p) d / vnormSq d))))

/-- The stops of a number on its bond, as parts of the way from one end to the other, in the order
in which they are tried. -/
def stops : List Rat := [1 / 2, 2 / 5, 3 / 5, 1 / 3, 2 / 3, 3 / 10, 7 / 10, 1 / 4, 3 / 4]

/-- The first stop of a number at which it is nearer to its own bond, from `p` to `q`, than to each
one of the `others`. At the stop `t` the center of the number is moved by `w` from the point `t` of
the bond. -/
def stop? (others : List (QPoint × QPoint)) (p q w : QPoint) : Option Rat :=
  stops.find? fun t =>
    let x := vadd (onBond p q t) w
    others.all fun b => decide (bondDistSq p q x < bondDistSq b.1 b.2 x)

/-- The place of a number: at its first free stop, and in the middle when no stop is free. -/
def besideBond (others : List (QPoint × QPoint)) (p q w : QPoint) : QPoint :=
  vadd (onBond p q ((stop? others p q w).getD (1 / 2))) w

/-- The bonds between the vertices `0, …, n - 1` at the places `ps`, without the one from `i` to
`j`; `joined` says which vertices are joined. -/
def otherBonds (n : Nat) (joined : Nat → Nat → Bool) (ps : List QPoint) (i j : Nat) :
    List (QPoint × QPoint) :=
  (pairs n).filterMap fun (k, l) =>
    if (k, l) ≠ (i, j) ∧ joined k l = true then some (ps.getD k (0, 0), ps.getD l (0, 0)) else none

/-- The factors by which a diagram can be enlarged to give its numbers their room. -/
def enlargements : List Rat := [1, 3 / 2, 2, 5 / 2, 3, 4]

/-- The places `ps` enlarged by the first one of the `enlargements` that is good for `ok`, and `ps`
itself when none is. The kernel reduces the places before it tests them. -/
def enlarge (ps : List QPoint) (ok : List QPoint → Bool) : List QPoint :=
  withReduced ps fun ps => withReduced
    (((enlargements.map fun f => ps.map (vsmul f)).find? fun qs => withReduced qs ok).getD ps) id

/-- True if the entries `a` and `b` of two joined vertices are drawn by lines and arrows alone: one
is -1 and the other is not below -4, or both are -2. -/
def isPlain (a b : Int) : Bool := (a = -1 && -4 ≤ b) || (b = -1 && -4 ≤ a) || (a = -2 && b = -2)

/-- The way from a bond to the center of its two numbers: up, or to the left of a vertical line. -/
def pairOffset (p q : QPoint) : QPoint :=
  let u := vperp (direction p q)
  vsmul (3 / 10) (if u.2 < 0 then vneg u else u)

/-- The bonds of the matrix other than that between the vertices `i` and `j`. -/
def others (M : Cartan) (ps : List QPoint) (i j : Nat) : List (QPoint × QPoint) :=
  otherBonds M.size (fun k l => M.entry k l != 0) ps i j

/-- The place of the two numbers of a bond that is not plain: beside the middle of its line, or,
where another bond is nearer there, beside another one of the `stops`. -/
def pairPlace (M : Cartan) (ps : List QPoint) (i j : Nat) : QPoint :=
  let (p, q) := (ps.getD i (0, 0), ps.getD j (0, 0))
  besideBond (M.others ps i j) p q (pairOffset p q)

/-- True if the numbers of each bond that is not plain have a free stop. -/
def pairsFree (M : Cartan) (ps : List QPoint) : Bool :=
  (pairs M.size).all fun (i, j) => M.entry i j == 0 || isPlain (M.entry i j) (M.entry j i) ||
    let (p, q) := (ps.getD i (0, 0), ps.getD j (0, 0))
    (stop? (M.others ps i j) p q (pairOffset p q)).isSome

/-- The places of the vertices in the drawing: `Cartan.places`, enlarged when the numbers of a bond
have no free stop there. -/
def diagramPlaces (M : Cartan) : List QPoint :=
  withReduced M.rows fun rows => enlarge (places ⟨rows⟩) (pairsFree ⟨rows⟩)

section Draw

variable {K : Type} [Scalar K]

/-- The labels of the vertices, with the number `first` for the first one. -/
def labelTexts (M : Cartan) (first : Nat) : DynkinLabels → List String
  | .numbers => (List.range M.size).map fun i => s!"${first + i}$"
  | .roots => (List.range M.size).map fun i => s!"$\\alpha_\{{first + i}}$"
  | .marks => withReduced ((M.marks?).getD []) (·.map fun a => s!"${a}$")
  | .these fs => fs.map fun f => s!"${f}$"
  | .none => []

/-- The circle with the center `c` and the radius `r`, in four curves (`Cubic.quarter`). -/
def ring (c : QPoint) (r : Rat) : List Cubic :=
  Cubic.half c (r, 0) (0, r) ++ Cubic.half c (-r, 0) (0, -r)

/-- A filled vertex: a disk, and round it a wide line whose outer edge is that of an open vertex. The
box of the disk contains no end of a line at the vertex. -/
def solid (c : QPoint) (ink : Ink) : List (Elem K) :=
  [fill (Cubic.path (ring c (radius * (7 / 10)))) ink |>.style
      { fill := some (.flat ink true), stroked := some false },
    draw (Cubic.path (ring c (radius * (7 / 8))) true) |>.width (17 / 10) |>.stroke ink]

/-- The diagram of the matrix with its vertices at the places `ps` (`Cartan.draw`). -/
def drawAt (M : Cartan) (ps : List QPoint) (texts : List String) (filled crossed : List Nat)
    (ink : Option Ink) (name : String := "") : Elem K :=
  withReduced (ps, M.rows) fun (ps, rows) =>
    let M : Cartan := ⟨rows⟩
    let at_ := fun (i : Nat) => ps.getD i (0, 0)
    let bonds := M.bonds
    let circles : List (Elem K) := (List.range M.size).flatMap fun i =>
      if filled.contains i then solid (at_ i) (ink.getD .ink)
      else [withReduced (at_ i, (((at_ i).1 + radius, (at_ i).2) : QPoint)) fun (c, d) =>
        circle (pt c) (pt d)]
    let crosses : List (Elem K) := (crossed.filter (· < M.size)).flatMap fun i =>
      let c := at_ i
      let h := radius * (12 / 17)
      [line (c.1 - h, c.2 - h) (c.1 + h, c.2 + h), line (c.1 - h, c.2 + h) (c.1 + h, c.2 - h)]
    let lines : List (Elem K) := bonds.flatMap fun ((i, j), b) =>
      let (p, q) := (at_ i, at_ j)
      (bondLines b.lines p q).map (fun (a, c) => match b with
        | .pair .. => line a c |>.width (9 / 5)
        | _ => line a c) ++
        (heads b p q).map fun cs => withReduced cs fun cs => polyline (cs.map pt)
    let pairs : List (Elem K) := bonds.filterMap fun ((i, j), b) => match b with
      | .pair x y => some (withReduced (M.pairPlace ps i j) fun p =>
          node "" s!"$({x}, {y})$" |>.pos (pt p))
      | _ => none
    let labels : List (Elem K) := (texts.zip (List.range M.size)).map fun (s, i) =>
      let side := labelSide ((M.neighbors i).map fun j => direction (at_ i) (at_ j))
      let far : Rat := if side = .below || side = .above then 1 / 3 else 2 / 5
      withReduced (vadd (at_ i) (vsmul far side.dir)) fun p => node "" s |>.pos (pt p)
    let names : List (Elem K) := if name.isEmpty then [] else
      (List.range M.size).map fun i => coord s!"v{i}" (pt (at_ i))
    .scope { name, style := { width := some (9 / 10), cap := some .round, join := some .round } }
      (circles ++ crosses ++ lines ++ pairs ++ labels ++ names)

/-- The Dynkin diagram of the matrix as an element of a picture, one unit between two neighbors. For
a matrix that is not a Cartan matrix the picture has a problem, the first one of `Cartan.problems`.
The picture needs about 34 points for one unit, as `Cartan.picture` has: write `unit := some 34` in
a picture of your own.

Two numbers beside a bond stand at its middle. Where another bond is as near there, they slide along
their own bond to the first one of the `Cartan.stops` at which their center is nearer to it than to
all others, and when some numbers have no such stop, the whole diagram is enlarged by up to a factor
of 4 (`Cartan.enlargements`). With many crossing bonds no factor can be enough; then the numbers
without a free stop stand at the middle, in the size of one unit. That a number is off the labels of
the vertices and off the other numbers is not checked.

* `name` names the diagram: with `name := "E"`, `E.v3` is the center of the vertex number 3, from 0.
* `labels` says what is written at the vertices.
* `filled` and `crossed` have the numbers (from 0) of the vertices that are filled, as in Satake
  diagrams, or crossed, as for parabolic subalgebras. -/
def draw (M : Cartan) (labels : DynkinLabels := .numbers) (filled crossed : List Nat := [])
    (name : String := "") : Elem K :=
  withReduced M.rows fun rows =>
  let M : Cartan := ⟨rows⟩
  match M.problems with
  | [] => M.drawAt M.diagramPlaces (M.labelTexts 1 labels) filled crossed none name
  | p :: _ => refusal s!"the Dynkin diagram of a matrix that is not a Cartan matrix: {p}"

/-- The picture of the diagram alone, with 34 points to the unit. The other parameters are those of
`Cartan.draw`. -/
def picture (M : Cartan) (labels : DynkinLabels := .numbers) (filled crossed : List Nat := [])
    (title : String := "") (description : String := "") : Picture K :=
  { elems := [M.draw labels filled crossed], unit := some 34, title, description }

end Draw

end Cartan

/-- The Dynkin diagram of the type as an element of a picture (`Cartan.draw`). The vertex number `i`
of an affine type is the affine root for `i = 0`, and it is filled with the first accent. `filled`
adds vertices, by the numbers from 0. For a name that is not `DynkinType.valid`, such as the affine
type of E₉, the picture has a problem. The picture needs about 34 points for one unit, as
`DynkinType.picture` has. -/
def DynkinType.draw {K : Type} [Scalar K] (t : DynkinType) (labels : DynkinLabels := .numbers)
    (filled crossed : List Nat := []) (name : String := "") : Elem K :=
  if !t.valid then refusal s!"the Dynkin diagram of {t.tex} (this is not the name of a type)"
  else withReduced t.cartan.rows fun rows =>
    let M : Cartan := ⟨rows⟩
    M.drawAt ((List.range t.size).map t.place) (M.labelTexts t.first labels)
    (if t.twist = 0 then filled else 0 :: filled) crossed
    (if t.twist = 0 then none else some (.accent 0)) name

/-- The picture of the diagram of the type alone, with 34 points to the unit. The other parameters
are those of `DynkinType.draw`. -/
def DynkinType.picture {K : Type} [Scalar K] (t : DynkinType) (labels : DynkinLabels := .numbers)
    (filled crossed : List Nat := []) (title : String := "") (description : String := "") :
    Picture K :=
  { elems := [t.draw labels filled crossed], unit := some 34, title, description }

end PILean.Algebra
