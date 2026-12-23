/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Axes.Basic

/-!
# Series: data as elements

Each function of this module gives one element with a name, in the coordinates of data, for the body
of `Axes.plot`. Every modifier of an element applies to it: `curve "f" ps |>.accent 1 |>.dashed`.
A datum of a series that is a scope has a name of its own, so that `bars "deg"` has the bars
`deg.b0`, `deg.b1` and so on.

| Series | Parts | What it draws |
|---|---|---|
| `curve` | | the polyline through the points |
| `steps` | | the graph of a function that is constant between the abscissas |
| `points` | `p0` … | a marker at each point |
| `bars` | `b0` …, `v0` … | a bar from a base to each value, and the point of the value |
| `histogram` | | the bars between given edges, as one path |
| `area` | | the region between the points and a base |
| `intervals`, `errorBars` | `e0` … | an interval of values at each abscissa, with end strokes |
| `valuesAt` | `v0` … | the text of each value beside its point |

Bars, histograms and areas are on the layer `background`, under the axes, the curves and the texts.
A bar has no line at its base, where the line of the axis is. A bar is a path, and an arrow cannot
end at a path: `arrow "a" "deg.v0"` goes to the named coordinate at the value of bar `deg.b0`. A
path of straight segments is what the rules about hidden marks read. A histogram of many bins is one
mark, so it costs far less to check
than bars do.

`Axes.cut` gives the parts of a polyline inside the axes, with exact ends (`Axes.cut_mem`, in
`PILean.Axes.Proofs`).
-/

namespace PILean.Picture

open Vec

variable {K : Type}

/-! ### Lines -/

/-- The polyline through the points. -/
def curve (name : String) (ps : List (K × K)) : Elem K := polyline (ps.map .pt) |>.named name

/-- The points and the corners of the graph of a function that has the value of each point up to the
next abscissa. -/
def Impl.stairs : List (K × K) → List (K × K)
  | p :: q :: ps => p :: (q.1, p.2) :: stairs (q :: ps)
  | ps => ps

/-- The graph of the function that has the value of each point from its abscissa up to the next one:
horizontal lines, joined by vertical ones. -/
def steps (name : String) (ps : List (K × K)) : Elem K := curve name (Impl.stairs ps)

/-! ### Markers and texts -/

/-- A marker at each point: `p0`, `p1` and so on, in the scope `name`. -/
def points (name : String) (ps : List (K × K)) : Elem K :=
  scope (ps.zipIdx.map fun (p, i) => dot (.pt p) |>.named s!"p{i}") |>.named name

/-- The text of the value of each point, above it, or below it for `below := true`: `v0`, `v1` and
so on, in the scope `name`. `text` gives the text of a number, such as `ratText`. -/
def valuesAt [Scalar K] (name : String) (ps : List (K × K)) (text : K → String)
    (below : Bool := false) : Elem K :=
  scope (ps.zipIdx.map fun (p, i) =>
    node s!"v{i}" (text p.2)
      |>.pos (.nudge (.pt p) (0, if below then -4 else 4)) (if below then .north else .south))
    |>.textSize 8 |>.named name

/-- The interval from the second number of each datum to the third, at the abscissa that is the
first, with a stroke at each end: `e0`, `e1` and so on, in the scope `name`. -/
def intervals (name : String) (ps : List (K × K × K)) : Elem K :=
  scope (ps.zipIdx.map fun ((x, lo, hi), i) =>
    let a : Coord K := .pt (x, lo)
    let b : Coord K := .pt (x, hi)
    draw (.segs [.move a, .line b, .move (.nudge a (-3, 0)), .line (.nudge a (3, 0)),
      .move (.nudge b (-3, 0)), .line (.nudge b (3, 0))]) |>.named s!"e{i}") |>.named name

/-- The interval of values that are not farther than `e` from `y` at the abscissa `x`, for each
datum `(x, y, e)`, as `intervals` draws it. -/
def errorBars [Scalar K] (name : String) (ps : List (K × K × K)) : Elem K :=
  intervals name (ps.map fun (x, y, e) => (x, y - e, y + e))

/-! ### Filled series -/

/-- The outline of the rectangle with the opposite corners `p` and `q` but for its lower side, or
for its left side with `across := true`. The filled region is the whole rectangle. -/
def Impl.boxPath (p q : K × K) (across : Bool := false) : List (Seg (Coord K)) :=
  let a : K × K := if across then (q.1, p.2) else (p.1, q.2)
  let b : K × K := if across then (p.1, q.2) else (q.1, p.2)
  [.move (.pt p), .line (.pt a), .line (.pt q), .line (.pt b)]

/-- A bar from the ordinate `base` to the value of each point, `width` units of the data wide and
centered at its abscissa: `b0`, `b1` and so on, in the scope `name`. With `across := true` the bars
are horizontal: a point `(v, y)` has a bar at the ordinate `y` from `base` to the abscissa `v`. The
point of bar `b0`, in the middle of its end, is the named coordinate `v0`, and so on: an arrow to a
bar goes there. -/
def bars [Scalar K] (name : String) (ps : List (K × K)) (width : Rat := 3 / 5)
    (base : K := Scalar.ofRat 0) (across : Bool := false) : Elem K :=
  let h : K := Scalar.ofRat (width / 2)
  scope ((ps.zipIdx.map fun (p, i) =>
    draw (.segs (if across then Impl.boxPath (base, p.2 - h) (p.1, p.2 + h) true
      else Impl.boxPath (p.1 - h, base) (p.1 + h, p.2))) |>.named s!"b{i}") ++
      ps.zipIdx.map fun (p, i) => coord s!"v{i}" (.pt p))
    |>.tint |>.onLayer .background |>.named name

/-- The text in the problem `misused` of a histogram whose numbers of edges and of heights do not
fit. -/
def histogramText : String := Leaf.fault "a histogram needs one edge more than it has heights"

/-- The bins of a histogram: a rectangle over each interval between two edges in a row. -/
def Impl.bins [Scalar K] (base : K) : List K → List K → List (Seg (Coord K))
  | a :: b :: es, h :: hs => Impl.boxPath (a, base) (b, h) ++ bins base (b :: es) hs
  | _, _ => []

/-- The histogram with the bins between the numbers `edges` in a row and the heights `heights`, as
one path. There is one edge more than there are heights; other numbers are the problem `misused`.
`binCounts` counts data in bins. -/
def histogram [Scalar K] (name : String) (edges heights : List K) (base : K := Scalar.ofRat 0) :
    Elem K :=
  let e : Elem K := draw (.segs (Impl.bins base edges heights)) |>.tint |>.onLayer .background
    |>.named name
  if edges.length == heights.length + 1 then e else e.refuse histogramText

/-- The number of the data `xs` in each bin between two of the numbers `edges` in a row. A bin has
its left edge and not its right one, and the last bin has both. -/
def binCounts (edges xs : List Rat) : List Nat :=
  match edges with
  | a :: b :: [] => [xs.countP fun x => a ≤ x && x ≤ b]
  | a :: b :: es => (xs.countP fun x => a ≤ x && x < b) :: binCounts (b :: es) xs
  | _ => []

/-- The region between the polyline through the points and the ordinate `base`, without a line
around it. -/
def area [Scalar K] (name : String) (ps : List (K × K)) (base : K := Scalar.ofRat 0) : Elem K :=
  let cs : List (K × K) := match ps, ps.getLast? with
    | p :: _, some q => (p.1, base) :: ps ++ [(q.1, base), (p.1, base)]
    | _, _ => []
  polyline (cs.map .pt) |>.tint |>.noStroke |>.onLayer .background |>.named name

/-! ### The part of a polyline inside the axes -/

/-- A half plane: the points `(x, y)` where `a x + b y + c` is not negative. -/
structure Impl.Half (K : Type) where
  /-- The factor of the abscissa. -/
  a : K
  /-- The factor of the ordinate. -/
  b : K
  /-- The constant. -/
  c : K

/-- The number that is not negative in the half plane. -/
def Impl.Half.value [Scalar K] (h : Impl.Half K) (p : K × K) : K := h.a * p.1 + h.b * p.2 + h.c

/-- True if the point is in the half plane. -/
def Impl.Half.has [Scalar K] (h : Impl.Half K) (p : K × K) : Bool :=
  !klt (h.value p) (Scalar.ofRat 0)

/-- The point where the segment from `p` to `q` crosses the border of the half plane. -/
def Impl.Half.cross [Scalar K] (h : Impl.Half K) (p q : K × K) : K × K :=
  vadd p (vsmul (h.value p / (h.value p - h.value q)) (vsub q p))

/-- The parts in the half plane of the polyline from `p` through the points, in front of which the
part `part` (the last point first) is already there. -/
def Impl.Half.parts [Scalar K] (h : Impl.Half K) (p : K × K) (part : List (K × K)) :
    List (K × K) → List (List (K × K))
  | [] => [part.reverse]
  | q :: qs =>
    if h.has q then
      if h.has p || Scalar.isZero (h.value q) then parts h q (q :: part) qs
      else parts h q [q, h.cross p q] qs
    else if h.has p && !Scalar.isZero (h.value p) then
      (h.cross p q :: part).reverse :: parts h q [] qs
    else part.reverse :: parts h q [] qs

/-- The parts of a polyline in the half plane, each with two points or more. -/
def Impl.Half.cut [Scalar K] (h : Impl.Half K) : List (K × K) → List (List (K × K))
  | [] => []
  | p :: ps => (h.parts p (if h.has p then [p] else []) ps).filter fun l => 2 ≤ l.length

/-- The four half planes whose common part is the rectangle of the data between the ends of the
axes. -/
def Axes.halves [Scalar K] (A : Axes K) : List (Impl.Half K) :=
  let z : K := Scalar.ofRat 0
  let w := A.x.hi - A.x.lo
  let h := A.y.hi - A.y.lo
  [⟨w, z, -(w * A.x.lo)⟩, ⟨-w, z, w * A.x.hi⟩, ⟨z, h, -(h * A.y.lo)⟩, ⟨z, -h, h * A.y.hi⟩]

/-- The parts of the polyline through `ps` between the ends of the axes, in order: where the
polyline leaves the axes, a part ends at the exact point of the crossing. A part has two points or
more. For data of the second vertical axis, `A.right.cut`. -/
def Axes.cut [Scalar K] (A : Axes K) (ps : List (K × K)) : List (List (K × K)) :=
  A.halves.foldl (fun parts h => parts.flatMap h.cut) [ps]

end PILean.Picture
