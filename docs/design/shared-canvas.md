# The shared canvas: design

This note gives the design of one canvas on which a commutative diagram, a graph, a function
plot, a plane construction and free drawing stand together, refer to each other and move
together. The canvas is the picture core (`docs/design/picture-core.md`): a combined figure is a
`Picture K`, and nothing else. What this design adds is

* the **panel**: elements with a box, made from any kind of figure by one function, `panel`;
* the **axes**: an exact map from data to the picture, applied to ordinary elements;
* the **field of the regular polygons**, which also holds several square roots at once;
* the rules for combining, naming, animating and checking panels.

Steps 1, 2, 3, 4, 5, 6, 7 and 8 of section 11, the panels, the axes, the diagrams, the commutative
diagrams, the graphs, the plane geometry, the finished drawings and the field with its audit, are
built. The rest is not. The signatures and the five pictures of section 1 were first compiled in a
prototype against the library; section 12 says what was run with the prototype and what was not.

| Module | Contents |
|---|---|
| `PILean.Panel.Basic` | `Panel`, `ToPanel`, `panel`, `Panel.add`, `row`, `column`, `inset`, `picture` |
| `PILean.Panel.Number` | `Elem.mapNum`, `Panel.over`: a rational panel in a picture over another field |
| `PILean.Panel.Crowded` | `Picture.crowded`: the panels whose drawn ink overlaps, in compiled code |
| `PILean.Panel.Diagram` | the exact marks of a `Diagram` as elements, and their read-back |
| `PILean.Panel.CommDiagram`, `CommRoute`, `CommText`, `CommProofs`, `CommGrid` | commutative diagrams on the nodes and edges of the core; rows and columns that size themselves |
| `PILean.Panel.Graph` | graphs on the nodes and edges of the core |
| `PILean.Graph.Straight`, `Graph.Stress`, `Graph.Planar` | exact places for a graph: the stress layout, the planar layout, and the test for crossings |
| `PILean.Panel.Plane` | the words of plane geometry as elements over any field |
| `PILean.Panel.Drawn` | any finished drawing (`Canvas.Shape`) as an illustration |
| `PILean.Axes.Map` | `AxisMap`: the map of the data, on every element |
| `PILean.Axes.Basic` | `Tick`, `Axis`, `Axes`, `Axes.plot`, `numberLine` |
| `PILean.Axes.Series` | `curve`, `points`, `bars`, `histogram`, `area`, `steps`, `errorBars`, `valuesAt`, `Axes.cut` |
| `PILean.Axes.Sample` | `samples`, `sinPi`, `cosPi`, `decades`: sampled functions in rational arithmetic |
| `PILean.Axes.Faithful` | the induction over the elements behind `AxisMap.locs_elems` |
| `PILean.Axes.Proofs` | the statements of section 9 about the axes |
| `PILean.Exact.RealCyc` | the field `RealCyc m`, `PolygonField n`, its instances `Scalar` and `Approx` |

`Panel`, `panel`, the axes and the series are in the namespace `PILean.Picture`, so a file opens
one namespace.

## 1. Five pictures

These are complete. Each has no problem, no floating part and no feature that can hide a mark
(`problems`, `inexact` and `hidden` are empty, by the kernel).

**A diagram beside a plot, joined by an arrow.** `square : Diagram.CommDiagram` is the value that
an author writes today.

```lean
def parabola : Panel Rat :=
  Axes.plot { x := .every (-2) 2, y := .every 0 4 }
    [curve "f" (samples (fun x => x ^ 2) (-2) 2), coord "top" at(2, 4)]

def fig1 : Picture Rat :=
  Panel.row [panel "cd" square, panel "plot" parabola]
    |>.add [arrow "cd.v1" "plot.top" |>.bend |>.label "$F$"]
    |>.picture
```

**A curve with its tangent.** The body of a plot is a list of ordinary elements, in the
coordinates of the data.

```lean
def fig2 : Picture Rat :=
  Axes.plot { x := { Axis.every (-2) 2 with place := .origin, tip := true, label := "$x$" },
              y := { Axis.every (-1) 4 with place := .origin, tip := true, label := "$y$" } }
    [curve "f" (samples (fun x => x ^ 2) (-2) 2),
     segment at(0, -1) at(2, 3) |>.accent 1 |>.named "tangent",
     dot at(1, 1) |>.named "P",
     node "p" "$(1, 1)$" |>.beside "P" .right 6]
    |>.picture
```

**A graph beside its degrees.**

```lean
def g : Graph := .ofPairs [(0, 1), (1, 2), (2, 0), (2, 3)] false

def degrees : Panel Rat :=
  Axes.plot { x := { Axis.names ["0", "1", "2", "3"] with label := "vertex" },
              y := { Axis.every 0 3 with grid := true }, size := (3, 2) }
    [bars "deg" [(1, 2), (2, 2), (3, 3), (4, 1)]]

def fig3 : Picture Rat :=
  Panel.row [panel "g" (g.at (.given #[(0, 0), (0, 2), (1, 1), (2, 1)])), panel "plot" degrees]
    |>.add [arrow "g.v3" (anchor "plot.x-tick-3" .south) |>.dashed |>.bend (-1 / 3)]
    |>.picture
```

**Two scales, a legend in the plot, and an inset.**

```lean
def near0 : Panel Rat :=
  Axes.plot { x := .every 0 1, y := .every 0 1 } [curve "f" (samples (· ^ 2) 0 1)]

def fig4 : Picture Rat :=
  Axes.plot { x := .every 0 4, y := .every 0 16 4, y2 := some (.every 0 100 25) }
    [curve "sq" (samples (· ^ 2) 0 4)]
    (right := [curve "lin" [(0, 0), (4, 100)] |>.dashed])
    (legend := [("sq", "$x^2$"), ("lin", "$25x$")]) (legendAt := .southEast)
    |>.inset (panel "zoom" near0) (1 / 2, 9 / 5) (7 / 4, 14 / 5)
    |>.picture
```

**A regular heptagon beside a function of the angle.** The meeting point of the two diagonals is
exact, and so is the point at the angle `2π/7`.

```lean
def heptagon : List (Elem (PolygonField 7)) :=
  [polygon ((List.range 7).map fun k => .pt (vertex 7 k)) |>.named "P",
   segment (.pt (vertex 7 0)) (.pt (vertex 7 2)) |>.accent 1 |>.named "d",
   segment (.pt (vertex 7 1)) (.pt (vertex 7 4)) |>.accent 1 |>.named "e",
   coord "X" (.meet "d" "e"), dot "X"]

def turns : Panel Rat :=
  Axes.plot { x := .pi 0 2, y := .every 0 7 }
    [curve "f" [(0, 0), (2, 7)], coord "one" at(2 / 7, 1), dot "one"]

def fig5 : Picture (PolygonField 7) :=
  Panel.row [panel "hept" heptagon, panel "plot" (turns.over _)]
    |>.add [arrow "hept.X" "plot.one" |>.dashed]
    |>.picture
```

The rules that an author needs:

1. `panel "name" x` makes a panel of `x`: a figure, a list of elements, or a panel.
2. Inside a plot, coordinates are those of the data. Everywhere else they are those of the
   picture.
3. An element of a panel is `"name.element"`. A link between panels is drawn after both, by `add`.
4. `row`, `column` and `inset` place panels; `picture` ends the figure.

## 2. The decisions

| Decision | Reason |
|---|---|
| A combined figure is a `Picture K`. No new constructor of `Leaf`, `Elem` or `Coord`. | Names, scopes, exact marks, the rules about hiding, the trust record, the three writers and the scenes apply as they are. |
| Old kinds enter through a class, `ToPanel`; their renderers stay. | Their drawings differ from the core's in page size, line joins and tints, so no output could stay byte-identical through the core. |
| Two ways in: exact where the old value still holds exact data, and drawn where it holds floating-point numbers. The type of the old value decides which. | An author cannot take the inexact way by mistake, and no floating place is called exact. |
| The axes rewrite the coordinates of elements. They do not put the elements in a scaled scope. | A scale below 1/10 in a scope is refused by the rules about hiding (`Hide.collapse`), and data commonly need one. |
| Every axis is affine. Angles are counted in units of π, and logarithmic data in decades. | The map stays exact in the field, and every element can be drawn in data coordinates. |
| Layout uses the exact boxes that panels declare, with gaps in units of the picture. | Positions do not depend on fonts, and stay points without an offset on the page, which the rules about covering need. |
| One new field, indexed by one natural number. | A number cannot describe a wrong field; an index that holds a polynomial or a tower can. |
| No clip by default. Data outside the axes are a problem, and `Axes.cut` cuts exactly. | A clip excludes the standing `linked`, and a silent cut hides data. |
| No rule about hiding and no standing is relaxed. | The meaning of `linked` is the same for a combined figure. |

## 3. Panels

```lean
structure Panel (K : Type) where
  name : String
  body : List (Elem K)
  lo : K × K                       -- the box that the layout uses
  hi : K × K
  deriving DecidableEq, Repr

class ToPanel (α : Type u) (K : outParam Type) where
  toPanel : String → α → Panel K

def panel [ToPanel α K] (name : String) (x : α) : Panel K

namespace Panel
def elem    (p : Panel K) : Elem K                       -- the scope with the name of the panel
def add     (p : Panel K) (es : List (Elem K)) : Panel K
def row     (ps : List (Panel K)) (gap : Rat := 1) : Panel K
def column  (ps : List (Panel K)) (gap : Rat := 1) : Panel K
def inset   (p inner : Panel K) (lo hi : K × K) : Panel K
def scaled  (p : Panel K) (k : K) : Panel K
def over    (K : Type) [Scalar K] (p : Panel Rat) : Panel K
def picture (p : Panel K) (width : Rat := 360) (title : String := "") : Picture K
end Panel
```

A panel is plain data. `elem` is the scope that has the name of the panel, with nine named
coordinates of its box in front of the body: `box` (the center), `box-n`, `box-e`, `box-s`,
`box-w` and the four corners `box-ne`, …. They are coordinates, so they draw nothing. The names
of these nine are reserved in a panel; a second one is the problem `duplicateName`. A panel without
a name, such as a row that is not an argument of `panel`, adds no name and has no such points. A
reference to a scope itself is a problem in the core, so an arrow to a whole panel goes to one of
these points.

**The box.** An exact kind computes its box. The box of a list of elements is the box of the exact
locations of its marks; an ellipse with the conjugate radii `u` and `v` counts as the rectangle
about its center of the half sides `|u.1| + |v.1|` and `|u.2| + |v.2|`, and a circle likewise,
with its radius and that radius turned. This holds the curve and needs no square root. An arc, a
bend and a curve by directions count by their coordinates only. A named coordinate, a text and a location
without an exact world point do not count. An author who wants another box writes the structure.

**Placing.** `row` puts the boxes from left to right on one middle height, `gap` units apart;
`column` puts them from top to bottom on one middle line. `inset` scales a panel by one factor to
fit a box of the outer panel and centers it. Texts, line widths and tick lengths are lengths on
the page and do not scale. The scale of an inset is a scope of the core, so an inset smaller than
a tenth of its panel is refused by `hidden`; the author gives the inner plot a smaller `size`
instead.

**The room for labels.** The boxes do not hold the texts, because the size of a text is known only
when it is set. `Picture.crowded` (floating, in compiled code) lists the pairs of panels whose
drawn ink overlaps, for tests and for the warnings of a build. It draws each panel of a pair alone
and compares the pixels. An inset is not compared with the panel that holds it.

**Other fields.** `Elem.mapNum f` applies `f` to every number of an element. `Panel.over K` is
`mapNum Scalar.ofRat`; it puts a rational panel in a picture over `K`.

## 4. Axes

### The map

```lean
structure AxisMap (K : Type) where      -- (x, y) goes to (sx x + tx, sy y + ty)
  sx : K
  sy : K
  tx : K
  ty : K

def AxisMap.coord? (m : AxisMap K) : Coord K → Option (Coord K)
def AxisMap.path?  (m : AxisMap K) : Path (Coord K) → Option (Path (Coord K))
def AxisMap.elems  (m : AxisMap K) : List (Elem K) → List (Elem K)
def AxisMap.xform  (m : AxisMap K) : Xform K
```

The meaning of `m.elems es` is one sentence: **its marks have the exact locations that the marks
of the scope `es` under the transformation `m.xform` have.** The rewriting gives them without the
scope. It follows from the core's own rules:

* A point is mapped, and a vector is mapped by the linear part. A name keeps its place, so an
  element in data coordinates can refer to a named element of the plot.
* `between`, `corner`, `foot` and `lineMeet` are of the mapped points. A foot is thus a foot on
  the page, and a right angle at it is checked as such.
* A circle about a point is an ellipse when the two scales differ.
* A transformation `s` inside the body becomes `m ∘ s ∘ m⁻¹`, as steps.
* A bend, an arc, `outIn` and a direction that the field does not hold have no exact image when
  the two scales differ. Such an element is `misused`, with the words "drawing in data
  coordinates (it has no exact image)". Nothing is approximated in silence.
* Texts, line widths, tips and offsets in points do not change.

### Axes and plots

```lean
structure Tick (K : Type) where
  at_ : K
  label : String := ""                  -- LaTeX

inductive AxisPlace | low | high | origin | none

structure Axis (K : Type) where
  lo : K
  hi : K
  ticks : List (Tick K) := []
  minor : List K := []
  label : String := ""
  place : AxisPlace := .low
  tip : Bool := false
  grid : Bool := false
  reversed : Bool := false

def Axis.every   (lo hi : Rat) (step : Rat := 1) (text : Rat → String := ratText) : Axis K
def Axis.pi      (lo hi : Rat) (step : Rat := 1 / 2) : Axis K
def Axis.decades (lo hi : Int) : Axis K
def Axis.names   (ns : List String) : Axis K

structure Axes (K : Type) where
  x : Axis K
  y : Axis K
  y2 : Option (Axis K) := none
  size : Rat × Rat := (4, 3)            -- in units of the picture
  overflow : Bool := false

def Axes.map  (A : Axes K) : AxisMap K
def Axes.map2 (A : Axes K) : AxisMap K
def Axes.plot (A : Axes K) (body : List (Elem K)) (right : List (Elem K) := [])
    (legend : List (String × String) := []) (legendAt : Anchor := .northEast) : Panel K
def Axes.cut  (A : Axes K) (ps : List (K × K)) : List (List (K × K))
def numberLine (a : Axis K) (width : Rat) (body : List (Elem K)) : Panel K
```

`right` is in the coordinates of the second axis. A legend entry names an element of the plot and
gives its text; the sample line has the style of that element.

| Name in a plot | What it is |
|---|---|
| `x-axis`, `y-axis`, `y2-axis` | the axis lines |
| `x-tick-i`, `y-tick-i`, `y2-tick-i` | the label of tick `i`, from 0; a named coordinate when the tick has no text |
| `x-grid-i`, `y-grid-i` | the grid line of tick `i`; none under the line of an axis |
| `x-label`, `y-label`, `y2-label` | the labels of the axes |
| `legend-i`, `legend-text-i` | the sample line and the text of entry `i` |

The label of the vertical axis stands upright above the axis. The core has no turned node, and a
text along the axis, far enough to clear the tick labels, is beyond the distance that the rules
about hiding accept. `Axis.label` is therefore never turned.

**Series are elements.** `curve "f" ps` is a named polyline, and `points`, `bars`, `histogram`,
`area`, `steps`, `errorBars` and `valuesAt` are likewise functions to `Elem K`, in data
coordinates. Every modifier applies to them.

**Order.** The grid, the bars and the areas are on the layer `background`, in this order; the axes,
the curves and the texts are on `main`. A filled mark then comes after no line or text of another
panel. The outline of a bar has no line at its base, where the axis is: two lines at one place leave
neither with ink of its own, and `Picture.visibility` reports that. For the same reason a tick is on
the outer side of its axis, no grid line is under the line of an axis, and a tick that another axis
covers, such as the zero where two axes cross, is a named coordinate alone. An outline has no
`close`, because `Hide.exactBox?` accepts straight segments and Bézier curves only. An area over
whole grid lines hides them, and `hidden` says so.

**Outside the axes.** A path or a marker of the body with a point outside the box of the axes is
`misused`, with the words "a place outside the axes". `Axes.cut` gives the parts of a polyline
inside the box, with exact ends. `overflow := true` allows such elements, uncut.

### Units of π, decades and sampled functions

An axis counts in a unit that its labels show.

* `Axis.pi (-1) 2` counts in units of π. The abscissa `1 / 2` is the angle `π/2`; the tick, the
  point and a link to it are exact.
* `Axis.decades 0 3` counts in powers of ten: the ordinate `k` is `10 ^ k`. The function
  `decades : Rat → Rat` gives the decimal logarithm, exact at the powers of ten and rounded to 24
  binary digits elsewhere. `decadePoints` maps data with it and declares the element an
  illustration unless each value is a power of ten.
* `sinPi` and `cosPi` give the sine and the cosine of `π t`, rounded to 40 binary digits.
  `sampled "sin" sinPi 0 2` is the curve through the samples, declared an illustration.

These functions use rational arithmetic with a fixed rounding and no `Float`. The kernel computes
them, so a picture that uses them can still be audited, with the standing `linked-floating`. A
sample of a Lean function on `Float` is possible (`sampledFloat`); the kernel cannot compute it,
and the figure is an illustration.

`samples f lo hi n` samples a function on `Rat`. Its points are exact points of the graph, and the
lines between them are lines. The theorem that a figure can carry is about the points.

## 5. How each kind enters

| Kind | What `panel` gives | Exact | Left to the renderer or declared |
|---|---|---|---|
| `CommDiagram`, `FinQuiver` | nodes and edges of the core, `3/2` units to a grid step | the centers, the arrows as data | where an arrow meets the box of its object, as in the core |
| The other diagram kinds (`Diagram`) | one element for each mark | every coordinate | nothing |
| `Graph` with positions: `g.at layout` | nodes and edges of the core | the positions of a `Diagram.Layout`, the edge list | the border cuts |
| `Graph` with a computed layout: `g.layered` | nodes and edges of the core, routes as curves | the edge list | the places: declared, computed in `Float` |
| Exact data of a plot | `Axes.plot` with `curve`, `points`, `bars` | every datum and tick | nothing |
| Plane constructions over a field | the elements of `Panel.Plane` | every point | roots that the field does not hold |
| `Plot.Figure`, `Plane.Figure`, `Graph.Layout` | the finished drawing | nothing | the whole panel, declared |

**Graphs.** `Graph.drawnNodes` and `Graph.drawnEdges` read the nodes and the edges back from the
elements. `Graph.drawnNodes_at` and `Graph.drawnEdges_at` state that they are those of the graph, in
order; `Graph.center?_at` that node `i` is at its point in the resolved picture; and
`Graph.drawnEdges_layered` that a layered panel has the edges of the graph. The places of a layout
can be computed: `Graph.stressPlaces` for any graph, and `Graph.planarPlaces?` for a planar one,
with the theorem that its drawing has no crossing.

**Diagrams.** `Diagram.elems` translates mark `i` to element `i`. The name of a part is short:

| Part | Name | Part | Name |
|---|---|---|---|
| `vertex i` | `v1` | `set k` | `set1` |
| `edge i j` | `e0-2` | `member x m` | `m1-3` |
| `cell i j` | `c0-1` | `step k` | `step1` |
| `entry i j` | `t0-1` | `datum k n` | `d0-7` |
| `strand i` | `s1` | `curve j` | `curve0` |
| `arrow k i j` | `a0` | `axis k`, `note k` | `axis0`, `note0` |
| `twoCell k` | `cell0` | `header a i` | `h0-1` |

When several marks have one part, the first has the name and the others add `-tip`, `-tail`,
`-label`, or `-1`, `-2`, …. Naming is linear in the number of marks. The ends of the names are
numbers, so no name has a dot.

**Commutative diagrams** use the core's nodes, so an arrow ends at the measured box of its object,
and not at the estimate `labelHalf`. The names are those of the table, so a link written for one
is right for the other. The builder also has the rest of tikz-cd's arrows: two-sided, double-shaft
and triple arrows, harpoons, squiggly lines, sloped labels, loops on each side, `out` and `in`,
and shifts. They are a new type of options, `CDStyle`, by the numbers of the arrows of the diagram
(`CommDiagram.panelWith`, `CDOptions.styles`): so a style cannot change what an arrow joins, and
the claims of the diagram stay about what is drawn. `ArrowStyle` and `CDArrow` do not change. Two
shafts are two lines, and an arrow under another one is cut: neither `double` nor a halo is used,
because the rules on hiding refuse both. `CDGrid` places the objects in rows and columns by an
estimate of the texts' sizes that the kernel computes, or by the measured sizes.

**Plane geometry.** `Panel.Plane` has the words that the core does not have yet: `lens`,
`labelBeside`, `tickAt`, and lines and rays cut at a box. They are elements over any field. The
functions of the same names in `PILean.Plane.Exact` do not change: a project that uses them gets
the same drawings.

**Finished drawings.** `Canvas.Shape.elems` translates the paths, texts and groups of any old
drawing, one unit to the point (or `perUnit` points to the unit), with `y` up. Each floating-point
number becomes the dyadic rational that it is. A drawing with its page is a `Canvas.Drawn`; plots,
plane figures and laid-out graphs give theirs by `drawn`. The panel is a scope with the
illustration "drawn in floating point". Colors are the fixed colors of the style of the old figure;
the author passes `Style.dark` for a dark page. A turned text is set along a path that is not
stroked (a text decoration), which keeps the angle of a text that is upside down; a sloped label
would turn it over. The kernel has a model of `Float`, so the conversion is an opaque function
with a proved equation: the picture does not rebuild from the kernel's term of its value, and a
figure with a drawn panel can be neither `linked` nor `linked-floating`; a weak link gives
`partial`. A group with an id is a named scope; other shapes have no name.

## 6. Names, links and problems

The names are the core's (picture core, section 3). Three rules follow from it:

* A link between two panels is an element after both, in the scope around them (`Panel.add`). An
  element inside a panel that was moved cannot name an element outside it: the core reports
  `misused`.
* Panels nest: in `panel "top" (Panel.row [panel "a" x, panel "b" y])`, an element is
  `top.a.name`. A `row` without a name adds nothing.
* Two panels of one name are the problem `duplicateName`.

## 7. The field of the regular polygons

```lean
structure RealCyc (m : Nat) where
  coeffs : List Rat                     -- in 1, g, g², … for g = 2 cos (2π/m); the last not zero
  deriving DecidableEq, Repr

instance : Scalar (RealCyc m)
instance : Approx (RealCyc m)
abbrev PolygonField (n : Nat) := RealCyc (Nat.lcm 4 n)
def vertex [Scalar K] (n k : Nat) : K × K        -- vertex k of the regular n-gon
```

`RealCyc m` is the field of the rational combinations of the numbers `cos (2πk/m)`. When 4 divides
`m`, it holds the cosine and the sine of every multiple of the turn `1/m`, so `rotate (k / m)` is
exact in it. The minimal polynomial of the generator is computed from the cyclotomic polynomial of
`m`; no author gives a polynomial, an interval or a claim of irreducibility.

* **Square roots.** When 4 divides `m`, the field holds `√p` for each odd prime `p` that divides
  `m`, as a Gauss sum of cosines, and `√2` when 8 divides `m`. `sqrt?` finds the root of every
  rational number whose root is a rational multiple of a product of these, and checks it by
  squaring. `RealCyc 24` holds `√2`, `√3` and `√6`; `RealCyc 120` holds `√5` too. The root of an
  irrational number is `none`, so the location is left to the renderer and listed by `inexact`.
* **Normal form.** The type is plain data, so it is compared and decoded as data. Every operation
  gives a number in normal form: fewer coefficients than the degree, the last not zero. Two
  numbers in normal form are equal exactly when their lists are. An author builds numbers with
  numerals, `vertex` and the operations; the audit refuses a list that is not in normal form.
* **Signs.** A number that is not zero has a sign, found by halving an interval that holds the
  generator and no other root of its polynomial. The number of halvings comes from the
  coefficients: the norm of an algebraic integer that is not zero is at least 1.
* **Correctness** is proved in `mathlib/PILeanMathlib/RealCyc.lean`, by the value
  `RealCyc.val : RealCyc m → ℝ`: the operations have the values that their names say, for numbers in
  normal form `isZero` holds exactly when the value is zero, `pos` exactly when it is positive (so
  the number of halvings is enough), and `unit? t` is `(cos (2πt), sin (2πt))`. There is no
  instance of `LawfulScalar`, whose laws range over every list.
* **Cost.** The degree is `φ(m)/2`: 4 for the pentagon, 6 for the heptagon and for the 9-gon, 16
  for the 17-gon and for `RealCyc 120`. The kernel decides the statements about a polygon with two
  diagonals in half a second at degree 4, two seconds at degree 6, and eight seconds at degree 16.
* `QSqrt d` stays: it is faster and finds every root that it holds. `Zeta5` and `QSqrt5` stay as
  they are; `Zeta5.toReal : Zeta5 → PolygonField 5 × PolygonField 5` takes a point over.

## 8. Animation

A panel is a named scope, and an object of a scene is a named element. So the stage of a scene is
`p.elem` for a panel `p`, and:

| Motion | How |
|---|---|
| Move, fade or enter a panel | `slide "cd" (0, 1)`, `fadeOut "plot"`, as for each object |
| Move one element of it | `slide "cd.v1" …`, `create "plot.f"` |
| Links follow | a link is an element that names its ends, so it follows them without a clip |
| Turn or scale a panel about its center | `turn "cd" (1 / 4)`: the center is the coordinate `box` of the panel |
| Change the range of an axis | a dependent element: the panel as a function of a tracked value |
| A second view of a part | the camera's lenses; an `inset` is another panel, not a view |
| A key-frame motion | `Plane.Motion.embedded`, an illustration in its scope |

The range of an axis moves so:

```lean
def grow : Scene Rat where
  trackers := [("t", 2)]
  derived := [fun v => (panel "plot" (plotTo (v "t"))).elem]
  play := [set "t" 8]
```

Here `plotTo h` is the panel of a plot whose axis ends at `h`. At each rational time the plot is a
new exact panel, so its ticks and points are exact at every time.

One change of the scene model is needed. The center of an object comes from its coordinates today,
and a panel with moved parts or with texts beside points has none (`Scene.Problem.noCenter`).
`Scene.centerOf?` takes the coordinate `box` of a scope that has one, under the scope's own exact
transformation, before it looks at the other coordinates.

## 9. What is proved

For the maps:

```lean
theorem AxisMap.locs_elems (m : AxisMap Rat) (es : List (Elem Rat))
    (h : ({ elems := m.elems es } : Picture Rat).problems = [])
    (hi : ({ elems := m.elems es } : Picture Rat).inexact = [])
    (hd : Elem.nestingList es < maxDepth) :
    ({ elems := m.elems es } : Picture Rat).plan.marks.map (·.shape.locs.map SLoc.world?) =
      ({ elems := [scope es |>.xform m.xform] } : Picture Rat).plan.marks.map
        (·.shape.locs.map SLoc.world?)

theorem Axes.map_low [LawfulScalar K] (A : Axes K) :
    A.map.apply (A.x.first, A.y.first) = Vec.origin
theorem Axes.map_high [LawfulScalar K] (A : Axes K) (hx : A.x.flat = false)
    (hy : A.y.flat = false) : A.map.apply (A.x.last, A.y.last) =
      (Scalar.ofRat A.size.1, Scalar.ofRat A.size.2)
theorem Axes.cut_mem (A : Axes Rat) (hx : A.x.lo < A.x.hi) (hy : A.y.lo < A.y.hi)
    (hl : l ∈ A.cut ps) (hp : p ∈ l) :
    (A.x.lo ≤ p.1 ∧ p.1 ≤ A.x.hi) ∧ A.y.lo ≤ p.2 ∧ p.2 ≤ A.y.hi
```

`Axis.first` is the number at the left or lower end on the page and `Axis.last` that at the other
end, so the corners hold for reversed axes too. The two further hypotheses of `locs_elems` are
needed. The scope on the right side takes one level of the depth that the core allows, and a circle
about two points in unequal scales, in a scope at a place that the renderer gives, has three
locations as an ellipse and two as a circle. `AxisMap.exactLocs_elems` needs no `inexact = []` and
speaks of the exact locations alone. A location with an offset in points has no `SLoc.world?`:
`locs_elems` says only that it is there, and the kernel computes its place for each figure. For the layout,
`Panel.rowAt_succ`: the box of a panel of a row starts one gap after the end of the box before it,
over any numbers; `Panel.row_getElem?`: panel `i` of a row is placed at that abscissa; and the same
for a column. Over `Rat`, `Panel.placeAff_corner` states where the map of a placed panel puts each
point of its box, `Panel.insetScale_fits` that an inset is not larger than its box, and
`Panel.boxOf_holds`, with its forms for circles and ellipses, what the box of a list of elements
holds. `Elem.mapNum_id` and `Elem.mapNum_mapNum` state that `mapNum` is a functor.

For the diagrams, the elements are read back:

```lean
theorem Shape.ofLeaf?_toLeaf (n : String) (s : Shape) :
    Shape.ofLeaf? (s.toLeaf n) = some s.drawn
theorem Diagram.shapes?_elems (d : Diagram) :
    shapes? d.elems = some (d.marks.map (·.shape.drawn))
theorem Diagram.plan_locs (d : Diagram) :
    ({ elems := d.elems } : Picture Rat).plan.marks.map (·.shape.locs.map worldPoint?) =
      d.marks.map (·.shape.points.map some)
theorem Diagram.elems_problems (d : Diagram) :
    ({ elems := d.elems } : Picture Rat).problems = []
theorem Diagram.names_nodup (d : Diagram) : d.names.Nodup
theorem Part.key_eq_iff {p q : Part} : p.key = q.key ↔ p.withoutEnds = q.withoutEnds
```

`Part.key` is not injective: the key of an arrow has its number and not its ends, so two arrows of
one number have one key. On the parts that are no arrows it is (`Part.eq_of_key_eq`), and the names
of the elements of one diagram are distinct in every case.

`Shape.drawn` is the shape without the two choices that the core makes itself: the side `auto` of
a text is above, and the gap of a double line is the core's. With these, a statement `Faithful` of
a kind about its parts and shapes is a statement about the embedded elements. For a commutative
diagram and a graph on core nodes, the theorem is that the named nodes are the objects at their
positions and the edges are the arrows, in order.

A statement about one figure needs none of these: `Picture.center?_of_plan` with
`by decide +kernel` states the place of a named element, as for every picture. For example, the
point `P` of the second picture is at `(3, 6/5)`.

`LawfulScalar` has an instance for `Rat` only, so the general statements about axes and
placed panels are over `Rat`. Over another field, the kernel computes the statement for each figure.

The theorems about the old writers (`Plot.Exact`, `Plane.Exact`, `Diagram.toPlane`) stay about
them. They say nothing about a panel.

## 10. Outputs, trust and cost

**Existing outputs.** No instance of `ToOutputs`, no default and no field of an old kind changes.
All files of `examples/` stay byte-identical, and each step is tested for it. Two steps change the
source of the renderer or its imports (the images, step 9, and the scenes, step 10, where the
identity covers them); then `rendererId` changes in new records, and no drawing does.

**Standings.** A combined figure uses the instance of `Picture K`.

| The figure has | Standing that it can have |
|---|---|
| exact panels, border cuts as the core makes them | `linked` |
| a panel sampled in rational arithmetic, declared | `linked-floating` |
| a panel drawn from `Float` | neither of the two; an illustration |

**The audit.** It rebuilds pictures over `Rat` and `QSqrt d`. The constructor
`Rebuilt.realCyc (m : Nat) (pic : Picture (RealCyc m))` adds the new field, with the check that the
instances are PILean's, in `Trust/Decode.lean` and in `compiledPictureProblem?`. The audit reads
`m` as a natural number, and nothing else of the field comes from the project. This comes after
the theorems of section 7: before them, a picture over `RealCyc m` is drawn and cannot be
`linked`.

**Images above 65,536 cells.** At or below the limit nothing changes. Above it, where a drawing is
an error today, `Canvas.Shape.image` holds the pixels: an image object in PDF, direct sampling in
PNG. In SVG it is one `image` element whose `href` is a PNG that PILean writes. The check of inert
SVG then accepts one more thing: the attribute `href` of `image`, with the exact prefix
`data:image/png;base64,`, whose bytes decode in PILean's own PNG reader to the size that the
element states, at most 64,000,000 pixels. All other `data:` values stay refused, `xlink:href`
included. An image stays an illustration.

**Cost in the kernel.** The three lists of the first picture take 1.3 s together. A named place
takes milliseconds. Naming and mapping are linear in the number of elements. The rules about
hiding compare each filled mark with the other marks, so their cost grows with the square of the
number of bars: 40 bars and 80 bars together take half a minute of processor time. `histogram`
draws all its bars as one filled path, and a plot with more than about 40 bars uses it.

## 11. The steps

Each step has its own files and can land alone when the steps that it needs are in. The shared
lists (`PILean.lean`, `PILean/Trust/AuditSources.lean`, `PILeanTest/Main.lean`,
`PILeanTest/Axioms.lean`, `docs/DESIGN.md`, `docs/TIKZ-RANGE.md`, the API pages of the manual) are
edited in a separate last commit of each step.

Every step has the gate: `lake build --wfail` and `lake test`, with every file of `examples/`
byte-identical and no new axiom. The table gives what each step adds to it.

| Step | Size | Files | Needs | Its own gate |
|---|---|---|---|---|
| 1. Panels (built) | medium | new `PILean/Panel/Basic.lean`, `Panel/Number.lean`, `Panel/Crowded.lean`, `PILeanTest/Panels.lean` | – | exact places in rows, columns and insets by the kernel; `mapNum id` is the identity; planted: two panels of one name, a second `box`, an inset below a tenth |
| 2. Axes (built) | large | new `PILean/Axes.lean`, `Axes/Map.lean`, `Axes/Faithful.lean`, `Axes/Basic.lean`, `Axes/Series.lean`, `Axes/Sample.lean`, `Axes/Proofs.lean`, `PILeanTest/AxesChecks.lean` | 1 | `locs_elems` and the corners proved; pictures 2 and 4 with three empty lists; planted: a tick at a wrong value, a point outside, a bend in unequal scales, bars above a text |
| 3. Diagrams (built) | medium | new `PILean/Panel/Diagram.lean`, `PILeanTest/PanelDiagrams.lean` | 1 | the read-back and the names proved; each of the kinds embedded once; planted: a moved mark, a changed text |
| 4. Commutative diagrams (built) | large | new `PILean/Panel/CommRoute.lean`, `Panel/CommText.lean`, `Panel/CommDiagram.lean`, `Panel/CommProofs.lean`, `Panel/CommGrid.lean`, `PILeanTest/PanelCommDiagrams.lean` | 1 | objects and arrows proved; picture 1; a chart of all arrow styles as a golden; planted: an arrow to a wrong object |
| 5. Graphs (built) | medium | new `PILean/Panel/Graph.lean`, `PILean/Graph/Straight.lean`, `Graph/Stress.lean`, `Graph/Planar.lean`, `PILeanTest/PanelGraphs.lean` | 1 | the edge list proved; places of `g.layered` against the old layout within a tolerance; planted: a dropped edge, a turned edge, a moved node, a crossing |
| 6. Plane geometry (built) | medium | new `PILean/Panel/Plane.lean`, `PILeanTest/PanelPlane.lean` | – | places against `Plane.Exact` within a tolerance; exact incidences by the kernel |
| 7. Finished drawings (built) | medium | new `PILean/Panel/Drawn.lean`, `PILeanTest/PanelDrawn.lean` | 1 | each control point is the exact value of the old number; drawings compared as images; planted: a drawn panel offered for a link is refused |
| 8a. The field (built) | large | new `PILean/Exact/RealCyc.lean`, `PILeanTest/RealCyc.lean`, `mathlib/PILeanMathlib/RealCyc.lean` | – | the field and the signs proved over the real numbers; regular polygons to 20 sides close exactly; signs against enclosures; planted: a list that is not in normal form |
| 8b. The field in the audit (built) | small | `PILean/Trust/Decode.lean`, `PILean/Trust/Attr.lean`, `PILeanTest/DecodeChecks.lean`, `docs/TRUST.md` | 8a | a heptagon audited as `linked`; planted: another instance of `Scalar`, another compiled value |
| 9a. Large images in PDF and PNG | medium | `PILean/Canvas.lean`, `PILean/Picture/Render.lean`, `PILean/Pdf/Write.lean`, `PILean/Raster/SvgRender.lean`, `PILeanTest/LargeImages.lean` | the web, camera, morph and output branches merged | 257 × 256 cells read back from both; 256 × 256 cells byte-identical |
| 9b. Large images in SVG | medium | `PILean/Svg/Inert.lean`, `PILean/Picture/Render.lean`, `PILeanTest/Inert.lean`, `docs/TRUST.md` | 9a; the owner's approval (section 13) | a set of hostile `href` values, each refused; a second reader of the change |
| 10. Panels in scenes | medium | `PILean/Scene/Semantics.lean`, new `PILean/Panel/Motion.lean`, `PILeanTest/PanelScenes.lean` | 1, 2; the camera and morph branches merged | a panel turned about its center; a link that follows; an axis range exact at three times; the old scenes unchanged |
| 11. Combined samples | small | new `PILeanTest/PanelSamples.lean`, new files in `examples/`, a manual page | 2, 3, 4, 5, 8b | the five pictures as goldens in both themes, each with a linked theorem |

Steps 1, 6 and 8a start together. Steps 2, 3, 4, 5 and 7 can then run side by side: no two of them
share a file outside the shared lists. Steps 3 and 4 use the same names for objects and arrows;
the table of section 5 is their contract.

`docs/TIKZ-RANGE.md` changes with step 2 (the rows F2a; ticks in multiples of π are exact in units
of π) and with steps 3 to 7 (R1 to R5 are reached by panels, with the old renderers kept).

## 12. What was checked, and what was not

The prototype has `Panel`, `row`, `column`, `inset`, `over`, the box of elements, `AxisMap` on all
elements, `Axes.plot` with the second axis and the legend, `curve`, `bars`, `samples`, `sinPi`,
`decades`, commutative diagrams with a part of the arrow styles, `Graph.at`, and `RealCyc`.

Checked with it:

* The five pictures: `problems`, `inexact` and `hidden` are empty by `decide +kernel`, and their
  SVG files were looked at, with the built-in lettering.
* `AxisMap.elems` against the scaled scope, for one body with circles, feet, meets and a scope that
  is moved, turned and scaled, in equal and in unequal scales: the same exact locations. The scaled
  scope is refused by `hidden` and the rewriting is not.
* Regular polygons with 5, 7, 9 and 17 sides with two diagonals and their meeting point; `√2`,
  `√3` and `√5` together in `RealCyc 120`, with the sign of `√2 + √3 - √5` and a quotient, by the
  kernel.
* A scene that slides, fades and turns panels, with a link that follows, and one that changes the
  range of an axis: no problems, and exact places at the times that were tried.
* Pictures 1 to 4 rebuild from the kernel's terms of their values, equal to what their compiled
  code gives (`compiledPictureProblem?`). Picture 5 is refused there for its field, which step 8b
  changes. A picture with a place that comes from `Float` is refused, and the kernel cannot
  compute the `hidden` of one with filled marks.
* The statements of section 9 and the instances for the old kinds have been elaborated, without
  proofs.

Not checked with it: the general theorems of section 9 and the correctness of section 7; LeAnTeX, PDF and
the program `pilean-audit` on a combined picture; the rest of the arrow styles;
the images; key-frame motions as clips.

## 13. What the owner decides

1. **The meaning of R1 to R5.** The range table says "re-base onto the core". This design makes
   every old kind reachable from the core and keeps the old renderers, because retiring them would
   change nearly all existing drawings. Recommended: accept this as R1 to R5.
2. **PNG data inside SVG.** Step 9b widens the check of inert SVG in the one narrow form of
   section 10. Recommended: yes. Without it, an image above 65,536 cells is written to PDF and PNG
   only, and its SVG stays an error. Step 9a and all other steps do not depend on the answer.

## 14. What was not taken

* **A scaled scope for the data.** It is one line, and it draws rightly. It cannot be `linked` for
  most data (section 2).
* **A third coordinate system for elements** (a constructor `Coord.data`). Every proof about
  coordinates would change, and an element would depend on the axes around it.
* **Gaps of a layout in points.** They look the same at each scale, but each location of a moved
  panel then has an offset on the page, and a filled mark in a later panel is refused as covering.
* **A tower of quadratic fields** (`Adjoin K d`). It holds several roots with a complete `sqrt?`,
  but not the heptagon; its correctness needs that each `d` has no root in the field below; and
  the audit would rebuild a type that nests.
* **A field given by a polynomial and an interval.** One type for every real number field, but a
  polynomial with a factor gives wrong signs without an error.
* **A logarithmic scale in the axes.** The map is not affine: a segment has no exact image, and
  free drawing would need rules of its own.
* **New constructors of `Plot.Series` and `Diagram.Shape`.** Code that matches on them, here and in
  other projects, would break.
