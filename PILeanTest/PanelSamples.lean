/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Panel.CommGrid
import PILean.Trust.Attr

/-!
# Combined pictures: figures of several kinds on one canvas

Five pictures that join panels of different kinds, each with a theorem that is linked to it:

* `diagramPlot`: a commutative square beside a parabola, with an arrow from an object of the square
  to a point of the curve.
* `tangent`: a parabola with its tangent, drawn in the coordinates of the data.
* `graphDegrees`: a graph beside a bar chart of its degrees, with an arrow from a node to the label
  of its bar.
* `twoScales`: two vertical scales in one plot, a legend, and a second plot as an inset.
* `heptagonTurns`: a regular heptagon with two diagonals over the field of its vertices, beside a
  plot in units of `π`, with an arrow from the point where the diagonals meet to a point of the
  plot.

Each theorem states the picture and what it shows: the arrows of the square, the point of contact,
the degrees, the scales, and the incidence of the two diagonals; and where the named elements are,
for each measure of the texts. The kernel decides that no picture has a problem, a floating part or
a feature that can hide a mark, and `lake test` that each figure is of the class `linked`, that each
mark is seen in both themes, that no two panels have ink that overlaps, and that the files in
`examples/` are the same byte for byte.

**Planted defects.** An arrow of the square to another object, a tangent with another slope, a bar
of another height, a second scale with another range, and a point beside the diagonals each make a
picture that the statement refuses.

## Main definitions

* `pictures`, `checks`, `goldenChecks`, `writeFiles` (`pilean-test --panel-out DIR`).
-/

namespace PILeanTest.PanelSamples

open Lean Meta PILean PILean.Exact PILean.Picture PILean.Trust

/-- The world point of a named element of a picture. -/
def place {K : Type} [Scalar K] (pic : Picture K) (id : String) : Option (K × K) :=
  (pic.plan.center? id).bind SLoc.world?

/-- The world points of the coordinates of the marks with the id `id`, in order. -/
def pointsOf {K : Type} [Scalar K] (pic : Picture K) (id : String) : List (Option (K × K)) :=
  (pic.plan.marks.filter (·.id == id)).flatMap (·.shape.locs.map SLoc.world?)

/-- True if a picture has no problem, no floating part and no feature that can hide a mark. -/
def clean {K : Type} [Scalar K] (pic : Picture K) : Bool :=
  pic.problems.isEmpty && pic.inexact.isEmpty && pic.hidden.isEmpty

/-! ### A diagram beside a plot -/

/-- A square of four objects with the claim that it commutes. -/
def square : Diagram.CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 1), (1, 1), (0, 0), (1, 0)]
  arrows := [{ src := 0, tgt := 1, label := "f" },
    { src := 0, tgt := 2, label := "g", swap := true }, { src := 1, tgt := 3, label := "h" },
    { src := 2, tgt := 3, label := "k", swap := true }]
  paths := [(0, [0, 2], [1, 3])]

/-- The parabola over the interval from -2 to 2, with a name for its last point. -/
def parabola : Panel Rat :=
  Axes.plot { x := .every (-2) 2, y := .every 0 4 }
    [curve "f" (samples (fun x => x ^ 2) (-2) 2), coord "top" at(2, 4)]

/-- The panel of a square beside the parabola, and an arrow between them. -/
def diagramPlotOf (d : Diagram.CommDiagram) : Picture Rat :=
  Panel.row [panel "cd" d, panel "plot" parabola]
    |>.add [arrow "cd.v1" "plot.top" |>.bend (3 / 10) |>.label "$F$" |>.named "F"]
    |>.picture (title := "A commutative square beside a parabola")

/-- A commutative square beside a parabola. -/
@[figure] def diagramPlot : Picture Rat := diagramPlotOf square

/-- The arrows of the diagram are drawn between its objects, its two paths have the same ends, and
the arrow `F` goes from the object `B` to the point `(2, 4)` of the parabola. -/
theorem diagramPlot_spec :
    diagramPlot = diagramPlotOf square ∧
    square.panel.drawnArrows.map (fun a => (a.1.2, a.2.2)) =
      [("v0", "v1"), ("v0", "v2"), ("v1", "v3"), ("v2", "v3")] ∧
    square.pathEnd [0, 2] 0 = square.pathEnd [1, 3] 0 ∧
    (∀ m, (diagramPlot.resolve m).center? "cd.v1" =
      some (.exact { world := (3 / 2, 9 / 4) })) ∧
    (∀ m, (diagramPlot.resolve m).center? "plot.top" =
      some (.exact { world := (13 / 2, 3) })) ∧
    figure_pins% diagramPlot :=
  ⟨rfl, by decide +kernel, by decide +kernel, Picture.center?_of_plan (by decide +kernel),
    Picture.center?_of_plan (by decide +kernel), by figure_pins⟩

figure_links diagramPlot diagramPlot_spec

/-! ### A curve with its tangent -/

/-- Axes through the origin, for the parabola and its tangent. -/
def tangentAxes : Axes Rat where
  x := { Axis.every (-2) 2 with place := .origin, tip := true, label := "$x$" }
  y := { Axis.every (-1) 4 with place := .origin, tip := true, label := "$y$" }

/-- The parabola, the line through `(0, -1)` with the slope `s`, and the point `(1, 1)`. -/
def tangentOf (s : Rat) : Picture Rat :=
  tangentAxes.plot
    [curve "f" (samples (fun x => x ^ 2) (-2) 2),
      segment at(0, -1) (.pt (2, 2 * s - 1)) |>.accent 1 |>.named "tangent",
      dot at(1, 1) |>.named "P",
      node "p" "$(1, 1)$" |>.beside "P" .right 6]
    |>.picture (title := "A parabola and its tangent")

/-- A parabola with its tangent at `(1, 1)`. -/
@[figure] def tangent : Picture Rat := tangentOf 2

/-- The line and the parabola have one common point, `(1, 1)`, the line drawn has its ends on that
line, and `P` is where the axes put `(1, 1)`. -/
theorem tangent_spec :
    tangent = tangentOf 2 ∧
    (∀ x : Rat, x ^ 2 = 2 * x - 1 ↔ x = 1) ∧
    pointsOf tangent "tangent" =
      [(0, 2 * 0 - 1), (2, 2 * 2 - 1)].map (fun p => some (tangentAxes.map.apply p)) ∧
    (∀ m, (tangent.resolve m).center? "P" =
      some (.exact { world := tangentAxes.map.apply (1, 1) })) ∧
    figure_pins% tangent := by
  refine ⟨rfl, fun x => ⟨fun h => ?_, fun h => by subst h; decide +kernel⟩, by decide +kernel,
    Picture.center?_of_plan (by decide +kernel), by figure_pins⟩
  have : (x - 1) * (x - 1) = 0 := by grind
  rcases Rat.mul_eq_zero.1 this with h | h <;> grind

figure_links tangent tangent_spec

/-! ### A graph beside its degrees -/

/-- A triangle with one more node on its third corner. -/
def g : Graph := .ofPairs [(0, 1), (1, 2), (2, 0), (2, 3)] false

/-- The degrees of the nodes of a graph without loops: the number of the edges at each node. -/
def degrees (g : Graph) : List Nat :=
  (List.range g.nodes.size).map fun i =>
    g.edges.toList.countP fun e => e.src == i || e.dst == i

/-- The numbers `ds` as bars, one for each node. -/
def degreePlot (ds : List Nat) : Panel Rat :=
  Axes.plot
    { x := { Axis.names (ds.zipIdx.map fun d => toString d.2) with label := "vertex" }
      y := { Axis.every 0 3 with grid := true, label := "degree" }
      size := (3, 2) }
    [bars "deg" (ds.zipIdx.map fun d => (((d.2 + 1 : Nat) : Rat), ((d.1 : Nat) : Rat))) (1 / 2)]

/-- The graph beside the numbers `ds` as bars, and an arrow from node 3 to the label of the fourth
bar. -/
def graphDegreesOf (ds : List Nat) : Picture Rat :=
  Panel.row [panel "g" (g.at (.given #[(0, 0), (0, 2), (1, 1), (2, 1)])),
      panel "plot" (degreePlot ds)]
    |>.add [arrow "g.v3" (anchor "plot.x-tick-3" .south) |>.dashed |>.bend (-1 / 3)
      |>.named "link"]
    |>.picture (title := "A graph beside its degrees")

/-- A graph beside its degrees. -/
@[figure] def graphDegrees : Picture Rat := graphDegreesOf (degrees g)

/-- The heights of the bars, read from the marks: the difference of the ordinates of the first two
corners of each, in units of the axis (`2/3` of the picture). -/
def barHeights (pic : Picture Rat) (n : Nat) : List (Option Rat) :=
  (List.range n).map fun i =>
    match pointsOf pic s!"plot.deg.b{i}" with
    | some a :: some b :: some c :: _ => some ((max (max a.2 b.2) c.2 - min (min a.2 b.2) c.2)
        * (3 / 2))
    | _ => none

/-- The edges of the graph are drawn, the degrees are 2, 2, 3 and 1, and the bars have these
heights. -/
theorem graphDegrees_spec :
    graphDegrees = graphDegreesOf (degrees g) ∧
    Graph.drawnEdges (g.at (.given #[(0, 0), (0, 2), (1, 1), (2, 1)])).body =
      [("v0", "v1", false), ("v1", "v2", false), ("v2", "v0", false), ("v2", "v3", false)] ∧
    degrees g = [2, 2, 3, 1] ∧
    barHeights graphDegrees 4 = (degrees g).map (fun d => some ((d : Nat) : Rat)) ∧
    (∀ m, (graphDegrees.resolve m).center? "g.v3" = some (.exact { world := (2, 1) })) ∧
    figure_pins% graphDegrees :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    Picture.center?_of_plan (by decide +kernel), by figure_pins⟩

figure_links graphDegrees graphDegrees_spec

/-! ### Two scales, a legend and an inset -/

/-- The parabola near zero. -/
def near0 : Panel Rat :=
  Axes.plot { x := .every 0 1, y := .every 0 1 } [curve "f" (samples (· ^ 2) 0 1)]

/-- Axes with the ordinates from 0 to 16 on the left and from 0 to `h` on the right. -/
def scales (h : Rat) : Axes Rat :=
  { x := .every 0 4, y := .every 0 16 4, y2 := some (.every 0 h 25) }

/-- `x²` in the scale of the left side and `25 x` in that of the right side. -/
def twoScalesOf (h : Rat) : Picture Rat :=
  (scales h).plot [curve "sq" (samples (· ^ 2) 0 4)]
    (right := [curve "lin" [(0, 0), (4, 100)] |>.dashed])
    (legend := [("sq", "$x^2$"), ("lin", "$25x$")]) (legendAt := .southEast)
    |>.inset (panel "zoom" near0) (1 / 2, 9 / 5) (7 / 4, 14 / 5)
    |>.picture (title := "Two scales, a legend and an inset")

/-- Two vertical scales, a legend and an inset. -/
@[figure] def twoScales : Picture Rat := twoScalesOf 100

/-- The line is where the second scale puts `(0, 0)` and `(4, 100)`, the last points of the two
curves are at one place, the upper right corner, and the inset has its box in the place for it. -/
theorem twoScales_spec :
    twoScales = twoScalesOf 100 ∧
    pointsOf twoScales "lin" =
      [(0, 0), (4, 100)].map (fun p => some ((scales 100).map2.apply p)) ∧
    (scales 100).map.apply (4, 4 ^ 2) = (4, 3) ∧ (scales 100).map2.apply (4, 25 * 4) = (4, 3) ∧
    (∀ m, (twoScales.resolve m).center? "zoom.box-sw" =
      some (.exact { world := (1 / 2, 293 / 160) })) ∧
    (∀ m, (twoScales.resolve m).center? "zoom.box-ne" =
      some (.exact { world := (7 / 4, 443 / 160) })) ∧
    figure_pins% twoScales :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    Picture.center?_of_plan (by decide +kernel), Picture.center?_of_plan (by decide +kernel),
    by figure_pins⟩

figure_links twoScales twoScales_spec

/-! ### A regular heptagon beside a function of the angle -/

/-- Vertex `k` of the regular heptagon, over the field that holds it. -/
def v (k : Nat) : PolygonField 7 × PolygonField 7 := vertex 7 k

/-- The regular heptagon with the diagonals from vertex 0 to vertex 2 and from vertex 1 to vertex
4, and the dot `X` at the coordinate `x`. -/
def heptagonOf (x : Coord (PolygonField 7)) : List (Elem (PolygonField 7)) :=
  [polygon ((List.range 7).map fun k => .pt (v k)) |>.named "P",
    segment (.pt (v 0)) (.pt (v 2)) |>.accent 1 |>.named "d",
    segment (.pt (v 1)) (.pt (v 4)) |>.accent 1 |>.named "e",
    coord "X" x, dot "X"]

/-- The number of the vertex as a function of the angle, in units of `π`, with a dot at the angle
`2π/7`. -/
def turns : Panel Rat :=
  Axes.plot { x := .pi 0 2, y := .every 0 7 }
    [curve "f" [(0, 0), (2, 7)], coord "one" at(2 / 7, 1), dot "one"]

/-- The heptagon with its dot at `x`, beside the plot, and an arrow between them. -/
def heptagonTurnsOf (x : Coord (PolygonField 7)) : Picture (PolygonField 7) :=
  Panel.row [panel "hept" (heptagonOf x), panel "plot" (turns.over _)]
    |>.add [arrow "hept.X" "plot.one" |>.bend (3 / 20) |>.dashed |>.named "link"]
    |>.picture (title := "A regular heptagon beside the angles of its vertices")

/-- A regular heptagon with two diagonals, beside the angles of its vertices. -/
@[figure] def heptagonTurns : Picture (PolygonField 7) := heptagonTurnsOf (.meet "d" "e")

/-- True if the point `X` of a picture of the heptagon is on the lines of both diagonals, whose ends
are read from their marks. -/
def onDiagonals (pic : Picture (PolygonField 7)) : Bool :=
  ["hept.d", "hept.e"].all fun s =>
    match pointsOf pic s, place pic "hept.X" with
    | [some a, some b], some x => Geo.collinear a b x
    | _, _ => false

/-- True if the seven points `v 0`, …, `v 6` are the vertices of a regular heptagon in the unit
circle, counterclockwise: they are on the circle, the sides from `v k` to `v (k + 1)` have one
length, and every other vertex is strictly to the left of each side. So the seven points are
different, and the polygon is convex and not a star. The point `v 7` is `v 0`. -/
def regular (v : Nat → PolygonField 7 × PolygonField 7) : Bool :=
  v 7 == v 0 && (List.range 7).all fun k =>
    Geo.onCircle (v k) Vec.origin 1 &&
      Scalar.isZero (Geo.radiusSq (v k) (v (k + 1)) - Geo.radiusSq (v 0) (v 1)) &&
      (List.range 7).all fun j => j == k || j == (k + 1) % 7 ||
        Scalar.pos (Vec.vcross (Vec.vsub (v (k + 1)) (v k)) (Vec.vsub (v j) (v k)))

/-- The heptagon is regular (`regular`): convex, with its vertices on the unit circle and seven
sides of one length. The point `X` is on both diagonals, exactly; and the dot of the plot is at the
angle `2π/7`: `4/7` to the right of the corner of the plot, and `3/7` above it. -/
theorem heptagonTurns_spec :
    heptagonTurns = heptagonTurnsOf (.meet "d" "e") ∧
    regular v = true ∧
    onDiagonals heptagonTurns = true ∧
    (place heptagonTurns "plot.one").bind (fun p =>
      (place heptagonTurns "plot.box-sw").map (Vec.vsub p)) =
      some (Scalar.ofRat (4 / 7), Scalar.ofRat (3 / 7)) ∧
    figure_pins% heptagonTurns :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by figure_pins⟩

figure_links heptagonTurns heptagonTurns_spec

/-! ### All five -/

/-- No picture has a problem, a floating part or a feature that can hide a mark. -/
theorem samples_clean : clean diagramPlot = true ∧ clean tangent = true ∧
    clean graphDegrees = true ∧ clean twoScales = true ∧ clean heptagonTurns = true := by
  decide +kernel

/-- info: "linked linked linked linked linked" -/
#guard_msgs in
#eval show MetaM String from do
  let mut r := #[]
  for (f, t) in [(``diagramPlot, ``diagramPlot_spec), (``tangent, ``tangent_spec),
      (``graphDegrees, ``graphDegrees_spec), (``twoScales, ``twoScales_spec),
      (``heptagonTurns, ``heptagonTurns_spec)] do
    r := r.push <| ← match ← linkClass f t {} with
      | .ok .linked => pure "linked"
      | .ok _ => pure "of another class"
      | .error m => m.toString
  return " ".intercalate r.toList

set_option maxHeartbeats 2000000 in
/-- info: [none, none, none, none, none] -/
#guard_msgs in
#eval show MetaM (List (Option String)) from
  [``diagramPlot, ``tangent, ``graphDegrees, ``twoScales, ``heptagonTurns].mapM
    compiledPictureProblem?

/-! ### Planted defects -/

/-- The square with its arrow `h` to the object `C`. -/
def wrongSquare : Diagram.CommDiagram :=
  { square with arrows := square.arrows.set 2 { src := 1, tgt := 2, label := "h" } }

/-- The arrows of the square are not those of the wrong one. -/
theorem planted_arrows : wrongSquare.panel.drawnArrows ≠ square.panel.drawnArrows := by
  rw [show wrongSquare.panel = wrongSquare.panelWith {} from rfl,
    show square.panel = square.panelWith {} from rfl,
    Diagram.CommDiagram.drawnArrows_panelWith, Diagram.CommDiagram.drawnArrows_panelWith]
  decide +kernel

/-- Each statement refuses a picture with one wrong part, also when that picture is clean. -/
theorem planted :
    clean (diagramPlotOf wrongSquare) = true ∧
    pointsOf (tangentOf 1) "tangent" ≠ pointsOf tangent "tangent" ∧
    clean (graphDegreesOf [2, 2, 3, 2]) = true ∧
    barHeights (graphDegreesOf [2, 2, 3, 2]) 4 ≠ (degrees g).map (fun d => some ((d : Nat) : Rat)) ∧
    clean (twoScalesOf 125) = true ∧
    pointsOf (twoScalesOf 125) "lin" ≠ pointsOf twoScales "lin" ∧
    onDiagonals (heptagonTurnsOf (.pt (Vec.vlerp (v 0) (v 2) (1 / 5)))) = false := by
  decide +kernel

/-- The two stars with seven corners and one point taken seven times are not regular heptagons,
although they are on the circle and have equal sides. -/
theorem planted_regular : regular (fun k => vertex 7 (2 * k)) = false ∧
    regular (fun k => vertex 7 (3 * k)) = false ∧ regular (fun _ => vertex 7 0) = false := by
  decide +kernel

/-! ### Checks in compiled code, and the files -/

/-- What the checks and the files need of a picture over any field. -/
structure Sample where
  /-- The name of the files, after `panel-`. -/
  name : String
  /-- The pairs of marks and themes in which a mark is not seen are none. -/
  seen : Unit → Bool
  /-- The panels whose ink overlaps. -/
  crowded : Unit → List (String × String)
  /-- The SVG file in a theme. -/
  svg : Theme → Except String String
  /-- The PNG file in a theme. -/
  png : Theme → Except String ByteArray
  /-- The PDF file in a theme. -/
  pdf : Theme → Except String ByteArray

/-- The sample of a picture. -/
def sampleOf {K : Type} [Scalar K] [Approx K] (name : String) (pic : Picture K) : Sample where
  name
  seen _ := pic.visibility.isEmpty
  crowded _ := pic.crowded
  svg theme := pic.toSvg { theme }
  png theme := pic.toPng { theme }
  pdf theme := pic.toPdf { theme }

/-- The five pictures. -/
def pictures : List Sample :=
  [sampleOf "diagram-plot" diagramPlot, sampleOf "tangent" tangent,
    sampleOf "graph-degrees" graphDegrees, sampleOf "two-scales" twoScales,
    sampleOf "heptagon-turns" heptagonTurns]

/-- The checks that need compiled code. -/
def checks : Array (String × Bool) :=
  (pictures.flatMap fun s =>
    [(s!"combined pictures: every mark of `{s.name}` is seen, in both themes", s.seen ()),
      (s!"combined pictures: no two panels of `{s.name}` have ink that overlaps",
        (s.crowded ()).isEmpty),
      (s!"combined pictures: `{s.name}` has a PDF file", match s.pdf Theme.light with
        | .ok b => b.size > 1000 && b.toList.take 5 == "%PDF-".toUTF8.toList
        | .error _ => false)]).toArray

/-- The golden files of the pictures in `examples/`: the SVG file in the light and in the dark
theme, and the PNG file in the light one. `update` writes them. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r := #[]
  for s in pictures do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      let stem := s!"panel-{s.name}{suffix}"
      let png := if suffix.isEmpty then
        [(s!"{stem}.png", (s.png theme).toOption.getD .empty)] else []
      for (file, bytes) in (s!"{stem}.svg", ((s.svg theme).toOption.getD "").toUTF8) :: png do
        let path : System.FilePath := "examples" / file
        if update then
          IO.FS.writeBinFile path bytes
          IO.println s!"wrote {path}"
        else
          let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
          r := r.push (s!"combined pictures golden {path}: same",
            !bytes.isEmpty && old.data == bytes.data)
  return r

/-- Writes the pictures as PNG files in both themes and as PDF files into the folder `dir`, to look
at. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for s in pictures do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      IO.FS.writeBinFile (dir / s!"panel-{s.name}{suffix}.png") (← IO.ofExcept (s.png theme))
    IO.FS.writeBinFile (dir / s!"panel-{s.name}.pdf") (← IO.ofExcept (s.pdf Theme.light))

end PILeanTest.PanelSamples
