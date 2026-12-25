/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Layered
import PILean.Canvas

/-!
# Drawing graphs

A `Layout` drawn on the vector canvas (`PILean.Canvas`). The SVG and the image are written from this
drawing, so that both show the same picture. The craft follows the plots:

* one-pixel outlines on pixel centers (boxes are on whole pixels)
* text measured by the style's text engine
* nothing drawn in a series color but the clusters (faint tints of the palette).

Back to front: clusters, edges with their heads, and labels on plates of the page color. Then the
stems and arrowheads of the ports (bundled routes), node boxes, and node labels.

## Main definitions

* `Layout.draw`, `Graph.draw`: the drawing.
* `Graph.toSvg`, `Graph.toImage`, `Graph.toPng`: the written forms.
* `roundRectPath`, `NodeBox.draw`, `RoutedEdge.draw`, `PortMark.draw`, `ClusterBox.draw`: the
  parts.
-/

namespace PILean.Graph

open PILean Canvas

/-- A closed rectangle with rounded corners of radius `r` (cubic quarter arcs). -/
def roundRectPath (b : Box) (r : Float) : Outline :=
  let r := min r (min b.width b.height / 2)
  let k := Outline.kappa * r
  let p := fun (x y : Float) => (⟨x, y⟩ : Point)
  let path := (Outline.empty.moveTo (p (b.x0 + r) b.y0)).lineTo (p (b.x1 - r) b.y0)
  let path := path.cubicTo (p (b.x1 - r + k) b.y0) (p b.x1 (b.y0 + r - k)) (p b.x1 (b.y0 + r))
  let path := path.lineTo (p b.x1 (b.y1 - r))
  let path := path.cubicTo (p b.x1 (b.y1 - r + k)) (p (b.x1 - r + k) b.y1) (p (b.x1 - r) b.y1)
  let path := path.lineTo (p (b.x0 + r) b.y1)
  let path := path.cubicTo (p (b.x0 + r - k) b.y1) (p b.x0 (b.y1 - r + k)) (p b.x0 (b.y1 - r))
  let path := path.lineTo (p b.x0 (b.y0 + r))
  (path.cubicTo (p b.x0 (b.y0 + r - k)) (p (b.x0 + r - k) b.y0) (p (b.x0 + r) b.y0)).close

/-- The baseline that centers a line of text of `size` vertically at `cy`. -/
def baselineAt (cy size : Float) : Float := cy + size * 0.36

/-- The shape of a node: its outline (on pixel centers) and its label. -/
def NodeBox.draw (st : Style) (n : NodeBox) : Shape :=
  let b := n.box.inset 0.5 0.5 0.5 0.5
  let outline : Outline := match n.shape with
    | .box => Outline.rect b.x0 b.y0 b.width b.height
    | .round => roundRectPath b st.nodeRadius
    | .ellipse =>
      Outline.ellipse ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ (b.width / 2) (b.height / 2)
  let cx := (n.box.x0 + n.box.x1) / 2
  let cy := (n.box.y0 + n.box.y1) / 2
  .group #[.path outline (some (.solid n.fill)) (some { ink := n.stroke, width := 1 }),
    .text n.label ⟨cx, baselineAt cy st.nodeLabelSize⟩ st.nodeLabelSize st.inkPrimary .middle]

/-- The shape of an edge: its curve, its arrowhead and its label on a plate of the page
color. -/
def RoutedEdge.draw (st : Style) (e : RoutedEdge) : Shape :=
  let line : Line := { ink := st.edge, width := st.edgeWidth, cap := "round", join := "round" }
  let curve := Shape.path e.path none (some line)
  let head := match e.head with
    | some h => #[Shape.path h (some (.solid st.edge)) (some { line with width := 0.5 })]
    | none => #[]
  let label := match e.label with
    | some l =>
      let cx := (l.box.x0 + l.box.x1) / 2
      let cy := (l.box.y0 + l.box.y1) / 2
      #[Shape.path (roundRectPath l.box 3) (some (.solid st.background)) none,
        .text l.text ⟨cx, baselineAt cy st.noteSize⟩ st.noteSize st.inkSecondary .middle]
    | none => #[]
  .group (#[curve] ++ head ++ label)

/-- The shape of what a port draws once for its edges: the stem, as an edge's curve, and the
arrowhead. -/
def PortMark.draw (st : Style) (p : PortMark) : Shape :=
  let line : Line := { ink := st.edge, width := st.edgeWidth, cap := "round", join := "round" }
  .group ((p.stem.map fun s => #[Shape.path s none (some line)]).getD #[] ++
    (p.head.map fun h =>
      #[Shape.path h (some (.solid st.edge)) (some { line with width := 0.5 })]).getD #[])

/-- The shape of a cluster: a faint tint of a palette color, a hairline, the title at the top
left. -/
def ClusterBox.draw (st : Style) (c : ClusterBox) : Shape :=
  let ink := (st.seriesColor c.index).1
  let b := c.box.inset 0.5 0.5 0.5 0.5
  let outline := roundRectPath b 8
  .group #[.path outline (some (.solid ink)) none (opacity := 0.09),
    .path outline none (some { ink, width := 1 }) (opacity := 0.55),
    .text c.name ⟨c.box.x0 + 12, c.box.y0 + 12 + st.noteSize * 0.72⟩ st.noteSize
      st.inkSecondary .start 1.15]

/-- The drawing of a layout on the page color. -/
def Layout.draw (l : Layout) (st : Style) : Shape :=
  .group (#[.path (rect 0 0 l.width l.height) (some (.solid st.background)) none] ++
    l.clusters.map (·.draw st) ++ l.edges.map (·.draw st) ++ l.ports.map (·.draw st) ++
    l.nodes.map (·.draw st))

/-- The style `st` with the texts of the graph `g` (its node labels, edge labels and cluster
names) set once by its text engine (`TextEngine.prepare`), at the scales `scales` of the drawing,
so that the layout, the drawing and the checks of a large graph set each text once. -/
def prepared (g : Graph) (st : Style) (scales : Array Float := #[1]) : Style :=
  let texts : Array (String × Float × Float) :=
    g.nodes.map (fun n => (n.label, st.nodeLabelSize, 1)) ++
    (g.edges.filter (!·.label.isEmpty)).map (fun e => (e.label, st.noteSize, 1)) ++
    g.clusters.map (fun c => (c.name, st.noteSize, 1.15))
  { st with text := st.text.prepare (scales.flatMap fun k =>
      texts.map fun (s, size, w) => (s, TextEngine.styleOf (size * k) w)) }

/-- The labels of the graph that a text engine sets: its node labels, its edge labels and its
cluster names, without the empty ones. -/
def labels (g : Graph) : Array String :=
  (g.nodes.map (·.label) ++ g.edges.map (·.label) ++ g.clusters.map (·.name)).filter (!·.isEmpty)

/-- Why the text engine of `st` would set too much for the graph `g` under the options `o`: a
typesetter (`TextEngine.set?`, LeAnTeX by default) sets at most `o.maxTypesetLabels` labels and
`o.maxTypesetChars` characters for a graph, since each label costs it about a millisecond and its
outlines make a large SVG (`docs/design/text.md`, "Costs"). The message names the choice. An
estimator (the lettering) has no such limit. -/
def textBudgetProblem? (g : Graph) (o : LayeredOptions) (st : Style) : Option String :=
  if st.text.set?.isNone then none
  else
    let ls := g.labels
    let chars := ls.foldl (· + ·.length) 0
    if ls.size ≤ o.maxTypesetLabels && chars ≤ o.maxTypesetChars then none
    else some s!"the graph has {ls.size} labels ({chars} characters), and its text engine, a \
      typesetter, sets at most {o.maxTypesetLabels} labels and {o.maxTypesetChars} characters \
      for a graph: select the lettering (`text := .lettering` in the style), or raise \
      `maxTypesetLabels` and `maxTypesetChars` in the layout options"

/-- The most bytes of the SVG file of a graph's output (`Trust.GraphFigure`). -/
def maxSvgBytes : Nat := 256 * 1024 * 1024

/-- The most pixels of the PNG image of a graph, as for a picture. -/
def maxPixels : Nat := Canvas.maxImagePixels

/-- The scale of the PNG image of a graph, as for a picture. -/
def pngScale : Float := Canvas.pngScale.toFloat

/-- The layered layout of the graph, drawn. -/
def draw (g : Graph) (o : LayeredOptions := {}) (st : Style := {}) : Shape :=
  let st := g.prepared st
  (g.layout o st).draw st

/-- A layout as an SVG document, with text as SVG text. Text is shapes when `outlines` holds, or
when the style's text engine is not plain text (`TextMode.forSvg`). -/
def Layout.toSvg (l : Layout) (st : Style) (outlines : Bool := false) : String :=
  Svg.document l.width l.height ((l.draw st).render (.forSvg st.text st.fontFamily outlines))

/-- A layout as an RGBA image `scale` times its size (text as shapes from the style's text
engine). It has no pixels when they would be more than `maxPixels`. -/
def Layout.toImage (l : Layout) (st : Style) (scale : Float := pngScale)
    (maxPixels : Nat := Graph.maxPixels) : Image :=
  let w := (l.width * scale).ceil.toUInt64.toNat
  let h := (l.height * scale).ceil.toUInt64.toNat
  if w * h > maxPixels then { mode := .rgba, width := 0, height := 0, data := .empty }
  else (Shape.group #[l.draw st] (Affine.scale scale scale)).toImage w h st.text st.background

/-- The layered layout of the graph as an SVG document. -/
def toSvg (g : Graph) (o : LayeredOptions := {}) (st : Style := {}) (outlines : Bool := false) :
    String :=
  let st := g.prepared st
  (g.layout o st).toSvg st outlines

/-- The layered layout of the graph as an image `scale` times its size (`Layout.toImage`). -/
def toImage (g : Graph) (o : LayeredOptions := {}) (st : Style := {}) (scale : Float := pngScale)
    (maxPixels : Nat := Graph.maxPixels) : Image :=
  let st := g.prepared st #[1, scale]
  (g.layout o st).toImage st scale maxPixels

/-- The layered layout of the graph as PNG bytes; an error for an image of no pixels
(`Layout.toImage`). -/
def toPng (g : Graph) (o : LayeredOptions := {}) (st : Style := {}) (scale : Float := pngScale)
    (maxPixels : Nat := Graph.maxPixels) : Except Png.PngError ByteArray :=
  (g.toImage o st scale maxPixels).writePng

end PILean.Graph
