/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Raster.SvgRender
import PILean.Text.Engine

/-!
# The vector canvas

A small composable drawing model: shapes (paths with a fill and a stroke), text, and groups with a
transformation, an opacity and a clip. A drawing is a value (`Shape`). It is written as SVG
(`Shape.toSvg`) or drawn as an image (`Shape.toImage`) from the same SVG nodes (`Shape.render`), so
the two agree. Plots and graphs are built on it, and it can be used directly.

* **Transformations** are applied to the geometry when the drawing is written. The output has no
  `transform` attributes (except the rotation of SVG text). Thus every renderer, PILean's own
  included, draws it the same way. A stroke's width is scaled by the transformation's largest scale.
* **Paints** are colors or gradients (`Raster.Paint`, linear or radial, interpolated in linear
  light). A gradient is written to SVG with stops sampled so that SVG's own interpolation shows the
  same colors (`Raster.gradientNode`).
* **Clips** are paths, transformed with their group and written as `clipPath` elements.
* **Fill rules**: a path is filled, and a group is clipped, by the non-zero rule or by the even-odd
  rule (`Raster.FillRule`). SVG writes `fill-rule` and `clip-rule`; the image and the PDF read
  them from the same nodes.
* **Text** is a placeholder that the output resolves. It becomes SVG text in the style's font family
  (`TextMode.native`), or shapes from a `TextEngine` (`TextMode.shapes`), which is how text reaches
  images. Its position is its anchor point on the baseline.
* Ids of clips and gradients are numbered in drawing order, so the output is deterministic.
* **Metadata** (`ShapeInfo`, `Shape.tagged`): an accessible title and description, CSS classes, a
  stable id and the name of a Lean declaration, attached to a shape. SVG writes them as a `g` with
  `id`, `class` and `data-lean-decl` attributes and `title` and `desc` children. An image draws the
  shape alone (the rasterizer skips `title` and `desc`). Ids and classes are reduced to ASCII
  letters, digits, `_`, `-` and `.`, so that what a caller passes cannot become markup or a link.
  Titles and descriptions are text, escaped by the writer.

## Main definitions

* `Fill`, `Line`, `LinePart`, `ShapeInfo`, `Shape`, `TextMode`.
* `Shape.render`, `Shape.toSvg`, `Shape.toImage`, `Shape.toPng`.
* `pngScale`, `imageSize`, `maxImagePixels`, `Shape.magnify`, `imageOfNodes`: the image of a drawing
  at a number of pixels to a pixel of the canvas.
* `Shape.texts`, `textProblems`, `textWarnings`: the texts of a shape, and what an engine finds
  wrong with them.
-/

namespace PILean.Canvas

open PILean Svg

/-- How a shape is filled. -/
inductive Fill where
  /-- A color. -/
  | solid (c : Rgba)
  /-- A gradient. -/
  | paint (p : Raster.Paint)
  deriving Inhabited

/-- Which part of a subpath a line draws, or, while a formula is written, which part of all the
subpaths of an outline, one after the other. The writers of still drawings do not read it: the
outline of the line is that part already. The writer of a scene (`PILean.Scene.Web`) draws each
whole subpath with a moving dash from it. -/
structure LinePart where
  /-- The number of the subpath in its outline; while a formula is written, that of the shape. -/
  sub : Nat := 0
  /-- What the line is of its subpath: 0 the halo, 1 the line, 2 the gap of a double line. 3 is the
  line of a shape that is being written. -/
  layer : Nat := 1
  /-- The whole subpath, open, from its start; while a formula is written, the whole outline. -/
  whole : Outline
  /-- Where the line starts, as a fraction of the length of `whole`. -/
  lo : Float := 0
  /-- Where the line ends, as a fraction of the length of `whole`. -/
  hi : Float := 1
  /-- True if the style trims the line (`Picture.StyleDelta.trim`), or the line is being written. -/
  trimmed : Bool := false
  deriving Inhabited

/-- How a shape's outline is stroked. -/
structure Line where
  /-- The color. -/
  ink : Rgba
  /-- The width. -/
  width : Float := 1
  /-- `butt`, `round` or `square`. -/
  cap : String := "butt"
  /-- `miter`, `round` or `bevel`. -/
  join : String := "miter"
  /-- The dash pattern (empty for solid). -/
  dash : Array Float := #[]
  /-- Where in the dash pattern the stroke starts. -/
  dashOffset : Float := 0
  /-- The miter limit, in widths; `none` is SVG's default, 4. -/
  miterLimit : Option Float := none
  /-- The part of a subpath that the line draws, when it is one. -/
  part : Option LinePart := none
  deriving Inhabited

/-- Metadata of a shape, all optional (empty strings are left out). It has an accessible title and
description, CSS classes separated by spaces, and a stable id. It also has the name of the Lean
declaration that the shape shows. -/
structure ShapeInfo where
  /-- The accessible name, written as a `title` child. -/
  title : String := ""
  /-- The accessible description, written as a `desc` child. -/
  description : String := ""
  /-- CSS classes, separated by spaces. -/
  cssClass : String := ""
  /-- A stable id, unique within the document if the page refers to it. -/
  id : String := ""
  /-- The full name of a Lean declaration, written as `data-lean-decl`. -/
  leanDecl : String := ""
  deriving BEq, Inhabited, Repr

/-- True if every field of the metadata is empty. -/
def ShapeInfo.isEmpty (i : ShapeInfo) : Bool :=
  i.title.isEmpty && i.description.isEmpty && i.cssClass.isEmpty && i.id.isEmpty &&
    i.leanDecl.isEmpty

/-- The metadata of `j` where it has a field, else that of `i`. Classes are joined. -/
def ShapeInfo.merge (i j : ShapeInfo) : ShapeInfo where
  title := if j.title.isEmpty then i.title else j.title
  description := if j.description.isEmpty then i.description else j.description
  cssClass := if i.cssClass.isEmpty then j.cssClass else if j.cssClass.isEmpty then i.cssClass
    else i.cssClass ++ " " ++ j.cssClass
  id := if j.id.isEmpty then i.id else j.id
  leanDecl := if j.leanDecl.isEmpty then i.leanDecl else j.leanDecl

/-- An identifier reduced to ASCII letters, digits, `_`, `-` and `.`: every other character
becomes `_`. -/
def safeToken (s : String) : String :=
  s.map fun c => if (c.isAlphanum && c.val < 128) || c == '_' || c == '-' || c == '.' then c
    else '_'

/-- The attributes and children of the metadata in SVG: `id`, `class` (each class through
`safeToken`) and `data-lean-decl`, and the `title` and `desc` elements. Empty fields are left out.
-/
def ShapeInfo.svgParts (i : ShapeInfo) : Array (String × String) × Array Svg.Node :=
  let classes := (i.cssClass.split (· == ' ')).toList.map (·.toString) |>.filter (!·.isEmpty)
  let attrs := (if i.id.isEmpty then #[] else #[("id", safeToken i.id)]) ++
    (if classes.isEmpty then #[] else #[("class", " ".intercalate (classes.map safeToken))]) ++
    (if i.leanDecl.isEmpty then #[] else #[("data-lean-decl", i.leanDecl)])
  let kids := (if i.title.isEmpty then #[] else #[Svg.el "title" #[] #[.text i.title]]) ++
    (if i.description.isEmpty then #[] else #[Svg.el "desc" #[] #[.text i.description]])
  (attrs, kids)

/-- A drawing. -/
inductive Shape where
  /-- A path with an optional fill and stroke, at an opacity. The fill holds the points that the
  rule `rule` gives. -/
  | path (p : Outline) (fill : Option Fill := none) (line : Option Line := none)
      (opacity : Float := 1) (rule : Raster.FillRule := .nonZero)
  /-- A line of text: its anchor point on the baseline, size, color, anchor, weight (1 is regular)
  and rotation. The rotation is in radians, clockwise on screen, about the anchor point. -/
  | text (s : String) (at_ : Point) (size : Float) (ink : Rgba) (anchor : Anchor := .start)
      (weight : Float := 1) (rotation : Float := 0)
  /-- Shapes drawn together under a transformation, at an opacity, clipped to a path (in the
  group's coordinates) by the rule `clipRule`. -/
  | group (children : Array Shape) (transform : Affine := Affine.id) (opacity : Float := 1)
      (clip : Option Outline := none) (clipRule : Raster.FillRule := .nonZero)
  /-- A shape with metadata (see `ShapeInfo`): in SVG a `g` that carries it around the shape's
  nodes, in an image the shape alone. -/
  | tagged (info : ShapeInfo) (child : Shape)
  deriving Inhabited

/-- How text is written. -/
inductive TextMode where
  /-- SVG `text` elements in a font family. -/
  | native (family : String)
  /-- Shapes from a text engine. -/
  | shapes (engine : TextEngine)

/-- How an SVG document writes the text of `engine`. It writes `text` elements in `family`, unless
the caller asks for `outlines` or the engine's strings are not plain text (`TextEngine.native`). -/
def TextMode.forSvg (engine : TextEngine) (family : String) (outlines : Bool := false) :
    TextMode :=
  if outlines || !engine.native then .shapes engine else .native family

/-- The state of rendering: the definitions written so far and the next id. -/
structure RenderState where
  /-- `clipPath` and gradient definitions. -/
  defs : Array Node := #[]
  /-- The next id's number. -/
  next : Nat := 0

/-- A text's horizontal offset for its anchor, given its width. A width that is negative or not a
number is taken as zero (`PILean.TextEngine`, "The width of a box"): such a text is anchored as a
text without width, at its start for every anchor, so that an anchor never moves a text the wrong
way. -/
def anchorOffset (a : Anchor) (w : Float) : Float :=
  let w := if w.isNaN || w < 0 then 0 else w
  match a with
  | .start => 0 | .middle => -w / 2 | .finish => -w

/-- The attributes of a stroke at a scale. -/
def lineAttrs (l : Line) (k : Float) : Array (String × String) :=
  paint "stroke" (some l.ink) ++ #[("stroke-width", fmtNum (l.width * k))] ++
    (if l.cap != "butt" then #[("stroke-linecap", l.cap)] else #[]) ++
    (if l.join != "miter" then #[("stroke-linejoin", l.join)] else #[]) ++
    (match l.miterLimit with
      | some m => #[("stroke-miterlimit", fmtNum m)]
      | none => #[]) ++
    (if l.dash.isEmpty then #[] else
      #[("stroke-dasharray", " ".intercalate (l.dash.toList.map fun d => fmtNum (d * k)))]) ++
    (if l.dash.isEmpty || l.dashOffset == 0 then #[] else
      #[("stroke-dashoffset", fmtNum (l.dashOffset * k))])

/-- The nodes of a shape under transformation `m`, nested at most `fuel` deep. -/
def renderAt (mode : TextMode) : Nat → Affine → Shape → StateM RenderState (Array Node)
  | 0, _, _ => pure #[]
  | fuel + 1, m, s => match s with
    | .path p fill line opacity rule => do
      let q := p.transform m
      let k := m.maxScale
      let fillAttrs ← match fill with
        | none => pure (paint "fill" none)
        | some (.solid c) => pure (paint "fill" (some c))
        | some (.paint g) =>
          let st ← get
          let id := s!"p{st.next}"
          match (Raster.gradientNode id (transformPaint m g)) with
          | some n => set { st with defs := st.defs.push n, next := st.next + 1 }
                      pure #[("fill", s!"url(#{id})")]
          | none => match g with
            | .solid c => pure (paint "fill" (some c))
            | _ => pure (paint "fill" none)
      let strokeAttrs := match line with
        | some l => lineAttrs l k
        | none => #[]
      let op := if opacity < 1 then #[("opacity", fmtNum (max 0 opacity) 3)] else #[]
      let ruleAttr := if rule == .evenOdd && fill.isSome then #[("fill-rule", "evenodd")] else #[]
      let node := el "path" (#[("d", pathData q)] ++ fillAttrs ++ ruleAttr ++ strokeAttrs)
      return #[if op.isEmpty then node else el "g" op #[node]]
    | .text str at_ size ink anchor weight rot => do
      let p := m.apply at_
      let k := m.maxScale
      match mode with
      | .native family =>
        let rotAttr := if rot == 0 then #[] else
          #[("transform", s!"rotate({fmtNum (rot * 180 / 3.141592653589793)} \
            {fmtNum p.x} {fmtNum p.y})")]
        let weightAttr := if weight > 1.15 then #[("font-weight", "600")] else #[]
        return #[Svg.text p.x p.y str (size * k) ink anchor
          (#[("font-family", family)] ++ weightAttr ++ rotAttr)]
      | .shapes eng =>
        let sz := size * k
        let shp := eng.shape str sz weight
        let dx := anchorOffset anchor (eng.width str sz weight)
        let place := ((Affine.translate p.x p.y).comp (Affine.rotate rot)).comp
          (Affine.translate dx 0)
        let mut out := #[]
        if !shp.fill.cmds.isEmpty then
          out := out.push (el "path" (#[("d", pathData (shp.fill.transform place) 3)] ++
            paint "fill" (some ink)))
        if !shp.strokes.cmds.isEmpty then
          out := out.push (el "path" (#[("d", pathData (shp.strokes.transform place) 3)] ++
            paint "fill" none ++ paint "stroke" (some ink) ++
            #[("stroke-width", fmtNum shp.strokeWidth 3), ("stroke-linecap", "round"),
              ("stroke-linejoin", "round")]))
        return out
    | .group children t opacity clip clipRule => do
      let m' := m.comp t
      let mut inner : Array Node := #[]
      for c in children do inner := inner ++ (← renderAt mode fuel m' c)
      let mut attrs : Array (String × String) := #[]
      if let some cp := clip then
        let st ← get
        let id := s!"c{st.next}"
        let ruleAttr := if clipRule == .evenOdd then #[("clip-rule", "evenodd")] else #[]
        let clipNode := el "clipPath" #[("id", id)]
          #[el "path" (#[("d", pathData (cp.transform m'))] ++ ruleAttr)]
        set { st with defs := st.defs.push clipNode, next := st.next + 1 }
        attrs := attrs.push ("clip-path", s!"url(#{id})")
      if opacity < 1 then attrs := attrs.push ("opacity", fmtNum (max 0 opacity) 3)
      return if attrs.isEmpty then inner else #[el "g" attrs inner]
    | .tagged info child => do
      let inner ← renderAt mode fuel m child
      if info.isEmpty then return inner
      let (attrs, kids) := info.svgParts
      return #[el "g" attrs (kids ++ inner)]
where
  /-- A gradient's geometry under a transformation. -/
  transformPaint (m : Affine) : Raster.Paint → Raster.Paint
    | .solid c => .solid c
    | .linear a b stops => .linear (m.apply a) (m.apply b) stops
    | .radial c r stops => .radial (m.apply c) (r * m.maxScale) stops

/-- The texts of a shape, each with its size under the transformations of its groups and its
weight, nested at most `fuel` deep (as `renderAt` follows them). -/
def textsAt : Nat → Affine → Shape → Array (String × Float × Float)
  | 0, _, _ => #[]
  | fuel + 1, m, s => match s with
    | .path .. => #[]
    | .text str _ size _ _ weight _ => #[(str, size * m.maxScale, weight)]
    | .group children t .. => children.foldl (init := #[]) fun acc c => acc ++ textsAt fuel (m.comp t) c
    | .tagged _ child => textsAt fuel m child

/-- The texts of a shape: string, size and weight. -/
def Shape.texts (s : Shape) : Array (String × Float × Float) := textsAt 256 Affine.id s

/-- What is wrong with the texts of the shapes `ss` for the engine `e`: one message for each text
that the engine cannot set (`TextEngine.problem?`), each text once. A figure with such a text
cannot be written (`PILean.Trust.ToOutputs`). -/
def textProblems (e : TextEngine) (ss : Array Shape) : Array String := Id.run do
  let mut out := #[]
  let mut seen : Array (String × Float × Float) := #[]
  for s in ss do
    for t@(str, size, weight) in s.texts do
      if seen.contains t then continue
      seen := seen.push t
      if let some m := e.problem? str size weight then
        let msg := TextEngine.describe str m
        if !out.contains msg then out := out.push msg
  return out

/-- The warnings of the engine `e` for the texts of the shapes `ss`, each once. -/
def textWarnings (e : TextEngine) (ss : Array Shape) : Array String := Id.run do
  let mut out := #[]
  for s in ss do
    for (str, size, weight) in s.texts do
      for w in e.warnings str size weight do
        let msg := s!"the text {repr str}: {w}"
        if !out.contains msg then out := out.push msg
  return out

/-- A shape's nodes: its definitions (in a `defs` element) and its body. -/
def Shape.render (s : Shape) (mode : TextMode) : Array Node :=
  let (body, st) := (renderAt mode 256 Affine.id s).run {}
  (if st.defs.isEmpty then #[] else #[el "defs" #[] st.defs]) ++ body

/-- A shape as an SVG document of `width × height`, text in `family` (or as shapes from
`engine` when given). -/
def Shape.toSvg (s : Shape) (width height : Float) (family : String)
    (engine : Option TextEngine := none) : String :=
  document width height (s.render (match engine with
    | some e => .shapes e
    | none => .native family))

/-- A shape drawn as an RGBA image of `w × h` pixels on `bg`, with text as shapes from `engine`. It
is composited in `space` (linear light, or sRGB as browsers composite SVG). -/
def Shape.toImage (s : Shape) (w h : Nat) (engine : TextEngine) (bg : Rgba := ⟨0, 0, 0, 0⟩)
    (space : Raster.Space := .linear) : Image :=
  (Raster.Svg.rasterize w h (s.render (.shapes engine)) bg space).toImage .rgba

/-- A shape as PNG bytes (see `Shape.toImage`). -/
def Shape.toPng (s : Shape) (w h : Nat) (engine : TextEngine) (bg : Rgba := ⟨0, 0, 0, 0⟩)
    (md : Png.Metadata := {}) (space : Raster.Space := .linear) :
    Except Png.PngError ByteArray :=
  (s.toImage w h engine bg space).writePng md

/-- The pixels of a PNG file to a pixel of the canvas, unless the caller gives another number: a
file is sharp on a dense display. -/
def pngScale : Nat := 2

/-- The most pixels of the image of a drawing. -/
def maxImagePixels : Nat := 64000000

/-- The width and the height in pixels of the image of a drawing of `width × height` at `scale`
pixels to a pixel of the canvas: whole pixels that hold the whole drawing. A size that is a whole
number of pixels but for the rounding of the arithmetic is that whole number. -/
def imageSize (width height : Float) (scale : Nat) : Nat × Nat :=
  let s := (max 1 scale).toFloat
  let px := fun (x : Float) =>
    if x.isFinite && x > 0 then (x * s - 1e-6).ceil.toUInt64.toNat else 0
  (px width, px height)

/-- The nodes of the shape magnified `scale` times, with its text as shapes: each text is that of
the shape itself, magnified (`TextEngine.magnified`). -/
def Shape.magnify (s : Shape) (scale : Nat) (engine : TextEngine) : Array Node :=
  let k := max 1 scale
  (Shape.group #[s] (Affine.scale k.toFloat k.toFloat)).render (.shapes (engine.magnified k))

/-- The image of a drawing of `width × height` at `scale` pixels to a pixel of the canvas, on `bg`,
which covers every pixel. `nodes` are the nodes of its shapes at that scale (`Shape.magnify`). An
image of more than `maxImagePixels` pixels is not drawn: the result has no pixels. -/
def imageOfNodes (nodes : Unit → Array Node) (width height : Float) (scale : Nat) (bg : Rgba)
    (space : Raster.Space := .linear) (mode : Mode := .rgb) : Image :=
  let (w, h) := imageSize width height scale
  if w * h > maxImagePixels then { mode, width := 0, height := 0, data := .empty }
  else (Raster.Svg.rasterize w h (nodes ()) bg space).toImage mode

/-- A rectangle path. -/
def rect (x y w h : Float) : Outline := Outline.rect x y w h

/-- A circle path. -/
def circle (c : Point) (r : Float) : Outline := Outline.ellipse c r r

end PILean.Canvas
