/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean.Canvas
import PILean.Text.TeX
import PILean.Pdf.Write
import PILean.Picture.Place
import PILean.Picture.Decorate
import PILean.Picture.Pattern
import PILean.Picture.Hiding
import PILean.Path.Tween

/-!
# The drawing of a picture

`Picture.drawWith` draws a picture: it resolves the picture by a measure, places it on the page
(`Picture.placed`), and makes a shape of the vector canvas (`Canvas.Shape`), from which the SVG
file, the PDF file and the PNG image are written (`Picture.toSvg`, `Picture.toPdf`,
`Picture.toPng`). The three are written from the same nodes. They show the same drawing where
every paint is opaque. Where a paint is not opaque (an opacity of a style or of a scope, a
shadow), the PNG image mixes the colors in linear light and a viewer of the SVG file or the PDF
file mixes them in sRGB, so those places differ in color between the image and the two files.
A fill that is not solid (`Paint.flat`) is an opaque mixture of its ink with the color of the
page, so it is the same in the three.

A drawing with an error (`Drawing.errors`) gives no file: `Picture.toSvg`, `Picture.toPdf` and
`Picture.toPng` give the errors.

The drawing is floating point. It starts from the placed picture, in which every exact location is
`Layout.place` of its resolved position (`PILean.Picture.Place`); it applies no transformation to
such a location.

## The page

Lengths on the page are points, with `y` up. The canvas has pixels with `y` down, and a point is
`4 / 3` pixels (`pxPerPt`), so the PDF page has the lengths of the picture in points.

* A picture with a `unit` has that many points to a world unit.
* A picture with a `view` and no unit shows the view at its `width`.
* Another picture is fitted to its `width`: the unit is the one at which the drawing, with its
  labels and its line widths, is as wide as `width` (`Impl.fitUnit`). Lengths in points do not
  change with the unit.
* `lenses` draws regions of the picture again in boxes of the page (`Impl.lensShapes`), over the
  picture. A region or a box without an area is an error.
* `scaleLengths` draws the picture at its unit (the unit of the theme when it gives none) and
  then scales the whole drawing to `width`.

The page is the box of the drawing with the margin of the theme, or the view.

## The style

An element has the values of the theme, then the style of its mark (the changes of its scopes
and its own, which resolution merged), with the named styles of the theme put in place
(`Theme.expand`). A name that neither the picture nor the theme defines is an error of the
drawing (`Drawing.errors`), and so is a style of the theme that sets a field of the box of a node
(`Theme.boxErrors`).

## Main definitions

* `DrawOptions`, `Drawing`, `Drawing.Item`.
* `Picture.drawings`: the drawings of the frames of a film, with each morph matched once.
* `Picture.drawWith`, `Picture.drawing`: the drawing by a measure, and by the measure of the
  theme with its text engine.
* `Picture.toSvg`, `Picture.toPdf`, `Picture.toPng`, `Picture.toImage`: the files.
-/

namespace PILean.Picture

open PILean PILean.Exact Canvas Impl

/-- The pixels of the canvas to a point. -/
def pxPerPt : Float := 4 / 3

/-- The options of a drawing. -/
structure DrawOptions where
  /-- The theme. -/
  theme : Theme := .light
  /-- The text engine that shapes the texts, and that measures them in `Picture.drawing`: LeAnTeX
  by default (`TextEngine.tex`); `.lettering` selects the built-in single-stroke lettering. -/
  engine : TextEngine := .tex
  /-- The pixels of a PNG image to a pixel of the canvas: 2 is an image for a dense display. -/
  pngScale : Nat := Canvas.pngScale
  /-- True if the page is painted in the color of the page of the theme. -/
  background : Bool := true
  /-- The matchings of outlines that are known from other drawings (`Drawing.matchings`): a morph
  reads them and does not make them again. The drawing does not depend on them. -/
  matchings : Morph.Table := {}

/-- What the drawing has for one mark: its id, its center on the page when it is a node or a
box, and its outline on the page (in points, `y` up): the path of a path as it is placed, before
the cuts for tips and before a decoration; the outline of a node; the outlines of the text of a
label. -/
structure Drawing.Item where
  /-- The id of the mark. -/
  id : String
  /-- The center of a node or of a fitted box. -/
  center : Option Point := none
  /-- The outline. -/
  outline : Outline := {}
  /-- True if the mark is a path. -/
  path : Bool := false
  deriving Inhabited

/-- A drawing of a picture. -/
structure Drawing where
  /-- The shape, in the pixels of the canvas. -/
  shape : Shape := .group #[]
  /-- The shape that an image of the drawing is made of: `shape`, but the color of the page goes on
  past the right and the bottom side of the page. The size of an image is a whole number of pixels,
  so its last column and row can be partly outside the page, and the color covers them too. -/
  imageShape : Shape := shape
  /-- The width of the canvas in pixels. -/
  width : Float := 0
  /-- The height of the canvas in pixels. -/
  height : Float := 0
  /-- The layout: the length of a world unit in points. -/
  layout : Layout := ⟨1⟩
  /-- The map from the page (points, `y` up) to the canvas (pixels, `y` down). -/
  toCanvas : Affine := {}
  /-- What was drawn for each mark, in the order of the picture. -/
  items : Array Drawing.Item := #[]
  /-- The height on the canvas of the baseline of the picture, when it names one. -/
  baseline : Option Float := none
  /-- The errors of the drawing: the problems of the picture, a style that is not defined, a
  location without a point, a style of the theme that sets a field of a box. -/
  errors : List String := []
  /-- The warnings of the text engine for the texts of the picture (an overfull line, a character
  that no font has). They do not stop the drawing. -/
  warnings : List String := []
  /-- The places where the ink of a text is not where the picture puts the text
  (`Drawing.inkProblems`): outside the box of a node's text, farther from a label's place than
  the label's distance and the size of its text, or outside the view. And the paths whose rounded
  corners leave less than half of a side straight (`Curve.overRounded`). They do not stop the
  drawing; a build refuses a figure of a trusted standing with one. -/
  inkProblems : List String := []
  /-- Each mark in picture order, with text separate from a line or outline: its id, whether it
  draws anything, and a box on the page (in points, `y` up) that holds its ink
  (`Impl.markBox`), `none` when a part of its ink has no box. -/
  markInk : Array (String × Bool × Option Box) := #[]
  /-- For each scope that a change enters (`Change.enter`) and that is between its two ends: the
  id of the scope, the fraction of the change that is done, and the tweens of the change on the
  page (in points, `y` up; `toCanvas` maps them to the canvas). A writer of an animated file reads
  them; `Morph.Tween.at` gives the shapes that `shape` has. -/
  tweens : Array (String × Rat × Array Morph.Tween) := #[]
  /-- The matchings of outlines that the drawing used, for the next drawing of the same change
  (`DrawOptions.matchings`). -/
  matchings : Morph.Table := {}
  /-- The shape of the drawing with only the marks whose places in the order of the picture
  `keep` selects, on the same page, at the same unit and in the same canvas as `shape`
  (`Drawing.visibility` compares the two). -/
  select : (Nat → Bool) → Shape := fun _ => .group #[]
  deriving Inhabited

/-! ### Styles on the page -/

/-- A color at an opacity. -/
def Impl.fade (c : Rgba) (o : Float) : Rgba :=
  let o := if o.isNaN then 1 else max 0 (min 1 o)
  { c with a := (c.a.toNat.toFloat * o).round.toUInt8 }

/-- What the drawing of one element reads. -/
structure Impl.Cx where
  /-- The theme. -/
  th : Theme
  /-- The text engine. -/
  engine : TextEngine
  /-- The measure. -/
  m : Measure
  /-- The node shapes of the picture. -/
  shapes : List (String × ShapeDef) := []
  /-- The small pictures of the picture, drawn: their shapes, one world unit to the point, and
  their period. -/
  pics : List (String × Array Shape × (Float × Float)) := []
  /-- The matchings of outlines that are known (`DrawOptions.matchings`). -/
  matchings : Morph.Table := {}
  /-- True for the picture of a moment (`Picture.moment`). -/
  moment : Bool := false

namespace Impl.Cx

/-- The line width of a style; a negative width is zero. -/
def width (cx : Cx) (st : StyleDelta) : Float := max 0 (toFloat (st.width.getD cx.th.lineWidth))

/-- The opacity of the line of a style. -/
def strokeAlpha (st : StyleDelta) : Float :=
  toFloat ((st.opacity.getD 1) * (st.strokeOpacity.getD 1))

/-- The ink of the line of a style, at its opacity. -/
def ink (cx : Cx) (st : StyleDelta) : Rgba :=
  fade (cx.th.rgba (st.stroke.getD .ink)) (strokeAlpha st)

/-- The lengths on and off of the dash pattern of a style, and its phase. -/
def dash (cx : Cx) (st : StyleDelta) : Array Float × Float :=
  let w := cx.width st
  let on := toFloat (cx.th.dashes.headD 3)
  let off := toFloat ((cx.th.dashes.drop 1).headD 3)
  let gap := toFloat cx.th.dotGap
  let k := fun (d : Density) => (match d with
    | .dense => 2 / 3
    | .normal => 1
    | .loose => 2 : Float)
  match st.dash.getD .solid with
  | .solid => (#[], 0)
  | .dashed d => (#[on, off * k d], 0)
  | .dotted d => (#[w, gap * k d], 0)
  | .dashDot d => (#[on, gap * k d, w, gap * k d], 0)
  | .dashDotDot d => (#[on, gap * k d, w, gap * k d, w, gap * k d], 0)
  | .pattern ls phase =>
    let ls := ls.map toFloat
    -- a pattern with a negative length, or shorter than a tenth of a point in all, is solid
    (if ls.all (· ≥ 0) && ls.foldl (· + ·) 0 ≥ 0.1 then ls.toArray else #[], toFloat phase)

/-- The line of a style, of the width `w`. -/
def line (cx : Cx) (st : StyleDelta) (w : Float) (ink : Rgba) : Line :=
  let (dash, dashOffset) := cx.dash st
  { ink, width := w, dash, dashOffset,
    cap := match st.cap.getD .butt with
      | .butt => "butt" | .round => "round" | .square => "square"
    join := match st.join.getD .miter with
      | .miter => "miter" | .round => "round" | .bevel => "bevel"
    miterLimit := some (toFloat (st.miterLimit.getD 10)) }

/-- The shapes of the text `s` of the size `size`, in the ink `ink`, with the left end of its
baseline at `origin` and its baseline in the direction `dir` (a unit vector; `y` up). A
typesetter breaks its lines at the width `width` when there is one; an estimator sets one line. -/
def text (cx : Cx) (s : String) (size : Float) (ink : Rgba) (origin : Point)
    (dir : Point := ⟨1, 0⟩) (width : Option Rat := none) : Array Shape :=
  let s := if cx.engine.set?.isSome then s else TextAlign.strip s
  let str := if cx.engine.native then plainText s else s
  if str.isEmpty then #[]
  else
    let shp := match cx.engine.set?, width with
      | some f, some w => match f str { size := TextEngine.ratOfSize size, width := some w } with
        | .ok t => t.shape.get
        | .error _ => cx.engine.shape str size 1
      | _, _ => cx.engine.shape str size 1
    let up := Curve.perp dir
    let f := fun (p : Point) => origin + (p.x * dir) - (p.y * up)
    (if shp.fill.cmds.isEmpty then #[]
      else #[Shape.path (Tips.mapPoints f shp.fill) (some (.solid ink))]) ++
    (if shp.strokes.cmds.isEmpty then #[]
      else #[Shape.path (Tips.mapPoints f shp.strokes) none
        (some { ink, width := shp.strokeWidth, cap := "round", join := "round" })])

/-- The size of the text of a style. -/
def textSize (cx : Cx) (st : StyleDelta) : Float := toFloat (st.textSize.getD cx.th.textSize)

/-- The ink of the text of a style. -/
def textInk (cx : Cx) (st : StyleDelta) : Rgba :=
  fade (cx.th.rgba (st.textInk.getD .ink))
    (toFloat ((st.opacity.getD 1) * (st.textOpacity.getD 1)))

/-- The width, the height above the baseline and the depth of a text in a style. -/
def textBox (cx : Cx) (st : StyleDelta) (s : String) : Float × Float × Float :=
  let b := cx.m.text (st.aligned s) st.textSize st.textWidth
  (max 0 (toFloat b.width), toFloat b.height, toFloat b.depth)

/-- The shapes of the text `s` in the style `st`, with the center of its box at `c`. -/
def textAt (cx : Cx) (st : StyleDelta) (s : String) (c : Point) : Array Shape :=
  let (w, h, d) := cx.textBox st s
  cx.text (st.aligned s) (cx.textSize st) (cx.textInk st) ⟨c.x - w / 2, c.y - (h - d) / 2⟩
    (width := st.textWidth)

/-- The style of the leaf of a text with the names `names`: the style `st` of the node with the
changes of the parts that the leaf is in. -/
def partStyle (st : StyleDelta) (parts : List (String × StyleDelta))
    (names : List Morph.PartName) : StyleDelta :=
  parts.foldl (fun st (n, d) => if names.any (·.matches n) then d.over st else st) st

/-- The leaves of the text `s` in the style `st`, with the center of the box of the text at `c`:
each with its shape on the page, in its ink, and with the names of the pieces that it is in. A
text of an engine that gives no pieces, or that has none, is one leaf without a name. -/
def textItems (cx : Cx) (st : StyleDelta) (parts : List (String × StyleDelta)) (s : String)
    (c : Point) : Array Morph.Item :=
  let pen := 0.02 * cx.textSize st
  let whole := (cx.textAt st s c).map fun shape => ({ shape, pen } : Morph.Item)
  let style : TextStyle := { size := TextEngine.ratOfSize (cx.textSize st), width := st.textWidth }
  let pieces? : Option (Except String (Array TextPiece)) :=
    cx.engine.pieces?.map fun f => f (st.aligned s) style
  match pieces? with
  | some (.ok ps) =>
    if ps.isEmpty then whole
    else
      let (w, h, d) := cx.textBox st s
      let origin : Point := ⟨c.x - w / 2, c.y - (h - d) / 2⟩
      let name := fun (p : TextPiece) =>
        ({ id := p.id, tag := p.tag, text := p.text, occurrence := p.occurrence } : Morph.PartName)
      -- the groups around a piece come before it
      let names := ps.foldl (init := (#[] : Array (List Morph.PartName))) fun acc p =>
        acc.push (name p :: ((p.parent.bind (acc[·]?)).getD []))
      (ps.zip names).zipIdx.filterMap fun ((p, ns), index) =>
        if p.group || p.outline.cmds.isEmpty then none
        else
          let o := Tips.mapPoints (fun q => ⟨origin.x + q.x, origin.y - q.y⟩) p.outline
          some { shape := Shape.path o (some (.solid (cx.textInk (partStyle st parts ns)))),
                 parts := ns, index := index, pen := pen }
  | _ => whole

/-- The pieces of tips and of decorations as shapes, in the ink `ink`. -/
def pieces (cx : Cx) (ps : Array Tips.Piece) (ink : Rgba) : Array Shape :=
  ps.map fun pc =>
    let fillInk := (pc.fillInk.map fun i => fade (cx.th.rgba i)
      (ink.a.toNat.toFloat / 255)).getD ink
    let lineInk := (pc.ink.map fun i => fade (cx.th.rgba i) (ink.a.toNat.toFloat / 255)).getD ink
    let join := if pc.round then "round" else "miter"
    Shape.path pc.outline (if pc.fill then some (.solid fillInk) else none)
      (if pc.stroke > 0 then
        some { ink := lineInk, width := pc.stroke, cap := join, join,
               miterLimit := some 10 }
      else none)

/-- The fill of the region of the outline `o` in the style `st`: one color, a pattern clipped to
the region, or a shading. -/
def fill (cx : Cx) (st : StyleDelta) (o : Outline) (rule : Raster.FillRule) : Array Shape :=
  let alpha := toFloat ((st.opacity.getD 1) * (st.fillOpacity.getD 1))
  match st.fill.getD .none, o.bounds with
  | .none, _ | _, none => #[]
  | .flat i solid, _ =>
    -- a fill that is not solid is the opaque mixture of the page and the ink
    let ink := if solid then i else Ink.mix .page i cx.th.tint
    #[Shape.path o (some (.solid (fade (cx.th.rgba ink) alpha))) none 1 rule]
  | .shade s, some box => #[Shape.path o (some (.paint (s.paint cx.th box))) none alpha rule]
  | .pattern p i, some box =>
    let c := fade (cx.th.rgba i) alpha
    let inner : Array Shape := match p with
      | .tile name =>
        match cx.pics.lookup name with
        | some (shapes, (px, py)) =>
          let xs := Pattern.multiples box.x0 box.x1 (max 0.5 px)
          let ys := (Pattern.multiples box.y0 box.y1 (max 0.5 py)).take
            (Pattern.maxCount / max 1 xs.length)
          -- one more column and row before the box, so that a tile that starts there is drawn
          ((box.x0 - px) :: xs).toArray.flatMap fun x => ((box.y0 - py) :: ys).toArray.map fun y =>
            Shape.group shapes (Affine.translate x y)
        | none => #[]
      | p =>
        let d := p.draw box
        (if d.lines.cmds.isEmpty then #[]
          else #[Shape.path d.lines none (some { ink := c, width := d.width })]) ++
        (if d.figures.cmds.isEmpty then #[] else #[Shape.path d.figures (some (.solid c))])
    #[Shape.group inner Affine.id 1 (some o) rule]

/-- The line of the subpath `s` in the style `st`: the subpath cut by `shorten` and `trim`, its
decoration, its tips with the line cut for them, a double line and a halo (a line with one of these
two has its opacity as a whole). A closed subpath has ends only after `trim`, so `shorten` cuts the
ends of the part that is drawn. `tail` and `head` are false for a subpath that takes no tips there
(the outline of a node). `sub` is the number of the subpath in its outline; each line without a
decoration says which part of the subpath it is (`Canvas.LinePart`). -/
def strokeSub (cx : Cx) (st : StyleDelta) (s : Curve.Sub) (tail head : Bool) (sub : Nat := 0) :
    Array Shape :=
  Id.run do
    let w := cx.width st
    -- a line of more than one color has its opacity as a whole
    let layers := st.halo.isSome || st.double.isSome
    let alpha := strokeAlpha st
    let ink := if layers then cx.th.rgba (st.stroke.getD .ink) else cx.ink st
    let gap := max 0 ((st.double.map toFloat).getD 0)
    let full := if st.double.isSome then 2 * w + gap else w
    -- the part of the subpath that is drawn
    let mut s := s
    if !s.closed then
      if let some (a, b) := st.shorten then
        s := s.cut (toFloat a) (s.length - toFloat b)
    let whole := s
    let wholeLen := s.length
    let mut trimLo : Float := 0
    let mut trimHi : Float := wholeLen
    if let some (a, b) := st.trim then
      let len := wholeLen
      let a := max 0 (min 1 (toFloat a))
      let b := max 0 (min 1 (toFloat b))
      trimLo := a * len
      trimHi := b * len
      if a > 0 || b < 1 then
        if whole.closed then
          if let some (x, y) := st.shorten then
            trimLo := trimLo + toFloat x
            trimHi := trimHi - toFloat y
        s := s.cut trimLo trimHi
    if s.pieces.isEmpty then return #[]
    let tips := st.tips.getD {}
    let (tailPieces, tailCut) :=
      if tail && !s.closed && !tips.tail.isEmpty then Tips.place tips.tail w s.reverse gap
      else (#[], 0)
    let (headPieces, headCut) :=
      if head && !s.closed && !tips.head.isEmpty then Tips.place tips.head w s gap else (#[], 0)
    let body := if tailCut > 0 || headCut > 0 then s.cut tailCut (s.length - headCut) else s
    let deco : Decorate.Result := match st.decoration with
      | some d => Decorate.decorate d body w cx.shapes
      | none => { line := Curve.ofSubs #[body] }
    let part := fun (layer : Nat) =>
      if st.decoration.isSome || !(wholeLen > 0) then none
      else some ({ sub, layer, whole := Curve.ofSubs #[{ whole with closed := false }],
                   lo := (trimLo + tailCut) / wholeLen, hi := (trimHi - headCut) / wholeLen,
                   trimmed := st.trim.isSome } : LinePart)
    let mut out : Array Shape := #[]
    if !deco.line.cmds.isEmpty then
      if let some h := st.halo then
        out := out.push (Shape.path deco.line none
          (some { cx.line { st with dash := none } (full + 2 * max 0 (toFloat h)) cx.th.page with
                  part := part 0 }))
      out := out.push (Shape.path deco.line none (some { cx.line st full ink with part := part 1 }))
      if st.double.isSome then
        let inner := cx.th.rgba (st.doubleInk.getD .page)
        out := out.push (Shape.path deco.line none (some { cx.line st gap inner with
          part := part 2 }))
    out := out ++ cx.pieces (deco.pieces ++ tailPieces ++ headPieces) ink
    for (t, p, dir) in deco.texts do
      out := out ++ cx.text t (cx.textSize st) (cx.textInk st) p dir
    for (name, p, dir) in deco.pics do
      if let some (shapes, _) := cx.pics.lookup name then
        let rot : Affine := { a := dir.x, b := dir.y, c := -dir.y, d := dir.x, e := p.x, f := p.y }
        out := out.push (Shape.group shapes rot)
    return if layers then #[Shape.group out Affine.id alpha] else out

/-- True if the style draws a line. -/
def stroked (st : StyleDelta) : Bool := st.stroked.getD true

/-- The shapes of the outline `o` in the style `st`: its shadow, its fill and its line. `tips`
is false for an outline that takes no tips and is not made shorter (the outline of a node). -/
def outline (cx : Cx) (st : StyleDelta) (o : Outline) (rule : Raster.FillRule)
    (tips : Bool := true) : Array Shape :=
  let o := match st.rounded with
    | some r => Curve.roundCorners o (toFloat r)
    | none => o
  let rule := (st.fillRule.map FillRule.raster).getD rule
  let subs := Curve.subs o
  let n := subs.size
  let st := if tips then st else { st with shorten := none }
  let draw := fun (st : StyleDelta) =>
    cx.fill st o rule ++
    (if stroked st then
      (List.range n).toArray.flatMap fun i =>
        cx.strokeSub st (subs[i]?.getD default) (tips && i == 0) (tips && i + 1 == n) i
    else #[])
  let shadow : Array Shape := match st.shadow with
    | some sh =>
      let ink := sh.ink
      let st' : StyleDelta := { st with
        shadow := none
        dash := none
        stroke := ink.or st.stroke
        fill := match ink, st.fill with
          | some i, some (.flat _ _) => some (.flat i true)
          | some i, some _ => some (.flat i true)
          | _, f => f }
      #[Shape.group (draw st') (Affine.translate (toFloat sh.dx) (toFloat sh.dy))
        (toFloat sh.opacity)]
    | none => #[]
  shadow ++ draw st

end Impl.Cx

/-! ### The marks -/

/-- The state of the drawing of the marks of a picture, in the order of the picture. -/
structure Impl.Pass (K : Type) where
  /-- What is placed already. -/
  geo : OnPage K
  /-- The shapes of each mark. -/
  out : Array (Array Shape) := #[]
  /-- The start of the text in a mark that also has a line or an outline. -/
  textStarts : Std.HashMap Nat Nat := {}
  /-- The ids of the scopes that are in a change. -/
  changing : List String := []
  /-- The leaves of the text of each mark whose text is drawn piece by piece, by the place of the
  mark: a node with a style for a part of its text, and a node in a change. -/
  texts : Std.HashMap Nat (Array Morph.Item) := {}
  /-- The leaves of the text of each node, by its id. -/
  leaves : Std.HashMap String (Thunk (Array Morph.Item)) := {}
  /-- What was drawn for each mark. -/
  items : Array Drawing.Item := #[]
  /-- The errors. -/
  errors : Array String := #[]
  /-- The decorations of the paths that have one, by their ids. -/
  decorations : Std.HashMap String Decoration := {}
  /-- The places where the ink of a text is not where the picture puts it, and the paths whose
  rounded corners leave too little of a side. -/
  ink : Array String := #[]
  /-- The box of the ink of each text, by the id of its mark. -/
  inks : Array (String × Box) := #[]

section Marks

variable {K : Type} [Scalar K] [Approx K]

/-- The sign of a number: -1, 0 or 1. -/
def Impl.signum (x : Float) : Float := if x > 0 then 1 else if x < 0 then -1 else 0

/-- The center of a box of the half sizes `hw` and `hh` that touches the point `p` and lies in
the direction `n` from it (a unit vector), at the distance `dist`. -/
def Impl.boxBeside (p n : Point) (dist hw hh : Float) : Point :=
  p + ((dist + n.x.abs * hw + n.y.abs * hh) * n)

/-- The center of a box of the half sizes `hw` and `hh` on the side `dir` of the point `p`
(a step of a `Side`): the box is moved by its half sizes in the directions of the side, and by
the distance `dist` along the side. -/
def Impl.boxOnSide (p : Point) (dir : Rat × Rat) (dist hw hh : Float) : Point :=
  let d : Point := ⟨toFloat dir.1, toFloat dir.2⟩
  let n := Curve.unit d ⟨0, 0⟩
  ⟨p.x + dist * n.x + signum d.x * hw, p.y + dist * n.y + signum d.y * hh⟩

/-- The box of the ink of the shapes of a text: the bounds of their outlines, made larger by half
the width of a line. `none` when the text draws nothing. -/
def Impl.inkBox (shapes : Array Shape) : Option Box :=
  shapes.foldl (init := none) fun acc s => match s with
    | .path p _ line _ _ => match p.bounds with
      | some b =>
        let h := ((line.map (·.width)).getD 0) / 2
        let bx : Box := ⟨b.x0 - h, b.y0 - h, b.x1 + h, b.y1 + h⟩
        some ((acc.map (·.union bx)).getD bx)
      | none => acc
    | _ => acc

/-- The distance from the point `p` to the box `b`: zero inside it. -/
def Impl.boxDistance (p : Point) (b : Box) : Float :=
  let dx := max 0 (max (b.x0 - p.x) (p.x - b.x1))
  let dy := max 0 (max (b.y0 - p.y) (p.y - b.y1))
  (dx * dx + dy * dy).sqrt

/-- A label as drawn: the shapes of its pin's line, the shapes of its text, the place that the
text stands at (the point of the path, the point of the node's border, the far end of the pin, or
the node's center), and its distance from that place. -/
structure Impl.LabelDraw where
  /-- The shapes of the line of a pin. -/
  line : Array Shape := #[]
  /-- The shapes of the text. -/
  text : Array Shape := #[]
  /-- The place of the text. -/
  place : Option Point := none
  /-- The distance of the text from its place, in points. -/
  dist : Float := 0

/-- The label `l` of the element `of` drawn in the style `st`: beside a node, or on a path at a
fraction of its length, which is that of all its subpaths together (`Impl.LabelDraw`). -/
def Impl.labelDraw (cx : Cx) (g : OnPage K) (st : StyleDelta) (of : String) (l : Label)
    (deco : Option Decoration := none) : LabelDraw :=
  let (tw, th, td) := cx.textBox st l.text
  let hw := tw / 2
  let hh := (th + td) / 2
  let dist := toFloat (l.distance.getD cx.th.labelDistance)
  match g.nodes[of]? with
  | some nd =>
    let side := if l.side == .auto then Side.above else l.side
    if side == .center then
      { text := cx.textAt st l.text nd.center, place := some nd.center, dist := 0 }
    else
      let d : Point := ⟨toFloat side.dir.1, toFloat side.dir.2⟩
      let n := Curve.unit d
      let at_ := { nd with grow := 0 }.border cx.shapes (nd.center + d)
      match l.pin with
      | none =>
        { text := cx.textAt st l.text (boxOnSide at_ side.dir dist hw hh), place := some at_,
          dist }
      | some len =>
        let len := toFloat len
        let far := at_ + ((len + dist) * n)
        let near := at_ + (dist * n)
        let tips : Option Tips := if l.arrow then some { head := [{}] } else none
        let lineSt : StyleDelta := { stroke := st.stroke, width := st.width, tips }
        { line := cx.strokeSub lineSt ⟨#[⟨#[far, near]⟩], false⟩ false true,
          text := if l.text.isEmpty then #[]
            else cx.textAt st l.text (boxOnSide far side.dir dist hw hh),
          place := some far, dist }
  | none =>
    let t := toFloat (if l.pos < 0 then 0 else if l.pos > 1 then 1 else l.pos)
    match g.line? of with
    | none => {}
    | some o =>
      match Curve.placeAtLength (Curve.subs o) t with
      | none => {}
      | some (p, dir) =>
        -- the side `auto` is the left of the path, or its right when its decoration is mirrored
        let mirrored := (deco.map (·.mirror)).getD false
        let side : Side := if l.side == .auto then (if mirrored then .right else .left) else l.side
        let left := Curve.perp dir
        -- a label on the side of the decoration of its path stands beyond the decoration
        let dist := match deco with
          | some d =>
            let onRight := side == .right
            if (side == .left || onRight) && d.mirror == onRight then
              dist + toFloat (d.amplitude + d.raise)
            else dist
          | none => dist
        if l.sloped then
          -- the text along the path, the right way up
          let flip := dir.x < 0
          let along : Point := if flip then ⟨-dir.x, -dir.y⟩ else dir
          let up := Curve.perp along
          -- left and right are sides of the path, above and below are sides of the page
          let off : Float := match side with
            | .right => if flip then 1 else -1
            | .left | .auto => if flip then -1 else 1
            | .center => 0
            | .below | .belowLeft | .belowRight => -1
            | .above | .aboveLeft | .aboveRight => 1
          let c := p + ((off * (dist + hh)) * up)
          { text := cx.text l.text (cx.textSize st) (cx.textInk st)
              (c - (hw * along) - (((th - td) / 2) * up)) along, place := some p, dist }
        else
          let c := match side with
            | .auto | .left => boxBeside p left dist hw hh
            | .right => boxBeside p (⟨0, 0⟩ - left) dist hw hh
            | .center => p
            | side => boxOnSide p side.dir dist hw hh
          { text := cx.textAt st l.text c, place := some p, dist }

/-- The shapes of a mark of geometry. -/
def Impl.annotShapes (cx : Cx) (g : OnPage K) (items : Array Drawing.Item) (st : StyleDelta)
    (a : Annot (PLoc K)) : Array Shape :=
  match a.map g.point with
  | .rightAngle (some a) (some v) (some b) =>
    let s := toFloat cx.th.rightAngle
    let ua := Curve.unit (a - v)
    let ub := Curve.unit (b - v) (Curve.perp ua)
    cx.outline { st with tips := none }
      ⟨#[.move (v + (s * ua)), .line (v + (s * ua) + (s * ub)), .line (v + (s * ub))]⟩ .nonZero
  | .angle (some a) (some v) (some b) arcs =>
    let r := toFloat cx.th.angleRadius
    let ua := Curve.unit (a - v)
    let arcsCmds := (List.range (max 1 arcs)).toArray.flatMap fun (i : Nat) =>
      let from_ := v + ((r + 2.5 * i.toFloat) * ua)
      #[OutlineCmd.move from_] ++ (Curve.arcToward v from_ b).1
    cx.outline { st with tips := none } ⟨arcsCmds⟩ .nonZero
  | .corner (some p) (some q) =>
    let s := toFloat cx.th.corner
    let d := q - p
    -- the mark stands outside the node that is at the point, if there is one
    let at_ := items.find? fun it => match it.center with
      | some c => decide ((c - p).norm < 1e-6)
      | none => false
    let start := match at_.bind fun it => g.nodes[it.id]? with
      | some nd => nd.border cx.shapes q
      | none => p
    let c := start + ((s / 2 + 4) * Curve.unit d)
    let sx := if d.x < 0 then -1 else 1
    let sy := if d.y > 0 then 1 else -1
    let v : Point := ⟨c.x + sx * s / 2, c.y + sy * s / 2⟩
    cx.outline { st with tips := none }
      ⟨#[.move ⟨v.x - sx * s, v.y⟩, .line v, .line ⟨v.x, v.y - sy * s⟩]⟩ .nonZero
  | _ => #[]

/-- The most cells of a raster image that is drawn as cells of the vector canvas. -/
def Impl.maxRasterCells : Nat := 65536

/-- The shapes of a raster image between the corners `lo` and `hi` of the page: one rectangle
for each run of pixels of one color in a row. A rectangle of an opaque color is a little longer
and taller than its run, so that no line of the page shows between two cells. -/
def Impl.rasterShapes (lo hi : Point) (im : Pixels) : Array Shape := Id.run do
  let w := im.width
  let h := im.height
  if w == 0 || h == 0 || im.rgba.size < 4 * w * h then return #[]
  let x0 := min lo.x hi.x
  let y1 := max lo.y hi.y
  let cw := (hi.x - lo.x).abs / w.toFloat
  let ch := (hi.y - lo.y).abs / h.toFloat
  let px := fun (i j : Nat) =>
    let k := 4 * (j * w + i)
    (⟨im.rgba[k]!, im.rgba[k + 1]!, im.rgba[k + 2]!, im.rgba[k + 3]!⟩ : Rgba)
  let mut out : Array Shape := #[]
  for j in [0:h] do
    let mut i := 0
    while i < w do
      let c := px i j
      let mut e := i + 1
      while e < w && px e j == c do e := e + 1
      if c.a != 0 then
        let over := if c.a == 255 then 0.2 else 0
        let last := j + 1 == h
        out := out.push (Shape.path
          (Outline.rect (x0 + cw * i.toFloat)
            (y1 - ch * (j + 1).toFloat - (if last then 0 else over))
            (cw * (e - i).toFloat + (if e == w then 0 else over))
            (ch + (if last then 0 else over)))
          (some (.solid c)))
      i := e
  return out

/-- The shapes of a raster image between the points `lo` and `hi` of the page in a scope whose
coordinates go to the page by the map `frame`, with `unit` points to a world unit. The two points
are the corners of the image in the coordinates of the scope: a turn, a mirror image or a shear of
the scope is one of the image too. -/
def Impl.rasterIn (frame : Affine) (unit : Float) (lo hi : Point) (im : Pixels) : Array Shape :=
  if frame.b == 0 && frame.c == 0 && frame.a > 0 && frame.d > 0 then rasterShapes lo hi im
  else
    -- the image is drawn in the scope, in lengths of about a point, and the map is applied to it
    let map := frame.comp (Affine.scale (1 / unit) (1 / unit))
    match map.inverse? with
    | some back => #[Shape.group (rasterShapes (back.apply lo) (back.apply hi) im) map]
    | none => #[]

/-- The words for a path whose locations have points on the page and that has no outline
(`OnPage.outline`). -/
def Impl.noRegion : String :=
  "a Boolean operation of paths has no outline, as the paths have too many sides together, or \
    their sides do not join into closed polygons"

/-- What is wrong with the path of the mark `mk`, drawn as the outline `o` with the shapes `shapes`,
in the words of an error:

* an edge that is cut at the border of a node at one end or at both ends, and whose cuts are not in
  the order of its ends: the nodes overlap, or one end is in the node of the other;
* a path with a line or a fill that leaves nothing on the page, because it is shortened to nothing,
  because its `trim` goes from a greater fraction to a smaller one, or because it has no length.

A `trim` between two equal fractions draws nothing and is not an error (the start of a line that is
being drawn), and neither are an empty Boolean operation and a path in a scope whose transformation
takes the plane to a line or a point. -/
def Impl.pathErrors (g : OnPage K) (mk : PlacedMark K) (st : StyleDelta) (p : Path (PLoc K))
    (o : Outline) (shapes : Array Shape) : List String :=
  let node? := fun (l : PLoc K) => match l with
    | .deferred _ (.border n _) _ => (g.nodes[n]?).map fun (nd : NodeGeom) => (n, nd)
    | _ => none
  let ends? : Option (PLoc K × PLoc K) := match p with
    | .segs [.move a, .line b] _ | .segs [.move a, .bend b _] _ => some (a, b)
    | _ => none
  let subs := Curve.subs o
  let crossed : List String := match ends? with
    | none => []
    | some (a, b) =>
      let tip := fun (c : Option OutlineCmd) => (c.bind (·.points.getLast?)).getD ⟨0, 0⟩
      let first := tip o.cmds[0]?
      let last := tip o.cmds.back?
      let back := fun (x y : Point) => !(Curve.dot (last - first) (y - x) > 0)
      -- the borders of two nodes on the line of their centers: a bent edge between nodes that
      -- overlap starts and ends where their borders cross, so its own ends do not show it
      let overlap := fun (m n : NodeGeom) =>
        !(Curve.dot (n.border g.shapes m.center - m.border g.shapes n.center)
          (n.center - m.center) > 0)
      match node? a, node? b with
      | some (m, x), some (n, y) =>
        if m == n then []
        else if back x.center y.center || overlap x y then
          [s!"{mk.id}: the nodes {m} and {n} overlap, so the edge between them has no room"]
        else []
      | some (n, x), none =>
        if back x.center last then
          [s!"{mk.id}: the end of the edge is in the node {n} where it starts"]
        else []
      | none, some (n, y) =>
        if back first y.center then
          [s!"{mk.id}: the start of the edge is in the node {n} where it ends"]
        else []
      | none, none => []
  let flat := ((g.frame g.depth mk.frame.steps).map (·.inverse?.isNone)).getD true
  let inked := (Cx.stroked st && 0 < st.width.getD 1) || (st.fill.getD .none) != .none
  let region := match p with
    | .op .. => true
    | _ => false
  if !crossed.isEmpty then crossed
  else if !shapes.isEmpty || !inked || region || flat then []
  else match st.trim, st.shorten with
    | some (a, b), _ =>
      if a == b then []
      else [s!"{mk.id}: nothing of the path is drawn from the fraction {a} to the fraction {b} of \
        its length (`trim`)"]
    | none, some (a, b) =>
      if subs.any (·.length > 0) then
        [s!"{mk.id}: the path is shorter than the lengths {a} and {b} that `shorten` cuts from it"]
      else [s!"{mk.id}: the path has no length, so it draws nothing"]
    | none, none => [s!"{mk.id}: the path has no length, so it draws nothing"]

/-- The half width and the half height of the outline `shape` around a box with the half sizes `w`
and `h`, as `nodeBox` has them for the box of a text: the outline holds the box. -/
def Impl.around (shape : NodeShape) (w h : Float) : Float × Float :=
  match shape with
  | .circle => let r := max w h + toFloat circleSlack * min w h; (r, r)
  | .ellipse => (toFloat ellipseSlack * w, toFloat ellipseSlack * h)
  | .diamond a =>
    if a = 0 then (2 * w, 2 * h) else (w + toFloat a * h, h + w / toFloat a)
  | _ => (w, h)

/-- True if every point of the shape is a finite number. -/
partial def Impl.finiteShape : Shape → Bool
  | .path p _ line _ _ =>
    p.cmds.all (fun c => c.points.all Point.isFinite) &&
      ((line.map fun l => l.width.isFinite).getD true)
  | .text _ at_ size .. => at_.isFinite && size.isFinite
  | .group children t _ clip _ =>
    children.all finiteShape && (t.apply ⟨1, 1⟩).isFinite &&
      ((clip.map fun c => c.cmds.all fun k => k.points.all Point.isFinite).getD true)
  | .tagged _ c => finiteShape c

/-- The depth of the groups of a shape. -/
partial def Impl.shapeDepth : Shape → Nat
  | .group children .. => 1 + children.foldl (fun d c => max d (shapeDepth c)) 0
  | .tagged _ c => 1 + shapeDepth c
  | _ => 1

/-- The box of the part of the text of a node that the id `n` names (`partSplits`), on the page:
the box of the whole text when the text engine gives no pieces. -/
def Impl.Pass.partBox (ps : Pass K) (n : String) : Option Box :=
  (partSplits n).findSome? fun (node, part) =>
    (ps.leaves[node]?).bind fun leaves =>
      Morph.itemsBox (if leaves.get.all (·.parts.isEmpty) then leaves.get
        else leaves.get.filter fun i => i.parts.any (·.matches part))

/-- The pass with the mark `mk` drawn: its node or its path is placed, and its shapes are
added. -/
def Impl.Pass.add (cx : Cx) (ps : Pass K) (mk : PlacedMark K) : Pass K := Id.run do
  let g := ps.geo
  let st0 := cx.th.expand mk.style
  let unknown := (st0.use.filter fun n => !n.startsWith "every ").map fun n =>
    s!"{mk.id}: the style {n} is not defined"
  let st := st0
  let finish := fun (ps : Pass K) (shapes : Array Shape) (item : Drawing.Item)
      (errs : List String) =>
    -- a place that is not a finite number is an error, and the mark is not drawn
    let finite := shapes.all finiteShape
    let shapes := if finite then shapes else #[]
    let errs := if finite then errs
      else errs ++ [s!"{mk.id}: a place on the page is not a finite number"]
    { ps with out := ps.out.push shapes, items := ps.items.push item,
              errors := ps.errors ++ unknown.toArray ++ errs.toArray }
  let done := fun (ps : Pass K) (shapes : Array Shape) (item : Drawing.Item) =>
    finish ps shapes item []
  let noPoint := [s!"{mk.id}: a location has no point on the page"]
  match mk.shape with
  | .node center box shape text anchor =>
    let grow := toFloat (st.outerSep.getD (cx.th.lineWidth / 2))
    let nd0 := NodeGeom.ofBox ⟨0, 0⟩ box shape grow
    let at_ : Option Point := match center with
      | .exact p => some p
      | l => (g.point l).map fun p => p - nd0.anchor cx.shapes anchor
    match at_ with
    | none => return finish ps #[] { id := mk.id } noPoint
    | some c =>
      let nd := { nd0 with center := c }
      let o := nd.outline cx.shapes
      let outlineShapes : Array Shape := match shape with
        | .plain | .point => #[]
        | .dot =>
          let fill := some (st.fill.getD (.flat (st.stroke.getD .ink) true))
          let dotSt : StyleDelta :=
            { st with fill, stroked := some false, tips := none, decoration := none }
          cx.outline dotSt o .nonZero false
        | _ => cx.outline { st with tips := none } o .nonZero false
      let leaves : Thunk (Array Morph.Item) := Thunk.mk fun _ => cx.textItems st mk.parts text c
      let split := !text.isEmpty && (!mk.parts.isEmpty || mk.groups.any (ps.changing.contains ·))
      let textShapes := if split then leaves.get.map (·.shape) else cx.textAt st text c
      let ps := { ps with leaves := ps.leaves.insert mk.id leaves }
      let ps := if split then { ps with texts := ps.texts.insert ps.out.size leaves.get } else ps
      let lost := if cx.engine.pieces?.isNone then [] else mk.parts.filterMap fun (n, _) =>
        if leaves.get.any fun i => i.parts.any (·.matches n) then none
        else some s!"{mk.id}: the text has no part {n}"
      let shapes := outlineShapes ++ textShapes
      let ps := if outlineShapes.isEmpty || textShapes.isEmpty then ps else
        { ps with textStarts := ps.textStarts.insert ps.out.size outlineShapes.size }
      -- the ink of the text must lie in the box of the text, with half its size of room
      let (tw, th', td) := cx.textBox st text
      let room := cx.textSize st / 2
      let ps := match inkBox textShapes with
        | some ib =>
          let inside := ib.x0 ≥ c.x - tw / 2 - room && ib.x1 ≤ c.x + tw / 2 + room &&
            ib.y0 ≥ c.y - (th' + td) / 2 - room && ib.y1 ≤ c.y + (th' + td) / 2 + room
          { ps with inks := ps.inks.push (mk.id, ib),
                    ink := if inside then ps.ink else
                      ps.ink.push s!"{mk.id}: the ink of the text of the node leaves the box of \
                        the text" }
        | none => if text.isEmpty then ps else
            { ps with ink := ps.ink.push s!"{mk.id}: nonempty node text has no ink" }
      return finish { ps with geo := { g with nodes := g.nodes.insert mk.id nd } } shapes
        { id := mk.id, center := some c, outline := o } lost.eraseDups
  | .label of l =>
    let deco := ps.decorations[of]?
    let ld := labelDraw cx g st of l deco
    let shapes := ld.line ++ ld.text
    let ps := if ld.line.isEmpty || ld.text.isEmpty then ps else
      { ps with textStarts := ps.textStarts.insert ps.out.size ld.line.size }
    -- the ink of the text must be near its place: within its distance and its size
    let ps := match inkBox ld.text, ld.place with
      | some ib, some p =>
        let far := boxDistance p ib
        let most := ld.dist.abs + cx.textSize st
        { ps with inks := ps.inks.push (mk.id, ib),
                  ink := if far ≤ most then ps.ink else
                    ps.ink.push s!"{mk.id}: the ink of the text of the label is {far} points from \
                      its place, more than its distance and its size ({most} points)" }
      | some ib, none => { ps with inks := ps.inks.push (mk.id, ib) }
      | none, _ => if l.text.isEmpty then ps else
          { ps with ink := ps.ink.push s!"{mk.id}: nonempty label text has no ink" }
    -- the outline of a label is the outline of its text
    let outline : Outline := shapes.foldl (fun acc s => match s with
      | .path p .. => acc.append p
      | _ => acc) {}
    return done ps shapes { id := mk.id, outline }
  | .fit names sep shape =>
    let pts : List Point := names.flatMap fun n =>
      match g.nodes[n]? with
      | some nd => [⟨nd.center.x - nd.hw, nd.center.y - nd.hh⟩,
          ⟨nd.center.x + nd.hw, nd.center.y + nd.hh⟩]
      | none =>
        match g.paths[n]?.bind Outline.bounds, g.names.find? (keyOf n) with
        | some b, _ => [⟨b.x0, b.y0⟩, ⟨b.x1, b.y1⟩]
        | none, some (.coord l) => (g.point l).toList
        | none, _ => match ps.partBox n with
          | some b => [⟨b.x0, b.y0⟩, ⟨b.x1, b.y1⟩]
          | none => []
    let lost := names.filterMap fun n =>
      if (g.nodes[n]?).isNone && (g.names.find? (keyOf n)).isNone && (ps.partBox n).isNone then
        some s!"{mk.id}: the text has no part {n}"
      else none
    match Box.ofPoints pts.toArray with
    | none => return finish ps #[] { id := mk.id } noPoint
    | some b =>
      let sep := toFloat sep
      let center : Point := ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩
      let grow := toFloat (st.outerSep.getD (cx.th.lineWidth / 2))
      let (hw, hh) := around shape ((b.x1 - b.x0) / 2 + sep) ((b.y1 - b.y0) / 2 + sep)
      let nd : NodeGeom := { center, hw, hh, shape, grow }
      let o := nd.outline cx.shapes
      return finish { ps with geo := { g with nodes := g.nodes.insert mk.id nd } }
        (cx.outline { st with tips := none } o .nonZero false)
        { id := mk.id, center := some nd.center, outline := o } lost
  | .path p =>
    match g.outline p with
    | none =>
      let why := if (g.pagePath p).isNone then noPoint else [s!"{mk.id}: {noRegion}"]
      return finish ps #[] { id := mk.id } why
    | some (o, rule) =>
      let decorations := match st.decoration with
        | some d => ps.decorations.insert mk.id d
        | none => ps.decorations
      let shapes := cx.outline st o rule
      let lines := match st.rounded with
        | some r =>
          if 0 < r then g.lines.insert mk.id (Curve.roundCorners o (toFloat r)) else g.lines
        | none => g.lines
      -- rounded corners must leave a part of each side between them straight
      let ink := match st.rounded with
        | some r =>
          if Curve.overRounded o (toFloat r) (toFloat Hide.minStraight) then
            ps.ink.push s!"{mk.id}: the rounded corners leave less than half of a side straight"
          else ps.ink
        | none => ps.ink
      return finish
        { ps with geo := { g with paths := g.paths.insert mk.id o, lines }, decorations, ink }
        shapes { id := mk.id, outline := o, path := true }
        (if cx.moment then [] else pathErrors g mk st p o shapes)
  | .annot a => return done ps (annotShapes cx g ps.items st a) { id := mk.id }
  | .raster lo hi image =>
    match g.point lo, g.point hi, g.frame g.depth mk.frame.steps with
    | some a, some b, some frame =>
      if image.width * image.height > maxRasterCells then
        return finish ps #[] { id := mk.id }
          [s!"{mk.id}: a raster image of more than {maxRasterCells} pixels is not drawn"]
      else return done ps (rasterIn frame g.L.unit a b image) { id := mk.id }
    | _, _, _ => return finish ps #[] { id := mk.id } noPoint

end Marks

/-! ### Groups, layers and the box of the drawing -/

/-- The points of the sharp corners of the line of the outline `o`, of the width `w`, with the
miter limit `limit`: at a corner between two pieces, the point where the two outer sides of the
line meet, when it is not farther from the corner than the limit allows (else the corner is
cut, inside the half width). -/
def Impl.miterTips (o : Outline) (w limit : Float) : Array Point := Id.run do
  let mut out := #[]
  for s in Curve.subs o do
    let n := s.pieces.size
    for i in [0:n] do
      if i + 1 < n || s.closed then
        let a := s.pieces[i]?.getD default
        let b := s.pieces[(i + 1) % n]?.getD default
        let v := a.dir 1 - b.dir 0
        let half := 1 - Curve.dot v v / 4
        -- `half` is the square of the sine of half the angle of the corner
        if half > 0 && v.norm > 1e-9 && 1 ≤ limit * limit * half then
          out := out.push (a.last + ((w / 2 / half.sqrt) * Curve.unit v))
  return out

/-- The box of a shape of the page: the boxes of its outlines, made larger by half the widths of
their lines and by the sharp corners of their lines, inside the clips of its groups. -/
partial def Impl.shapeBox : Shape → Option Box
  | .path p _ line _ _ =>
    p.bounds.map fun b =>
      let h := ((line.map (·.width)).getD 0) / 2
      let box : Box := ⟨b.x0 - h, b.y0 - h, b.x1 + h, b.y1 + h⟩
      match line with
      | some l =>
        if l.join == "miter" then
          (miterTips p l.width (l.miterLimit.getD 4)).foldl Box.add box
        else box
      | none => box
  | .text .. => none
  | .group children t _ clip _ =>
    let inner := children.foldl (fun acc c =>
      match acc, shapeBox c with
      | some a, some b => some (a.union b)
      | a, none => a
      | none, b => b) none
    let moved := inner.bind fun b =>
      Box.ofPoints #[t.apply ⟨b.x0, b.y0⟩, t.apply ⟨b.x1, b.y0⟩, t.apply ⟨b.x1, b.y1⟩,
        t.apply ⟨b.x0, b.y1⟩]
    match moved, clip.bind fun c => (c.transform t).bounds with
    | some b, some c =>
      let r : Box := ⟨max b.x0 c.x0, max b.y0 c.y0, min b.x1 c.x1, min b.y1 c.y1⟩
      if r.x1 ≥ r.x0 && r.y1 ≥ r.y0 then some r else none
    | b, _ => b
  | .tagged _ c => shapeBox c

/-- A box that holds all the ink of a shape of the page, for the render check
(`PILean.Picture.visibility`): the boxes of its outlines made larger by the farthest that a line
can reach from its outline, inside the clips of its groups. That is half the width times the miter
limit for a mitered line, and else times 3/2, which holds a square cap at a slanted end. The image
renderer joins the pieces of a flattened curve, so a mitered line reaches that far also at a cusp
of a curve, where `shapeBox`, which follows the curve's own tangents, adds nothing. -/
partial def Impl.markBox : Shape → Option Box
  | .path p _ line _ _ =>
    p.bounds.map fun b =>
      let h := match line with
        | some l => l.width / 2 * (if l.join == "miter" then max (l.miterLimit.getD 4) 1.5 else 1.5)
        | none => 0
      ⟨b.x0 - h, b.y0 - h, b.x1 + h, b.y1 + h⟩
  | .text .. => none
  | .group children t _ clip _ =>
    let inner := children.foldl (fun acc c =>
      match acc, markBox c with
      | some a, some b => some (a.union b)
      | a, none => a
      | none, b => b) none
    let moved := inner.bind fun b =>
      Box.ofPoints #[t.apply ⟨b.x0, b.y0⟩, t.apply ⟨b.x1, b.y0⟩, t.apply ⟨b.x1, b.y1⟩,
        t.apply ⟨b.x0, b.y1⟩]
    match moved, clip.bind fun c => (c.transform t).bounds with
    | some b, some c =>
      let r : Box := ⟨max b.x0 c.x0, max b.y0 c.y0, min b.x1 c.x1, min b.y1 c.y1⟩
      if r.x1 ≥ r.x0 && r.y1 ≥ r.y0 then some r else none
    | b, _ => b
  | .tagged _ c => markBox c

/-- What the drawing has for one mark, or for the text of a mark that also has a line. -/
structure Impl.Drawn where
  /-- The ids of its groups, from the outside in. -/
  groups : List String
  /-- The items. -/
  items : Array Morph.Item

/-- A tree of the items of marks in their groups. -/
inductive Impl.GroupTree where
  /-- The items of one mark. -/
  | leaf (items : Array Morph.Item)
  /-- The group with the id `id`, and what is in it. -/
  | node (id : String) (children : Array GroupTree)
  deriving Inhabited

/-- The trees of the marks `ms` (each with the ids of its groups from the outside in, and its
items), in order: marks that follow each other in one group are in one tree of that group.
`depth` is the number of groups that are opened already. -/
partial def Impl.groupTrees (depth : Nat) (ms : List Drawn) : Array GroupTree :=
  match ms with
  | [] => #[]
  | m :: rest =>
    match m.groups[depth]? with
    | none => #[GroupTree.leaf m.items] ++ groupTrees depth rest
    | some id =>
      let same := fun (m : Drawn) => m.groups[depth]? == some id
      let run := (m :: rest).takeWhile same
      let after := (m :: rest).dropWhile same
      #[GroupTree.node id (groupTrees (depth + 1) run)] ++ groupTrees depth after

/-- The trees of the group `id` in the trees `ts`, each with the ids of the groups around it (after
`around`), from the outside in. -/
partial def Impl.GroupTree.find (id : String) (around : List String) (ts : Array GroupTree) :
    Array (List String × Array GroupTree) :=
  ts.flatMap fun
    | .leaf _ => #[]
    | .node n children =>
      if n == id then #[(around, children)] else find id (around ++ [n]) children

/-- The trees of the groups of which `p` holds and that are in no other such group, each with the ids
of the groups around it (after `around`), from the outside in, and its id. -/
partial def Impl.GroupTree.outermost (p : String → Bool) (around : List String)
    (ts : Array GroupTree) : Array (List String × String × Array GroupTree) :=
  ts.flatMap fun
    | .leaf _ => #[]
    | .node n children =>
      if p n then #[(around, n, children)] else outermost p (around ++ [n]) children

/-- What the drawing of trees of groups gives: the items, the errors, and the tweens of the
changes. -/
structure Impl.TreeDraw where
  /-- The items. -/
  items : Array Morph.Item := #[]
  /-- The errors. -/
  errors : List String := []
  /-- The tweens (`Drawing.tweens`). -/
  tweens : Array (String × Rat × Array Morph.Tween) := #[]
  /-- The matchings that were used. -/
  matchings : Morph.Table := {}
  deriving Inhabited

/-- The items in the clip and at the opacity of the group `gr`: clipped to its clip path (to the
outside of it for an inverse clip: the region of a large box around the items without the path) and
drawn at its opacity. A clip path without an outline is an error, and its group is not drawn. -/
def Impl.wrapGroup {K : Type} [Scalar K] [Approx K] (g : OnPage K) (gr : GroupOf Point K)
    (inner : Array Morph.Item) : Array Morph.Item × List String :=
  let opacity := (gr.opacity.map toFloat).getD 1
  let shapes := inner.map (·.shape)
  match gr.clip, gr.opacity with
  | none, none => (inner, [])
  | none, some _ => (#[{ shape := Shape.group shapes Affine.id opacity }], [])
  | some p, _ =>
    let clip : Option (Outline × Raster.FillRule) := (g.outline p).bind fun (o, rule) =>
      if gr.clipInverse then
        let large : Box := ⟨-20000, -20000, 20000, 20000⟩
        let box := shapes.foldl (init := large) fun b s => match markBox s with
          | some c => if c.x0.isFinite && c.y0.isFinite && c.x1.isFinite && c.y1.isFinite then
              b.union ⟨c.x0 - 100, c.y0 - 100, c.x1 + 100, c.y1 + 100⟩ else b
          | none => b
        (Region.combine? .diff (Outline.rect box.x0 box.y0 box.width box.height) o .nonZero
          rule).map fun out => (out, Raster.FillRule.nonZero)
      else some (o, rule)
    match clip with
    | some (o, rule) => (#[{ shape := Shape.group shapes Affine.id opacity (some o) rule }], [])
    | none => (#[], [s!"{gr.id}: the clip path of the scope has no outline: \
        {if (g.pagePath p).isNone then "a location has no point on the page" else noRegion}"])

/-- The items with the changes `cs` of the parts of their texts: each named part is moved by its
pose, about the center of its box, and the fraction of it that is written is drawn. The second
result is the names of parts that no text has; a text of an engine that names no parts is left as it
is. -/
def Impl.changeParts {K : Type} [Scalar K] [Approx K] (g : OnPage K)
    (cs : List (String × PartChange K)) (items : Array Morph.Item) :
    Array Morph.Item × List String :=
  let has := fun (n : String) (i : Morph.Item) => i.parts.any (·.matches n)
  let lost := if items.all (·.parts.isEmpty) then [] else
    (cs.map (·.1)).filter fun n => !items.any (has n)
  let out := cs.foldl (init := items) fun items (n, c) =>
    let mine := has n
    let part := items.filter mine
    match Morph.itemsBox part with
    | none => items
    | some b =>
      let o : Point := ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩
      let u := g.L.unit
      -- the frame of the pose maps world units to points, so the part goes back to world units
      let move := match g.frame g.depth c.pose.steps with
        | some F => if c.pose.steps.isEmpty || !(u > 0) then none
          else some ((Affine.translate o.x o.y).comp (F.comp ((Affine.scale (1 / u) (1 / u)).comp
            (Affine.translate (-o.x) (-o.y)))))
        | none => none
      let moved := match move with
        | some m => part.flatMap fun i => Morph.itemsOf i m
        | none => part
      let drawn := match c.written with
        | some p => Morph.writtenItems moved p
        | none => moved
      -- the part is drawn after the other parts, which it can pass over
      items.filter (!mine ·) ++ drawn
  (out, lost)

/-- The drawing of trees of groups. `path` has the ids of the groups around the trees, `all` the
trees of the whole drawing, in which the elements that a change leaves are looked for, `fuel`
bounds the depth of changes inside changes, and `known` has the matchings that are known. -/
partial def Impl.drawTrees {K : Type} [Scalar K] [Approx K] (g : OnPage K)
    (groups : List (GroupOf Point K)) (all : Array GroupTree) (known : Morph.Table) (fuel : Nat)
    (path : List String) (ts : Array GroupTree) : TreeDraw :=
  let join := fun (a b : TreeDraw) =>
    ({ items := a.items ++ b.items, errors := a.errors ++ b.errors,
       tweens := a.tweens ++ b.tweens, matchings := a.matchings.union b.matchings } : TreeDraw)
  ts.foldl (init := {}) fun acc t => join acc <| match t with
    | .leaf items => { items }
    | .node id children =>
      let inner := drawTrees g groups all known fuel (path ++ [id]) children
      match groups.find? (·.id == id) with
      | none => inner
      | some gr =>
        let changed : TreeDraw := match gr.change with
          | none => inner
          | some (.write p) => { inner with
              items := (Morph.written inner.items p).map fun shape => { shape } }
          | some (.parts cs) =>
            let (items, lost) := changeParts g cs inner.items
            let errors := lost.map fun n => s!"{id}: the text has no part {n}"
            { inner with items, errors := inner.errors ++ errors }
          | some (.leave key) =>
            match (groups.findSome? fun e => match e.change with
              | some (.enter k p how) => if k == key then some (e.id, p, how) else none
              | _ => none) with
            | none => { inner with items := #[]
                                   errors := [s!"{id}: no scope enters the change {key}"] }
            | some (e, p, how) =>
              -- the scope that enters draws both, unless it draws nothing itself
              if !(GroupTree.find e [] all).isEmpty then { items := if how.copy then inner.items
                else #[] }
              else { inner with items :=
                #[{ shape := Shape.group (inner.items.map (·.shape)) {} (1 - toFloat p) }] }
          | some (.enter key p how) =>
            let leaves := fun (l : GroupOf Point K) => match l.change with
              | some (.leave k) => k == key
              | _ => false
            match fuel, groups.find? leaves with
            | 0, _ | _, none => { inner with
                errors := inner.errors ++ [s!"{id}: no scope leaves for the change {key}"] }
            | fuel + 1, some l =>
              let left := (GroupTree.find l.id [] all).foldl (init := ({} : TreeDraw))
                fun acc (around, children) =>
                  let own := drawTrees g groups all known fuel (around ++ [l.id])
                    children
                  -- the groups around the elements that leave and not around those that enter
                  let (items, errs) := (around.filter (!path.contains ·)).foldr
                    (init := (own.items, own.errors)) fun n (items, errs) =>
                      match groups.find? (·.id == n) with
                      | some h => let (is, es) := wrapGroup g h items
                                  (is, errs ++ es)
                      | none => (items, errs)
                  join acc { own with items, errors := errs }
              if p == 0 then { left with tweens := left.tweens ++ inner.tweens }
              else if p == 1 then { inner with errors := left.errors ++ inner.errors }
              else
                let both := join left inner
                let (ts, _, used) := (Morph.tweensOf how left.items inner.items).run
                  (known, both.matchings)
                { items := ts.map fun t => { shape := t.at p }
                  errors := both.errors ++
                    (Morph.keyFaults how left.items inner.items).map (s!"{id}: " ++ ·)
                  tweens := both.tweens.push (id, p, ts), matchings := used }
        let (items, errs) := wrapGroup g gr changed.items
        { changed with items, errors := changed.errors ++ errs }

/-! ### The drawing -/

/-- The drawing of a picture on the page, before it is put on the canvas: the shapes in the
order of drawing (in points, `y` up), their box, and what was drawn for each mark. -/
structure Impl.PageDraw (K : Type) where
  /-- The shapes. -/
  shapes : Array Shape := #[]
  /-- The box of the shapes. -/
  box : Option Box := none
  /-- What was drawn for each mark. -/
  items : Array Drawing.Item := #[]
  /-- The errors. -/
  errors : List String := []
  /-- The places where the ink of a text is not where the picture puts it, and the paths whose
  rounded corners leave too little of a side (`Impl.Pass.ink`). -/
  ink : List String := []
  /-- The box of the ink of each text, by the id of its mark. -/
  inks : Array (String × Box) := #[]
  /-- Each mark: its id, whether it draws anything, and the box of its ink. -/
  marks : Array (String × Bool × Option Box) := #[]
  /-- Ink bounds of each part before the clip of the page. -/
  bounds : Array (String × Box) := #[]
  /-- The shapes of the marks that a predicate on their places selects, grouped as `shapes`. -/
  select : (Nat → Bool) → Array Shape := fun _ => #[]
  /-- The tweens of the changes. -/
  tweens : Array (String × Rat × Array Morph.Tween) := #[]
  /-- The matchings that were used. -/
  matchings : Morph.Table := {}
  /-- What is placed. -/
  geo : OnPage K

section Draw

variable {K : Type} [Scalar K] [Approx K]

/-- The picture placed on the page by the measure of `cx`, with `unit` points to a world unit, and
the pass that has drawn its marks in the order of the picture. -/
def Impl.drawMarks (pic : Picture K) (cx : Cx) (unit : Float) : Placed K × Pass K :=
  let L : Layout := ⟨unit⟩
  let placed := pic.placed cx.m L
  -- the depth of the evaluation: enough for the longest frame of the picture
  let longest := placed.marks.foldl (fun n mark => max n mark.frame.steps.length) 0
  let geo0 : OnPage K :=
    { L, names := placed.names, shapes := placed.shapes, depth := 256 + 2 * longest }
  let changing := (placed.groups.filter (·.change.isSome)).map (·.id)
  (placed, placed.marks.foldl (Pass.add cx) ({ geo := geo0, changing } : Pass K))

/-- What each mark of the pass draws, in the order of the picture. The text of a mark that also has a
line is by itself: a line or an outline must not supply the evidence for its text. -/
def Impl.markParts (placed : Placed K) (pass : Pass K) : List (PlacedMark K × Array Shape) :=
  placed.marks.zipIdx.flatMap fun (mark, i) =>
    let out := pass.out[i]?.getD #[]
    match pass.textStarts[i]? with
    | none => [(mark, out)]
    | some k => [(mark, out.extract 0 k), ({ mark with id := mark.id ++ " (text)" }, out.extract k)]

/-- What the marks draw, in the trees of their groups and in the order of drawing: by layer, and in
the order of the picture inside a layer. The elements of a change are drawn together, on the layer
of the first of them. `keep` selects from `markParts`, by place. -/
def Impl.markTrees (cx : Cx) (placed : Placed K) (pass : Pass K) (keep : Nat → Bool) :
    Array GroupTree :=
  let changing := pass.changing
  let layers : Std.HashMap String Int := placed.marks.foldl (init := {}) fun m mark =>
    (mark.groups.filter changing.contains).foldl (fun m id => m.insertIfNew id mark.layer.rank) m
  let rank := fun (mark : PlacedMark K) =>
    ((mark.groups.find? changing.contains).bind (layers[·]?)).getD mark.layer.rank
  let ordered := (markParts placed pass).zipIdx.mergeSort fun a b => rank a.1.1 ≤ rank b.1.1
  -- the items of a mark: the leaves of its text, or its shapes under the last name of its id
  let texts := placed.marks.zipIdx.foldl
    (init := ({} : Std.HashMap String (Array Morph.Item))) fun m (mark, i) =>
      match pass.texts[i]? with
      | some items => m.insert (if pass.textStarts.contains i then mark.id ++ " (text)" else mark.id)
        items
      | none => m
  let itemsFor := fun (mark : PlacedMark K) (out : Array Shape) =>
    if out.isEmpty then #[]
    else match (if changing.isEmpty then none else texts[mark.id]?) with
      | some items => items
      | none =>
        let last := (mark.id.splitOn ".").getLastD ""
        let name := if last.startsWith "#" then "" else last
        out.map fun shape => { shape, name, pen := toFloat cx.th.lineWidth / 2 }
  groupTrees 0 (ordered.map fun ((mark, out), i) =>
    ({ groups := mark.groups, items := if keep i then itemsFor mark out else #[] } : Drawn))

/-- What the changes of the pass draw: for each scope in a change that is in no other such scope, its
id and its shapes, with the scopes in it; the errors; and the matchings that were used. The scopes
around it are not in the shapes. -/
def Impl.changedShapes (cx : Cx) (placed : Placed K) (pass : Pass K) :
    Array (String × Array Shape) × List String × Morph.Table :=
  if pass.changing.isEmpty then (#[], [], {})
  else
    let all := markTrees cx placed pass fun _ => true
    (GroupTree.outermost pass.changing.contains [] all).foldl (init := (#[], [], {}))
      fun (out, errors, used) (around, id, children) =>
        let d := drawTrees pass.geo placed.groups all cx.matchings 8 around #[.node id children]
        (out.push (id, d.items.map (·.shape)), errors ++ d.errors, used.union d.matchings)

/-- The picture drawn on the page by the measure of `cx`, with `unit` points to a world unit. -/
def Impl.page (pic : Picture K) (cx : Cx) (unit : Float) : PageDraw K :=
  let (placed, pass) := drawMarks pic cx unit
  let parts := markParts placed pass
  let treesOf := markTrees cx placed pass
  let drawn := fun (known : Morph.Table) (keep : Nat → Bool) =>
    let ts := treesOf keep
    drawTrees pass.geo placed.groups ts known 8 [] ts
  let whole := drawn cx.matchings fun _ => true
  let shapes := whole.items.map (·.shape)
  let select := fun (keep : Nat → Bool) => (drawn whole.matchings keep).items.map (·.shape)
  let marks := parts.toArray.map fun (mark, out) =>
    let boxes := out.map markBox
    (mark.id, !out.isEmpty, if boxes.any Option.isNone then none
      else boxes.foldl (fun acc b => match acc, b with
        | some a, some c => some (a.union c)
        | none, c => c
        | a, none => a) none)
  { shapes, box := shapeBox (.group shapes), items := pass.items,
    errors := pass.errors.toList ++ whole.errors, tweens := whole.tweens,
    matchings := whole.matchings, ink := pass.ink.toList,
    inks := pass.inks, marks, select, geo := pass.geo
    bounds := parts.toArray.filterMap fun (mark, out) =>
      (shapeBox (.group out)).map (mark.id, ·) }

/-- The unit at which the drawing of the picture is `target` points wide. The width of the
drawing is the world width of the picture times the unit, plus lengths in points (labels, line
widths, node boxes), so it is nearly a linear function of the unit: the unit is found from the
widths at two units, and corrected twice. A picture without a width in the world has the unit
of the theme. -/
def Impl.fitUnit (pic : Picture K) (cx : Cx) (target : Float) : Float := Id.run do
  let width := fun (u : Float) => (((page pic cx u).box.map Box.width).getD 0)
  let u0 := toFloat cx.th.unit
  let mut a := u0
  let mut wa := width a
  let mut b := 2 * u0
  let mut wb := width b
  for _ in [0:3] do
    let slope := (wb - wa) / (b - a)
    if !(slope > 1e-9) || !slope.isFinite then return u0
    let u := b + (target - wb) / slope
    if !(u > 0) || !u.isFinite then return u0
    a := b; wa := wb
    b := u; wb := width u
    if (wb - target).abs < 1e-7 then return b
  return b

/-- The depth of groups that the drawing allows: the SVG writer follows groups to the depth 256
and the image and the PDF read nodes to the depth 64 of SVG elements, and a group of the drawing
is at most one element. -/
def Impl.maxGroupDepth : Nat := 60

/-- The greatest width and height of the canvas of a drawing, in pixels. A larger page (a
picture with a very large coordinate and a unit, or one that the fit to the width cannot fit) is
an error of the drawing. -/
def Impl.maxPageSize : Float := 1000000

/-- The texts of a decoration: the text set along a path, and the texts of its markings. -/
def Impl.decorationTexts (d : Decoration) : List String :=
  match d.kind with
  | .text t => [t]
  | .markings ms => ms.filterMap fun
    | (_, .text t) => some t
    | _ => none
  | _ => []

/-- The texts that the drawing of the marks `ms` sets, each with its size and the width of its
lines: the texts of the nodes, of the labels and of the decorations (a text along a path, the
texts of markings). -/
def Impl.markTexts (cx : Cx) (ms : List (Mark K)) : List (String × Float × Option Rat) :=
  ms.flatMap fun mk =>
    let st := cx.th.expand mk.style
    let size := cx.textSize st
    let own : List (String × Float × Option Rat) := match mk.shape with
      | .node _ _ _ t _ => if t.isEmpty then [] else [(st.aligned t, size, st.textWidth)]
      | .label _ l => if l.text.isEmpty then [] else [(l.text, size, none)]
      | _ => []
    let deco := ((st.decoration.map decorationTexts).getD []).filter (!·.isEmpty) |>.map
      fun t => (t, size, none)
    own ++ deco

/-- The errors and the warnings of the text engine of `cx` for the texts of the picture resolved
by `m` and of its small pictures (`markTexts`), each at the size of its style and with the width
of its lines: a text that the engine cannot set is an error of the drawing (never a text that is
left out), and so is a width of lines that is not positive; each text once. -/
def Impl.textReport (pic : Picture K) (m : Measure) (cx : Cx) : List String × List String :=
  let subs := pic.pics.map fun (_, d) =>
    ({ elems := d.body, styles := pic.styles, shapes := pic.shapes } : Picture Rat)
  let texts := (markTexts cx (pic.marks m) ++ subs.flatMap (fun sub => markTexts cx (sub.marks m)))
    |>.eraseDups
  let result := fun (t : String) (size : Float) (w : Option Rat) =>
    (match w, cx.engine.set? with
    | some w, _ =>
      if w ≤ 0 then some (.error "the width of its lines is not positive")
      else cx.engine.set?.map fun f =>
        f t { size := TextEngine.ratOfSize size, width := some w }
    | none, some f => some (f t (TextEngine.styleOf size 1))
    | none, none => none : Option (Except String TextSet))
  let errs := texts.filterMap fun (t, size, w) => match result t size w with
    | some (.error e) => some (TextEngine.describe (TextAlign.strip t) e)
    | _ => none
  let warns := texts.flatMap fun (t, size, w) => match result t size w with
    | some (.ok r) => r.warnings.toList.map fun x => s!"the text {repr (TextAlign.strip t)}: {x}"
    | _ => []
  (errs.eraseDups, warns.eraseDups)

/-- How a region of the world is drawn in a box of a drawing: the drawing of the picture with
`unit` points to a world unit, scaled by `scale`, then moved. -/
structure Impl.ViewMap where
  /-- The points to a world unit of the drawing that the box shows. -/
  unit : Float
  /-- The length of a point of that drawing in the drawing that holds the box. -/
  scale : Float
  /-- The map of that drawing into the box. -/
  map : Affine

/-- The map that takes the region of the world with the corners `a` and `b` into the box `inner` of a
drawing with `unit` points to a world unit: the height of the region to the height of the box, and
the center to the center. A length in points is `marks` times as long in the box as in the drawing
around it, and with `none` it is magnified as the geometry is. `none` when the region or the box has
no area, or a number is not finite. -/
def Impl.viewMap (unit : Float) (inner : Box) (a b : K × K) (marks : Option Rat) :
    Option ViewMap :=
  let (x₀, y₀) := (min (approx a.1) (approx b.1), min (approx a.2) (approx b.2))
  let (x₁, y₁) := (max (approx a.1) (approx b.1), max (approx a.2) (approx b.2))
  let good := fun (x : Float) => x > 0 && x.isFinite
  if !(good (x₁ - x₀) && good (y₁ - y₀) && good inner.width && good inner.height && good unit) then
    none
  else
    -- the geometry is `zoom` times as large as in the drawing around the box
    let zoom := inner.height / (unit * (y₁ - y₀))
    let scale := match marks with
      | some m => toFloat m
      | none => zoom
    let u := match marks with
      | some _ => zoom * unit / scale
      | none => unit
    if !(good scale && good u) then none
    else
      let s := scale * u
      some
        { unit := u, scale
          map :=
            { a := scale, d := scale, e := (inner.x0 + inner.x1) / 2 - s * ((x₀ + x₁) / 2)
              f := (inner.y0 + inner.y1) / 2 - s * ((y₀ + y₁) / 2) } }

/-- The box of a second view on the page `box`. -/
def Impl.lensBox (box : Box) (l : Lens K) : Box :=
  let at_ := fun (p : Rat × Rat) =>
    (⟨box.x0 + toFloat p.1 * box.width, box.y0 + toFloat p.2 * box.height⟩ : Point)
  let (lo, hi) := (at_ l.lo, at_ l.hi)
  ⟨lo.x, lo.y, hi.x, hi.y⟩

/-- The most dashes of a line that a second view draws without cutting the line to its region. -/
def Impl.maxDashes : Float := 1000

/-- The shape for a page that shows only the box `box`: a dashed line of more than `maxDashes`
dashes is drawn only near the box, with its dashes where they were. The writers draw a bounded
number of dashes, and in a strong second view a line has far more, nearly all outside the region.
Groups are followed to the depth `fuel`. -/
def Impl.nearBox : Nat → Box → Shape → Shape
  | _, box, .path p fill (some line) opacity rule =>
    let period := line.dash.foldl (· + ·) 0
    let subs := Curve.subs p
    if !(period > 0) || !(subs.any fun s => s.length > maxDashes * period) then
      .path p fill (some line) opacity rule
    else
      let room := line.width * (line.miterLimit.getD 4) + line.width
      let wide : Box := ⟨box.x0 - room, box.y0 - room, box.x1 + room, box.y1 + room⟩
      .group ((if fill.isSome then #[.path p fill none opacity rule] else #[]) ++
        subs.flatMap fun s => (s.near wide).map fun (s, l) =>
          .path (Curve.ofSubs #[s]) none
            (some { line with dashOffset := line.dashOffset + l }) opacity)
  | fuel + 1, box, .group children transform opacity clip rule =>
    match transform.inverse? with
    | some inv =>
      let corners := #[(⟨box.x0, box.y0⟩ : Point), ⟨box.x1, box.y0⟩, ⟨box.x1, box.y1⟩,
        ⟨box.x0, box.y1⟩].map inv.apply
      .group (children.map (nearBox fuel ((Box.ofPoints corners).getD box))) transform opacity clip
        rule
    | none => .group children transform opacity clip rule
  | fuel + 1, box, .tagged info child => .tagged info (nearBox fuel box child)
  | _, _, s => s

/-- The shapes of the second view `l` of a drawing with `unit` points to a world unit, on the page
`box` with the outline `pageRect`: the border of its region where the region is, then, inside its
box, the page's color, the shapes `shapes` under the map `v`, and the border of the box. A point of
the page is `pt` units of the drawing long: the two borders are drawn at the lengths of their styles
on the page. -/
def Impl.lensShapes (cx : Cx) (unit pt : Float) (box : Box) (pageRect : Outline) (l : Lens K)
    (v : ViewMap) (shapes : Array Shape) : Array Shape :=
  let (a, b) := l.view
  let region : Box :=
    ⟨unit * min (approx a.1) (approx b.1), unit * min (approx a.2) (approx b.2),
      unit * max (approx a.1) (approx b.1), unit * max (approx a.2) (approx b.2)⟩
  let inner := lensBox box l
  -- the box of the page in the drawing that it shows
  let shown : Box := ⟨(inner.x0 - v.map.e) / v.map.a, (inner.y0 - v.map.f) / v.map.d,
    (inner.x1 - v.map.e) / v.map.a, (inner.y1 - v.map.f) / v.map.d⟩
  -- an outline around `b` in points of the page
  let around := fun (st : StyleDelta) (b : Box) =>
    Shape.group
      (cx.outline (cx.th.expand st)
        (Outline.rect 0 0 (b.width / pt) (b.height / pt)) .nonZero false)
      { a := pt, d := pt, e := b.x0, f := b.y0 }
  let window := Outline.rect inner.x0 inner.y0 inner.width inner.height
  let marker := match l.region with
    | some st => #[Shape.group #[around st region] Affine.id 1 (some pageRect)]
    | none => #[]
  let all := marker ++
    #[Shape.group #[.path window (some (.solid cx.th.page)),
          .group (shapes.map (nearBox maxGroupDepth shown)) v.map] Affine.id 1 (some window),
      around l.border inner]
  if l.opacity == 1 then all
  else #[Shape.group all Affine.id (toFloat (max 0 (min 1 l.opacity)))]

/-- What the drawing of the elements of the picture by the measure `m` reads, with the options
`opts`: the small pictures of the picture are drawn, one world unit to the point. -/
def Impl.context (pic : Picture K) (m : Measure) (opts : DrawOptions) : Cx :=
  let th := opts.theme
  let cx0 : Cx :=
    { th, engine := opts.engine, m, shapes := pic.shapes, matchings := opts.matchings,
      moment := pic.moment }
  -- the small pictures, one world unit to the point
  let pics := pic.pics.map fun (n, d) =>
    let sub : Picture Rat := { elems := d.body, styles := pic.styles, shapes := pic.shapes }
    (n, (page sub cx0 1).shapes, (toFloat d.period.1, toFloat d.period.2))
  { cx0 with pics }

/-- The drawing of the picture by the measure `m`, with the options `opts`. -/
def drawWith (pic : Picture K) (m : Measure) (opts : DrawOptions := {}) : Drawing :=
  let th := opts.theme
  let cx := context pic m opts
  let margin := toFloat th.margin
  let target := toFloat pic.width
  let viewWidth : Option Float := pic.view.map fun (lo, hi) => (approx hi.1 - approx lo.1).abs
  let natural : Float := (pic.unit.map toFloat).getD (toFloat th.unit)
  let unit : Float :=
    if pic.scaleLengths then natural
    else match pic.unit, viewWidth with
      | some u, _ => toFloat u
      | none, some vw => if vw > 0 then target / vw else natural
      | none, none => fitUnit pic cx (target - 2 * margin)
  let pg := page pic cx unit
  -- the box of the page: the view, or the box of the drawing with the margin
  let viewBox : Option Box := pic.view.map fun (lo, hi) =>
    ⟨unit * min (approx lo.1) (approx hi.1), unit * min (approx lo.2) (approx hi.2),
      unit * max (approx lo.1) (approx hi.1), unit * max (approx lo.2) (approx hi.2)⟩
  let drawn : Box := (pg.box.getD ⟨0, 0, 0, 0⟩)
  let box : Box := viewBox.getD
    ⟨drawn.x0 - margin, drawn.y0 - margin, drawn.x1 + margin, drawn.y1 + margin⟩
  -- the scale of the whole drawing
  let k : Float :=
    if pic.scaleLengths && box.width > 0 then pxPerPt * target / box.width else pxPerPt
  let toCanvas : Affine := { a := k, d := -k, e := -k * box.x0, f := k * box.y1 }
  let width := k * box.width
  let height := k * box.height
  let pageRect := Outline.rect box.x0 box.y0 box.width box.height
  let frame : Array Shape := match pic.frame with
    | some d => cx.outline (th.expand d) pageRect .nonZero false
    | none => #[]
  let back := fun (area : Outline) =>
    if opts.background then #[Shape.path area (some (.solid th.page))] else #[]
  -- the marks that are fixed to the page, by the places of the parts of a drawing
  let pinnedId := fun (id : String) => match pic.pinned with
    | some p => p.ids.any fun n => id == n || (n ++ ".").isPrefixOf id
    | none => false
  -- a drawing has the outline and the text of a node as two parts, and the id of the text ends in a
  -- remark
  let fixed := fun (id : String) => pinnedId id || pinnedId ((id.splitOn " (text)").headD "")
  let pins : Array Bool := match pic.pinned with
    | some _ => pg.marks.map (fixed ·.1)
    | none => #[]
  let isPinned := fun (i : Nat) => pins[i]?.getD false
  -- the shapes of a drawing of the picture without the marks that are fixed to the page
  let free := fun (pg : PageDraw K) (keep : Option (Nat → Bool)) =>
    match keep, pic.pinned with
    | none, none => pg.shapes
    | some keep, none => pg.select keep
    | none, some _ => pg.select fun i => !isPinned i
    | some keep, some _ => pg.select fun i => keep i && !isPinned i
  let info : ShapeInfo := { title := pic.title, description := pic.description }
  -- a second view shows the picture drawn at the unit of its map, so that its marks have the
  -- lengths of the second view
  let lenses : Array (Lens K × Option (ViewMap × PageDraw K)) := pic.lenses.toArray.map fun l =>
    (l, (viewMap unit (lensBox box l) l.view.1 l.view.2 l.marks).map fun v =>
      (v, if v.unit == unit then pg else page pic cx v.unit))
  -- in a picture whose lengths scale with the view, a point is as long as in the fixed view
  let pinned : Option (ViewMap × PageDraw K) := pic.pinned.bind fun p =>
    (viewMap unit box p.view.1 p.view.2 (if pic.scaleLengths then none else some 1)).map fun v =>
      (v, if v.unit == unit then pg else page pic cx v.unit)
  let lensErrors := lenses.toList.flatMap (fun (l, v) => match v with
      | some (_, pg) => pg.errors.map fun e => s!"the second view {l.name}: {e}"
      | none => [s!"the second view {l.name}: its region or its box has no area on the page, or \
          the lengths of its marks are not positive"]) ++
    match pic.pinned, pinned with
    | some _, some (_, pg) => pg.errors
    | some _, none => ["the view of the marks that are fixed to the page has no area"]
    | none, _ => []
  let whole := fun (page : Outline) (keep : Option (Nat → Bool)) =>
    Shape.tagged info (Shape.group (back page ++ frame ++
      #[Shape.group (free pg keep) Affine.id 1 (viewBox.map fun _ => pageRect)] ++
      lenses.flatMap (fun (l, v) => match v with
        | some (v, pg) => lensShapes cx unit (pxPerPt / k) box pageRect l v (free pg keep)
        | none => #[]) ++
      match pinned with
        | some (v, pg) =>
          #[Shape.group #[Shape.group
            (pg.select fun i => isPinned i && (keep.map (· i)).getD true) v.map] Affine.id 1
              (some pageRect)]
        | none => #[]) toCanvas)
  let shape := whole pageRect none
  -- a page as large again to the right and below: more than a pixel of an image at every scale
  let imageShape := whole
    (Outline.rect box.x0 (box.y0 - box.height) (2 * box.width) (2 * box.height)) none
  let select := fun (keep : Nat → Bool) => whole pageRect (some keep)
  let baseline : Option Float :=
    if pic.baseline.isEmpty then none
    else
      let p : Option Point := match pg.geo.nodes[pic.baseline]? with
        | some nd => some (nd.anchor pic.shapes .base)
        | none => pg.geo.coord pg.geo.depth (Affine.scale unit unit) (.anchor pic.baseline)
      p.map fun p => (toCanvas.apply p).y
  -- the writers follow groups to a depth; a deeper drawing is an error, not a cut drawing
  let deep := if shapeDepth shape > maxGroupDepth then
      [s!"the groups of the drawing are nested deeper than {maxGroupDepth}"]
    else []
  let finite := if width.isFinite && height.isFinite && unit.isFinite && unit > 0 then []
    else ["the size of the page or the unit is not a finite number"]
  let large := if width > maxPageSize || height > maxPageSize then
      [s!"the page is larger than {maxPageSize} pixels"]
    else []
  let (textErrors, textWarnings) := textReport pic m cx
  -- with a view, the ink of every text must be in it, with half a point of room: a mark that is
  -- fixed to the page in the fixed view, another one in the view of the picture
  let leaves := fun (v b : Box) =>
    b.x0 < v.x0 - 0.5 || b.y0 < v.y0 - 0.5 || b.x1 > v.x1 + 0.5 || b.y1 > v.y1 + 0.5
  let views : List (PageDraw K × Bool × Box) :=
    (match viewBox with
      | some v => [(pg, false, v)]
      | none => []) ++
    match pic.pinned, pinned with
      | some p, some (v, pg) =>
        [(pg, true, ⟨v.unit * min (approx p.view.1.1) (approx p.view.2.1),
          v.unit * min (approx p.view.1.2) (approx p.view.2.2),
          v.unit * max (approx p.view.1.1) (approx p.view.2.1),
          v.unit * max (approx p.view.1.2) (approx p.view.2.2)⟩)]
      | _, _ => []
  let outside := views.flatMap fun (pg, pin, v) =>
    (pg.inks.filter fun (id, b) => fixed id == pin && leaves v b).toList.map
      fun (id, _) => s!"{id}: the ink of the text is not inside the view"
  -- Compare with the ink before the view crops it. A clipped sliver would otherwise
  -- supply both the numerator and the denominator of the visibility check.
  let clipped := views.flatMap fun (pg, pin, v) => pg.bounds.toList.filterMap fun (id, b) => do
    guard (fixed id == pin && leaves v b)
    return s!"{id}: the ink of the mark is not inside the view"
  { shape, imageShape, width, height, layout := ⟨unit⟩, toCanvas, items := pg.items, baseline,
    errors := pic.problemTexts ++ th.boxErrors ++ pg.errors ++ deep ++ finite ++ large ++
      lensErrors ++ textErrors,
    warnings := textWarnings, inkProblems := pg.ink ++ outside ++ clipped,
    markInk := pg.marks, tweens := pg.tweens, matchings := pg.matchings, select }

/-- The text engine of the options with the texts of the picture and of its small pictures set
once (`TextEngine.prepare`, `Impl.markTexts`): the measure, the shapes and the checks of the
drawing then read one table. The texts are read from the marks of the picture resolved by any
measure, since a measure changes their places, not their texts or their styles. -/
def Impl.preparedEngine (pic : Picture K) (opts : DrawOptions) : TextEngine :=
  let cx : Cx := { th := opts.theme, engine := opts.engine, m := default }
  let subs := pic.pics.map fun (_, d) =>
    ({ elems := d.body, styles := pic.styles, shapes := pic.shapes } : Picture Rat)
  let texts := markTexts cx (pic.marks default) ++
    subs.flatMap (fun sub => markTexts cx (sub.marks default))
  opts.engine.prepare (texts.toArray.map fun (t, size, w) =>
    (t, { size := TextEngine.ratOfSize size, width := w }))

/-- The drawing of the picture with the options `opts`: by the measure of the theme with the
text engine of the options (`Theme.measure`), each text set once (`Impl.preparedEngine`). -/
def drawing (pic : Picture K) (opts : DrawOptions := {}) : Drawing :=
  let opts := { opts with engine := Impl.preparedEngine pic opts }
  pic.drawWith (opts.theme.measure opts.engine) opts

/-- The drawings of pictures that follow each other, as the frames of a film: each is
`Picture.drawing`, and each is given the matchings of the one before it, so the outlines of a morph
are matched once for all its frames. -/
def drawings (pics : List (Picture K)) (opts : DrawOptions := {}) : List Drawing :=
  go opts.matchings pics
where
  /-- The drawings, when the matchings `known` are known. -/
  go (known : Morph.Table) : List (Picture K) → List Drawing
    | [] => []
    | pic :: rest =>
      let d := pic.drawing { opts with matchings := known }
      d :: go d.matchings rest

end Draw

namespace Impl

/-- The SVG document of a drawing, whatever its errors. -/
def svgOf (d : Drawing) : String :=
  d.shape.toSvg d.width d.height "sans-serif" (some TextEngine.lettering)

/-- The one-page PDF file of a drawing, whatever its errors. -/
def pdfOf (d : Drawing) : ByteArray :=
  Pdf.ofSvgNodes d.width d.height (d.shape.render (.shapes TextEngine.lettering))

/-- The width and the height in pixels of the image of a drawing at `scale` pixels to a pixel of
the canvas (`Canvas.imageSize`). -/
def imageSize (d : Drawing) (scale : Nat) : Nat × Nat :=
  Canvas.imageSize d.width d.height scale

/-- The nodes of the image of a drawing at `scale` pixels to a pixel of the canvas. -/
def imageNodes (d : Drawing) (scale : Nat) : Array Svg.Node :=
  d.imageShape.magnify scale TextEngine.lettering

/-- The image of a drawing at `scale` pixels to a pixel of the canvas, on a clear ground,
whatever its errors. -/
def imageOf (d : Drawing) (scale : Nat := Canvas.pngScale) : Image :=
  let (w, h) := imageSize d scale
  (Raster.Svg.rasterize w h (imageNodes d scale)).toImage .rgba

end Impl

namespace Drawing

/-- The most pixels of an image of a drawing. -/
def maxPixels : Nat := Canvas.maxImagePixels

/-- Nothing for a drawing without an error; else its errors in one text. A drawing with an error
is not written: a picture is never written with a part left out. -/
def check (d : Drawing) : Except String Unit :=
  if d.errors.isEmpty then .ok ()
  else .error ("the picture is not drawn: " ++ "; ".intercalate d.errors)

/-- The drawing as an SVG document; its errors when it has one. -/
def toSvg (d : Drawing) : Except String String := do
  d.check
  return svgOf d

/-- The drawing as a one-page PDF file (the page has the lengths of the picture in points); its
errors when it has one. -/
def toPdf (d : Drawing) : Except String ByteArray := do
  d.check
  return pdfOf d

/-- The drawing as an image of `scale` pixels to a pixel of the canvas, on a clear ground; its
errors when it has one, and an error for an image of more than `maxPixels` pixels. -/
def toImage (d : Drawing) (scale : Nat := Canvas.pngScale) : Except String Image := do
  d.check
  let (w, h) := imageSize d scale
  if w * h > maxPixels then
    throw s!"the image of {w} by {h} pixels has more than {maxPixels} pixels"
  return imageOf d scale

/-- The drawing as PNG bytes (`toImage`). -/
def toPng (d : Drawing) (scale : Nat := Canvas.pngScale) : Except String ByteArray := do
  match (← d.toImage scale).writePng with
  | .ok bytes => return bytes
  | .error _ => throw "the image cannot be written as a PNG file"

end Drawing

section Files

variable {K : Type} [Scalar K] [Approx K]

/-- The picture as an SVG document, with the options `opts`; the errors of its drawing when it
has one (a problem of the picture, a place without a point). -/
def toSvg (pic : Picture K) (opts : DrawOptions := {}) : Except String String :=
  (pic.drawing opts).toSvg

/-- The picture as a one-page PDF file, with the options `opts`; the errors of its drawing when
it has one. -/
def toPdf (pic : Picture K) (opts : DrawOptions := {}) : Except String ByteArray :=
  (pic.drawing opts).toPdf

/-- The picture as PNG bytes, with the options `opts`: `DrawOptions.pngScale` pixels to a pixel
of the canvas; the errors of its drawing when it has one. -/
def toPng (pic : Picture K) (opts : DrawOptions := {}) : Except String ByteArray :=
  (pic.drawing opts).toPng opts.pngScale

end Files

end PILean.Picture
