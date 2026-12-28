/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILeanTest.PictureSamples

/-!
# Checks of the drawing of a picture

The checks of the modules that draw a picture (`PILean.Picture.Place`, `Render`, `Tips`,
`Decorate`, `Pattern`, `Intersect`, `Region`, `Curve`, `Theme`) and of the fill rule in the
canvas and its three writers.

The first group checks the agreement of the drawing with the resolution on what is written: the
outline that the drawing has for a mark goes through `Layout.place` of the resolved positions of
the mark, bit for bit, and the SVG file has those points; an element in a transformed scope is
drawn where it is resolved, and is not transformed again.

## Main definitions

* `agrees`, `written`: the agreement of a drawing with the resolved picture.
* `checks`: the checks, by name. `goldenChecks`: the files of the sample pictures in `examples/`.
* `sourceChecks`: no module of the drawing calls the mathematics library of the platform.

## Changes to the library that the checks catch

Each line is one change to a function of the modules that draw a picture (or of a module that
they use), made in a copy of the library, with the number of checks of this module that then fail
(the golden files are not counted). No check catches D42.

* D01 Layout.place: the offset on the page is dropped: a check
* D02 Layout.place: the ordinate takes the abscissa of the world point: 24 checks
* D03 Picture.placed: positions are placed with another unit: a check
* D04 OnPage.frame: the steps are composed in the wrong order: 4 checks
* D05 OnPage.frame: an origin step does not place the scope: 2 checks
* D06 NodeGeom.border: a rectangle is cut as a square: 2 checks
* D07 NodeGeom.border: the outer separation is not added: 4 checks
* D08 NodeGeom.anchor: north is below: a check
* D09 segCmds: hv goes vertical first: 2 checks
* D10 FillRule.raster: the even-odd rule is the non-zero rule: 4 checks
* D11 pathOutline: the exact outline of a Boolean operation is not used: a check
* D12 BoolOp.region: a difference is an intersection: a check
* D13 OnPage.loc: an exact location is moved: 17 checks
* D14 OnPage.coord: a shift is not in the frame: a check
* D15 OnPage.coord: a world point left to the renderer is not in its frame: 4 checks
* D16 Pass.add: a node with an exact center is moved by its anchor again: 2 checks
* D17 drawWith: the canvas has y up: 2 checks
* D18 fitUnit: the unit is not corrected: 2 checks
* D19 strokeSub: the line is not cut for its tips: a check
* D20 Cx.outline: the fill rule of the style is not used: a check
* D21 GroupTree.shapes: an inverse clip is a clip: a check
* D22 Impl.page: the layers are not used: a check
* D23 rasterShapes: the rows are upside down: a check
* D24 labelShapes: a label of a path is on its right: a check
* D25 labelShapes: a label is not beyond the decoration: 2 checks
* D26 strokeSub: trim is not applied: a check
* D27 drawWith: the margin is not in the width: 2 checks
* D28 Pass.add: a style that is not defined is no error: a check
* D29 drawWith: a style of the theme that sets a box is no error: a check
* D30 Tips.place: a tip points away from the path: 6 checks
* D31 Tips.place: the second tip is on the first: a check
* D32 Tips.place: a tip on a curve is always on the tangent: a check
* D33 Tips.shape: a reversed tip is not reversed: a check
* D34 Tips.shape: the scale is not used: a check
* D35 Decorate.decorate: mirror is not used: a check
* D36 Decorate.decorate: the number of periods is rounded down: a check
* D37 Decorate.decorate: the start that is not decorated is decorated: a check
* D38 Pattern.multiples: the lines start at the box, not at fixed places of the page: a check
* D39 Pattern.multiples: the number of lines has no bound: a check
* D40 Region.Op.holds: a difference is an intersection: 5 checks
* D41 Region.inside: the even-odd rule is the non-zero rule: a check
* D42 Region.cutSides: a side is not cut at an end of another side on it: nothing
* D43 Region.combine: a part is not turned to have the result on its left: 6 checks
* D44 Intersect.meets: the points of one piece are in reverse order: a check
* D45 Intersect.segMeet: a segment has no far end: 2 checks
* D46 Curve.arcBy: the pieces turn the other way: a check
* D47 Curve.arcToward: a clockwise arc goes counterclockwise: 2 checks
* D48 Curve.conic: the weight of a half is the weight of the whole: a check
* D49 Curve.Sub.cut: the end of the part is the end of its piece: 4 checks
* D50 Theme.expand: the named styles of the theme are not put in place: 2 checks
* D51 Theme.color: an accent is the ink: a check
* D52 nodeBox: a negative text width is used as it is: 2 checks
* D53 Ctx.placed: the steps after the origin step do not move the place: 2 checks
* D54 Canvas.renderAt: a negative text width is used as it is: a check
* D55 Canvas.renderAt: the fill rule is not written: 3 checks
* D56 Canvas.renderAt: the rule of a clip is not written: 2 checks
* D57 Raster.drawNodes: the rule of a clip is not read: a check
* D58 Draw.withClipPath: a clip inside a clip replaces it: a check
* D59 labelShapes: the label of a path with a mirrored decoration is on its left: 2 checks
* D60 Picture.pointAt: the fraction is taken as a length: a check
* R01 Layout.place: the abscissa takes the vertical offset on the page: 2 checks
* R02 Approx Rat: a number is a little larger: 20 checks
* R03 Approx QSqrt: the root is not taken: a check
* R04 OnPage.loc: an unresolved location is drawn: a check
* R05 segCmds: vh goes horizontal first: a check
* R06 segCmds: close leaves the current point: a check
* R07 segCmds: a move does not start a subpath: a check
* R08 segCmds: a circle is always counterclockwise: a check
* R09 Pass.add: a node with a deferred center is not moved by its anchor: a check
* R10 GroupTree.shapes: the clip of a scope is dropped: 4 checks
* R11 GroupTree.shapes: the rule of the clip of a scope is dropped: a check
* R12 GroupTree.shapes: the opacity of a group is not used: a check
* R13 groupTrees: marks of the next group are put in this group: a check
* R14 drawWith: the drawing is not clipped to the view: a check
* R15 drawWith: the left side of the view is not at the unit: a check
* R16 drawWith: scaleLengths does not scale: a check
* R17 nodeBox: the box (not the text half width) uses a negative width: 2 checks
* R18 splitOrigin: the first origin step places the scope in a frame: 2 checks
* R19 OnPage.frame: an origin step adds to the place of the scopes around: a check
* R20 pathOutline: the outline of a named node is empty: a check
* R21 Mask.inter: the union of two masks: a check
* R22 clipPaths: the clip-rule of a shape of a clipPath is not read: 2 checks
* R23 Pdf: an even-odd clip is written W: a check
* R24 Pass.add: a fitted box uses the half width for the bottom: a check
* R25 Pass.add: a path is not kept for later elements: 5 checks
* R26 pathLength: an element that is not a path has a length: a check
* R27 OnPage.coord: a nudge on the page is transformed by the frame: a check
* R28 Impl.page: the layers are in reverse order, and the order inside a layer is reversed: a check
* R29 drawWith: the problems of the picture are not errors of the drawing: 2 checks
* R30 Pass.add: a mark that is not drawn is no error: 2 checks
* N01 Exact.toFloat: the numerator is not shifted before the division: 2 checks
* N02 Exact.toFloat: the two parts are always converted before the division: 2 checks
* N03 OnPage.frame: a frame deeper than the depth is the unit alone: a check
* N04 Impl.page: the depth does not follow the longest frame: a check
* N05 Pass.add: a place that is not finite is drawn: a check
* N06 Drawing.check: a drawing with an error gives a file: 4 checks
* N07 Cx.fill: a fill that is not solid is the ink itself: 2 checks
* N08 Tips.shape: a hollow tip is not moved back by half its line: a check
* N09 Tips.shape: the line stops at the length of a hollow tip, not at its back: a check
* N10 Tips.shape: the lines of a double line do not stop at the barbs: a check
* N11 OnPage.pagePath: a bent edge is cut toward the other node: a check
* N12 drawWith: groups nested too deep are no error: a check
* N13 Drawing.toImage: the number of pixels has no limit: the check program ends without a
  result (it cannot make an image of that size)
* N14 Region.combine?: the number of sides has no limit: a check
* N15 Impl.shapeBox: the sharp corners of a line are not in the box: a check
* N16 Cx.outline: a shadow has the dashes of its element: a check
* N17 splitOrigin: after a turn that the field does not hold, a later origin step is not seen: a
  check
* N18 Cx.width: a negative width is used as it is: a check
* N19 Decorate.maxPeriods: the periods of a decoration have no bound: a check
* N20 Impl.imageSize: a size a little over a whole number is one more: a check
* N21 flipSide: the other side of `auto` is `auto`: a check
* N22 GroupTree.shapes: a scope whose clip path has no outline is drawn without the clip: a check
* N23 drawWith: a page of any size is written: a check
-/

namespace PILeanTest.PictureRender

open PILean PILean.Exact PILean.Picture PILean.Picture.Impl PILeanTest.PictureSamples

/-- The SVG document of a drawing, whatever its errors. -/
def _root_.PILean.Picture.Drawing.svg (d : Drawing) : String := svgOf d

/-- The PDF file of a drawing, whatever its errors. -/
def _root_.PILean.Picture.Drawing.pdf (d : Drawing) : ByteArray := pdfOf d

/-- The image of a drawing, whatever its errors. -/
def _root_.PILean.Picture.Drawing.image (d : Drawing) (scale : Nat := 2) : Image :=
  imageOf d scale

/-- The points of the `move` and `line` commands of an outline. -/
def vertices (o : Outline) : List Point :=
  o.cmds.toList.filterMap fun
    | .move p | .line p => some p
    | _ => none

/-- The last points of all the commands of an outline. -/
def ends (o : Outline) : List Point :=
  o.cmds.toList.filterMap fun
    | .move p | .line p | .quad _ p | .cubic _ _ p => some p
    | .close => none

/-- True if two points are the same floating-point numbers. -/
def same (p q : Point) : Bool := p.x == q.x && p.y == q.y

/-- True if two points are within `tol` of each other. -/
def near (p q : Point) (tol : Float := 1e-6) : Bool := (p - q).norm < tol

/-- True if two numbers are within `tol` of each other. -/
def close (a b : Float) (tol : Float := 1e-6) : Bool := (a - b).abs < tol

/-- True if the text `t` is in the text `s`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The agreement of the drawing `d` of the picture `pic` by the measure `m` with the resolved
picture: for each mark, each exact location of a `move`, a `line`, a curve end and a circle of
its path is a point of the outline that the drawing has for the mark, at `Layout.place` of its
resolved position, bit for bit; and the center of a node with an exact center is at its place. -/
def agrees (pic : Picture Rat) (m : Measure) (d : Drawing) : Bool :=
  (pic.resolve m).marks.all fun mk =>
    match d.items.find? (·.id == mk.id), mk.shape with
    | some it, .path (.segs ss _) =>
      ss.all fun s => match s with
        | .move (.exact p) | .line (.exact p) | .quad _ (.exact p) | .cubic _ _ (.exact p)
        | .circle _ (.exact p) _ =>
          (ends it.outline).any (same (d.layout.place p))
        | _ => true
    | some it, .node (.exact p) .. => (it.center.map (same (d.layout.place p))).getD false
    | none, _ => false
    | _, _ => true

/-- True if the SVG file of the drawing has each point of the page of `pts`, as the writer
writes a point of a path. -/
def written (d : Drawing) (pts : List Point) : Bool :=
  let svg := d.svg
  pts.all fun p =>
    let q := d.toCanvas.apply p
    has svg (fmtNum q.x 2 ++ " " ++ fmtNum q.y 2)

/-- A measure for the checks: six points for each character. -/
def stub : Measure := ⟨fun s _ _ => ⟨6 * s.length, 7, 2⟩, 3, 2, fun _ => 4⟩

/-- A measure that gives a negative width, as a typesetter that cannot set a text can. -/
def negative : Measure := ⟨fun _ _ _ => ⟨-40, 7, 2⟩, 3, 2, fun _ => 4⟩

/-- The sample pictures by name. -/
def samples : List (String × Picture Rat) :=
  [("triangle", triangle), ("pullback", pullback), ("automaton", automaton),
    ("parabola", parabola), ("rosette", rosette), ("lens", lens)]

/-- A square in a scope turned a quarter turn about `(1, 0)` and moved: its corners are resolved
exactly, and the frame of its mark has the two steps. -/
def turned : Picture Rat where
  unit := some 10
  elems :=
    [scope [polygon [at(0, 0), at(2, 0), at(2, 1)]] |>.rotate (deg 90) (1, 0) |>.shift (5, 0)]

/-- A segment in a scope turned by a twelfth of a turn, which the rationals do not hold, placed
at `(2, 3)`: its ends are left to the renderer. -/
def turnedFloat : Picture Rat where
  unit := some 10
  elems :=
    [scope [segment at(0, 0) at(1, 0), segment at(0, 0) (.shift at(0, 0) (1, 0))]
      |>.rotate (deg 30) |>.placedAt at(2, 3)]

/-- Two nodes and an arrow between them, with a fixed unit. -/
def twoNodes : Picture Rat where
  unit := some 20
  elems :=
    [ node "A" "a" |>.shape .rect, node "B" "b" |>.shape .circle |>.rightOf "A" 5,
      arrow "A" "B" |>.named "e" ]

/-- A ring with the even-odd rule: two squares, one inside the other. -/
def ring : Picture Rat where
  unit := some 10
  elems :=
    [ fill ((Path.polygon [at(0, 0), at(4, 0), at(4, 4), at(0, 4)]
        |>.moveTo at(1, 1) |>.lineTo at(3, 1) |>.lineTo at(3, 3) |>.lineTo at(1, 3)
        |>.close).evenOdd) (.rgba ⟨0, 0, 0, 255⟩) |>.paint (.flat (.rgba ⟨0, 0, 0, 255⟩) true) ]

/-- A square that is clipped to the outside of a smaller square. -/
def clippedOut : Picture Rat where
  unit := some 10
  elems :=
    [ fill (Path.polygon [at(0, 0), at(4, 0), at(4, 4), at(0, 4)]) (.rgba ⟨0, 0, 0, 255⟩)
        |>.paint (.flat (.rgba ⟨0, 0, 0, 255⟩) true)
        |>.clipOut (Path.polygon [at(1, 1), at(3, 1), at(3, 3), at(1, 3)]) ]

/-- The alpha of the pixel of an image at a point of the page of a drawing. -/
def alphaAt (d : Drawing) (im : Image) (scale : Nat) (p : Point) : Nat :=
  let q := d.toCanvas.apply p
  let x := (q.x * scale.toFloat).floor.toUInt64.toNat
  let y := (q.y * scale.toFloat).floor.toUInt64.toNat
  (im.data[4 * (y * im.width + x) + 3]?.getD 0).toNat

/-- The area of the polygons of an outline. -/
def area (o : Outline) : Float := Id.run do
  let mut s := 0
  for pl in o.flatten 0.001 do
    let n := pl.points.size
    for i in [0:n] do
      let a := pl.points[i]?.getD ⟨0, 0⟩
      let b := pl.points[(i + 1) % n]?.getD ⟨0, 0⟩
      s := s + (a.x * b.y - a.y * b.x) / 2
  return s

/-- A square outline. -/
def sq (x y w : Float) : Outline := Outline.rect x y w w

/-- A circle outline. -/
def disc (x y r : Float) : Outline := ⟨Curve.circle ⟨x, y⟩ ⟨x + r, y⟩⟩

/-- The box of the shapes of the tip `t` at the end of the segment from `(0, 0)` to `(40, 0)`, and
the length cut from the line. -/
def tipBox (t : Tip) (w : Float := 0.8) : Option Box × Float :=
  let s : Curve.Sub := ⟨#[⟨#[⟨0, 0⟩, ⟨40, 0⟩]⟩], false⟩
  let (pieces, cut) := Tips.place [t] w s
  (pieces.foldl (fun acc pc => match acc, pc.outline.bounds with
    | some a, some b => some (a.union b)
    | a, none => a
    | none, b => b) none, cut)

/-- The tip kinds. -/
def tipKinds : List TipKind :=
  [.straightBarb, .arcBarb, .teeBarb, .bar, .bracket, .parenthesis, .hooks, .cmRightarrow,
    .classical, .to, .implies, .stealth, .latex, .triangle, .kite, .square, .circle, .diamond,
    .ellipse, .rectangle, .turnedSquare, .buttCap, .roundCap, .triangleCap, .fastRound,
    .fastTriangle, .rays 4]

/-- The decoration kinds that draw a line through the path. -/
def lineKinds : List DecorationKind :=
  [.zigzag, .straightZigzag, .saw, .snake, .coil, .bumps, .bent, .brace]

/-- The cell number `i` of the row `j` of a picture of the range: the elements moved there. -/
def cell (i j : Nat) (es : List (Elem Rat)) : Elem Rat :=
  scope es |>.shift (3 * (i : Rat), -3 * (j : Rat))

/-- The path operations, the actions on a path, the coordinates and the transformations, one in
each cell. Row 0: lines and a closed path; horizontal-then-vertical and the other way; a cubic
curve; a parabola as one quadratic curve; a rectangle; rounded corners; a circle and an ellipse;
a grid. Row 1: an arc by a turn; an arc toward a point; an arc of an ellipse as a conic; a curve
by directions; a bent line; polar coordinates; a point between two points, a foot and the meeting
point of two lines; a corner of two coordinates. Row 2: the joins of a line with a miter limit;
dashes with a phase; a double line; fill and line in two colors with their opacities; the
even-odd rule; a scope clipped to a path; a shift by a vector and by points on the page; the same
path drawn twice (a white line under a line). Row 3: a shift; a scale in two directions; a
rotation about a point; a slant; a reflection; a scope placed at a point; a layer behind; a
group that fades as one. -/
def rangePaths : Picture Rat where
  title := "Path operations, actions, coordinates and transformations"
  elems :=
    let tri : Elem Rat := polygon [at(0, 0), at(2, 0), at(1, 3 / 2)]
    let flag : Elem Rat := draw (Path.start at(0, 0) |>.lineTo at(3 / 2, 0) |>.lineTo at(3 / 2, 1)
      |>.lineTo at(0, 1) |>.close |>.moveTo at(0, 1) |>.lineTo at(3 / 4, 3 / 2))
    [ cell 0 0 [tri],
      cell 1 0 [draw (Path.start at(0, 0) |>.hvTo at(2, 1)),
        draw (Path.start at(0, 1 / 2) |>.vhTo at(3 / 2, 3 / 2)) |>.accent 0],
      cell 2 0 [draw (Path.start at(0, 0) |>.cubicTo at(1 / 2, 2) at(3 / 2, -1) at(2, 3 / 2))],
      cell 3 0 [draw (Path.start at(0, 0) |>.quadTo at(1, 0) at(2, 3 / 2))],
      cell 4 0 [rect at(0, 0) at(2, 3 / 2)],
      cell 5 0 [tri |>.rounded 8],
      cell 6 0 [circle at(1 / 2, 3 / 4) at(1, 3 / 4),
        ellipse at(3 / 2, 3 / 4) at(2, 3 / 4) at(3 / 2, 3 / 2)],
      cell 7 0 [grid (0, 0) (2, 3 / 2) (4, 3)],
      cell 0 1 [draw (Path.start at(2, 0) |>.arcBy at(1, 0) (1 / 3))],
      cell 1 1 [draw (Path.start at(2, 0) |>.arcTo at(1, 0) at(0, 2)), dot at(0, 2) |>.faint],
      cell 2 1 [draw (Path.start at(2, 0) |>.conicTo at(2, 3 / 2) at(0, 3 / 2) (7 / 10))],
      cell 3 1 [draw (Path.start at(0, 0) |>.outInTo at(2, 1) (deg 90) (deg 180))],
      cell 4 1 [draw (Path.start at(0, 0) |>.bendTo at(2, 1) (1 / 4))],
      cell 5 1 ((List.range 8).map fun (k : Nat) =>
        dot (.polar at(1, 3 / 4) (3 / 4) ((k : Rat) / 8))),
      cell 6 1 [segment at(0, 0) at(2, 0), segment at(0, 0) at(2, 3 / 2),
        dot (.between at(0, 0) at(2, 3 / 2) (1 / 3)), dot (.foot at(2, 3 / 2) at(0, 0) at(2, 0)),
        segment at(0, 3 / 2) at(2, 0) |>.faint,
        dot (.lineMeet at(0, 0) at(2, 3 / 2) at(0, 3 / 2) at(2, 0)) |>.accent 1],
      cell 7 1 [dot at(0, 0), dot at(2, 3 / 2), dot (.corner at(0, 0) at(2, 3 / 2)) |>.accent 0,
        draw (Path.start at(0, 0) |>.lineTo (.corner at(0, 0) at(2, 3 / 2)) |>.lineTo at(2, 3 / 2))
          |>.faint],
      cell 0 2 [polyline [at(0, 0), at(1, 1 / 4), at(0, 1 / 2)] |>.width 3,
        polyline [at(1, 0), at(2, 1 / 4), at(1, 1 / 2)] |>.width 3 |>.join .round,
        polyline [at(0, 1), at(1, 5 / 4), at(0, 3 / 2)] |>.width 3 |>.join .bevel,
        polyline [at(1, 1), at(2, 5 / 4), at(1, 3 / 2)] |>.width 3 |>.join .miter (some 2)],
      cell 1 2 [segment at(0, 0) at(2, 0) |>.dashed, segment at(0, 1 / 2) at(2, 1 / 2) |>.dotted,
        segment at(0, 1) at(2, 1) |>.dash (.pattern [6, 2, 1, 2]),
        segment at(0, 3 / 2) at(2, 3 / 2) |>.dash (.pattern [6, 2, 1, 2] 4)],
      cell 2 2 [segment at(0, 0) at(2, 3 / 2) |>.double 2],
      cell 3 2 [rect at(0, 0) at(2, 3 / 2) |>.accent 1 |>.paint (.flat (.accent 0) true)
        |>.fillOpacity (1 / 2) |>.strokeOpacity (3 / 4) |>.width 2],
      cell 4 2 [fill ((Path.polygon [at(0, 0), at(2, 0), at(2, 3 / 2), at(0, 3 / 2)]
        |>.moveTo at(1 / 2, 1 / 2) |>.lineTo at(3 / 2, 1 / 2) |>.lineTo at(3 / 2, 1)
        |>.lineTo at(1 / 2, 1) |>.close).evenOdd)],
      cell 5 2 [scope [grid (0, 0) (2, 3 / 2) (8, 6)]
        |>.clip (Path.circle at(1, 3 / 4) at(7 / 4, 3 / 4))],
      cell 6 2 [dot at(0, 0), dot (.shift at(0, 0) (1, 1)) |>.accent 0,
        dot (.nudge at(0, 0) (12, 0)) |>.accent 1],
      cell 7 2 [segment at(0, 0) at(2, 3 / 2), segment at(0, 3 / 2) at(2, 0) |>.halo 3],
      cell 0 3 [flag |>.faint, flag |>.shift (1 / 2, 1 / 4)],
      cell 1 3 [flag |>.faint, flag |>.scaleXY (4 / 3) (1 / 2)],
      cell 2 3 [flag |>.faint, flag |>.rotate (deg 90) (1, 1 / 2)],
      cell 3 3 [flag |>.faint, flag |>.matrix 1 0 (1 / 2) 1],
      cell 4 3 [flag |>.faint, flag |>.reflect (1, 0) (1, 1)],
      cell 5 3 [coord "o" at(1, 1 / 2), scope [flag |>.scale (1 / 2)] |>.placedAt "o"],
      cell 6 3 [rect at(0, 0) at(1, 1) |>.paint (.flat (.accent 0) true),
        rect at(1 / 2, 1 / 2) at(3 / 2, 3 / 2) |>.paint (.flat (.accent 1) true)
          |>.onLayer .background],
      cell 7 3 [scope [rect at(0, 0) at(1, 1) |>.paint (.flat (.accent 0) true),
        rect at(1 / 2, 1 / 2) at(3 / 2, 3 / 2) |>.paint (.flat (.accent 0) true)]
          |>.groupOpacity (1 / 2)] ]

/-- Nodes, their anchors and their placement, one subject in each cell. Row 0: a text node; the
compass anchors, the center, `base` and `mid` of a node; anchors at angles of the border of a
circle and of a rectangle; a node placed with an anchor at a point and moved on the page; text
in a color and at an opacity; a least size and separations. Row 1: labels at fractions of a
path; a sloped label; a label and a pin of a node; nodes to the right, below and diagonally at a
distance in the world; nodes side by side at a distance between their borders; a box that fits
around nodes. Row 2: a style of every node and a named style of a scope; a named path, a named
coordinate and the outline of a named node used again; tips at both ends and a shortened line;
a tip in the middle of a path. -/
def rangeNodes : Picture Rat where
  title := "Nodes, anchors, placement and styles"
  width := 720
  elems :=
    let marks (n : String) (as : List Anchor) : List (Elem Rat) :=
      as.map fun a => dot (anchor n a) |>.accent 1
    [ cell 0 0 [node "t" "text" |>.pos at(1, 1 / 2)],
      cell 1 0 ([node "a" "anchor" |>.shape .rect |>.pos at(1, 1 / 2)] ++
        marks "a" [.center, .north, .northEast, .east, .southEast, .south, .southWest, .west,
          .northWest, .base, .mid]),
      cell 2 0 ([node "c" "c" |>.shape .circle |>.minSize 30 30 |>.pos at(1 / 2, 1 / 2),
        node "r" "r" |>.shape .rect |>.minSize 30 30 |>.pos at(2, 1 / 2)] ++
        marks "c" [.angle (deg 30), .angle (deg 135), .angle (deg 270)] ++
        marks "r" [.angle (deg 30), .angle (deg 135), .angle (deg 270)]),
      cell 3 0 [dot at(1, 1 / 2), node "" "nw" |>.shape .rect |>.pos at(1, 1 / 2) .northWest,
        node "" "s" |>.shape .rect |>.pos (.nudge at(1, 1 / 2) (0, 6)) .south],
      cell 4 0 [node "" "color" |>.textInk (.accent 0) |>.pos at(1 / 2, 1 / 2),
        node "" "faint" |>.style { textOpacity := some (2 / 5) } |>.pos at(2, 1 / 2)],
      cell 5 0 [node "" "m" |>.shape .rect |>.minSize 40 24 |>.pos at(1 / 2, 1 / 2),
        node "" "i" |>.shape .rect |>.innerSep 10 |>.pos at(2, 1 / 2)],
      cell 0 1 [draw (Path.start at(0, 0) |>.quadTo at(1, 2) at(2, 0)) |>.label "a" .left (1 / 4)
        |>.label "b" .left (1 / 2) |>.label "c" .right (3 / 4)],
      cell 1 1 [segment at(0, 0) at(2, 1) |>.label "sloped" .left (1 / 2) true],
      cell 2 1 [dot at(1, 1 / 2) |>.label "label" .below |>.pin "pin" .aboveRight 14],
      cell 3 1 [node "p" "p" |>.shape .rect |>.pos at(0, 1),
        node "" "r" |>.shape .rect |>.rightOf "p",
        node "" "b" |>.shape .rect |>.belowOf "p",
        node "" "d" |>.shape .rect |>.pos (.shift "p" (1, -1))],
      cell 4 1 [node "q" "wide node" |>.shape .rect |>.pos at(0, 1 / 2),
        node "" "x" |>.shape .rect |>.beside "q" .right 6,
        node "" "y" |>.shape .rect |>.beside "q" .below 6],
      cell 5 1 [node "f1" "a" |>.pos at(0, 0), node "f2" "b" |>.pos at(3 / 2, 1),
        fit "box" ["f1", "f2"] |>.dashed],
      cell 0 2 [scope [node "" "a" |>.pos at(0, 1 / 2), node "" "b" |>.pos at(1, 1 / 2),
        scope [node "" "c" |>.pos at(2, 1 / 2)]
          |>.restyle "every node" { stroke := some (.accent 1) }]
          |>.restyle "every node" { shape := some .rect, stroke := some (.accent 0) }],
      cell 1 2 [draw (Path.start at(0, 0) |>.quadTo at(1, 2) at(2, 0)) |>.named "arch",
        coord "mid" (.between at(0, 0) at(2, 0) (1 / 2)), dot "mid",
        node "n" "n" |>.shape .circle |>.pos at(1, 1 / 4),
        draw (.ofName "n") |>.accent 0 |>.width 2, draw (.ofName "arch") |>.dashed |>.accent 1],
      cell 2 2 [segment at(0, 0) at(2, 0) |>.tips { tail := [{ kind := .stealth }], head := [{}] },
        segment at(0, 1) at(2, 1) |>.tips { head := [{ kind := .stealth }] } |>.shorten 10 10,
        dot at(0, 1) |>.faint, dot at(2, 1) |>.faint],
      cell 3 2 [draw (Path.start at(0, 0) |>.quadTo at(1, 2) at(2, 0))
        |>.decorate { kind := .markings [(1 / 2, .tip { kind := .stealth })] }] ]

/-- Pictures of the range of the drawing that the samples do not show, to look at: tips,
decorations, patterns, shadings, node shapes and Boolean operations. -/
def extras : List (String × Picture Rat) :=
  let row : Rat → List (Rat → Rat → Elem Rat) → List (Elem Rat) := fun y es =>
    (es.zip (List.range es.length)).map fun (e, i) => e (2 * (i : Rat)) y
  let tip : TipKind → Rat → Rat → Elem Rat := fun k x y =>
    segment at(x, y) at(x + 3 / 2, y) |>.tips { head := [{ kind := k }] }
  let deco : DecorationKind → Rat → Rat → Elem Rat := fun k x y =>
    segment at(x, y) at(x + 3 / 2, y) |>.decorate { kind := k, amplitude := 3, segment := 8 }
  let pat : Paint → Rat → Rat → Elem Rat := fun p x y =>
    rect at(x, y) at(x + 3 / 2, y + 1) |>.paint p
  let shp : NodeShape → Rat → Rat → Elem Rat := fun s x y =>
    node "" "ab" |>.shape s |>.pos at(x + 3 / 4, y)
  let st : Tip := { kind := .stealth }
  let tips : List (Elem Rat) :=
      row 0 (tipKinds.take 7 |>.map tip) ++ row 1 ((tipKinds.drop 7).take 7 |>.map tip) ++
      row 2 ((tipKinds.drop 14).take 7 |>.map tip) ++ row 3 ((tipKinds.drop 21).map tip) ++
      [ segment at(0, 4) at(3 / 2, 4) |>.tips { head := [st, st], tail := [{ kind := .bar }] },
        draw (Path.start at(2, 4) |>.arcBy at(2, 5) (1 / 6))
          |>.tips { head := [{ kind := .latex }] },
        segment at(4, 4) at(11 / 2, 4) |>.double 2 |>.tips { head := [{ kind := .implies }] },
        segment at(6, 4) at(15 / 2, 4) |>.thick |>.tips { head := [{ kind := .stealth }] },
        segment at(8, 4) at(19 / 2, 4) |>.tips { head := [{ kind := .triangle, hollow := true }] },
        segment at(10, 4) at(23 / 2, 4) |>.tips { head := [{ kind := .to, half := .left }] },
        segment at(12, 4) at(27 / 2, 4)
          |>.tips { head := [{ kind := .stealth, reversed := true }] } ]
  let decorations : List (Elem Rat) :=
      row 0 ([.zigzag, .straightZigzag, .saw, .snake, .coil, .bumps].map deco) ++
      row 1 ([.bent, .brace, .ticks, .border, .waves, .crosses].map deco) ++
      row 2 ([DecorationKind.triangles, .shapes .circle, .expandingWaves,
        .markings [(1 / 4, .tick 6), (1 / 2, .tip {}), (3 / 4, .cross 5)],
        .markings [(1 / 2, .shape .diamond 5)], .text "path"].map deco) ++
      [ draw (Path.start at(0, 3) |>.cubicTo at(1, 5) at(3, 2) at(4, 4))
          |>.decorate { kind := .snake, amplitude := 2, segment := 8, pre := 6, post := 6 }
          |>.tips { head := [{}] },
        draw (Path.start at(5, 3) |>.cubicTo at(6, 5) at(8, 2) at(9, 4))
          |>.decorate { kind := .coil, amplitude := 3, segment := 5 } ]
  let fills : List (Elem Rat) :=
      row 0 ([Paint.hatch, .crosshatch, .pattern (.dots), .pattern (.stars), .pattern (.bricks),
        .pattern (.checkerboard)].map pat) ++
      row (3 / 2) ([Paint.shade (.axis [(0, .accent 0), (1, .accent 1)]),
        .shade (.axis [(0, .page), (1, .ink)] (1 / 4)),
        .shade (.radial [(0, .page), (1, .accent 2)]),
        .shade (.ball (.accent 0)), .flat (.accent 1), .flat (.accent 2) true].map pat) ++
      row (13 / 4) ([NodeShape.rect, .rounded 3, .circle, .ellipse, .diamond 1, .plain].map shp) ++
      [ fill ((Path.disk at(1, 5) 1) ∪ (Path.rect at(1, 4) at(3, 5))) |>.named "u",
        draw (.ofName "u"),
        fill ((Path.disk at(5, 5) 1) \ (Path.rect at(5, 4) at(7, 5))) |>.named "d",
        draw (.ofName "d"),
        fill ((Path.disk at(9, 5) 1).xor (Path.rect at(9, 4) at(11, 5))) |>.named "x",
        draw (.ofName "x"),
        disk at(13, 5) 1 |>.paint (.flat (.accent 0)) |>.shadow |>.dashed ]
  [("range-tips", { elems := tips }), ("range-decorations", { elems := decorations }),
    ("range-fills", { elems := fills }), ("range-paths", rangePaths), ("range-nodes", rangeNodes)]

/-- The checks of the agreement of the drawing with the resolution. -/
def agreementChecks : Array (String × Bool) :=
  let light : DrawOptions := {}
  let dTurned := turned.drawWith stub
  let dFloat := turnedFloat.drawWith stub
  let dTwo := twoNodes.drawWith stub
  let cross : Picture Rat :=
    { unit := some 10, elems := [segment at(0, 0) at(1, 0), segment at(0, 0) at(0, 1)] }
  let dCross := cross.drawWith stub
  #[ ("agreement: each sample is drawn through the places of its resolved positions",
      samples.all fun (_, p) => agrees p (light.theme.measure light.engine) (p.drawing light)),
    ("agreement: the same for another measure and the dark theme",
      samples.all fun (_, p) => agrees p stub (p.drawWith stub { theme := .dark })),
    ("agreement: place is the unit times the world point, plus the offset on the page",
      same ((⟨10⟩ : Layout).place
        ({ world := ((3 : Rat), (-2 : Rat)), page := (1 / 2, 4) } : Pos Rat))
        ⟨30.5, -16⟩),
    ("agreement: the placed picture has each node and path at the places of its positions",
      let L : Layout := ⟨17⟩
      samples.all fun (_, pic) =>
        let r := pic.resolve stub
        let q := pic.placed stub L
        q.marks.map (·.id) == r.marks.map (·.id) && pic.ids.all fun id =>
          match r.center? id, q.center? id with
          | some (.exact p), some (.exact c) => same (L.place p) c
          | none, none => true
          | some (.deferred ..), some (.deferred ..) => true
          | _, _ => false),
    ("agreement: the SVG file of the triangle has the places of its corners",
      let d := triangle.drawing light
      written d [d.layout.place { world := ((0 : Rat), (0 : Rat)) },
        d.layout.place { world := ((6 : Rat), (0 : Rat)) },
        d.layout.place { world := ((4 : Rat), (5 : Rat)) }]),
    ("agreement: a polygon in a turned and moved scope is drawn where it is resolved",
      agrees turned stub dTurned &&
        (turned.resolve stub).marks.map (·.frame.steps.length) == [2] &&
        ((((dTurned.items[0]?.map fun it => vertices it.outline).getD []).zip
          [(⟨60, -10⟩ : Point), ⟨60, 10⟩, ⟨50, 10⟩]).all fun (p, q) => same p q)),
    ("agreement: the frame of a mark is not applied to an exact location in the written file",
      written dTurned [⟨60, -10⟩, ⟨60, 10⟩, ⟨50, 10⟩] && !written dTurned [⟨0, 0⟩]),
    ("agreement: the canvas has y down, and the top left of the drawing is at the margin",
      -- the top of the vertical line is at the margin of two points and half a line width from
      -- the top of the canvas, and from its left
      near (dCross.toCanvas.apply ⟨0, 10⟩) ⟨pxPerPt * 2.4, pxPerPt * 2.4⟩ 1e-9 &&
        near (dCross.toCanvas.apply ⟨10, 0⟩) ⟨pxPerPt * 12.4, pxPerPt * 12.4⟩ 1e-9),
    ("paths: a horizontal-then-vertical line has its corner, and the other way",
      let pic : Picture Rat := { unit := some 10, elems :=
        [draw (Path.start at(0, 0) |>.hvTo at(2, 1)), draw (Path.start at(0, 0) |>.vhTo at(2, 1))] }
      (pic.drawWith stub).items.toList.map (fun it => vertices it.outline) ==
        [[⟨0, 0⟩, ⟨20, 0⟩, ⟨20, 10⟩], [⟨0, 0⟩, ⟨0, 10⟩, ⟨20, 10⟩]]),
    ("deferred: a segment in a scope turned by a twelfth of a turn and placed at a point",
      (turnedFloat.inexact.map (·.1)) == ["#0.#0", "#0.#1"] &&
        -- the second segment ends at its start moved by a vector of the scope: the same point
        dFloat.items.toList.all fun it =>
          match vertices it.outline with
          | [a, b] => near a ⟨20, 30⟩ 1e-9 && near b ⟨20 + 10 * 0.8660254037844386, 35⟩ 1e-9
          | _ => false),
    ("deferred: an arrow between two nodes is cut at their borders, on the line of their centers",
      match dTwo.items.find? (·.id == "e") |>.map fun it => vertices it.outline with
      | some [a, b] =>
        -- the rectangle: half width 3 + 6 / 2 = 6, and the room of half a line width
        close a.x (6 + 0.4) && close a.y 0 && close b.y 0 &&
          -- the circle: radius max + slack * min of the half sizes 6 and 7.5
          close b.x (100 - (7.5 + 0.41422 * 6) - 0.4)
      | _ => false),
    ("fit: a picture without a unit is as wide as its width",
      (samples.all fun (n, p) =>
        n == "automaton" || close ((p.drawing light).width / pxPerPt) 360 0.01) &&
        -- a picture without a width in the world has the unit of the theme
        close (automaton.drawing light).layout.unit 28),
    ("fit: a picture with a unit has that unit, and the page has the margin of the theme",
      close dCross.layout.unit 10 && close (dCross.width / pxPerPt) (10 + 2 * 2 + 0.8) 1e-6),
    ("fit: a view is the page",
      let d := ({ turned with view := some ((0, 0), (8, 4)), unit := none, width := 160 }
        : Picture Rat).drawWith stub
      close d.layout.unit 20 && close (d.width / pxPerPt) 160 && close (d.height / pxPerPt) 80),
    ("fit: scaled lengths make the whole drawing the width",
      let d := ({ turned with scaleLengths := true, width := 200 } : Picture Rat).drawWith stub
      close (d.width / pxPerPt) 200 && close d.layout.unit 10),
    ("drawing: the same bytes each time",
      samples.all fun (_, p) =>
        (p.drawing light).svg == (p.drawing light).svg &&
          (p.drawing light).pdf.data == (p.drawing light).pdf.data),
    ("drawing: the samples have no error, in the light and in the dark theme",
      samples.all fun (_, p) =>
        (p.drawing light).errors.isEmpty && (p.drawing { theme := .dark }).errors.isEmpty),
    ("drawing: a problem of the picture, a style that is not defined and a style of the theme \
      that sets a field of a box are errors",
      let bad : Picture Rat := { elems := [segment "nobody" at(1, 1) |>.use "wobbly"] }
      let th : Theme := { Theme.light with styles := [("wide", { minSize := some (40, 10) })] }
      (bad.drawWith stub).errors.length == 3 &&
        (triangle.drawWith stub { theme := th }).errors.length == 1) ]

/-- The checks of the fill rule, the clips and the groups, in the three writers. -/
def ruleChecks : Array (String × Bool) :=
  let d := ring.drawWith stub { background := false }
  let im := d.image 2
  let dc := clippedOut.drawWith stub { background := false }
  let imc := dc.image 2
  #[ ("fill rule: the SVG file of an even-odd path has fill-rule, a non-zero path does not",
      has d.svg "fill-rule=\"evenodd\"" && !has (triangle.drawing {}).svg "fill-rule"),
    ("fill rule: the image of an even-odd ring has a hole, and is filled on the ring",
      alphaAt d im 2 ⟨20, 20⟩ == 0 && alphaAt d im 2 ⟨5, 5⟩ == 255),
    ("fill rule: the canvas writes clip-rule for a clip by the even-odd rule, and the rasterizer \
      reads it",
      let clip := (sq 0 0 40).append (sq 10 10 20)
      let s := Canvas.Shape.group #[.path (sq 0 0 40) (some (.solid ⟨0, 0, 0, 255⟩))] Affine.id 1
        (some clip) .evenOdd
      let px := fun (im : Image) (x y : Nat) => (im.data[4 * (y * im.width + x) + 3]?.getD 0).toNat
      has (s.toSvg 40 40 "sans-serif") "clip-rule=\"evenodd\"" &&
        px (s.toImage 40 40 TextEngine.lettering) 20 20 == 0 &&
        px (s.toImage 40 40 TextEngine.lettering) 5 5 == 255 &&
        px ((Canvas.Shape.group #[.path (sq 0 0 40) (some (.solid ⟨0, 0, 0, 255⟩))] Affine.id 1
          (some clip) .nonZero).toImage 40 40 TextEngine.lettering) 20 20 == 255),
    ("fill rule: the rule of a style replaces the rule of its path",
      let pic : Picture Rat := { unit := some 10, elems :=
        [fill (Path.polygon [at(0, 0), at(4, 0), at(4, 4), at(0, 4)]
          |>.moveTo at(1, 1) |>.lineTo at(3, 1) |>.lineTo at(3, 3) |>.lineTo at(1, 3) |>.close)
          |>.evenOdd] }
      has (pic.drawWith stub).svg "fill-rule=\"evenodd\""),
    ("clip: a clip inside a clip is the part of both, in the image",
      let black : Canvas.Fill := .solid ⟨0, 0, 0, 255⟩
      let inner := Canvas.Shape.group #[.path (sq 0 0 40) (some black)] Affine.id 1
        (some (Outline.rect 0 0 40 20))
      let s := Canvas.Shape.group #[inner] Affine.id 1 (some (Outline.rect 0 0 20 40))
      let im := s.toImage 40 40 TextEngine.lettering
      let px := fun (x y : Nat) => (im.data[4 * (y * im.width + x) + 3]?.getD 0).toNat
      px 5 5 == 255 && px 30 5 == 0 && px 5 30 == 0 && px 30 30 == 0),
    ("clip: an inverse clip leaves the inside clear and the outside filled",
      alphaAt dc imc 2 ⟨20, 20⟩ == 0 && alphaAt dc imc 2 ⟨5, 5⟩ == 255 &&
        (clippedOut.resolve stub).groups.map (·.clipInverse) == [true]),
    ("layers: the background circle of the rosette is drawn first",
      let d := rosette.drawing {}
      let svg := d.svg
      -- the dashed circle is written last and drawn first: its dash array is before the fills
      let petal := Svg.rgbHex (Theme.light.rgba (.mix .page (.accent 0) (1 / 5)))
      match svg.splitOn "stroke-dasharray", svg.splitOn petal with
      | a :: _ :: _, b :: _ :: _ => a.length < b.length
      | _, _ => false) ]

/-- The checks of the curves, the intersections and the Boolean operations in floating point. -/
def curveChecks : Array (String × Bool) :=
  let c := disc 0 0 5
  let c2 := disc 6 0 5
  let sub := (Curve.subs c)[0]?.getD default
  let pi : Float := 3.141592653589793
  #[ ("curve: the length of a circle of the radius 5",
      close sub.length (2 * pi * 5) 0.01),
    ("curve: the point and the direction at a quarter of a circle",
      let (p, dir) := sub.pointAt (sub.length / 4)
      near p ⟨0, 5⟩ 0.01 && near dir ⟨-1, 0⟩ 0.01),
    ("curve: a cut has the length of its part, and starts and ends on the curve",
      let part := sub.cut 2 9
      close part.length 7 0.01 && close ((part.first).norm) 5 0.01 &&
        close ((part.last).norm) 5 0.01),
    ("curve: an arc by a turn and an arc toward a point stay on their circle and end right",
      let by_ := Curve.arcBy ⟨0, 0⟩ ⟨5, 0⟩ (1 / 3)
      let (toward, e) := Curve.arcToward ⟨0, 0⟩ ⟨5, 0⟩ ⟨-3, -3⟩ true
      (ends ⟨by_⟩).all (fun p => close p.norm 5 1e-9) &&
        ((ends ⟨by_⟩).getLast?.map (near · ⟨-2.5, 4.330127018922193⟩ 1e-9)).getD false &&
        (ends ⟨toward⟩).all (fun p => close p.norm 5 1e-9) && toward.size == 3 &&
        near e ⟨-3.5355339059327378, -3.5355339059327378⟩ 1e-9 &&
        -- clockwise, the same end is reached the short way
        (Curve.arcToward ⟨0, 0⟩ ⟨5, 0⟩ ⟨-3, -3⟩ false).1.size == 2),
    ("curve: a conic with the weight of a quarter circle is on the circle",
      let o : Outline := ⟨#[.move ⟨5, 0⟩] ++ Curve.conic ⟨5, 0⟩ ⟨5, 5⟩ ⟨0, 5⟩ 0.7071067811865476⟩
      ((o.flatten 0.001)[0]?.map fun pl => pl.points.all fun p => close p.norm 5 0.01).getD false),
    ("curve: rounded corners keep the straight parts and start after the first corner",
      let r := Curve.roundCorners (sq 0 0 10) 2
      close (area r) (100 - (4 - pi) * 4 * 0.3333 * 3 / 3.4336) 2 &&
        (vertices r).head?.map (same · ⟨2, 0⟩) == some true),
    ("intersect: two circles meet where the exact operation says, in its order",
      match (Intersect.meets c c2 0.0002).toList,
        (Path.segs [.circle ((0 : Rat), (0 : Rat)) (5, 0)]).meets?
          (Path.segs [.circle ((6 : Rat), (0 : Rat)) (11, 0)]) with
      | [p, q], some [x, y] =>
        near p ⟨toFloat x.1, toFloat x.2⟩ 0.005 && near q ⟨toFloat y.1, toFloat y.2⟩ 0.005
      | _, _ => false),
    ("intersect: a line and a cubic curve, which the exact operation does not give",
      let curve : Outline := ⟨#[.move ⟨0, 0⟩, .cubic ⟨0, 10⟩ ⟨10, 10⟩ ⟨10, 0⟩]⟩
      let line : Outline := ⟨#[.move ⟨-5, 3.75⟩, .line ⟨15, 3.75⟩]⟩
      -- the curve is at the height 7.5 * 4 t (1 - t): 3.75 at t = (1 ± √½) / 2
      (Intersect.meets line curve).size == 2 &&
        (Intersect.meets line curve).all (fun p => close p.y 3.75 1e-9) &&
        -- two points on one straight piece are in its order
        (match (Intersect.meets line curve).toList with
          | [a, b] => a.x < b.x
          | _ => false)),
    ("region: union, intersection, difference and symmetric difference of two squares",
      close (area (Region.combine .union (sq 0 0 2) (sq 1 1 2))) 7 &&
        close (area (Region.combine .inter (sq 0 0 2) (sq 1 1 2))) 1 &&
        close (area (Region.combine .diff (sq 0 0 2) (sq 1 1 2))) 3 &&
        close (area (Region.combine .xor (sq 0 0 2) (sq 1 1 2))) 6),
    ("region: squares with a common side, a hole, and a square with itself",
      close (area (Region.combine .union (sq 0 0 2) (sq 2 0 2))) 8 &&
        close (area (Region.combine .inter (sq 0 0 2) (sq 2 0 2))) 0 &&
        close (area (Region.combine .diff (sq 0 0 4) (sq 1 1 2))) 12 &&
        (Region.combine .diff (sq 0 0 4) (sq 1 1 2)).cmds.size == 10 &&
        close (area (Region.combine .diff (sq 0 0 2) (sq 0 0 2))) 0 &&
        close (area (Region.combine .union (sq 0 0 2) (sq 0 0 2))) 4 &&
        -- a square on a part of a side of another: the side is cut at the ends of the part
        close (area (Region.combine .union (sq 0 0 2) (sq 2 0.5 1))) 5 &&
        close (area (Region.combine .diff (sq 0 0 2) (sq 2 0.5 1))) 4),
    ("region: a disk and a square, curved outlines",
      -- the quarter of the disk of the radius 5 in the square
      close (area (Region.combine .inter c (sq 0 0 10) (tol := 0.001))) (pi * 25 / 4) 0.02 &&
        close (area (Region.combine .diff (sq 0 0 10) c (tol := 0.001))) (100 - pi * 25 / 4) 0.02 &&
        close (area (Region.combine .union c c2 (tol := 0.001)))
          (2 * pi * 25 - 2 * (25 * 0.9272952180016122 - 12)) 0.05),
    ("region: the fill rules of the operands",
      let two := (sq 0 0 4).append (sq 1 1 2)
      close (area (Region.combine .inter two (sq 0 0 4) .evenOdd)) 12 &&
        close (area (Region.combine .inter two (sq 0 0 4) .nonZero)) 16),
    ("region: a point on an axis is one point, also from the side of the negative numbers",
      Region.key ⟨-0.0, 1⟩ == Region.key ⟨0.0, 1⟩ && Region.key ⟨1, -0.0⟩ == Region.key ⟨1, 0.0⟩ &&
        -- a square around the origin whose sides start at the two zeros
        (Region.chain #[(⟨-0.0, -1⟩, ⟨1, 0.0⟩), (⟨1, -0.0⟩, ⟨0.0, 1⟩), (⟨-0.0, 1⟩, ⟨-1, 0.0⟩),
          (⟨-1, -0.0⟩, ⟨0.0, -1⟩)]).2),
    ("region: a chain of sides that does not come back to its start is reported, not closed",
      let open_ : Array (Point × Point) := #[(⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨0, 1⟩)]
      Region.chain open_ == (#[], false) &&
        Region.chain (open_.push (⟨0, 1⟩, ⟨0, 0⟩)) ==
          (#[#[⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩]], true)),
    ("region: a disk at a corner of a square, at each sixteenth of a turn",
      (List.range 16).all fun k =>
        let t := k.toFloat * pi / 8
        let turn : Affine := { a := t.cos, b := t.sin, c := -t.sin, d := t.cos }
        let (p, q) := ((sq (-80) (-80) 160).transform turn, (disc 80 80 30).transform turn)
        [(Region.Op.diff, 25600 - pi * 225), (.union, 25600 + pi * 675), (.inter, pi * 225)].all
          fun (op, a) => match Region.combine? op p q with
            | some o => close (area o) a 2
            | none => false),
    ("region: each filled tip has a half of it on each side",
      tipKinds.all fun k => [TipHalf.left, .right].all fun side =>
        let filled := fun (h : TipHalf) =>
          (Tips.shape { kind := k, half := h } 2).pieces.filter (·.fill)
        (filled side).size == (filled .both).size &&
          (filled side).all fun pc => (area pc.outline).abs > 0),
    ("region: the lens of the sample is drawn by its exact outline, with arcs",
      let d := lens.drawing {}
      match d.items.find? (·.id == "lens") with
      | some it => it.outline.cmds.any (fun c => match c with | .cubic .. => true | _ => false)
      | none => false),
    ("region: a Boolean operation that has no exact outline is drawn by its polygons",
      let pic : Picture Rat := { unit := some 10, elems :=
        [fill ((Path.disk at(0, 0) 2) \ (Path.polygon [at(0, 0), at(3, 0), at(3, 3), at(0, 3)]))
          |>.named "r"] }
      match (pic.drawWith stub).items.find? (·.id == "r") with
      | some it => close (area it.outline) (300 * pi) 1 && pic.inexact.isEmpty
      | none => false) ]

/-- The checks of the tips, the decorations and the patterns. -/
def styleChecks : Array (String × Bool) :=
  let straight : Curve.Sub := ⟨#[⟨#[⟨0, 0⟩, ⟨40, 0⟩]⟩], false⟩
  #[ ("tips: each kind ends at the end of the path, and no tip goes beyond it",
      tipKinds.all fun k =>
        match tipBox { kind := k } with
        | (some b, _) =>
          -- the bar of a tee barb is behind the end of the line, which goes on to the end
          (k == .teeBarb || close b.x1 40 0.45) && b.x1 ≤ 40 + 1e-9 && b.x0 < 40
        | _ => false),
    ("tips: the line is cut inside the tip, and never more than the tip is long",
      tipKinds.all fun k =>
        let (b, cut) := tipBox { kind := k }
        let len := (Tips.shape { kind := k } 0.8).length
        cut ≥ 0 && cut ≤ len + 1e-9 && (b.map fun b => decide (40 - cut ≥ b.x0 - 1e-9)).getD false),
    ("tips: a tip is larger for a wider line, and for a larger scale",
      (Tips.shape { kind := .stealth } 2).length > (Tips.shape { kind := .stealth } 0.8).length &&
        close (Tips.shape { kind := .stealth, scale := 2 } 0.8).length
          (2 * (Tips.shape { kind := .stealth } 0.8).length)),
    ("tips: a reversed tip has its point at its back, and a half tip is on one side",
      -- the widest part of a stealth tip is its back: at the end of the path when reversed
      (let widest := fun (t : Tip) =>
        let s : Curve.Sub := ⟨#[⟨#[⟨0, 0⟩, ⟨40, 0⟩]⟩], false⟩
        (((Tips.place [t] 0.8 s).1[0]?.map fun pc => vertices pc.outline).getD []).foldl
          (fun (acc : Point) p => if p.y > acc.y then p else acc) ⟨0, 0⟩
      close (widest { kind := .stealth, reversed := true }).x 40 1e-9 &&
        (widest { kind := .stealth }).x < 35) &&
      (match tipBox { kind := .stealth, half := .left }, tipBox { kind := .to, half := .right } with
        | (some a, _), (some b, _) => a.y0 ≥ -1e-6 && a.y1 > 1 && b.y1 ≤ 0.5 && b.y0 < -1
        | _, _ => false)),
    ("tips: two tips at one end stand one after the other, and the line stops at the first",
      let (two, cut) := Tips.place [{ kind := .stealth }, { kind := .stealth }] 0.8 straight
      let (_, one) := Tips.place [{ kind := .stealth }] 0.8 straight
      two.size == 2 && close cut one &&
        ((two[1]?.bind fun pc => pc.outline.bounds).map fun b =>
          close b.x1 (40 - (Tips.shape { kind := .stealth } 0.8).length)).getD false),
    ("tips: on a curve a tip is on the chord of its length, and on the tangent when it is quick",
      let arc : Curve.Sub :=
        (Curve.subs ⟨#[.move ⟨10, 0⟩] ++ Curve.arcBy ⟨0, 0⟩ ⟨10, 0⟩ (1 / 4)⟩)[0]?.getD
        default
      let tipOf := fun (fit : TipFit) =>
        ((Tips.place [{ kind := .triangle, fit }] 0.8 arc).1[0]?.map fun pc => vertices pc.outline)
      match tipOf .flex, tipOf .quick with
      | some (p :: a :: b :: _), some (q :: c :: d :: _) =>
        -- the point of the tip is the end of the path; the middle of the back of the flexed tip
        -- is on the circle, and that of the quick tip is on the tangent
        near p ⟨0, 10⟩ 1e-6 && near q ⟨0, 10⟩ 1e-6 &&
          close (a.mid b).norm 10 0.02 && close (c.mid d).y 10 1e-6
      | _, _ => false),
    ("tips: the arrow of a drawing ends at its target, and its line stops before it",
      let d := twoNodes.drawWith stub
      -- the middle of the line of the barbs is half a line width before the border cut
      let target : Point := ⟨100 - (7.5 + 0.41422 * 6) - 0.4, 0⟩
      written d [⟨target.x - 0.4, 0⟩] && !written d [target]),
    ("decorations: each line decoration starts and ends on the path, and leaves it between",
      lineKinds.all fun k =>
        let r := Decorate.decorate { kind := k, amplitude := 3 } straight 0.8
        match (ends r.line).head?, (ends r.line).getLast? with
        | some a, some b =>
          near a ⟨0, 0⟩ && near b ⟨40, 0⟩ &&
            ((r.line.bounds.map fun bx => bx.y1 > 1 || bx.y0 < -1).getD false)
        | _, _ => false),
    ("decorations: a brace is on the left of its path, and on the right when mirrored",
      let b := Decorate.decorate { kind := .brace, amplitude := 5 } straight 0.8
      let m := Decorate.decorate { kind := .brace, amplitude := 5, mirror := true } straight 0.8
      ((b.line.bounds.map fun bx => close bx.y1 5 1e-9 && bx.y0 ≥ -1e-9).getD false) &&
        ((m.line.bounds.map fun bx => close bx.y0 (-5) 1e-9 && bx.y1 ≤ 1e-9).getD false) &&
        (ends b.line).any (near · ⟨20, 5⟩)),
    ("decorations: a whole number of periods, and the ends that are not decorated",
      let z := Decorate.decorate { kind := .zigzag, segment := 8, pre := 5, post := 5 } straight 0.8
      -- 30 points decorated: four periods of 7.5 (the nearest whole number to 30 / 8), three
      -- points each, after two points of the start
      (ends z.line).length == 2 + 12 + 1 && (ends z.line).any (near · ⟨5, 0⟩) &&
        (ends z.line).any (near · ⟨35, 0⟩)),
    ("decorations: marks along the path at fractions of its length",
      let r := Decorate.decorate { kind := .markings [(1 / 4, .tick 6), (1 / 2, .tip {}),
        (3 / 4, .text "x")] } straight 0.8
      r.pieces.size == 3 && r.texts.size == 1 &&
        ((r.pieces[0]?.bind fun pc => pc.outline.bounds).map fun b =>
          close b.x0 10 && close b.y0 (-3) && close b.y1 3).getD false &&
        (r.texts[0]?.map fun (_, p, dir) => near p ⟨30, 0⟩ && near dir ⟨1, 0⟩).getD false),
    ("decorations: ticks, crosses and waves at equal steps",
      (Decorate.decorate { kind := .ticks, segment := 10 } straight 0.8).pieces.size == 5 &&
        (Decorate.decorate { kind := .crosses, segment := 10 } straight 0.8).pieces.size == 10 &&
        (Decorate.decorate { kind := .waves, segment := 10 } straight 0.8).pieces.size == 4),
    ("patterns: parallel lines at fixed places of the page, over the box",
      let d := (Pattern.lines 0 5).draw ⟨0, 1, 20, 12⟩
      (vertices d.lines).map (·.y) == [5, 5, 10, 10] && close d.width 0.4),
    ("patterns: a grid, dots, stars, bricks and a checkerboard have their figures",
      ((Pattern.grid 0 5).draw ⟨0, 0, 20, 12⟩).lines.cmds.size == 2 * (3 + 5) &&
        ((Pattern.dots 5 1).draw ⟨1, 1, 9, 9⟩).figures.cmds.size == 9 * 6 &&
        ((Pattern.stars 8 2 5).draw ⟨1, 1, 7, 7⟩).figures.cmds.size == 4 * 11 &&
        ((Pattern.checkerboard 4).draw ⟨0, 0, 8, 8⟩).figures.cmds.size > 0 &&
        ((Pattern.bricks 8 4).draw ⟨0, 0, 16, 8⟩).lines.cmds.size > 6),
    ("patterns: a pattern with a very small period is drawn with a bounded number of figures",
      ((Pattern.lines 0 (1 / 1000000)).draw ⟨0, 0, 1000000, 1000000⟩).lines.cmds.size
        ≤ 2 * Pattern.maxCount),
    ("patterns: the hatching of the parabola is clipped to its region, inside the clip of its \
      scope",
      let svg := (parabola.drawing {}).svg
      (svg.splitOn "<clipPath").length == 3),
    ("shadings: an axis shading goes across the box, and a ball has its light at the top left",
      (match Shading.paint .light (.axis [(0, .ink), (1, .page)] 0) ⟨0, 0, 10, 4⟩ with
        | .linear a b stops => same a ⟨0, 2⟩ && same b ⟨10, 2⟩ && stops.size == 2
        | _ => false) &&
      (match Shading.paint .light (.ball (.accent 0)) ⟨0, 0, 10, 10⟩ with
        | .radial c _ stops => c.x < 5 && c.y > 5 && stops.size == 3
        | _ => false)),
    ("theme: colors of roles, a mixture, and one picture in two themes",
      Theme.light.color (.accent 4) == Theme.light.color (.accent 1) &&
        Theme.light.color (.accent 0) != Theme.light.ink &&
        Theme.light.color (.accent 0) != Theme.light.color (.accent 1) &&
        Theme.light.rgba (.mix (.rgba ⟨0, 0, 0, 255⟩) (.rgba ⟨255, 255, 255, 255⟩) (1 / 2)) ==
          ⟨128, 128, 128, 255⟩ &&
        (triangle.drawing {}).svg != (triangle.drawing { theme := .dark }).svg &&
        has (triangle.drawing { theme := .dark }).svg "#18181b"),
    ("theme: named widths of the theme, and a text of simple LaTeX as plain text",
      (Theme.light.expand { use := ["thick"] }).width == some (8 / 5) &&
        plainText "$A \\times_C B$" == "A ×C B" && plainText "$y = x^2$" == "y = x²" &&
        plainText "$q_0$" == "q₀" && plainText "\\alpha\\to\\beta" == "α→β") ]

/-- The checks of nodes, labels, text widths, rasters and lengths. -/
def nodeChecks : Array (String × Bool) :=
  let box := nodeBox negative { text := "x" }
  let geo : NodeGeom := { center := ⟨10, 20⟩, hw := 8, hh := 6, axis := 1, mid := 2, textHalf := 5 }
  let anchors : List Anchor := [.center, .north, .south, .east, .west, .northEast, .southWest,
    .base, .mid, .text, .baseWest, .midEast, .angle (1 / 4), .angle (1 / 2)]
  let nb : NodeBox := { halfWidth := 8, halfHeight := 6, axis := 1, mid := 2, textHalfWidth := 5 }
  #[ ("negative width: the box of a node takes a negative text width as zero",
      box.halfWidth == 3 && box.textHalfWidth == 0 &&
        (nodeBox negative { text := "x", shape := .circle }).halfWidth > 0),
    ("negative width: a node with such a text is drawn, with its outline around its center",
      let pic : Picture Rat := { unit := some 10, elems := [node "A" "x" |>.shape .rect] }
      let d := pic.drawWith negative
      d.errors.isEmpty &&
        ((d.items[0]?.bind fun it => it.outline.bounds).map fun b =>
          close b.x0 (-3) && close b.x1 3).getD false),
    ("negative width: the canvas anchors a text of a negative width as a text without width",
      let eng : TextEngine := { TextEngine.lettering with measure := fun _ _ => -50 }
      let s := Canvas.Shape.text "x" ⟨20, 20⟩ 10 ⟨0, 0, 0, 255⟩ .finish
      let t := Canvas.Shape.text "x" ⟨20, 20⟩ 10 ⟨0, 0, 0, 255⟩ .start
      s.toSvg 40 40 "f" (some eng) == t.toSvg 40 40 "f" (some eng)),
    ("nodes: an anchor that the box gives is the center moved by the exact offset",
      anchors.all fun a =>
        match nb.offset? [] .rect a with
        | some (dx, dy) => near (({ geo with shape := .rect } : NodeGeom).anchor [] a)
            ⟨10 + toFloat dx, 20 + toFloat dy⟩ 1e-9
        | none => false),
    ("nodes: the border of each shape in a direction, and an anchor on a curved outline",
      let on := fun (shape : NodeShape) (toward : Point) =>
        ({ geo with shape } : NodeGeom).border [] toward
      near (on .rect ⟨100, 20⟩) ⟨18, 20⟩ && near (on .rect ⟨10, 100⟩) ⟨10, 26⟩ &&
        near (on .rect ⟨26, 32⟩) ⟨18, 26⟩ &&
        near (on .circle ⟨10, 100⟩) ⟨10, 28⟩ && near (on .ellipse ⟨100, 20⟩) ⟨18, 20⟩ &&
        near (on .diamond ⟨18, 26⟩) ⟨14, 23⟩ &&
        near (on (.rounded 2) ⟨100, 20⟩) ⟨18, 20⟩ 0.01 &&
        near (({ geo with shape := .circle, hh := 8 } : NodeGeom).anchor [] .northEast)
          ⟨10 + 8 * 0.7071067811865476, 20 + 8 * 0.7071067811865476⟩ 1e-9),
    ("nodes: the outline of each shape has the box of the node",
      [NodeShape.rect, .rounded 2, .circle, .ellipse, .diamond 1].all fun shape =>
        let g : NodeGeom := { geo with shape, hh := if shape == .circle then 8 else 6 }
        ((g.outline []).bounds.map fun b =>
          close b.x0 2 0.01 && close b.x1 18 0.01 && close b.y1 (20 + g.hh) 0.01).getD false),
    ("nodes: a fitted box is around its nodes, with its room",
      let d := automaton.drawWith stub
      match d.items.find? (·.id == "frame") |>.bind (·.outline.bounds),
        d.items.find? (·.id == "q0") |>.bind (·.outline.bounds),
        d.items.find? (·.id == "q1") |>.bind (·.outline.bounds) with
      | some f, some a, some b =>
        close f.x0 (a.x0 - 22) && close f.x1 (b.x1 + 22) && close f.y1 (max a.y1 b.y1 + 22) &&
          close f.y0 (min a.y0 b.y0 - 22)
      | _, _, _ => false),
    ("labels: a label of a path is on its left, and on its right when mirrored",
      let pic : Picture Rat := { unit := some 10, elems :=
        [segment at(0, 0) at(10, 0) |>.label "ab",
         segment at(0, 0) at(10, 0) |>.label "ab" .right] }
      let d := pic.drawWith stub
      match (d.items.find? (·.id == "#0.#l0")).bind (·.outline.bounds),
        (d.items.find? (·.id == "#1.#l0")).bind (·.outline.bounds) with
      | some l, some r =>
        -- above the line at the distance of the theme, and below it; at the middle of the line
        d.errors.isEmpty && l.y0 > 2.9 && l.y1 < 13 && r.y1 < -2.9 &&
          close ((l.x0 + l.x1) / 2) 50 1.5
      | _, _ => false),
    ("labels: the label of a node is on its side, and the label of a brace is beyond its point",
      let pic : Picture Rat := { unit := some 10, elems :=
        [dot at(0, 0) |>.label "ab" .right, brace at(0, 5) at(10, 5) |>.mirror |>.label "ab"] }
      let d := pic.drawWith stub
      match (d.items.find? (·.id == "#0.#l0")).bind (·.outline.bounds),
        (d.items.find? (·.id == "#1.#l0")).bind (·.outline.bounds) with
      | some a, some b => a.x0 > 2 + 2.9 && a.y1 > 0 && a.y0 < 0 && b.y1 < 50 - 5 - 2.9
      | _, _ => false),
    ("raster: runs of one color are one cell, and a clear pixel is not drawn",
      let im : Pixels := ⟨3, 2, ⟨#[255, 0, 0, 255, 255, 0, 0, 255, 0, 0, 255, 255,
        0, 0, 0, 0, 0, 255, 0, 255, 0, 255, 0, 255]⟩⟩
      (rasterShapes ⟨0, 0⟩ ⟨30, 20⟩ im).size == 3 &&
        -- the first row of the image is at the top: its run of two red pixels
        (match (rasterShapes ⟨0, 0⟩ ⟨30, 20⟩ im)[0]? with
          | some (Canvas.Shape.path p ..) => (p.bounds.map fun b =>
              close b.x0 0 && close b.y1 20 && b.y0 < 10.01
                && b.x1 > 19.99 && b.x1 < 20.5).getD false
          | _ => false) &&
        (triangle.inexact.isEmpty) &&
        (({ unit := some 10, elems := [raster at(0, 0) at(3, 2) im] } : Picture Rat).inexact.map
          (·.2)) == [[.raster]]),
    ("lengths: the length of a path and a point of it, as the drawing measures them",
      (match turned.pathLength stub "#0.#0" with
        | some ls => ls.size == 1 && close (ls[0]?.getD 0) (20 + 10 + 22.360679774997898) 1e-6
        | none => false) &&
      (match turned.pointAt stub "#0.#0" 0 0 with
        | some (x, y) => close x 60 && close y (-10)
        | none => false) &&
      (match ({ unit := some 10, elems := [segment at(0, 0) at(10, 0)] } : Picture Rat).pointAt stub
          "#0" 0 (1 / 4) with
        | some (x, y) => close x 25 && close y 0
        | none => false) &&
      turned.pathLength stub "nobody" == none && twoNodes.pathLength stub "A" == none),
    ("trim: half of a path is drawn",
      let pic : Picture Rat :=
        { unit := some 10, elems := [segment at(0, 0) at(10, 0) |>.trim 0 (1 / 2)] }
      let d := pic.drawWith stub
      written d [⟨50, 0⟩] && !written d [⟨100, 0⟩]) ]

/-- The checks of the parts of the range that the samples do not use. -/
def rangeChecks : Array (String × Bool) :=
  let count := fun (svg t : String) => (svg.splitOn t).length - 1
  -- a disk of the radius 1/2 at (1, 1), and a second view of the region of 2 by 2 units around it,
  -- on the right half of a page of 200 by 100 points
  let lensed (region : Option StyleDelta) : Picture Rat :=
    { unit := some 10, view := some ((0, 0), (20, 10)),
      elems := [disk at(1, 1) (1 / 2) |>.paint (.flat .ink true)],
      lenses :=
        [{ name := "l", view := ((0, 0), (2, 2)), lo := (1 / 2, 0), hi := (1, 1), region }] }
  let grey (pic : Picture Rat) (x y : Nat) : Nat :=
    match (pic.drawing { theme := { Theme.light with margin := 0 } }).toImage 1 with
    | .ok im =>
      -- the fractions of the canvas, in hundredths
      let c := im.getpixel (im.width * x / 100) (im.height * y / 100)
      c.r.toNat + c.g.toNat + c.b.toNat
    | .error _ => 1000
  #[ ("lens: a second view draws its region magnified in its box, on the page's color, and leaves \
        the picture beside it",
      -- the center of the box, a point of the magnified disk, one outside it, and the disk itself
      grey (lensed none) 75 50 < 200 && grey (lensed none) 84 50 < 200 &&
        grey (lensed none) 92 50 > 700 && grey (lensed none) 5 90 < 200 &&
        grey (lensed none) 20 50 > 700 && ((lensed none).drawing {}).errors.isEmpty),
    ("lens: the border of the region is drawn where the region is, when it is asked for",
      let r := lensed (some { stroke := some .ink, width := some 4 })
      grey r 10 90 < 200 && grey (lensed none) 10 90 > 700),
    ("lens: the box of a second view covers what the picture draws there",
      -- a second disk, under the box and outside the region
      let p := lensed none
      let p := { p with elems := p.elems ++ [disk at(11, 9) (1 / 2) |>.paint (.flat .ink true)] }
      grey { p with lenses := [] } 55 10 < 200 && grey p 55 10 > 700),
    ("lens: a second view whose region or box has no area is an error",
      let bad (l : Lens Rat → Lens Rat) : Bool :=
        !(({ lensed none with lenses := (lensed none).lenses.map l } : Picture Rat).drawing
          {}).errors.isEmpty
      bad ({ · with view := ((0, 0), (0, 2)) }) && bad ({ · with hi := (1 / 2, 1) }) &&
        bad ({ · with marks := some 0 }) && !bad ({ · with marks := none }) && !bad id),
    ("lens: a second view magnifies the geometry and keeps the width of a line, magnifies the line \
        too when it is asked for, and draws it at another width by a factor",
      -- a vertical line 2 points wide in the middle of the box, magnified 5 times: the box is 100
      -- points wide, so the line covers 2, 10 and 6 hundredths of it
      let p (marks : Option Rat) : Picture Rat :=
        { unit := some 10, view := some ((0, 0), (20, 10))
          elems := [segment at(1, 0) at(1, 2) |>.width 2]
          lenses := [{ view := ((0, 0), (2, 2)), lo := (1 / 2, 0), hi := (1, 1), marks
                       border := { stroked := some false } }] }
      -- the dark pixels of the row through the middle of the box, in points
      let wide (marks : Option Rat) : Nat :=
        match ((p marks).drawing { theme := { Theme.light with margin := 0 } }).toImage 3 with
        | .ok im =>
          let row := (List.range (im.width / 2)).filter fun i =>
            let c := im.getpixel (im.width / 2 + i) (im.height / 2)
            c.r.toNat + c.g.toNat + c.b.toNat < 380
          row.length * 200 / im.width
        | .error _ => 0
      wide (some 1) == 2 && wide none == 10 && wide (some 3) == 6),
    ("lens: a dashed line keeps its dashes in a view of a thousandth of the picture, and the drawing \
        stays small",
      let p (dashed : Bool) (marks : Option Rat) : Picture Rat :=
        { unit := some 10, view := some ((0, 0), (20, 10))
          elems := [(if dashed then (·.dashed) else id) (segment at(0, 1) at(19, 1) |>.width 2)]
          lenses := [{ view := ((9, 1 - 1 / 200), (9 + 1 / 100, 1 + 1 / 200)), lo := (1 / 2, 0),
                       hi := (1, 1), marks, border := { stroked := some false } }] }
      match ((p true (some 1)).drawing {}).toSvg,
          ((p true (some 1)).drawing { theme := { Theme.light with margin := 0 } }).toImage 2 with
      | .ok svg, .ok im =>
        -- the runs of the line in the row through the middle of the box, 100 points wide: the
        -- period of the dashes is 6 points
        let row := (List.range (im.width / 2)).map fun i =>
          let c := im.getpixel (im.width / 2 + i) (im.height / 2)
          decide (c.r.toNat + c.g.toNat + c.b.toNat < 380)
        let runs := ((false :: row).zip row).countP fun (a, b) => !a && b
        svg.length < 10000 && 15 ≤ runs && runs ≤ 18
      | _, _ => false),
    ("lens: an opacity fades the box, its ground and its border",
      let q (o : Rat) : Picture Rat :=
        { lensed none with lenses := (lensed none).lenses.map ({ · with opacity := o }) }
      let (a, b, c) := (grey (q 1) 75 50, grey (q (1 / 2)) 75 50, grey (q 0) 75 50)
      a < 200 && 500 < b && b < 650 && 700 < c),
    ("pinned: a mark that is fixed to the page stays at its place and size while the view moves \
        and zooms, and a second view does not show it",
      let pic (view : (Rat × Rat) × (Rat × Rat)) (scaleLengths : Bool) : Picture Rat :=
        { width := 200, view := some view, scaleLengths
          elems := [disk at(1, 1) (1 / 2) |>.paint (.flat .ink true) |>.named "d",
            scope [segment at(1, 9) at(5, 9) |>.width 4] |>.named "note"]
          pinned := some { ids := ["note"], view := ((0, 0), (20, 10)) } }
      let start := ((0, 0), (20, 10))
      let near := ((0, 0), (4, 2))
      [true, false].all fun scale =>
        -- the note is at the top left in every view
        grey (pic start scale) 15 10 < 200 && grey (pic near scale) 15 10 < 200 &&
          -- its line is as wide as in the fixed view
          grey (pic near scale) 15 14 > 700 && grey (pic near scale) 15 6 > 700 &&
          grey (pic near scale) 28 10 > 700 &&
          -- the disk is in the middle of the near view and small in the wide one
          grey (pic near scale) 25 50 < 200 && grey (pic start scale) 25 50 > 700 &&
          ((pic near scale).drawing {}).errors.isEmpty &&
          let l : Lens Rat := { view := ((0, 8), (4, 10)), lo := (1 / 2, 0), hi := (1, 1 / 2) }
          grey { pic start scale with lenses := [l] } 65 75 > 700),
    ("pinned: a mark after a box with a text is fixed to the page, and one that is not is not",
      let pic (view : (Rat × Rat) × (Rat × Rat)) (ids : List String) : Picture Rat :=
        { width := 200, view := some view, scaleLengths := true
          elems := [node "b" "text" |>.pos at(15, 2) |>.shape .rect,
            disk at(1, 1) (1 / 2) |>.paint (.flat .ink true) |>.named "d"]
          pinned := some { ids, view := ((0, 0), (20, 10)) } }
      let far := ((10, 0), (30, 10))
      -- the disk is at the bottom left of the fixed view, and outside of the far one
      grey (pic far ["d"]) 5 90 < 200 && grey (pic far ["b"]) 5 90 > 700),
    ("pinned: the ink of a fixed text is compared with the fixed view",
      let pic (v : Rat × Rat) : Picture Rat :=
        { width := 300, view := some ((0, 0), (1, 1)), scaleLengths := true
          elems := [node "n" "note" |>.pos (.pt v)]
          pinned := some { ids := ["n"], view := ((0, 0), (10, 10)) } }
      ((pic (5, 5)).drawing {}).inkProblems.isEmpty &&
        !((pic (12, 5)).drawing {}).inkProblems.isEmpty),
    ("fit: a box around a path is around its outline, also of a circle that is turned",
      let pic (t : Turn) : Picture Rat :=
        { elems := [circle at(0, 0) at(2, 0) |>.rotate t |>.named "c", fit "f" ["c"] 0] }
      [(0 : Turn), 1 / 8, 1 / 5].all fun t =>
        let d := (pic t).drawing {}
        d.errors.isEmpty && match (d.items.find? (·.id == "f")).bind (·.outline.bounds) with
          | some b => ((b.x1 - b.x0) / d.layout.unit - 4).abs < 2e-3 &&
              ((b.y1 - b.y0) / d.layout.unit - 4).abs < 2e-3
          | none => false),
    ("arc: an arc of more than a full turn ends where its turn takes its start",
      [(5 / 4 : Turn), -5 / 4, 9 / 4, 1001 / 4].all fun t =>
        let d := ({ elems := [draw (.segs [.move at(1, 0), .arcBy at(0, 0) t, .line at(0, 3)])
          |>.named "p"] } : Picture Rat).drawing {}
        match d.items.find? (·.id == "p") with
        | some it =>
          let ends := it.outline.cmds.toList.filterMap fun
            | .cubic _ _ q => some q
            | _ => none
          match ends.getLast? with
          | some q => q.x.abs < 1e-6 * d.layout.unit &&
              (q.y - (if t < 0 then -1 else 1) * d.layout.unit).abs < 1e-6 * d.layout.unit
          | none => false
        | none => false),
    ("along: a place on a path of several subpaths is by the length of all of them in order, \
        on straight and on curved ones",
      let at_ (p : Elem Rat) (t : Rat) : Option (Float × Float) :=
        let d := ({ elems := [p |>.named "p", dot (.along "p" t) |>.named "d"] }
          : Picture Rat).drawing {}
        ((d.items.find? (·.id == "d")).bind (·.center)).map fun c =>
          (c.x / d.layout.unit, c.y / d.layout.unit)
      let near (a : Option (Float × Float)) (x y : Float) : Bool :=
        a.any fun (u, v) => (u - x).abs < 1e-6 && (v - y).abs < 1e-6
      let straight := draw (.segs [.move at(0, 0), .line at(2, 0), .move at(0, 2), .line at(2, 2)])
      let curved := draw (.segs [.move at(0, 0), .quad at(1, 1) at(2, 0), .move at(0, 2),
        .quad at(1, 3) at(2, 2)])
      near (at_ straight (1 / 4)) 1 0 && near (at_ straight (3 / 4)) 1 2 &&
        near (at_ curved (1 / 4)) 1 0.5 && near (at_ curved (3 / 4)) 1 2.5 &&
        near (at_ curved 1) 2 2),
    ("range: the frame of a picture is drawn, and its baseline is the base of its node",
      let frame : Option StyleDelta := some { stroke := some (.rgba ⟨1, 2, 3, 255⟩) }
      let elems : List (Elem Rat) := [node "A" "ab" |>.pos at(1, 1)]
      let pic : Picture Rat := { unit := some 10, baseline := "A", frame, elems }
      let d := pic.drawWith stub
      -- the base of the node is its center lowered by its axis, (7 - 2) / 2
      d.errors.isEmpty && has d.svg "stroke=\"#010203\"" &&
        (d.baseline.map (close · (d.toCanvas.apply ⟨10, 7.5⟩).y)).getD false),
    ("range: a sloped label is set along its path",
      let pic := fun (sloped : Bool) => ({ unit := some 10, elems :=
        [segment at(0, 0) at(4, 3) |>.label "ab" .left (1 / 2) sloped] } : Picture Rat)
      (pic true).problems.isEmpty &&
        ((pic true).drawWith stub).svg != ((pic false).drawWith stub).svg),
    ("range: a pattern of a small picture, and a small picture as a mark on a path",
      let pics : List (String × PicDef) :=
        [("tick", { body := [segment at(0, 0) at(2, 2)], period := (5, 5) })]
      let elems : List (Elem Rat) :=
        [rect at(0, 0) at(2, 2) |>.pattern (.tile "tick") |>.noStroke,
          segment at(0, 4) at(2, 4) |>.decorate { kind := .markings [(1 / 2, .pic "tick")] }]
      let pic : Picture Rat := { unit := some 10, pics, elems }
      let d := pic.drawWith stub { background := false }
      -- six by six tiles: at the five multiples of the period in the box of 20 points and one
      -- before it, each way; the clip path of the region; the line and its mark
      d.errors.isEmpty && count d.svg "<path" == 36 + 1 + 1 + 1),
    ("range: a node shape that the picture defines has its outline and its anchor",
      let outline : List (Seg BoxPt) :=
        [.move ⟨-1, -1, 0, 0⟩, .line ⟨1, -1, 0, 0⟩, .line ⟨0, 1, 0, 0⟩, .close]
      let shapes : List (String × ShapeDef) :=
        [("tri", { outline, anchors := [("apex", ⟨0, 1, 0, 0⟩)] })]
      let elems : List (Elem Rat) :=
        [node "T" "x" |>.shape (.named "tri"),
          segment (anchor "T" (.named "apex")) at(0, 3) |>.named "s"]
      let pic : Picture Rat := { unit := some 10, shapes, elems }
      let d := pic.drawWith stub
      d.errors.isEmpty &&
        ((d.items.find? (·.id == "T")).map fun it => vertices it.outline) ==
          some [⟨-6, -7.5⟩, ⟨6, -7.5⟩, ⟨0, 7.5⟩] &&
        ((d.items.find? (·.id == "s")).map fun it => vertices it.outline) ==
          some [⟨0, 7.5⟩, ⟨0, 30⟩]),
    ("range: a picture over the floating-point numbers and over the numbers with a square root",
      let f : Picture Float := { unit := some 10, elems := [segment at(0, 0) at(1.5, 2)] }
      let q : Picture (QSqrt 2) := { unit := some 10, elems := [segment at(0, 0) at(⟨0, 1⟩, 2)] }
      ((f.drawWith stub).items[0]?.map fun it => vertices it.outline) == some [⟨0, 0⟩, ⟨15, 20⟩] &&
        (((q.drawWith stub).items[0]?.map fun it => vertices it.outline).map fun vs =>
          vs.zip [(⟨0, 0⟩ : Point), ⟨14.142135623730951, 20⟩] |>.all fun (a, b) => near a b 1e-12)
          == some true),
    ("range: a scope that fades as one, and a raster image as cells",
      let im : Pixels := ⟨2, 1, ⟨#[255, 0, 0, 255, 0, 0, 255, 255]⟩⟩
      let pic : Picture Rat := { unit := some 10, elems :=
        [scope [segment at(0, 0) at(1, 0), segment at(0, 1) at(1, 1)] |>.groupOpacity (1 / 2),
          raster at(0, 2) at(2, 3) im] }
      let svg := (pic.drawWith stub { background := false }).svg
      has svg "opacity=\"0.5\"" && has svg "fill=\"#ff0000\"" && has svg "fill=\"#0000ff\""),
    ("range: a path of a quarter circle, an arc toward a point, a conic and an ellipse is drawn \
      through its exact ends",
      let pic : Picture Rat := { unit := some 10, elems :=
        [draw (Path.start at(5, 0) |>.arcBy at(0, 0) (1 / 4) |>.arcTo at(0, 0) at(-1, 0)
          |>.conicTo at(-5, -5) at(0, -5) (1 / 2) |>.bendTo at(5, 0) (1 / 4)) |>.named "p",
          ellipse at(0, 0) at(2, 0) at(0, 1) |>.named "e"] }
      let d := pic.drawWith stub
      match d.items.find? (·.id == "p") |>.map fun it => ends it.outline with
      | some es =>
        pic.inexact.isEmpty && [(⟨50, 0⟩ : Point), ⟨0, 50⟩, ⟨-50, 0⟩, ⟨0, -50⟩].all fun p =>
          es.any (near · p 1e-9)
      | none => false) ]

/-- The points of the outlines that the shape of a drawing has, on the canvas: what the writers
write. -/
partial def writtenPoints (m : Affine) : Canvas.Shape → List Point
  | .path p .. => (ends p).map m.apply
  | .text .. => []
  | .group children t .. => children.toList.flatMap (writtenPoints (m.comp t))
  | .tagged _ c => writtenPoints m c

/-- The agreement of what is written with the resolved picture: each exact end of a straight
segment of a path whose style does not cut or replace its line (no tip, decoration, `shorten`,
`trim` or rounding) is a point of an outline of the shape of the drawing, at the place of its
resolved position on the canvas. -/
def agreesWritten (pic : Picture Rat) (m : Measure) (d : Drawing) : Bool :=
  let pts := writtenPoints Affine.id d.shape
  (pic.resolve m).marks.all fun mk =>
    let plain := mk.style.tips.isNone && mk.style.decoration.isNone && mk.style.shorten.isNone &&
      mk.style.trim.isNone && mk.style.rounded.isNone && mk.style.stroked != some false
    match mk.shape with
    | .path (.segs ss _) =>
      !plain || ss.all fun s => match s with
        | .move (.exact p) | .line (.exact p) =>
          pts.any (near (d.toCanvas.apply (d.layout.place p)) · 1e-9)
        | _ => true
    | _ => true

/-- The text of the streams of a PDF file, decoded. -/
def pdfStreams (b : ByteArray) : String := Id.run do
  let text := fun (x : ByteArray) => x.foldl (fun s c => s.push (Char.ofNat c.toNat)) ""
  let parts := (text b).splitOn "stream\n"
  let mut out := ""
  let mut at_ := 0
  for part in parts do
    -- a part after `stream` starts with the data of a stream, up to `endstream`
    if at_ > 0 then
      let data := b.extract at_ b.size
      match Png.zlibDecompress data 16000000 (allowTrailing := true) with
      | .ok x => out := out ++ text x ++ "\n"
      | .error _ => pure ()
    at_ := at_ + part.length + 7
  return out

/-- `n` scopes, each around the one before, each changed by `f`. -/
def nested (n : Nat) (f : Elem Rat → Elem Rat) (e : Elem Rat) : Elem Rat :=
  (List.range n).foldl (fun acc _ => f (scope [acc])) e

/-- The checks for the changes that no check caught in the review of the drawing. -/
def reviewChecks : Array (String × Bool) :=
  let outlineOf := fun (d : Drawing) (id : String) =>
    ((d.items.find? (·.id == id)).map fun it => it.outline).getD {}
  let unit10 := fun (es : List (Elem Rat)) => (({ unit := some 10, elems := es } : Picture Rat))
  let ringPath : Path (Coord Rat) := (Path.polygon [at(0, 0), at(4, 0), at(4, 4), at(0, 4)]
    |>.moveTo at(1, 1) |>.lineTo at(3, 1) |>.lineTo at(3, 3) |>.lineTo at(1, 3) |>.close).evenOdd
  let square : Elem Rat := rect at(0, 0) at(4, 4) |>.paint (.flat .ink true)
  #[ ("agreement: what is written has the places of the resolved positions, for every picture",
      (samples ++ extras ++ [("turned", turned), ("twoNodes", twoNodes), ("ring", ring)]).all
        fun (_, p) => agreesWritten p stub (p.drawWith stub)),
    ("agreement: a written point that is moved is found",
      let d := turned.drawWith stub
      !agreesWritten turned stub { d with toCanvas := { d.toCanvas with e := d.toCanvas.e + 1 } }),
    ("errors: an element with a problem is not drawn, also when its coordinate has a point",
      let pic := unit10 [node "A" "a", node "B" "b" |>.rightOf "A" 5,
        arrow "A" "B" |>.shift (0, 1) |>.named "e"]
      let d := pic.drawWith stub
      (outlineOf d "e").cmds.isEmpty && !d.errors.isEmpty && !pic.problems.isEmpty),
    ("paths: a close goes back to the start of its subpath, and a move starts a subpath",
      let d := (unit10 [draw (Path.start at(0, 1) |>.lineTo at(1, 1) |>.moveTo at(2, 2)
        |>.lineTo at(3, 4) |>.close |>.hvTo at(5, 3)) |>.named "p"]).drawWith stub
      (vertices (outlineOf d "p")).any (same · ⟨50, 20⟩)),
    ("paths: a circle in a mirror image goes clockwise",
      let d := (unit10 [scope [circle at(0, 0) at(1, 0) |>.named "c"]
        |>.reflect (0, 0) (0, 1)]).drawWith stub
      match ends (outlineOf d "c") with
      | a :: b :: _ => near a ⟨-10, 0⟩ 1e-9 && near b ⟨0, 10⟩ 1e-9
      | _ => false),
    ("nodes: a node placed by an anchor at a border cut has its center moved by the anchor",
      let d := (unit10 [node "A" "a" |>.shape .rect,
        node "L" "l" |>.pos (.border "A" at(5, 0)) .west]).drawWith stub
      -- the cut is at the half width 6 and the room 0.4; the node is 6 wide to its center
      ((d.items.find? (·.id == "L")).bind (·.center)).map (near · ⟨12.4, 0⟩ 1e-9) == some true),
    ("nodes: the outline of a named node, taken as a path, is its border",
      let d := (unit10 [node "A" "a" |>.shape .rect, draw (.ofName "A") |>.named "o"]).drawWith stub
      ((outlineOf d "o").bounds.map fun b => close b.x0 (-6) && close b.y1 7.5) == some true),
    ("clip: the rule of the clip path of a scope is written, in the SVG and in the PDF file",
      let d := (unit10 [square |>.clip ringPath]).drawWith stub
      let plain := (unit10 [square |>.clip (Path.polygon [at(0, 0), at(4, 0), at(4, 4)])]).drawWith
        stub
      has d.svg "clip-rule=\"evenodd\"" && !has plain.svg "clip-rule" &&
        has (pdfStreams d.pdf) "W* n" && !has (pdfStreams plain.pdf) "W* n" &&
        has (pdfStreams plain.pdf) "W n"),
    ("clip: two scopes with a clip, one after the other, are two groups",
      let clipTo := fun (x : Rat) => Path.polygon [at(x, 0), at(x + 1, 0), at(x + 1, 1), at(x, 1)]
      let d := (unit10 [square |>.clip (clipTo 0), square |>.clip (clipTo 2)]).drawWith stub
        { background := false }
      let im := d.image 2
      ((d.svg.splitOn "clip-path=\"url").length == 3) &&
        alphaAt d im 2 ⟨5, 5⟩ == 255 && alphaAt d im 2 ⟨25, 5⟩ == 255
          && alphaAt d im 2 ⟨15, 5⟩ == 0),
    ("view: the drawing is clipped to the view, and the view starts at its corner",
      let pic : Picture Rat :=
        { unit := some 10, view := some ((1, 0), (3, 2)), elems := [square] }
      let d := pic.drawWith stub { background := false }
      has d.svg "<clipPath" && near (d.toCanvas.apply ⟨10, 20⟩) ⟨0, 0⟩ 1e-9 &&
        close (d.width / pxPerPt) 20 && close (d.height / pxPerPt) 20),
    ("frames: the last origin step of a scope places it, and the steps after it move the place",
      let two := (unit10 [scope [segment at(0, 0) at(1, 0) |>.named "s"] |>.placedAt at(5, 5)
        |>.placedAt at(2, 3) |>.rotate (deg 30)]).drawWith stub
      let around := (unit10 [scope [scope [segment at(0, 0) at(1, 0) |>.named "s"]
        |>.placedAt at(2, 3) |>.rotate (deg 30)] |>.shift (1, 0)]).drawWith stub
      let turned : Point := ⟨20 * (3 : Float).sqrt / 2 - 15, 10 + 15 * (3 : Float).sqrt⟩
      (vertices (outlineOf two "s")).head?.map (near · turned 1e-9) == some true &&
        (vertices (outlineOf around "s")).head?.map
          (near · ⟨turned.x + 10, turned.y⟩ 1e-9) == some true),
    ("frames: the origin step that places a scope is the last one, also after a turn that the \
      field does not hold",
      ((splitOrigin (K := Rat) [.origin at(1, 1), .rotate (deg 30) (0, 0), .origin at(2, 3),
        .shift (1, 0)]).map fun (b, c, a) => (b.length, c, a.length)) == some (2, at(2, 3), 1)) ]

/-- The checks of the fixes of the review: large numbers, depth, errors, the opaque tint, tips,
bent edges, the side of a label, and bounds. -/
def fixChecks : Array (String × Bool) :=
  let unit10 := fun (es : List (Elem Rat)) => (({ unit := some 10, elems := es } : Picture Rat))
  let outlineOf := fun (d : Drawing) (id : String) =>
    ((d.items.find? (·.id == id)).map fun it => it.outline).getD {}
  let big : Rat := (10 : Rat) ^ 400
  let straight : Curve.Sub := ⟨#[⟨#[⟨0, 0⟩, ⟨40, 0⟩]⟩], false⟩
  let isError := fun {α : Type} (x : Except String α) => match x with
    | .error _ => true
    | .ok _ => false
  #[ ("numbers: a rational with a large numerator and denominator is its quotient",
      close (toFloat ((big + 1) / (big + 3))) 1 1e-15 && toFloat (1 / big) == 0 &&
        toFloat big == 1 / 0 && toFloat (-big) == -1 / 0 &&
        -- a quotient of 64 bits and more: within one unit in the last place
        close (toFloat ((2 : Rat) ^ 70 / 3) / 393530540239137101141.333) 1 4e-16 &&
        close (toFloat (((3 : Rat) ^ 80 + 1) / (3 : Rat) ^ 79)) 3 1e-15 &&
        toFloat (-7 / 2) == -3.5 && toFloat (1 / 3) == 1 / 3),
    ("numbers: a picture with such a coordinate is drawn at its place",
      let d := (unit10 [segment at(0, 0) at((big + 1) / (big + 3), 0) |>.named "s"]).drawWith stub
      d.errors.isEmpty &&
        (vertices (outlineOf d "s")).getLast?.map (near · ⟨10, 0⟩ 1e-9) == some true),
    ("numbers: a place that is not a finite number is an error, and no file is written",
      let pic := unit10 [segment at(0, 0) at(big, 0), segment at(0, 0) at(1, 1)]
      let d := pic.drawWith stub
      !d.errors.isEmpty && isError pic.toSvg && isError pic.toPdf && isError pic.toPng &&
        -- the mark with the place is named, and it is not drawn; the other mark is drawn
        d.errors.any (has · "#0: a place on the page") && (d.svg.splitOn "stroke=").length == 2 &&
        isError ({ elems := [segment at(0, 0) at(big, 1)] } : Picture Rat).toSvg),
    ("depth: sixty scopes around a turned scope are drawn at their place",
      let inner : Elem Rat := scope [segment at(0, 0) at(1, 0)] |>.rotate (deg 30)
      let d := (unit10 [nested 60 (·.shift (1 / 10, 0)) inner]).drawWith stub
      d.errors.isEmpty &&
        ((d.items[0]?.map fun it => vertices it.outline).bind (·.head?)).map (near · ⟨60, 0⟩ 1e-9)
          == some true),
    ("depth: a location deeper than the depth of the evaluation has no point, which is an error",
      let g : OnPage Rat := { L := ⟨10⟩, depth := 3 }
      let steps : List (Xform.Step Rat) := List.replicate 5 (.shift (1, 0))
      g.point (.deferred .turn at(0, 0) ⟨steps⟩) == none &&
        ({ g with depth := 8 } : OnPage Rat).point (.deferred .turn at(0, 0) ⟨steps⟩)
          == some ⟨50, 0⟩),
    ("depth: groups nested deeper than the writers read are an error, not a cut drawing",
      let clipTo := Path.polygon [at(0, 0), at(4, 0), at(4, 4), at(0, 4)]
      let pic := unit10 [nested 70 (·.clip clipTo) (segment at(0, 0) at(1, 1))]
      !(pic.drawWith stub).errors.isEmpty && isError pic.toSvg &&
        ((unit10 [nested 20 (·.clip clipTo) (segment at(0, 0) at(1, 1))]).drawWith
          stub).errors.isEmpty),
    ("errors: a picture with a problem gives no file, and a picture without one gives its files",
      let bad : Picture Rat := { elems := [segment "nobody" at(1, 1)] }
      isError bad.toSvg && isError bad.toPdf && isError bad.toPng &&
        !isError triangle.toSvg && !isError triangle.toPdf &&
        (match bad.toSvg with
          | .error e => has e "nobody"
          | .ok _ => false)),
    ("fill: a fill that is not solid is the opaque mixture of its ink and the page",
      let svg := (lens.drawing {}).svg
      !has svg "fill-opacity" &&
        has svg (Svg.rgbHex (Theme.light.rgba (.mix .page (.accent 0) (1 / 5)))) &&
        Theme.light.rgba (.mix .page (.accent 0) (1 / 5)) != Theme.light.rgba (.accent 0)),
    ("tips: a hollow tip ends at the end of the path with its line, and the line of the path \
      stops at its back",
      [TipKind.stealth, .kite, .triangle, .diamond, .circle, .square].all fun k =>
        match tipBox { kind := k, hollow := true } with
        | (some b, cut) =>
          -- the middle of the line of the outline is half a line width before the end
          close b.x1 39.6 1e-9 &&
            (k != .stealth || close cut
              ((Tips.shape { kind := .stealth } 0.8).length * 0.675 + 0.4))
            && (k == .stealth || close cut (40 - b.x0))
        | _ => false),
    ("tips: the two lines of a double line stop where the barbs of an implication cross them",
      let (_, cut) := Tips.place [{ kind := .implies }] 0.8 straight 2
      let (_, single) := Tips.place [{ kind := .implies }] 0.8 straight 0
      cut > 1 && cut < 3 && close single 0.4),
    ("edges: a bent edge leaves its node in the direction of its curve",
      let d := (unit10 [node "A" "a" |>.shape .rect, node "B" "b" |>.shape .rect |>.rightOf "A" 10,
        arrow "A" "B" |>.bend |>.named "e"]).drawWith stub
      -- the first end is the cut of the box of the first node toward the control point of the
      -- bend between the two ends, above the line of the centers
      match ends (outlineOf d "e") with
      | [a, b] =>
        let c := a.mid b + ((0.4 : Float) * Curve.perp (b - a))
        let box : NodeGeom := { hw := 6, hh := 7.5, grow := 0.4, shape := .rect }
        near a (box.border [] c) 0.01 && a.y > 1 && close a.x 6.4
      | _ => false),
    ("labels: the side of a label does not depend on the order of the modifiers",
      let deco : Decoration := { kind := .brace, amplitude := 5, mirror := true }
      let a := (unit10 [segment at(0, 5) at(10, 5) |>.decorate deco |>.label "ab"]).drawWith stub
      let b := (unit10 [segment at(0, 5) at(10, 5) |>.label "ab" |>.decorate deco]).drawWith stub
      let c := (unit10 [brace at(0, 5) at(10, 5) |>.label "ab" |>.mirror]).drawWith stub
      a.svg == b.svg && a.svg == c.svg &&
        ((outlineOf a "#0.#l0").bounds.map fun bx => decide (bx.y1 < 50 - 5 - 2.9)) == some true),
    ("labels: a label of a path without a decoration goes to the right when the path is mirrored",
      let d := (unit10 [segment at(0, 0) at(10, 0) |>.label "ab" |>.mirror]).drawWith stub
      ((outlineOf d "#0.#l0").bounds.map fun bx => decide (bx.y1 < -2.9)) == some true),
    ("bounds: a negative width, gap or pattern width is zero, and a very short dash is solid",
      let d := (unit10 [segment at(0, 0) at(1, 0) |>.width (-2) |>.double (-3),
        rect at(0, 1) at(1, 2) |>.paint (.pattern (.lines 0 5 (-1))),
        segment at(0, 3) at(1, 3) |>.dash (.pattern [1 / 100, 1 / 100])]).drawWith stub
      !has d.svg "=\"-" && !has d.svg "stroke-dasharray"),
    ("bounds: an image over the limit of pixels is an error, and the size of an image is whole",
      let d := triangle.drawing {}
      isError (d.toPng 100000) && (imageSize d 2).1 == 960),
    ("bounds: a page larger than the limit is an error",
      let huge : Rat := (10 : Rat) ^ 300
      isError ({ elems := [segment at(0, 0) at(huge, 1), segment at(0, 0) at(1, 1)] }
        : Picture Rat).toSvg &&
        isError ({ unit := some 10, elems := [segment at(0, 0) at(1, 1000000)] }
          : Picture Rat).toPdf),
    ("bounds: a decoration has a bounded number of periods",
      let long : Curve.Sub := ⟨#[⟨#[⟨0, 0⟩, ⟨10000000, 0⟩]⟩], false⟩
      (Decorate.decorate { kind := .zigzag, segment := 1 / 2 } long 0.8).line.cmds.size
        ≤ 3 * 20000 + 2),
    ("bounds: a Boolean operation over the limit of sides is refused, and is an error",
      (Region.combine? .union (disc 0 0 1e9) (sq 0 0 1)).isNone &&
        (Region.combine? .union (disc 0 0 5) (sq 0 0 1)).isSome &&
        !(({ unit := some 100000000, elems := [fill ((Path.disk at(0, 0) 10) ∪
            (Path.rect at(0, 0) at(20, 20)))] } : Picture Rat).drawWith stub).errors.isEmpty),
    ("bounds: a scope whose clip path is refused is not drawn, and a fitted box has the height \
      of its nodes",
      let clip : Path (Coord Rat) := (Path.disk at(0, 0) 10) ∪ (Path.rect at(0, 0) at(20, 20))
      let d := (({ unit := some 100000000, elems := [segment at(0, 0) at(1, 1) |>.clip clip] }
        : Picture Rat)).drawWith stub
      let fitted := (unit10 [node "A" "abcd" |>.shape .rect, fit "f" ["A"]]).drawWith stub
      !d.errors.isEmpty && !has d.svg "stroke=" &&
        -- the node is 30 wide and 15 high; the box has 4 points of room
        ((outlineOf fitted "f").bounds.map fun b =>
          close b.y0 (-11.5) && close b.y1 11.5 && close b.x0 (-19)) == some true),
    ("box: the page holds the sharp corners of a line, and a shadow has no dashes",
      let d := (unit10 [polyline [at(0, 0), at(10, 3), at(0, 6)]]).drawWith stub
      let sharp := (unit10 [polyline [at(0, 0), at(10, 1), at(0, 2)]]).drawWith stub
      let shadowed := (unit10 [segment at(0, 0) at(1, 0) |>.dashed |>.shadow]).drawWith stub
      -- the corner at (100, 30) has a tip of 1.39 points beyond it, where a line without a
      -- corner has half its width; a sharper corner than the miter limit allows is cut
      close (d.width / pxPerPt) (100 + 0.4 + 1.392 + 4) 0.01 &&
        close (sharp.width / pxPerPt) (100 + 0.8 + 4) 1e-6 &&
        (shadowed.svg.splitOn "stroke-dasharray").length == 2) ]

/-! ### The exact plan over ℚ(√2) against the drawing over ℚ -/

/-- The world point `(x, y)` with rational coordinates, in any field. -/
def wpt {K : Type} [Scalar K] (x y : Rat) : Coord K := .pt (Scalar.ofRat x, Scalar.ofRat y)

/-- The exact world points that the plan of `pic` gives for the mark `id`: its center for a node,
the ends of the segments of its path for a path. `none` when one of them is not exact. -/
def exactPoints {K : Type} [Scalar K] [Approx K] (pic : Picture K) (id : String) :
    Option (List Point) :=
  let plan := pic.plan
  let pt (l : LocOf (SPos K) K) : Option Point := match l with
    | .exact p => if p.page.isZero then some ⟨approx p.world.1, approx p.world.2⟩ else none
    | _ => none
  match plan.center? id, plan.pathOf? id with
  | some l, _ => (pt l).map ([·])
  | none, some (.segs ss _) =>
    (ss.filterMap fun s => match s with
      | .move l | .line l => some l
      | _ => none).mapM pt
  | _, _ => none

/-- The points of the page that the drawing has for the mark `id`, divided by the unit: world
points when the picture has no offset on the page. -/
def drawnPoints (d : Drawing) (id : String) : List Point :=
  match d.items.find? (·.id == id) with
  | some it =>
    ((it.center.map ([·])).getD (vertices it.outline)).map fun p =>
      ⟨p.x / d.layout.unit, p.y / d.layout.unit⟩
  | none => []

/-- True if the drawing over ℚ of `pic` puts each mark of `ids` where the exact plan over ℚ(√2)
puts it, to `1e-9` of a world unit. Over ℚ the turns by eighths are left to the renderer, which
evaluates them in floating point; over ℚ(√2) the plan has them exactly. -/
def planAgrees (pic : (K : Type) → [Scalar K] → Picture K) (ids : List String) : Bool :=
  let d := (pic Rat).drawWith stub
  d.errors.isEmpty && ids.all fun id =>
    match exactPoints (pic (QSqrt 2)) id with
    | some ps => !ps.isEmpty && ps.all fun p => (drawnPoints d id).any (near · p 1e-9)
    | none => false

/-- A dot named `d` turned by an eighth of a turn about `(1, 0)` and placed at the node `n`, in
one scope: the form in which the scene core places an object on its path. -/
def placedTurn (K : Type) [Scalar K] : Picture K where
  elems :=
    [ node "n" "" |>.pos (wpt 3 0),
      (dot (wpt 0 0) |>.named "d") |>.xform ⟨[.rotate (1 / 8) (Scalar.ofRat 1, Scalar.ofRat 0),
        .origin (.anchor "n")]⟩ ]

/-- A dot placed at the node `n`, inside a wrapper of its own that turns it by an eighth of a
turn about `(1, 0)`. -/
def placedInTurn (K : Type) [Scalar K] : Picture K where
  elems :=
    [ node "n" "" |>.pos (wpt 3 0),
      .scope { xform := ⟨[.rotate (1 / 8) (Scalar.ofRat 1, Scalar.ofRat 0)]⟩, wrapper := true }
        [(dot (wpt 0 0) |>.named "d") |>.placedAt (.anchor "n")] ]

/-- Two rectangles turned by an eighth of a turn: one with two points as corners, one with named
corners. -/
def turnedRects (K : Type) [Scalar K] : Picture K where
  elems :=
    [ rect (wpt (-1) (-1)) (wpt 1 1) |>.rotate (1 / 8) |>.named "r",
      polygon [wpt (-1) (-1), wpt 1 (-1), wpt 1 1, wpt (-1) 1] |>.rotate (1 / 8) |>.named "p",
      coord "a" (wpt 2 0), coord "b" (wpt 4 1), rect "a" "b" |>.named "q" ]

/-- The checks of the exact plan against the drawing. -/
def exactPlanChecks : Array (String × Bool) :=
  #[ ("rectangle: a rectangle with two points as corners turns with its scope, as a polygon \
        through its corners does",
      planAgrees turnedRects ["r", "p", "q"] &&
        exactPoints (turnedRects (QSqrt 2)) "r" == exactPoints (turnedRects (QSqrt 2)) "p" &&
        ((turnedRects Rat).plan.pathOf? "q").map (·.coords.map LocOf.pos?) ==
          some [some { world := (2, 0) }, some { world := (4, 0) }, some { world := (4, 1) },
            some { world := (2, 1) }]),
    ("origin: a turn and an origin step by name in one scope are drawn where the exact plan has \
        them",
      -- the dot is at `(3, 0) + (1, 0) - (cos 45°, sin 45°)`: the turn about `(1, 0)`, then the
      -- origin moved to the node
      planAgrees placedTurn ["n", "d"] &&
        ((exactPoints (placedTurn (QSqrt 2)) "d").map fun ps =>
          ps.map (near · ⟨4 - Float.sqrt 2 / 2, -(Float.sqrt 2 / 2)⟩ 1e-12)) == some [true]),
    ("origin: a scope placed at a name inside a wrapper that turns it is misused, over every \
        field, and the drawing has an error",
      (placedInTurn Rat).problems == [.misused "#1.#0" movedOrigin] &&
        (placedInTurn (QSqrt 2)).problems == [.misused "#1.#0" movedOrigin] &&
        !((placedInTurn Rat).drawWith stub).errors.isEmpty),
    ("origin: a scope placed at a name that the picture does not have is a problem of the picture",
      let pic : Picture Rat :=
        { elems := [scope [dot at(0, 0)] |>.placedAt "nowhere" |>.named "s"] }
      pic.problems == [.unknownName "s" "nowhere"]),
    ("origin: every origin step of a scope is checked, not only the last one",
      let pic : Picture Rat :=
        { elems := [node "n" "" |>.pos at(3, 0),
            scope [dot at(0, 0)] |>.xform ⟨[.origin (.anchor "nowhere"), .origin (.anchor "n")]⟩
              |>.named "s"] }
      pic.problems == [.unknownName "s" "nowhere"]),
    ("corner: a rectangle with a named corner, and a lone corner of names, under a map that is not \
        diagonal (a shear, a turn, a quarter turn, a swap of the axes) are misused; under a \
        translation, a scaling along the axes or a reflection in an axis they are drawn",
      let named (f : Elem Rat → Elem Rat) : Picture Rat :=
        { elems := [coord "a" at(0, 0), coord "b" at(2, 1), f (rect "a" "b" |>.named "r")] }
      let lone (f : Elem Rat → Elem Rat) : Picture Rat :=
        { elems := [coord "a" at(0, 0), coord "b" at(2, 1),
            f (dot (.corner (.anchor "a") (.anchor "b")) |>.named "m")] }
      (named (·.matrix 1 0 1 1)).problems == [.misused "r" slantedCorner] &&
        (named (·.rotate (1 / 8))).problems.contains (.misused "r" slantedCorner) &&
        (named (·.rotate (1 / 4))).problems == [.misused "r" slantedCorner] &&
        (named (·.matrix 0 1 1 0)).problems == [.misused "r" slantedCorner] &&
        (lone (·.rotate (1 / 4))).problems == [.misused "m" slantedCorner] &&
        (lone (·.matrix 0 1 1 0)).problems == [.misused "m" slantedCorner] &&
        (named id).problems.isEmpty && (named (·.shift (1, 1))).problems.isEmpty &&
        (named (·.scaleXY 2 3)).problems.isEmpty && (named (·.scaleXY (-1) 1)).problems.isEmpty &&
        (lone (·.scaleXY 2 (-3))).problems.isEmpty) ]

/-- The checks, by name. -/
def checks : Array (String × Bool) :=
  agreementChecks ++ ruleChecks ++ curveChecks ++ styleChecks ++ nodeChecks ++ rangeChecks ++
    reviewChecks ++ fixChecks ++ exactPlanChecks

/-- The modules that draw a picture. -/
def modules : List String :=
  ["Curve", "Intersect", "Region", "Theme", "Place", "Tips", "Decorate", "Pattern", "Render",
    "Floating"]

/-- The checks of the sources: no module that draws a picture calls a function of the
mathematics library of the platform (sine, cosine, tangent, their inverses, exponential,
logarithm, power), so the bytes of a drawing are the same on every machine. -/
def sourceChecks : IO (Array (String × Bool)) := do
  let banned := ["sin", "cos", "tan", "atan", "atan2", "asin", "acos", "exp", "exp2", "log",
    "log2", "log10", "pow", "sinh", "cosh", "tanh", "cbrt"]
  -- a call is `.name` or `Float.name` with no letter after the name; `^` is the power
  let calls := fun (code : String) (name : String) =>
    ((code.splitOn ("." ++ name)).drop 1).any fun rest =>
      !((rest.toList.head?.map fun c => c.isAlphanum || c == '_' || c == '?').getD false)
  let mut r := #[]
  for m in modules do
    let path : System.FilePath := "PILean" / "Picture" / s!"{m}.lean"
    let text ← if ← path.pathExists then IO.FS.readFile path else pure ".sin"
    -- the text outside the comments of the module
    let code := "\n".intercalate ((text.splitOn "\n").filter fun l =>
      !(l.trimAsciiStart.toString.startsWith "--") && !(l.trimAsciiStart.toString.startsWith "/--"))
    r := r.push (s!"no call of the mathematics library in PILean.Picture.{m}",
      banned.all (fun b => !calls code b) && !has code " ^ ")
  return r

/-- The golden files of the sample pictures and of the pictures of the range: the SVG, PDF and
PNG files of each in the light and in the dark theme, in `examples/`. `update` writes them. -/
def goldenChecks (update : Bool) (pictures : List (String × Picture Rat) := samples ++ extras) :
    IO (Array (String × Bool)) := do
  let mut r := #[]
  for (name, pic) in pictures do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      let d := pic.drawing { theme }
      let stem := s!"picture-{name}{suffix}"
      let files : List (String × ByteArray) :=
        [(s!"{stem}.svg", d.svg.toUTF8), (s!"{stem}.pdf", d.pdf),
          (s!"{stem}.png", (d.toPng 2).toOption.getD .empty)]
      for (file, bytes) in files do
        let path : System.FilePath := "examples" / file
        if update then
          IO.FS.writeBinFile path bytes
          IO.println s!"wrote {path}"
        else
          let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
          r := r.push (s!"picture golden {path}: same", !bytes.isEmpty && old.data == bytes.data)
  return r

/-- A picture to look at magnified: hollow tips and the tip of an implication on a double line,
between two thin lines at the ends of the paths; and a bent edge between two nodes. -/
def zoomTips : Picture Rat where
  width := 150
  elems :=
    let hollow := fun (k : TipKind) (y : Rat) => (segment at(0, y) at(2, y)
      |>.tips { head := [{ kind := k, hollow := true }], tail := [{ kind := k, hollow := true }] }
      : Elem Rat)
    let both : Tips := { head := [{ kind := .implies }], tail := [{ kind := .implies }] }
    let thin := fun (x : Rat) => (segment at(x, -3) at(x, 5) |>.faint |>.width (1 / 5) : Elem Rat)
    [ hollow .stealth 0, hollow .kite 1, hollow .triangle 2, hollow .circle 3,
      segment at(0, 4) at(2, 4) |>.double 2 |>.tips both, thin 0, thin 2,
      node "A" "a" |>.shape .rect |>.pos at(0, -2), node "B" "b" |>.shape .circle |>.pos at(2, -2),
      arrow "A" "B" |>.bend (2 / 5), arrow "B" "A" |>.bend (2 / 5) ]

/-- Writes the files of the sample pictures and of the pictures of the range of the drawing to
`dir`, with the time of each drawing, to look at them. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, pic) in samples ++ extras do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      let t0 ← IO.monoMsNow
      let d := pic.drawing { theme }
      IO.FS.writeFile (dir / s!"{name}{suffix}.svg") d.svg
      let t1 ← IO.monoMsNow
      IO.FS.writeBinFile (dir / s!"{name}{suffix}.pdf") d.pdf
      let t2 ← IO.monoMsNow
      IO.FS.writeBinFile (dir / s!"{name}{suffix}.png") ((d.toPng 2).toOption.getD .empty)
      let t3 ← IO.monoMsNow
      IO.println s!"{name}{suffix}: {d.width} x {d.height}, errors {d.errors}; drawing and SVG \
        {t1 - t0} ms, PDF {t2 - t1} ms, PNG {t3 - t2} ms"
  let z := zoomTips.drawing {}
  IO.FS.writeFile (dir / "zoom-tips.svg") z.svg
  IO.FS.writeBinFile (dir / "zoom-tips.png") ((z.toPng 8).toOption.getD .empty)

end PILeanTest.PictureRender
