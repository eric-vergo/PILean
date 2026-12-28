/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Render
import PILean.Scene.Semantics

/-!
# A scene drawn at a time, with its objects and its colors

`Picture.drawing` gives the shapes of a picture in one flat list with the colors of one theme. The
web writer (`PILean.Scene.Web`) needs more of a picture of a scene: which object each shape is of,
the scopes with an opacity or a clip, the color of each shape in the light and in the dark theme,
and, for a line that is drawn in part, the whole line and the part. This module draws a scene at a
time and keeps them.

**The drawing is the drawing of the picture core.** The marks of `Scene.at t` are placed and drawn
by `Picture.Impl.drawMarks`, once with each theme (the two differ in their colors alone), and the
scopes in a change by `Picture.Impl.changedShapes`. What is added is where each shape stands.

**Coordinates.** Points are in the pixels of the page of the file, with the origin at the center of
the view of the scene at its start and `y` down (`Stage.toFile`). They do not depend on the camera,
whose view is `Drawn.view`: the writer moves the whole drawing for it.

**Insets and pinned objects.** What an inset shows is drawn a second time, at the unit that the
inset has at the time, in coordinates of its own that do not move with its camera (`Pane`). What is
fixed to the page is drawn once, apart from what moves with the camera (`Drawn.roots`).

**Trails.** A trail grows, so its outline at a time is a part of the outline that it has at the end.
`TrailPlan` is that outline with the part that is drawn at each time, and a drawing has the whole
line with its part, as it has a line that a clip draws. A trail that is styled or changed in a way
that this does not cover is drawn as any other element.

**Texts that change.** The glyphs of a text that is not the same all the time (`numberCuts`) are
items of their own, so that a digit that comes again is one shape of the file.

**Keys.** Each item of a drawing has a key among its neighbors that says what it is and not where it
is: the id of its mark, the kind and the number of the shape in the mark, the commands of its
outline, the style of its line that does not vary, the number of the stops of its gradient. So an
item with one key at two times has the same outline but for the coordinates of its points.

## Main definitions

* `Hue`: a color in the light and in the dark theme.
* `Leaf`, `Knot`, `Item`: a shape with one paint, a group, a tree of them.
* `Drawn`: a scene drawn at a time.
* `Pane`, `PanePlan`: an inset at a time, and what of it does not change.
* `TrailPlan`, `Grown`: a trail as one line of which a part is drawn.
* `Stage`, `Stage.of`, `Stage.draw`: a scene made ready, and its drawing.
* `lastingRefusal?`: what the drawing shows at no time of the scene.
-/

namespace PILean.Scene

open Picture Picture.Impl Canvas

/-! ### The items of a drawing -/

/-- A color: what it is in the light theme and in the dark theme. -/
structure Hue where
  /-- The color in the light theme. -/
  light : Rgba
  /-- The color in the dark theme. -/
  dark : Rgba
  deriving BEq, Inhabited, Repr

/-- The color without its opacity, and the opacity, when it is one opacity in both themes. -/
def Hue.split (c : Hue) : Hue × Float :=
  if c.light.a == c.dark.a then
    (⟨{ c.light with a := 255 }, { c.dark with a := 255 }⟩, c.light.a.toNat.toFloat / 255)
  else (c, 1)

/-- What a shape is painted with. -/
inductive Coat where
  /-- One color. -/
  | flat (c : Hue)
  /-- A gradient, by its stops. Its geometry is in the points of the leaf (`Leaf.anchors`): the
  two ends of a linear gradient; the center and a point of the last circle of a radial one. -/
  | gradient (radial : Bool) (stops : Array (Float × Hue))
  deriving BEq, Inhabited, Repr

/-- The line of a shape, but for its color. -/
structure Pen where
  /-- The width in pixels. -/
  width : Float := 1
  /-- The cap (`butt`, `round`, `square`). -/
  cap : String := "butt"
  /-- The join (`miter`, `round`, `bevel`). -/
  join : String := "miter"
  /-- The miter limit. -/
  miter : Float := 4
  /-- The dash pattern in pixels. -/
  dash : Array Float := #[]
  /-- Where in the pattern the line starts. -/
  offset : Float := 0
  deriving BEq, Inhabited, Repr

/-- A shape with one paint: an outline that is filled, or a line. -/
structure Leaf where
  /-- The outline, in the pixels of the file. -/
  outline : Outline
  /-- The two points of the geometry of its gradient, when it has one. -/
  anchors : Array Point := #[]
  /-- The rule of the fill. -/
  rule : Raster.FillRule := .nonZero
  /-- What it is painted with; the colors are opaque when both themes have one opacity. -/
  coat : Coat
  /-- The opacity. -/
  alpha : Float := 1
  /-- The line; `none` for a fill. -/
  pen : Option Pen := none
  /-- For a line that is drawn in part: the start and the end of the part, as fractions of the
  length of the outline, which is the whole line. -/
  part : Option (Float × Float) := none
  /-- True if an error of a thousandth of a pixel in the ends of the part can be seen: the line of a
  trail, whose part must not go past a corner at which it ends. -/
  fine : Bool := false
  /-- True if the shape is a part of a trail that fades and is sampled: an outline that changes with
  the point (`WebOptions.trailBytes`). -/
  traced : Bool := false
  /-- The angle in turns by which the moves of the scene have turned the objects of the shape. -/
  turned : Float := 0
  deriving Inhabited

/-- A group of a drawing. -/
structure Knot where
  /-- The id of the object that the group is, or `""`. -/
  object : String := ""
  /-- The opacity of the group as a whole. -/
  opacity : Float := 1
  /-- The clip: an outline, in the pixels of the file, and its rule. -/
  clip : Option (Outline × Raster.FillRule) := none
  deriving Inhabited

/-- A tree of the shapes of a drawing. Each item has its key (see the module docstring). -/
inductive Item where
  /-- A shape. -/
  | leaf (key : String) (l : Leaf)
  /-- A group. -/
  | knot (key : String) (k : Knot) (children : Array Item)
  deriving Inhabited

/-- The key of the item. -/
def Item.key : Item → String
  | .leaf k _ | .knot k .. => k

/-- An inset at a time. Its content is drawn in coordinates of its own: the point `q` of the content
is at `zoom * (q + shift)` from the center of the box of the inset, in the pixels of the page. -/
structure Pane where
  /-- The opacity of the inset as a whole. -/
  opacity : Float := 1
  /-- The translation of the content. -/
  shift : Point := ⟨0, 0⟩
  /-- The scaling of the content: 1 when the marks keep their lengths, since then the content is
  drawn as large as it is. -/
  zoom : Float := 1
  deriving Inhabited

/-- A scene drawn at a time. -/
structure Drawn where
  /-- The items that move with the camera, in the order of drawing. -/
  items : Array Item := #[]
  /-- The insets, in the order of the scene; `none` for one that is not on the page. -/
  panes : Array (Option Pane) := #[]
  /-- The items that do not move with the camera, by the names of their lists: what is fixed to the
  page (`pinRoot`), and of each inset its content, its border and the border of its region
  (`paneRoot`). -/
  roots : Std.HashMap String (Array Item) := {}
  /-- The items by their paths: the keys of the groups around an item and its own key, each with a
  line feed before it. -/
  index : Std.HashMap String Item := {}
  /-- The view of the camera: the center, in the pixels of the file, and the zoom, 1 at the start
  of the scene. -/
  view : Point × Float := (⟨0, 0⟩, 1)
  /-- A number that two drawings with the same keys share. -/
  shape : UInt64 := 0
  /-- The errors of the marks. -/
  errors : List String := []
  deriving Inhabited

/-! ### Keys -/

/-- The commands of an outline without their points, as a number. -/
def outlineHash (o : Outline) : UInt64 :=
  o.cmds.foldl (init := 7) fun h c => mixHash h <| match c with
    | .move _ => 1 | .line _ => 2 | .quad .. => 3 | .cubic .. => 4 | .close => 5

/-- The key of a coat: its kind and the number of its stops. The colors and the places of the stops
are not a part of the key: they vary. -/
def Coat.key : Coat → String
  | .flat _ => ""
  | .gradient radial stops => s!"g{if radial then 1 else 0}{stops.size}"

/-- The colors of a coat: one, or one for each stop. -/
def Coat.hues : Coat → Array Hue
  | .flat c => #[c]
  | .gradient _ stops => stops.map (·.2)

/-- The places of the stops of a coat. -/
def Coat.offsets : Coat → Array Float
  | .flat _ => #[]
  | .gradient _ stops => stops.map (·.1)

/-- The key of the parts of a line that do not vary. -/
def Pen.key (p : Pen) : String := s!"{p.cap}{p.join}{p.miter}/{p.dash.size}"

/-- The items with the keys that come again made different: the second one has `'2` after it. -/
def distinctKeys (items : Array Item) : Array Item := Id.run do
  let mut seen : Std.HashMap String Nat := {}
  let mut out := #[]
  for i in items do
    let n := (seen[i.key]?).getD 0 + 1
    seen := seen.insert i.key n
    if n == 1 then out := out.push i
    else
      let k := s!"{i.key}'{n}"
      out := out.push (match i with
        | .leaf _ l => .leaf k l
        | .knot _ g cs => .knot k g cs)
  return out

/-- A number that two lists of items with the same keys share. -/
partial def shapeHash (items : Array Item) : UInt64 :=
  items.foldl (init := 3) fun h i => match i with
    | .leaf k _ => mixHash h (hash k)
    | .knot k _ cs => mixHash h (mixHash (hash k) (shapeHash cs))

/-- The items that are not clear: a shape with an opacity above 0, a group with such an opacity and
such a shape. -/
partial def visibleItems (items : Array Item) : Array Item :=
  items.filterMap fun i => match i with
    | .leaf _ l => if l.alpha ≤ 0 then none else some i
    | .knot k g cs => if g.opacity ≤ 0 then none else
      let inner := visibleItems cs
      if inner.isEmpty then none else some (.knot k g inner)

/-- True if the numbers are as many and within `tol`. -/
def nearAll (tol : Float) (a b : Array Float) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) => (x - y).abs ≤ tol

/-- True if the points are as many and within `tol`. -/
def nearPoints (tol : Float) (a b : Array Point) : Bool :=
  a.size == b.size && (a.zip b).all fun (p, q) => (p - q).norm ≤ tol

/-- The channels of a color in both themes. -/
def Hue.channels (c : Hue) : Array Float :=
  (#[c.light.r, c.light.g, c.light.b, c.light.a, c.dark.r, c.dark.g, c.dark.b, c.dark.a]).map
    (·.toNat.toFloat)

/-- The points of an outline, one after the other. -/
def pointsOf (o : Outline) : Array Point := o.cmds.flatMap fun c => c.points.toArray

/-- True if two shapes with one key look alike: each point within a twentieth of a pixel, each
channel of a color within one level. -/
def Leaf.looksLike (a b : Leaf) : Bool :=
  nearPoints 0.05 (pointsOf a.outline ++ a.anchors) (pointsOf b.outline ++ b.anchors) &&
    nearAll 1 (a.coat.hues.flatMap Hue.channels) (b.coat.hues.flatMap Hue.channels) &&
    nearAll 0.001 a.coat.offsets b.coat.offsets && (a.alpha - b.alpha).abs ≤ 0.01 &&
    (match a.pen, b.pen with
      | some p, some q => (p.width - q.width).abs ≤ 0.02 && nearAll 0.02 p.dash q.dash &&
          (p.offset - q.offset).abs ≤ 0.02
      | none, none => true
      | _, _ => false) &&
    match a.part, b.part with
      | some (s, t), some (s', t') => (s - s').abs ≤ 0.0001 && (t - t').abs ≤ 0.0001
      | none, none => true
      | _, _ => false

/-- True if two lists of items look alike: the same keys in the same order, and each shape, opacity
and clip alike. -/
partial def itemsLookAlike (as bs : Array Item) : Bool :=
  as.size == bs.size && (as.zip bs).all fun (a, b) => a.key == b.key && match a, b with
    | .leaf _ l, .leaf _ l' => l.looksLike l'
    | .knot _ g cs, .knot _ g' cs' =>
      let points := fun (g : Knot) => (g.clip.map fun (o, _) => pointsOf o).getD #[]
      (g.opacity - g'.opacity).abs ≤ 0.01 && nearPoints 0.05 (points g) (points g') &&
        itemsLookAlike cs cs'
    | _, _ => false

/-- True if two drawings look alike: what is not clear in them, and the view of the camera. -/
def Drawn.looksLike (a b : Drawn) : Bool :=
  (a.view.1 - b.view.1).norm ≤ 0.05 && (a.view.2 - b.view.2).abs ≤ 0.0001 &&
    itemsLookAlike (visibleItems a.items) (visibleItems b.items) &&
    a.panes.size == b.panes.size && ((a.panes.zip b.panes).all fun (p, q) => match p, q with
      | some p, some q => (p.opacity - q.opacity).abs ≤ 0.01 && (p.zoom - q.zoom).abs ≤ 0.0001 &&
          (p.shift - q.shift).norm ≤ 0.05
      | none, none => true
      | _, _ => false) &&
    a.roots.size == b.roots.size && a.roots.toList.all fun (n, is) => match b.roots[n]? with
      | some js => itemsLookAlike (visibleItems is) (visibleItems js)
      | none => false

/-- The name of the list of what is fixed to the page. -/
def pinRoot : String := "pins"

/-- The name of the list `part` (`view`, `border`, `region`) of the inset number `i`. -/
def paneRoot (i : Nat) (part : String) : String := s!"{i} {part}"

/-- The items in the list `path`, or under the path `path`. -/
def Drawn.under (d : Drawn) (path : String) : Array Item :=
  if path.isEmpty then d.items
  else match d.roots[path]?, d.index[path]? with
    | some is, _ => is
    | none, some (.knot _ _ cs) => cs
    | none, _ => #[]

/-- The items by their paths, under the path `path`. -/
partial def indexItems (path : String) (items : Array Item)
    (acc : Std.HashMap String Item) : Std.HashMap String Item :=
  items.foldl (init := acc) fun acc i =>
    let p := path ++ "\n" ++ i.key
    let acc := acc.insert p i
    match i with
    | .leaf .. => acc
    | .knot _ _ cs => indexItems p cs acc

/-! ### Shapes as items -/

/-- What the shapes of a mark are read with. -/
structure Reading where
  /-- True if a line that is drawn in part is given as the whole line and the part. -/
  parts : Bool := true
  /-- The angle in turns of the objects of the mark. -/
  turned : Float := 0

/-- The contours that the part `p` of a line goes along: each with the fractions of its length at
which its part starts and ends, and its number. An outline with one contour is kept as it is. -/
def contoursOf (p : LinePart) : Array (Outline × Float × Float × Nat) := Id.run do
  let subs := Picture.Curve.subs p.whole
  if subs.size ≤ 1 then return #[(p.whole, p.lo, p.hi, 0)]
  let total := subs.foldl (fun acc s => acc + s.length) 0
  let mut out := #[]
  let mut start := 0
  for (s, j) in subs.zipIdx do
    let len := s.length
    let at_ := fun (x : Float) => if len > 0 then max 0 (min 1 ((x * total - start) / len)) else 0
    let (lo, hi) := (at_ p.lo, at_ p.hi)
    -- a contour that the line has not reached is not drawn: a dash of no length can have caps
    if lo < hi then out := out.push (Picture.Curve.ofSubs #[s], lo, hi, j)
    start := start + len
  return out

/-- The items of the shapes `ls`, drawn with the light theme, and `ds`, the same shapes drawn with
the dark theme, under the map `m` to the file; `pre` starts their keys. The number of a shape is
its place among the shapes of its kind. -/
partial def itemsOf (r : Reading) (m : Affine) (pre : String) (ls ds : Array Shape) :
    Array Item := Id.run do
  let mut out : Array Item := #[]
  let mut fills := 0
  let mut lines := 0
  let mut groups := 0
  for i in [0:ls.size] do
    let l := ls[i]?.getD default
    let d := ds[i]?.getD l
    match l, d with
    | .path o fill line op rule, .path _ fill' line' .. =>
      if let some f := fill then
        let q := o.transform m
        let (coat, alpha, anchors) := match f, fill'.getD f with
          | .solid c, .solid c' =>
            let (h, a) := Hue.split ⟨c, c'⟩
            (Coat.flat h, a, #[])
          | .solid c, _ => (.flat ⟨c, c⟩, 1, #[])
          | .paint p, f' =>
            let dark := match f' with
              | .paint p' => p'
              | _ => p
            match p, dark with
            | .solid c, .solid c' =>
              let (h, a) := Hue.split ⟨c, c'⟩
              (.flat h, a, #[])
            | .linear a b s, .linear _ _ s' =>
              (.gradient false (stopsOf s s'), 1, #[m.apply a, m.apply b])
            | .radial c rad s, .radial _ _ s' =>
              let c' := m.apply c
              (.gradient true (stopsOf s s'), 1, #[c', ⟨c'.x + rad * m.maxScale, c'.y⟩])
            | _, _ => (.flat ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, 0, #[])
        out := out.push (.leaf s!"{pre}f{fills}:{outlineHash q}{coat.key}{if rule == .evenOdd
            then "e" else ""}"
          { outline := q, anchors, rule, coat, alpha := alpha * op, turned := r.turned })
        fills := fills + 1
      if let some s := line then
        let s' := line'.getD s
        let k := m.maxScale
        let (h, a) := Hue.split ⟨s.ink, s'.ink⟩
        let pen : Pen := { width := s.width * k, cap := s.cap, join := s.join,
                           miter := s.miterLimit.getD 4, dash := s.dash.map (· * k),
                           offset := s.dashOffset * k }
        let whole := match s.part with
          | some p => if r.parts && p.trimmed && s.dash.isEmpty && !(p.layer == 3 && p.hi ≥ 1)
              then some p else none
          | none => none
        -- the shapes that are being written keep their numbers when the ones before them are done
        let written := (s.part.filter (·.layer == 3)).map fun p => s!"w{p.sub}"
        let n := written.getD (toString lines)
        match whole with
        | none =>
          let q := o.transform m
          out := out.push (.leaf s!"{pre}s{n}:{outlineHash q}{pen.key}"
            { outline := q, coat := .flat h, alpha := a * op, pen := some pen,
              turned := r.turned })
        | some p =>
          for (sub, lo, hi, j) in contoursOf p do
            let q := sub.transform m
            let j := if j == 0 then "" else s!".{j}"
            out := out.push (.leaf s!"{pre}t{n}{j}:{outlineHash q}{pen.key}"
              { outline := q, coat := .flat h, alpha := a * op, pen := some pen,
                part := some (lo, hi), turned := r.turned })
        if written.isNone then lines := lines + 1
    | .group cs t op clip rule, .group cs' .. =>
      let m' := m.comp t
      let inner := itemsOf r m' s!"{pre}{groups}." cs cs'
      let clip := clip.map fun c => (c.transform m', rule)
      let sig := (clip.map fun (c, e) => s!"{outlineHash c}{e == .evenOdd}").getD ""
      out := out.push (.knot s!"{pre}g{groups}:{sig}" { opacity := op, clip } (distinctKeys inner))
      groups := groups + 1
    | .tagged _ c, .tagged _ c' => out := out ++ itemsOf r m pre #[c] #[c']
    | _, _ => pure ()
  return out
where
  /-- The stops of a gradient in both themes, sampled as the SVG writer samples them. -/
  stopsOf (s s' : Array Raster.Stop) : Array (Float × Hue) :=
    ((Raster.sampledStops s).zip (Raster.sampledStops s')).map fun ((o, c), (_, c')) =>
      (o, ⟨c, c'⟩)

/-! ### The groups around a mark -/

/-- The ids of the scopes around each leaf of the element (number `i` of the scope at `w`), from the
outside in, by the id of the leaf. -/
partial def chainsOf {K : Type} (w : Where) (i : Nat) (chain : List String)
    (acc : Std.HashMap String (List String)) : Elem K → Std.HashMap String (List String)
  | .leaf l => acc.insert (w.idOf l.name i) chain
  | .scope s body =>
    match w.depth with
    | 0 => acc
    | _ + 1 =>
      let chain := chain ++ [w.idOf s.name i]
      let w' := w.enter s.name i
      (body.zipIdx).foldl (fun acc (e, j) => chainsOf w' j chain acc e) acc

/-- The id of the element of a mark: that of the mark, without the segment of a label. -/
def elementId (id : String) : String := ((id.splitOn ".#l").head?).getD id

/-- The trees of the marks, each with its groups from the outside in and its items: marks that
follow each other in one group are in one tree of that group. -/
partial def knotTrees (ms : List (List (String × Knot) × Array Item)) : Array Item :=
  match ms with
  | [] => #[]
  | ([], items) :: rest => items ++ knotTrees rest
  | ((k, g) :: _, _) :: _ =>
    let same := fun (m : List (String × Knot) × Array Item) => (m.1.head?.map (·.1)) == some k
    let run := (ms.takeWhile same).map fun (gs, items) => (gs.tail, items)
    #[.knot k g (distinctKeys (knotTrees run))] ++ knotTrees (ms.dropWhile same)

/-! ### A scene made ready -/

/-- The options of the web output of a scene. -/
structure WebOptions where
  /-- The light theme. -/
  light : Theme := .light
  /-- The dark theme. It must differ from the light theme in its colors alone. -/
  dark : Theme := .dark
  /-- The text engine. -/
  engine : TextEngine := .tex
  /-- The start of every id of the file. Two files that are put in one page need two. -/
  idPrefix : String := "scene"
  /-- The greatest distance, in pixels of the page, that one track of the file may be from what it
  stands for between two of its key frames. A point takes part in at most three tracks at once
  (the shape, the turn and the shift of its object) and in the two of the camera. A greater one
  makes the file of a scene with sampled curves smaller, and the writer faster: the number of their
  key frames goes with the square root of its inverse. What is not sampled does not depend on
  it. -/
  tolerance : Float := 1 / 100
  /-- The most bytes that the outlines of trails that fade may take in the file. A trail that fades
  has `Trail.steps` parts, and where its point does not go along segments and arcs under a linear
  rate each part is an outline of its own that follows the point at every moment, in the scene and
  again in each inset. A scene that passes the limit has no file, and the message names the
  trail. -/
  trailBytes : Nat := 2000000

/-- What of an inset does not change with the time. -/
structure PanePlan where
  /-- The name. -/
  name : String
  /-- The box, in the pixels of the page, from its center and with `y` down. -/
  box : Box
  /-- The point of the world at the origin of the coordinates of the content. -/
  origin : Point
  deriving Inhabited

/-- The part of a line of a trail that is drawn at a time. -/
inductive Grown where
  /-- The part between two fractions of the length and, for a trail that is followed piece by piece,
  the number of the segment from the end of that part to the point, and its ends in the pixels of the
  file. -/
  | part (lo hi : Float) (live : Option (Nat × Point × Point))
  /-- For a line that is cut at its corners, the part of each of the outlines `Breaks.shapes`: a
  stretch between two corners in part, a joint as a whole or not at all. -/
  | cut (parts : Array (Float × Float))
  /-- An outline of its own, with as many commands at every time, in the pixels of the file. -/
  | drawn (o : Outline)
  deriving Inhabited

/-- A line with the length from its start to the end of each of its pieces, for many questions about
one line. -/
structure Measured where
  /-- The line. -/
  line : Curve.Sub
  /-- The lengths. -/
  ends : Array Float
  deriving Inhabited

/-- The line, measured. -/
def Measured.of (line : Curve.Sub) : Measured :=
  { line, ends := (line.pieces.foldl (init := (#[], 0)) fun ((out, acc) : Array Float × Float) b =>
      let l := acc + b.length
      (out.push l, l)).1 }

/-- The length of the line. -/
def Measured.length (m : Measured) : Float := m.ends.back?.getD 0

/-- The point and the direction at the length `l` from the start of the line (`Curve.Sub.pointAt`). -/
def Measured.pointAt (m : Measured) (l : Float) : Point × Point :=
  let i := (m.ends.findIdx? (l ≤ ·)).getD (m.ends.size - 1)
  let b := m.line.pieces[i]?.getD default
  let t := b.paramAt (l - if i == 0 then 0 else m.ends.getD (i - 1) 0)
  (b.at_ t, b.dir t)

/-- The length of the line `now`, whose first pieces can be those of the line. -/
def Measured.lengthOf (m : Measured) (now : Curve.Sub) : Float := Id.run do
  let mut n := 0
  for (a, b) in m.line.pieces.zip now.pieces do
    if a.pts != b.pts then break
    n := n + 1
  return (now.pieces.extract n now.pieces.size).foldl (fun acc b => acc + b.length)
    (if n == 0 then 0 else m.ends.getD (n - 1) 0)

/-- The corners of a line of a trail. A browser joins the end of a dash with the piece of the line
that comes after it when the dash reaches the corner between the two, so a part of the line that
ends at a corner is not drawn as a dash that ends there. On a line of straight pieces the dash stops
just before the corner. A browser measures curves less exactly than that, so a line with a curve is
cut into its stretches between the corners, and each corner that is inside of the part that is drawn
has its joint as one more line. -/
structure Breaks where
  /-- The lengths from the start of the line to its corners. -/
  corners : Array Float := #[]
  /-- For a line that is cut, the outlines of its stretches, then those of the joints at its
  corners; empty for another line. -/
  shapes : Array Outline := #[]
  deriving Inhabited

/-- The legs of a joint, in the pixels of the file: two short segments along the two pieces that
meet at the corner. They lie over the ends of the two stretches, so that no gap is seen. -/
def jointLeg : Float := 1 / 2

/-- The corners of the line: where two pieces meet at an angle of more than a hundredth of a
turn. -/
def Breaks.of (m : Measured) : Breaks := Id.run do
  let mut corners : Array Float := #[]
  let mut stretches : Array Outline := #[]
  let mut joints : Array Outline := #[]
  let mut now : Array Curve.Bez := #[]
  let mut from_ : Option Point := none
  for h : i in [0:m.line.pieces.size] do
    let b := m.line.pieces[i]
    let before := if i == 0 then 0 else m.ends.getD (i - 1) 0
    if m.ends.getD i 0 - before > 1e-9 then
      let (v, q) := (Curve.unit (b.dir 0), b.first)
      if let some u := from_ then
        if Curve.dot u v < 0.998 then
          corners := corners.push before
          stretches := stretches.push ⟨(⟨now, false⟩ : Curve.Sub).cmds⟩
          joints := joints.push (Outline.polyline
            #[q - jointLeg * u, q, q + jointLeg * v])
          now := #[]
      from_ := some (Curve.unit (b.dir 1))
      now := now.push b
  if corners.isEmpty || m.line.closed || m.line.pieces.all (·.pts.size == 2) then
    return { corners }
  return { corners, shapes := stretches.push ⟨(⟨now, false⟩ : Curve.Sub).cmds⟩ ++ joints }

/-- The part of a line of the length `len` between the lengths `lo` and `hi`. On a line that is not
cut, an end of the part that is at a corner is moved into the part by up to `ε`. -/
def Breaks.grown (b : Breaks) (len ε lo hi : Float) : Grown :=
  let at_ := fun (d x : Float) => b.corners.find? fun c => (c - x).abs ≤ d
  if b.shapes.isEmpty then
    let after := (at_ ε lo).map (· + ε)
    let before := (at_ ε hi).map (· - ε)
    -- a part with both ends at one corner is empty, on the side of the corner on which its end is
    let (lo, hi) := match after, before with
      | some a, some b => if a < b then (a, b) else if hi - b > ε + 1e-8 then (a, a) else (b, b)
      | _, _ => (after.getD lo, before.getD hi)
    .part (lo / len) (hi / len) none
  else
    -- an end at a corner is at it exactly
    let (lo, hi) := ((at_ 1e-8 lo).getD lo, (at_ 1e-8 hi).getD hi)
    let ends := (#[0] ++ b.corners).zip (b.corners.push len)
    .cut (ends.map (fun (x, y) =>
        let f := fun (l : Float) => (max x (min y l) - x) / max 1e-9 (y - x)
        (f lo, f hi)) ++
      b.corners.map fun c => if lo < c && c < hi then (0, 1) else (0, 0))

/-- A trail of a scene as lines that are the same at every time, of which a part is drawn. -/
structure TrailPlan (K : Type) where
  /-- The name of the trail. -/
  name : String
  /-- The element that stands for the trail at every time: a segment in the style of the trail for
  each of its lines, whose outline takes the place of the segment in the drawing (`grownItem`). A
  trail that fades has them once in each of its parts. -/
  elem : Elem K
  /-- The lines of the trail at the time, before it fades, in the pixels of the file. -/
  linesAt : Rat → Array Curve.Sub
  /-- The lines at the end of the scene. -/
  whole : Array Measured
  /-- The outlines of these lines. -/
  outlines : Array Outline := whole.map fun l => ⟨l.line.cmds⟩
  /-- The corners of these lines at which a part that is drawn must not go past its end. -/
  breaks : Array Breaks := whole.map fun _ => {}
  /-- How far before such a corner a part of a line of straight pieces ends, in the pixels of the
  file. -/
  margin : Float := 0
  /-- For a trail that fades, the times between which each part was traced, the oldest part first;
  `none` for a trail that does not fade. -/
  windows : Option (Rat → Array (Rat × Rat)) := none
  /-- True if the point leaves the straight lines between its sampled places by more than a small
  part of a pixel. Then the last piece of the trail is drawn by itself. -/
  live : Bool := false
  /-- For a trail that fades and is followed piece by piece, the most pieces of one part. -/
  most : Nat := 0
  /-- The times at which the trail can change its course. -/
  cuts : List Rat := []
  /-- The times at which the point starts a new segment of a trail that is followed piece by piece and
  does not fade. Nothing else changes its course there. -/
  turns : List Rat := []
  /-- For a trail that fades, how much later its parts do what the point does. -/
  delays : List Rat := []

/-- A scene made ready for its drawings. -/
structure Stage (K : Type) where
  /-- The scene. -/
  scene : Scene K
  /-- The scene, prepared. -/
  prep : Prepared K
  /-- The options. -/
  opts : WebOptions
  /-- The ids of the objects. -/
  objects : Std.HashMap String Unit
  /-- The width and the height of the page of the file, in pixels. -/
  size : Float × Float
  /-- The map from the page of the picture core (points, `y` up) to the pixels of the file. -/
  toFile : Affine
  /-- The small pictures of the scene, drawn with the light and with the dark theme. -/
  pics : List (String × Array Shape × (Float × Float)) ×
    List (String × Array Shape × (Float × Float))
  /-- The insets. -/
  panes : Array PanePlan := #[]
  /-- The trails that are drawn as parts of lines. -/
  trails : Array (TrailPlan K) := #[]
  /-- The times at which a text of a dependent element changes. -/
  numbers : Array Rat := #[]
  /-- The ids of the nodes whose texts change then. -/
  changing : Std.HashSet String := {}

/-- The texts that are set so far, and the drawings made so far. -/
structure Memory where
  /-- The text engine: it reads the texts that are set. -/
  engine : TextEngine
  /-- The keys of the texts that are set. -/
  texts : Std.HashSet String := {}
  /-- The drawings, by their times. -/
  drawn : Std.HashMap (Int × Nat) Drawn := {}
  /-- The matchings of outlines of the last drawing: the next one reads them. -/
  matchings : Morph.Table := {}
  /-- The matchings of the drawing that is being made. -/
  used : Morph.Table := {}
  /-- The number of the items of these drawings. -/
  held : Nat := 0
  /-- The drawings that stay when the others are dropped: those of the times at which the writer
  looks at every object. It is `none` until these times are known (`Memory.keep`); nothing is
  dropped before. -/
  kept : Option (Std.HashMap (Int × Nat) Drawn) := none
  /-- The lines of the trails so far, by the number of the trail and the time. -/
  grown : Std.HashMap (Nat × Int × Nat) (Array Curve.Sub) := {}
  /-- The glyphs of the texts that change, by the commands of their outlines: the points from the
  first one on, and a number. -/
  glyphs : Std.HashMap UInt64 (Array (Array Point × Nat)) := {}

/-- The most items of the drawings that are held at once (`Memory.held`). -/
def maxHeld : Nat := 400000

section Draw

variable {K : Type} [Scalar K] [Approx K]

/-- The picture of the scene at the time `t`. -/
def Stage.picture (st : Stage K) (t : Rat) : Picture K :=
  st.scene.pictureOf (st.prep.stateAt st.scene.frame (max 0 (min t st.prep.dur)))

/-- The memory before the first drawing. -/
def Stage.memory (st : Stage K) : Memory := { engine := st.opts.engine }

/-! ### Texts that change -/

/-- The texts of the nodes and the labels of the element. -/
partial def textsOf : Elem K → List String
  | .leaf (.node _ _ t _ _ ls _) => t :: ls.map (·.text)
  | .leaf (.path _ _ _ ls) => ls.map (·.text)
  | .leaf _ => []
  | .scope _ body => body.flatMap textsOf

/-- The times after `a` and up to `b` at which `f` has another value than a moment before, put after
`acc`: at each of them `f` has the new value, and `2 ^ (-n) * (b - a)` seconds before it the old
one. `x` and `y` are the values at `a` and at `b`; a value that comes and goes between two times at
which `f` is asked is not seen. At most `limit` times are looked for. -/
def changeTimes {α : Type} [BEq α] (f : Rat → α) (limit : Nat) :
    (n : Nat) → (a : Rat) → (x : α) → (b : Rat) → (y : α) → Array Rat → Array Rat
  | 0, _, _, b, _, acc => acc.push b
  | n + 1, a, x, b, y, acc =>
    if x == y || acc.size ≥ limit then acc
    else
      let mid := (a + b) / 2
      let z := f mid
      changeTimes f limit n mid z b y (changeTimes f limit n a x mid z acc)

/-- The most times at which the texts of a scene may change, for a file. -/
def maxNumbers : Nat := 5000

/-- The times at which a text of a dependent element of the scene is not the one of a moment before,
in increasing order. They are found from the texts alone, at first `1 / 64` seconds apart. -/
def numberCuts (s : Scene K) (p : Prepared K) : Array Rat := Id.run do
  if s.derived.isEmpty then return #[]
  let texts := fun (t : Rat) => let v := p.valueFn t; s.derived.flatMap fun d => textsOf (d v)
  let sets := s.cues.filterMap fun q => match q.clip with
    | .set .. => if q.start < q.stop then some (q.start, q.stop) else none
    | _ => none
  let mut out : Array Rat := #[]
  for (u, v) in spansOf (boundariesOf p.dur (sets.flatMap fun (a, b) => [a, b])) do
    if !(sets.any fun (a, b) => a ≤ u && v ≤ b) then continue
    let n : Nat := ((v - u) * 64).ceil.toNat
    let mut a := u
    let mut x := texts u
    for i in [0:n] do
      let b := u + (v - u) * ((i + 1 : Nat) : Rat) / (n : Rat)
      let y := texts b
      out := changeTimes texts maxNumbers 28 a x b y out
      a := b
      x := y
  return out

/-- The ids of the nodes of the scene whose texts change at the times `cuts`. -/
def changingNodes (s : Scene K) (p : Prepared K) (cuts : Array Rat) :
    Std.HashSet String := Id.run do
  let texts := fun (t : Rat) =>
    ((s.basePicture (p.valueFn t) s.frame).marks default).filterMap fun m => match m.shape with
      | .node _ _ _ text _ => some (m.id, text)
      | _ => none
  let first : Std.HashMap String String := .ofList (texts 0)
  let mut out : Std.HashSet String := {}
  for t in cuts do
    for (id, text) in texts t do
      if first[id]? != some text then out := out.insert id
  return out

/-- The outline as the outlines of its glyphs: contours that follow each other and whose boxes meet
are one glyph. -/
def glyphsOf (o : Outline) : Array Outline := Id.run do
  let mut out : Array (Outline × Box) := #[]
  let mut cur : Array OutlineCmd := #[]
  let mut contours : Array Outline := #[]
  for c in o.cmds do
    match c with
    | .move _ =>
      if !cur.isEmpty then contours := contours.push ⟨cur⟩
      cur := #[c]
    | _ => cur := cur.push c
  if !cur.isEmpty then contours := contours.push ⟨cur⟩
  for c in contours do
    let b := (c.controlBounds).getD ⟨0, 0, 0, 0⟩
    match out.back? with
    | some (q, a) =>
      if a.x0 ≤ b.x1 && b.x0 ≤ a.x1 && a.y0 ≤ b.y1 && b.y0 ≤ a.y1 then
        out := out.pop.push (⟨q.cmds ++ c.cmds⟩, a.union b)
      else out := out.push (c, b)
    | none => out := out.push (c, b)
  return out.map (·.1)

/-- The items of a text that changes, with one group for each place of a glyph: its shape is one of
the glyphs that the place has over time, and a glyph that comes again has the key that it had. -/
def glyphItems (items : Array Item) : StateM Memory (Array Item) := do
  let mut out : Array Item := #[]
  for i in items do
    match i with
    | .leaf k l =>
      if l.pen.isSome then out := out.push i; continue
      let mut n := 0
      for o in glyphsOf l.outline do
        let h := outlineHash o
        let ps := pointsOf o
        let own := ps.map (· - ps.getD 0 ⟨0, 0⟩)
        let known := ((← get).glyphs[h]?).getD #[]
        let number ← match known.find? fun (qs, _) => nearPoints 0.01 own qs with
          | some (_, m) => pure m
          | none =>
            modify fun m => { m with glyphs := m.glyphs.insert h (known.push (own, known.size)) }
            pure known.size
        let key := (k.splitOn ":").headD k
        out := out.push (.knot s!"{key}.{n}" {}
          #[.leaf s!"{key}.{n}:{h}~{number}" { l with outline := o }])
        n := n + 1
    | _ => out := out.push i
  return out

/-! ### Trails -/

/-- The lines of the marks of the scope `name` in the picture, in their order, under the map `m`;
`none` when a mark has something else than plain lines (a dash, a tip, a fill, a second line). -/
def plainLines (pic : Picture K) (cx : Cx) (unit : Float) (m : Affine) (name : String) :
    Option (Array Curve.Sub) := do
  let (placed, pass) := drawMarks pic cx unit
  let mut out : Array Curve.Sub := #[]
  for (mark, i) in placed.marks.zipIdx do
    if !mark.id.startsWith (name ++ ".") then continue
    for sh in pass.out[i]?.getD #[] do
      match sh with
      | .path o none (some line) _ _ =>
        if !line.dash.isEmpty then failure
        let ss := Curve.subs (o.transform m)
        -- a path of several lines is drawn as one, which shows where it is not opaque
        guard (!ss.isEmpty && (ss.size == 1 || line.ink.a == 255))
        out := out ++ ss
      | _ => failure
  return out

/-- How far, in the units of the points, the way of a point leaves the straight line between two of
its places: `q` is a place between `a` and `b`. -/
def offChord (a b q : Point) : Float :=
  let d := b - a
  let n := d.x * d.x + d.y * d.y
  let f := if n > 0 then max 0 (min 1 (((q.x - a.x) * d.x + (q.y - a.y) * d.y) / n)) else 0
  (q - (a + (f * d))).norm

/-- The element with each arc cut into arcs of a sixteenth of a turn and a rest. The pieces of a drawn
arc are up to a quarter of a turn long and leave the circle by up to `0.00027` of the radius; those
of a short arc are on it. An arc on its way has the first pieces of the whole arc. -/
partial def fineArcs : Elem K → Elem K
  | .leaf (.path n (.segs ss) st ls) => .leaf (.path n (.segs (ss.flatMap fun s => match s with
      | .arcBy o sweep =>
        let n := (sweep.abs * 16).floor.toNat
        let piece : Rat := if sweep < 0 then -1 / 16 else 1 / 16
        let rest := sweep - (n : Rat) * piece
        List.replicate n (.arcBy o piece) ++ if rest == 0 then [] else [.arcBy o rest]
      | s => [s])) st ls)
  | .leaf l => .leaf l
  | .scope s body => .scope s (body.map fineArcs)

/-- The lines `ls`, then the lines `more`, the first of which goes on from the last one of `ls` when it
starts where that one ends. -/
def goOn (ls more : Array Curve.Sub) : Array Curve.Sub :=
  match ls.back?, more[0]? with
  | some a, some b =>
    if (a.last - b.first).norm ≤ 1e-9 then
      ls.pop.push { a with pieces := a.pieces ++ b.pieces } ++ more.extract 1 more.size
    else ls ++ more
  | _, _ => ls ++ more

/-- The length along the line `whole` at which it is nearest to the point `p`, near the length `l`.
-/
def lengthAt (whole : Measured) (p : Point) (l : Float) : Float :=
  let len := whole.length
  let next := (List.range 4).foldl (init := l) fun l _ =>
    let (q, d) := whole.pointAt l
    let n := d.norm
    if n > 0 then max 0 (min len (l + ((p.x - q.x) * d.x + (p.y - q.y) * d.y) / n)) else l
  -- a small correction of `l`, else none
  if (next - l).abs ≤ 0.01 * l + 0.001 * len + 0.01 then next else l

/-- The part of the line `whole` that its part `now` is, as two lengths: `now` starts where `whole`
starts, or it ends where `whole` ends. -/
def partIn (whole : Measured) (now : Curve.Sub) : Float × Float :=
  let (len, l) := (whole.length, whole.lengthOf now)
  if (whole.line.first - now.first).norm ≤ (whole.line.last - now.last).norm then
    (0, if l < len then lengthAt whole now.last l else len)
  else (if l < len then lengthAt whole now.first (len - l) else 0, len)

/-- The trail `tr`, whose point the cues `cues` can move, as lines of which a part is drawn; `none`
when it is not of that kind: it has a dash, tips or a decoration, or a clip changes more of it than
its color, its opacity and its layer. The scene is drawn by `cx` with `unit` points to a world unit
and put in the file by `toFile`, and no view magnifies it more than `zoom` times. -/
def trailPlan? (s : Scene K) (p : Prepared K) (cx : Cx) (unit : Float) (toFile : Affine)
    (zoom : Float) (tr : Trail K) (cues : List (Cue K)) : Option (TrailPlan K) := do
  let w ← p.watches.find? (·.track.name == tr.of)
  let own := s.cues.filter fun q => q.names.contains tr.name
  guard <| own.all fun q => match q.clip with
    | .act _ a _ _ => [Channel.opacity, .paint, .presence, .layer].contains a.channel
    | _ => false
  -- the picture of the trail alone, with the paths of the stage that it can be a part of
  let read := p.watches.map (·.track.name)
  let paths := s.stage.zipIdx.map fun (e, i) =>
    if (targetsOf {} i e).any fun (n, _) => read.contains n then e else .scope {} []
  let base := s.basePicture (p.valueFn 0) s.frame
  -- a part of a trail that fades is short, so its arcs are on their circles
  let drawn := if tr.fade.isSome then fineArcs else id
  let linesFrom := fun (c t : Rat) =>
    let now := drawn (p.trailAt { tr with fade := none, start := c } cues t)
    plainLines { base with elems := paths ++ [now] } cx unit toFile tr.name
  let last := min (tr.stop.getD p.dur) p.dur
  let rate : Rat := ((max tr.samples 1 : Nat) : Rat)
  let knots := cues.flatMap fun q => q.start :: q.stop :: match q.clip with
    | .act _ _ d r | .set _ _ d r => r.knots.map fun k => q.start + k.time * max d 0
    | _ => []
  -- what the point has traced by some of its sampled places, each from the one before it: the lines
  -- at a time need only the places after the last of these
  let isSampled := fun
    | .sampled => true
    | (_ : Stretch K) => false
  let stops := (spansOf (boundariesOf last (tr.start :: knots))).flatMap
    fun (a, b) => if a < tr.start || !isSampled (p.stretch w tr.point cues a b) then [] else
      let i₀ := (a * rate).floor + 8
      (List.range ((((b * rate).ceil - i₀ : Int) : Rat) / 8).ceil.toNat).filterMap fun (i : Nat) =>
        let c : Rat := ((i₀ + 8 * i : Int) : Rat) / rate
        if a < c && c < b then some c else none
  let traced ← stops.foldlM (init := (#[] : Array (Rat × Array Curve.Sub))) fun acc c => do
    let ls ← match acc.back? with
      | none => linesFrom tr.start c
      | some (b, ls) => (linesFrom b c).map (goOn ls)
    return acc.push (c, ls)
  let linesAt? := fun (t : Rat) =>
    match traced.findRev? (·.1 < t) with
    | none => linesFrom tr.start t
    | some (c, ls) => (linesFrom c t).map (goOn ls)
  let whole := (← linesAt? p.dur).map Measured.of
  guard (!whole.isEmpty)
  let linesAt := fun (t : Rat) => (linesAt? t).getD #[]
  let first := max 0 (tr.start * rate).floor.toNat
  let grid := (List.range ((last * rate).ceil.toNat + 1 - first)).map fun i =>
    ((first + i : Nat) : Rat) / rate
  let events := tr.start :: last :: knots
  -- whether the point leaves the straight lines between its sampled places
  let sampled := (p.trace w tr.point cues tr.samples "p" tr.start last).2
  let onPage := fun (x : Spot K) =>
    toFile.apply ⟨unit * approx x.point.1, unit * approx x.point.2⟩
  let place := fun (t : Rat) => (p.spotAt w tr.point t).map onPage
  -- a clip can start with a jump, so the end of a line is the place that the clips before it leave
  let ending := fun (t : Rat) => ((p.before t).spotAt (w.before t) tr.point t).map onPage
  let live := sampled && (spansOf (boundariesOf last (grid ++ events))).any fun (a, b) =>
    tr.start ≤ a && match place a, ending b with
    | some x, some y => [1 / 4, 1 / 2, 3 / 4].any fun (f : Rat) =>
        match place (a + (b - a) * f) with
        | some q => offChord x y q * zoom > 1 / 50
        | none => true
    | _, _ => true
  -- round ends and joins hide the joint that a browser draws at the end of a part
  let look := tr.line
  let safe := look.cap == some .round && look.join == some .round
  let breaks := if live || safe then whole.map fun _ => {} else whole.map Breaks.of
  -- a stretch between two corners has flat ends there
  guard (look.cap.getD .butt == .butt || breaks.all (·.shapes.isEmpty))
  -- the times at which the point passes a corner of a line that is cut
  let corners : List Rat := if breaks.all (·.shapes.isEmpty) then [] else
    (spansOf (boundariesOf last events)).flatMap fun (u, v) => if u < tr.start then [] else
      let past := fun (ls : Array Curve.Sub) (n : Nat) (c : Float) =>
        ((match whole[n]?, ls[n]? with
        | some m, some s =>
          let (lo, hi) := partIn m s
          if lo == 0 then hi - c else c - lo
        | _, _ => -1) : Float)
      let (x, y) := (linesAt u, linesAt v)
      (breaks.toList.zipIdx).flatMap fun (b, n) => if b.shapes.isEmpty then [] else
        b.corners.toList.filterMap fun c =>
          if past x n c < -1e-6 && past y n c > 1e-6 then
            some ((List.range 40).foldl (fun ((a, b) : Rat × Rat) _ =>
              let t := (a + b) / 2
              if past (linesAt t) n c < 0 then (t, b) else (a, t)) (u, v)).2
          else none
  let events := events ++ corners
  let margin := 1 / (500 * max 1 (min 20 zoom))
  let marks : List (Elem K) := List.replicate whole.size <| .leaf <| .path "" <| .segs
    [.move (.pt (Scalar.ofRat 0, Scalar.ofRat 0)), .line (.pt (Scalar.ofRat 1, Scalar.ofRat 0))]
  match tr.fade with
  | none =>
    -- the last piece by itself meets the others in a round joint
    guard (!live || safe)
    return { name := tr.name, linesAt, whole, live, breaks, margin
             elem := .scope { name := tr.name, style := look } marks
             cuts := events, turns := if live then grid else [] }
  | some d =>
    let n := max tr.steps 1
    let old := fun (k : Nat) => d * (k : Rat) / (n : Rat)
    let parts : List (Elem K) := (List.range n).map fun j =>
      let i := n - 1 - j
      .scope { opacity := some (1 - ((i : Rat) + 1 / 2) / (n : Rat)) } marks
    let events := if live then events ++ grid else events
    let delays := (List.range (n + 1)).map old
    -- the pieces that the point has traced at each event: those of a part are at most as many as
    -- come between two events that are a part or a little more apart
    let ts := (boundariesOf p.dur events).toArray
    let count := if live then ts.map fun t =>
      (linesAt t).foldl (fun a s => a + s.pieces.size) 0 else #[]
    let most := (Array.range count.size).foldl (init := 0) fun m i =>
      let j := ((List.range ts.size).find? fun j => ts.getD i 0 + old 1 ≤ ts.getD j 0).getD
        (ts.size - 1)
      max m (count.getD j 0 - count.getD (i - 1) 0 + 2)
    return {
      name := tr.name, elem := .scope { name := tr.name, style := look } parts, linesAt, whole
      breaks, margin, live, most, cuts := delays.flatMap fun k => events.map (· + k), delays
      windows := some fun t => (Array.range n).map fun j =>
        let i := n - 1 - j
        (max tr.start (t - old (i + 1)), min (min (tr.stop.getD t) t) (t - old i)) }

/-- An outline with `most` pieces that is the pieces `ps`, then their last point; `curved` makes
every piece a cubic one. -/
def padded (most : Nat) (curved : Bool) (at_ : Point) (ps : Array Curve.Bez) : Outline := Id.run do
  let first := (ps[0]?.map (·.first)).getD at_
  let last := (ps.back?.map (·.last)).getD at_
  let mut out : Array OutlineCmd := #[.move first]
  for i in [0:most] do
    let b := ps.getD i ⟨#[last, last]⟩
    out := out.push <| match b.pts.toList with
      | [_, c₁, c₂, q] => .cubic c₁ c₂ q
      | pts =>
        let (a, q) := (b.first, b.last)
        if !curved then .line q
        else match pts with
          | [_, c, _] =>
            .cubic (a + ((2 / 3 : Float) * (c - a))) (q + ((2 / 3 : Float) * (c - q))) q
          | _ => .cubic (a + ((1 / 3 : Float) * (q - a))) (a + ((2 / 3 : Float) * (q - a))) q
  return ⟨out⟩

/-- The pieces that the line `b`, traced up to a time, has more than the line `a`, traced up to an
earlier one. The last piece of `a`, when it is straight, ends at the point and need not be on `b`.
-/
def tracedAfter (a : Option Curve.Sub) (b : Curve.Sub) : Array Curve.Bez :=
  match a with
  | none => b.pieces
  | some a =>
    match a.pieces.back? with
    | none => b.pieces
    | some p =>
      if p.pts.size == 2 then
        let i := a.pieces.size - 1
        if i + 1 < b.pieces.size || (p.last - b.last).norm > 0 then
          (b.pieces.extract i b.pieces.size).mapIdx fun j q =>
            if j == 0 then ⟨#[p.last, q.last]⟩ else q
        else #[]
      else (b.cut a.length b.length).pieces

/-- The lines of the trail number `k` at the time `t`, found once. -/
def Stage.linesAt (st : Stage K) (k : Nat) (t : Rat) : StateM Memory (Array Curve.Sub) := do
  let key := (k, t.num, t.den)
  match (← get).grown[key]? with
  | some ls => return ls
  | none =>
    let ls := (st.trails[k]?.map (·.linesAt t)).getD #[]
    modify fun m => { m with grown := m.grown.insert key ls }
    return ls

/-- What is drawn at the time `t` of each line of the trail number `k`: for a trail that fades, of
the lines of its first part, then of its second, and so on. -/
def Stage.grownAt (st : Stage K) (k : Nat) (t : Rat) : StateM Memory (Array Grown) := do
  let some plan := st.trails[k]? | return #[]
  let shown := fun (n : Nat) (lo hi : Float) =>
    (plan.breaks.getD n {}).grown (max 1e-9 (plan.whole.getD n default).length) plan.margin lo hi
  match plan.windows with
  | none =>
    let now ← st.linesAt k t
    return plan.whole.mapIdx fun n whole =>
      let len := max 1e-9 whole.length
      match now[n]? with
      | none => shown n 0 0
      | some s =>
        let (lo, hi) := partIn whole s
        match (if plan.live && n + 1 == now.size && lo == 0 then s.pieces.back? else none) with
        | some b =>
          if b.pts.size == 2 then .part 0 ((s.length - b.length) / len)
            (some (s.pieces.size, b.first, b.last))
          else .part 0 (hi / len) none
        | none => shown n lo hi
  | some windows =>
    let mut out : Array Grown := #[]
    for (a, b) in windows t do
      let (before, now) ← if a < b then pure (← st.linesAt k a, ← st.linesAt k b) else
        pure (#[], #[])
      for h : n in [0:plan.whole.size] do
        let whole := plan.whole[n]
        let len := whole.length
        out := out.push <| match now[n]? with
          | none => if plan.live then
              .drawn (padded plan.most (curved whole.line) whole.line.first #[]) else shown n 0 0
          | some s =>
            if plan.live then
              let ps := if n + 1 < before.size then #[] else tracedAfter before[n]? s
              .drawn (padded plan.most (curved whole.line) s.last ps)
            else
              let (lo, hi) := partIn whole s
              -- what was traced before the part is at the start or at the end of the line
              let (lo', hi') := match before[n]? with
                | some r => partIn whole r
                | none => if lo == 0 then (0, 0) else (len, len)
              if hi' - lo' ≥ hi - lo then shown n 0 0
              else if lo == 0 then shown n hi' hi
              else shown n lo lo'
    return out
where
  /-- True if a piece of the line is curved. -/
  curved (s : Curve.Sub) : Bool := s.pieces.any (·.pts.size != 2)

/-- The item of the line `whole` of a trail with the part `g` of it: the item given has the look of
the line, `breaks` has its corners, and `m` takes the pixels of the file to the coordinates of the
item. -/
def grownItem (whole : Outline) (breaks : Breaks) (live : Bool) (m : Affine) (g : Grown) :
    Item → Item
  | .leaf key l =>
    let l := { l with outline := whole.transform m, fine := !breaks.corners.isEmpty }
    match g with
    | .cut parts =>
      -- the stretches and the joints lie over each other, so their group has the opacity
      .knot (key ++ "+") { opacity := l.alpha } <| (parts.zip breaks.shapes).mapIdx fun i (p, o) =>
        .leaf s!"{key}c{i}" { l with
          outline := o.transform m, part := some p, alpha := if p.1 < p.2 then 1 else 0 }
    | .drawn o =>
      let ps := pointsOf o
      let still := ps.all fun p => (p - ps.getD 0 p).norm ≤ 1e-9
      .leaf key { l with
        outline := o.transform m, alpha := if still then 0 else l.alpha, traced := true }
    | .part lo hi tail =>
      let shown := fun (a : Float) => if lo < hi then a else 0
      if !live then .leaf key { l with part := some (lo, hi), alpha := shown l.alpha }
      else
        -- a segment and the one after it are two shapes, so that the end of one is not joined with the
        -- start of the other
        let (i, a, b) := tail.getD (0, ⟨0, 0⟩, ⟨0, 0⟩)
        .knot (key ++ "+") { opacity := l.alpha }
          #[.leaf key { l with part := some (lo, hi), alpha := shown 1 },
            .leaf s!"{key}live{i % 2}" { l with
              outline := Outline.polyline #[m.apply a, m.apply b]
              alpha := if tail.isSome then 1 else 0 }]
  | i => i

/-! ### The drawing -/

/-- The scene made ready. -/
def Stage.of (s : Scene K) (opts : WebOptions) : Stage K := Id.run do
  let pic := s.at 0
  let unit := Exact.toFloat opts.light.unit
  let ((x₀, y₀), (x₁, y₁)) := s.frame.box
  let f := Exact.toFloat
  let width := pxPerPt * f s.width
  let across := unit * f (x₁ - x₀)
  let k := if across > 0 then width / across else pxPerPt
  let cx := unit * f ((x₀ + x₁) / 2)
  let cy := unit * f ((y₀ + y₁) / 2)
  let pics := fun (th : Theme) =>
    (context pic (th.measure opts.engine) { theme := th, engine := opts.engine }).pics
  let prep := s.prepare
  let st : Stage K :=
    { scene := s, prep, opts
      objects := s.objects.foldl (fun m n => m.insert n ()) {}
      size := (width, k * unit * f (y₁ - y₀))
      toFile := { a := k, d := -k, e := -k * cx, f := k * cy }
      pics := (pics opts.light, pics opts.dark) }
  if s.insets.isEmpty && s.trails.isEmpty && s.derived.isEmpty then return st
  -- the cameras at the times at which a clip starts or ends, and in the middle between them
  let ts := s.boundaries ++ s.segments.map fun (a, b) => (a + b) / 2
  let across := fun (c : Camera K) => f (c.frame.height / s.frame.height)
  let mut zoom : Float := 1
  let mut panes : Array PanePlan := #[]
  for t in ts do
    zoom := max zoom (1 / across (cameraOf prep.centerAt { frame := s.frame } prep.camera t))
  for i in s.insets do
    let some (_, source, cues) := prep.insets.find? (·.1 == i.name) | continue
    let at_ := fun (p : Rat × Rat) =>
      (⟨(f p.1 - 1 / 2) * st.size.1, (1 / 2 - f p.2) * st.size.2⟩ : Point)
    let (lo, hi) := (at_ i.lo, at_ i.hi)
    let mut origin : Point := ⟨0, 0⟩
    let mut near : Float := 0
    for t in ts do
      let c := cameraOf prep.centerAt { frame := source } cues t
      let z := (lo.y - hi.y) / (st.size.2 * across c)
      if z.isFinite && z > near then
        near := z
        origin := ⟨approx c.center.1, approx c.center.2⟩
    zoom := max zoom near
    panes := panes.push { name := i.name, box := ⟨lo.x, hi.y, hi.x, lo.y⟩, origin }
  let plain : Cx := { th := opts.light, engine := opts.engine, m := opts.light.measure opts.engine }
  let trails := prep.trails.filterMap fun (tr, cues, _) =>
    trailPlan? s prep plain unit st.toFile zoom tr cues
  let numbers := numberCuts s prep
  return { st with
    panes, trails := trails.toArray, numbers, changing := changingNodes s prep numbers }

/-- The state of the scene at the time `t`; with `parts`, each trail that has a plan is the element
of the plan. -/
def Stage.stateAt (st : Stage K) (t : Rat) (parts : Bool) : State K :=
  let trails := st.prep.trails.map fun (tr, cues, i) =>
    (i, tr.name, match (if parts then st.trails.find? (·.name == tr.name) else none) with
      | some plan => plan.elem
      | none => st.prep.trailAt tr cues t)
  { ({ st.prep with trails := [] } : Prepared K).stateAt st.scene.frame t with trails }

/-- The shapes of the change `g` among the changes of a drawing (`Picture.Impl.changedShapes`). -/
def shapesOf (g : String) (cs : Array (String × Array Shape)) : Array Shape :=
  cs.foldl (init := #[]) fun acc (n, shapes) => if n == g then acc ++ shapes else acc

/-- The ids of the scopes around the change `g` and of the object that it changes, from the outside
in: `own` has the ids around an element of the change and its own id. The new shape of an object has
the name of the object with marks `'` after it. -/
def Stage.around (st : Stage K) (g : String) (own : List String) : List String :=
  let before := own.takeWhile (· != g)
  let plain := fun (id : String) => String.ofList (id.toList.reverse.dropWhile (· == '\'')).reverse
  let object := (own.drop before.length).findSome? fun n =>
    if st.objects.contains n then some n
    else if st.objects.contains (plain n) then some (plain n) else none
  before ++ (object.toList.filter fun n => !before.contains n)

/-- The items of the marks of the picture `pic` of the scene in the state `state`, drawn with `unit`
points to a world unit and put in their coordinates by `m`: those that move with the camera, and
those that are fixed to the page; and the errors. `grown` has what is drawn of each trail, and
`back` takes the pixels of the file to these coordinates. -/
def Stage.itemsAt (st : Stage K) (pic : Picture K) (state : State K) (unit : Float) (m : Affine)
    (parts : Bool) (grown : Array (Array Grown)) (back : Affine) :
    StateM Memory (Array Item × Array Item × List String) := do
  let engine := (← get).engine
  let cx := fun (th : Theme) (pics : List (String × Array Shape × (Float × Float))) =>
    ({ th, engine, m := st.opts.light.measure engine, shapes := pic.shapes, pics,
       moment := pic.moment } : Cx)
  let (cxLight, cxDark) := (cx st.opts.light st.pics.1, cx st.opts.dark st.pics.2)
  let (placed, light) := drawMarks pic cxLight unit
  let (darkPlaced, dark) := drawMarks pic cxDark unit
  -- the scopes in a change, each as it is drawn: a morph, a replacement, writing, moved parts
  let (changed, changeErrors, matchings) :=
    changedShapes { cxLight with matchings := (← get).matchings } placed light
  let (changedDark, _, _) := changedShapes { cxDark with matchings } darkPlaced dark
  modify fun m => { m with used := m.used.union matchings }
  -- the groups of each mark: the objects around it, and the scopes with an opacity or a clip
  let chains := pic.elems.zipIdx.foldl (fun acc (e, i) => chainsOf {} i [] acc e) {}
  let angles : Std.HashMap String Float := state.objs.foldl (init := {}) fun m (n, δ) =>
    m.insert n (δ.pose.foldl (init := 0) fun a mv => match mv with
      | .turn q _ => a + Exact.toFloat q
      | _ => a)
  let mut errors := light.errors.toList ++ changeErrors
  let mut knots : Std.HashMap String Knot := {}
  for g in placed.groups do
    let mut clip : Option (Outline × Raster.FillRule) := none
    if let some p := g.clip then
      match light.geo.outline p with
      | some (o, rule) =>
        if g.clipInverse then
          let out := Region.combine? .diff (Outline.rect (-20000) (-20000) 40000 40000) o
            .nonZero rule
          if out.isNone then
            errors := errors ++ [s!"{g.id}: the clip path of the scope has no outline"]
          clip := some ((out.getD {}).transform m, .nonZero)
        else clip := some (o.transform m, rule)
      | none => errors := errors ++ [s!"{g.id}: the clip path of the scope has no outline"]
    knots := knots.insert g.id { opacity := (g.opacity.map Exact.toFloat).getD 1, clip }
  -- the lines of each trail that are seen so far
  let mut lines : Array Nat := grown.map fun _ => 0
  let mut marks : Array (Bool × Int × List (String × Knot) × Array Item) := #[]
  let mut seen : List String := []
  for (mark, i) in placed.marks.zipIdx do
    let id := elementId mark.id
    let around := (chains[id]?).getD mark.groups
    let own := around ++ (if around.contains id then [] else [id])
    -- the first mark of a change stands for all of it
    let change := mark.groups.find? light.changing.contains
    if change.any seen.contains then continue
    let outside := match change with
      | some g => own.takeWhile (· != g)
      | none => own
    let own := match change with
      | some g => st.around g own
      | none => own
    let groups := own.filterMap fun g =>
      let object := if st.objects.contains g then g else ""
      -- the opacity and the clip of a scope in a change are in the shapes of the change
      match (if change.isSome && !outside.contains g then none else knots[g]?) with
      | some k =>
        let sig := (k.clip.map fun (c, e) =>
          s!"{outlineHash c}{e == Raster.FillRule.evenOdd}").getD ""
        some (s!"{mark.layer.rank}|{g}{sig}", { k with object })
      | none => if object.isEmpty then none else some (s!"{mark.layer.rank}|{g}", { object })
    let turned := own.foldl (fun a g => a + (angles[g]?).getD 0) 0
    let (name, ls, ds) := match change with
      | some g => (s!"{g} (change)", shapesOf g changed, shapesOf g changedDark)
      | none => (mark.id, light.out[i]?.getD #[], dark.out[i]?.getD #[])
    if let some g := change then seen := g :: seen
    let pre := s!"{mark.layer.rank}|{name}|"
    let trail := if !parts then none else st.trails.findIdx? fun p => own.head? == some p.name
    let mut items : Array Item := #[]
    if let some k := trail then
      let plan := st.trails[k]?
      let first := lines.getD k 0
      let own := itemsOf { parts := false, turned } m pre ls ds
      let outlines := (plan.map (·.outlines)).getD #[]
      items := own.mapIdx fun j item =>
        let line := (first + j) % max 1 outlines.size
        grownItem (outlines.getD line default) ((plan.bind (·.breaks[line]?)).getD {})
          ((plan.map fun p => p.live && p.windows.isNone).getD false) back
          ((grown.getD k #[]).getD (first + j) (.part 0 0 none)) item
      lines := lines.modify k (· + own.size)
    else if parts && change.isNone && st.changing.contains mark.id then
      let n := match light.textStarts[i]?, mark.shape with
        | some n, _ => n
        | none, .node _ _ .plain .. => 0
        | none, _ => ls.size
      items := itemsOf { parts, turned } m pre (ls.extract 0 n) (ds.extract 0 n) ++
        (← glyphItems (itemsOf { parts, turned } m (pre ++ "t") (ls.extract n ls.size)
          (ds.extract n ds.size)))
    else items := itemsOf { parts, turned } m pre ls ds
    let pinned := st.scene.pinned.any fun n => mark.id == n || (n ++ ".").isPrefixOf mark.id
    marks := marks.push (pinned, mark.layer.rank, groups, items)
  let tree := fun (pinned : Bool) =>
    let ordered := ((marks.filter (·.1 == pinned)).toList.map (·.2)).mergeSort fun a b => a.1 ≤ b.1
    distinctKeys (knotTrees (ordered.map (·.2)))
  return (tree false, tree true, errors)

/-- The scene drawn at the time `t`, with each line that is drawn in part given as the whole line
and its part when `parts` is true. The items that move with the camera are put through `camera`. -/
def Stage.draw (st : Stage K) (t : Rat) (parts : Bool := true) (camera : Affine := {}) :
    StateM Memory Drawn := do
  let t := max 0 (min t st.prep.dur)
  let state := st.stateAt t parts
  let pic := st.scene.pictureOf state
  -- the texts that are new are set once
  let mem : Memory ← get
  let texts : List (String × String × TextStyle) :=
    (markTexts { th := st.opts.light, engine := mem.engine, m := default }
      (pic.marks default)).filterMap fun (s, size, w) =>
      let style : TextStyle := { size := TextEngine.ratOfSize size, width := w }
      let k := TextEngine.tableKey s style
      if mem.texts.contains k then none else some (k, s, style)
  if !texts.isEmpty then
    let engine := mem.engine.prepare (texts.toArray.map fun (_, s, style) => (s, style))
    let known := texts.foldl (fun m (k, _) => m.insert k) mem.texts
    set { mem with engine, texts := known }
  let unit := Exact.toFloat st.opts.light.unit
  let mut grown : Array (Array Grown) := #[]
  if parts then
    for k in [0:st.trails.size] do grown := grown.push (← st.grownAt k t)
  let (items, pins, mainErrors) ← st.itemsAt pic state unit (camera.comp st.toFile) parts grown
    camera
  let view := match pic.view with
    | some ((x₀, y₀), (x₁, y₁)) =>
      let mid := fun (a b : K) => unit * (approx a + approx b) / 2
      let across := unit * (approx x₁ - approx x₀).abs
      (st.toFile.apply ⟨mid x₀ x₁, mid y₀ y₁⟩,
        if across > 0 then st.size.1 / across / st.toFile.a else 1)
    | none => (⟨0, 0⟩, 1)
  let mut errors := mainErrors
  let mut roots : Std.HashMap String (Array Item) := {}
  if !pins.isEmpty then
    -- what is fixed to the page does not go through the camera
    let fixed ← if parts then pure pins else
      Prod.fst <$> Prod.snd <$> st.itemsAt pic state unit st.toFile parts grown {}
    roots := roots.insert pinRoot fixed
  let mut panes : Array (Option Pane) := #[]
  for h : i in [0:st.panes.size] do
    let plan := st.panes[i]
    let some l := pic.lenses.find? (·.name == plan.name) | panes := panes.push none; continue
    let (a, b) := l.view
    let height := (approx b.2 - approx a.2).abs
    let center : Point := ⟨(approx a.1 + approx b.1) / 2, (approx a.2 + approx b.2) / 2⟩
    -- the pixels of the page to a world unit, and to a point of the marks
    let world := plan.box.height / height
    let point := match l.marks with
      | some m => st.toFile.a * Exact.toFloat (m * st.scene.frame.height / state.frame.height)
      | none => st.toFile.a
    let own := match l.marks with
      | some _ => world / point
      | none => unit
    if !(world > 0 && world.isFinite && point > 0 && point.isFinite) then
      errors := errors ++ [s!"the second view {l.name}: its region or its box has no area on the \
        page, or the lengths of its marks are not positive"]
      panes := panes.push none
      continue
    let s := point * own
    let toOwn : Affine :=
      { a := point, d := -point, e := -s * plan.origin.x, f := s * plan.origin.y }
    let back := (st.toFile.inverse?.map fun inv =>
      (toOwn.comp (.scale (own / unit) (own / unit))).comp inv).getD {}
    let (content, _, es) ← st.itemsAt pic state own toOwn parts grown back
    errors := errors ++ es.map fun e => s!"the second view {l.name}: {e}"
    let off := center - plan.origin
    panes := panes.push (some
      { opacity := max 0 (min 1 (Exact.toFloat l.opacity)), zoom := world / s
        shift := ⟨-s * off.x, s * off.y⟩ })
    -- a border around a box of the page, from its lower left corner
    let engine := (← get).engine
    let around := fun (part : String) (style : StyleDelta) (b : Box) =>
      let shapes := fun (th : Theme) =>
        ({ th, engine, m := st.opts.light.measure engine, shapes := pic.shapes } : Cx).outline
          (th.expand style) (Outline.rect 0 0 (b.width / pxPerPt) (b.height / pxPerPt)) .nonZero
          false
      itemsOf {} { a := pxPerPt, d := -pxPerPt, e := b.x0, f := b.y1 } s!"|{part}|"
        (shapes st.opts.light) (shapes st.opts.dark)
    let corner := fun (x y : K) => view.2 *
      (st.toFile.apply ⟨unit * approx x, unit * approx y⟩ - view.1)
    roots := roots.insert (paneRoot i "view") content
    roots := roots.insert (paneRoot i "border") (around "border" l.border plan.box)
    if let some style := l.region then
      if let some b := Box.ofPoints #[corner a.1 a.2, corner b.1 b.2] then
        roots := roots.insert (paneRoot i "region") (around "region" style b)
  modify fun m => { m with matchings := m.used, used := {} }
  let mut index := indexItems "" items {}
  let mut shape := shapeHash items
  for (n, is) in roots.toList.mergeSort fun a b => a.1 ≤ b.1 do
    index := indexItems n is index
    shape := mixHash shape (mixHash (hash n) (shapeHash is))
  for p in panes do if p.isSome then shape := mixHash shape 5 else shape := mixHash shape 6
  return { items, panes, roots, index, view, shape, errors := errors.eraseDups }

/-- The drawings at the times `ts` made the ones that stay, and the others dropped. -/
def Memory.keep (m : Memory) (ts : List Rat) : Memory :=
  { m with drawn := {}, held := 0, kept := some <| ts.foldl (init := {}) fun kept t =>
      match m.drawn[(t.num, t.den)]? with
      | some d => kept.insert (t.num, t.den) d
      | none => kept }

/-- The scene drawn at the time `t`. A drawing is held for the next object that asks for it, until
there are too many (`maxHeld`): then all but those that stay are dropped, and drawn again when they
are asked for. -/
def Stage.at (st : Stage K) (t : Rat) : StateM Memory Drawn := do
  let k := (t.num, t.den)
  let m ← get
  match m.drawn[k]?.or (m.kept.bind (·[k]?)) with
  | some d => return d
  | none =>
    let d ← st.draw t
    let n := d.index.size + 1
    modify fun m =>
      if m.kept.isSome && m.held + n > maxHeld then { m with drawn := .ofList [(k, d)], held := n }
      else { m with drawn := m.drawn.insert k d, held := m.held + n }
    return d

end Draw

/-- Why the scene is not written when an error of its drawing is there at every time at which
`Scene.lasting` looks, though no picture of a moment has it: an edge between two nodes that overlap
all the time, or a line that is always cut to nothing. `none` without such an error. -/
def lastingRefusal? {K : Type} [Scalar K] [Approx K] (s : Scene K) (opts : DrawOptions) :
    Option String :=
  match s.lasting fun pic => (pic.drawing opts).errors with
  | [] => none
  | es => some ("the scene is not written: at every time of the scene: " ++ "; ".intercalate es)

end PILean.Scene
