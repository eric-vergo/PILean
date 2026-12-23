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

**Keys.** Each item of a drawing has a key among its neighbors that says what it is and not where it
is: the id of its mark, the kind and the number of the shape in the mark, the commands of its
outline, the style of its line that does not vary, the number of the stops of its gradient. So an
item with one key at two times has the same outline but for the coordinates of its points.

## Main definitions

* `Hue`: a color in the light and in the dark theme.
* `Leaf`, `Knot`, `Item`: a shape with one paint, a group, a tree of them.
* `Drawn`: a scene drawn at a time.
* `Stage`, `Stage.of`, `Stage.draw`: a scene made ready, and its drawing.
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

/-- A scene drawn at a time. -/
structure Drawn where
  /-- The items, in the order of drawing. -/
  items : Array Item := #[]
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
    itemsLookAlike (visibleItems a.items) (visibleItems b.items)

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
  /-- The number of the items of these drawings. -/
  held : Nat := 0
  /-- The drawings that stay when the others are dropped: those of the times at which the writer
  looks at every object. It is `none` until these times are known (`Memory.keep`); nothing is
  dropped before. -/
  kept : Option (Std.HashMap (Int × Nat) Drawn) := none

/-- The most items of the drawings that are held at once (`Memory.held`). -/
def maxHeld : Nat := 400000

section Draw

variable {K : Type} [Scalar K] [Approx K]

/-- The scene made ready. -/
def Stage.of (s : Scene K) (opts : WebOptions) : Stage K :=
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
  { scene := s, prep := s.prepare, opts
    objects := s.objects.foldl (fun m n => m.insert n ()) {}
    size := (width, k * unit * f (y₁ - y₀))
    toFile := { a := k, d := -k, e := -k * cx, f := k * cy }
    pics := (pics opts.light, pics opts.dark) }

/-- The picture of the scene at the time `t`. -/
def Stage.picture (st : Stage K) (t : Rat) : Picture K :=
  st.scene.pictureOf (st.prep.stateAt st.scene.frame (max 0 (min t st.prep.dur)))

/-- The memory before the first drawing. -/
def Stage.memory (st : Stage K) : Memory := { engine := st.opts.engine }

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

/-- The scene drawn at the time `t`, with each line that is drawn in part given as the whole line
and its part when `parts` is true. -/
def Stage.draw (st : Stage K) (t : Rat) (parts : Bool := true) : StateM Memory Drawn := do
  let t := max 0 (min t st.prep.dur)
  let state := st.prep.stateAt st.scene.frame t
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
  let engine := (← get).engine
  let unit := Exact.toFloat st.opts.light.unit
  let cx := fun (th : Theme) (pics : List (String × Array Shape × (Float × Float))) =>
    ({ th, engine, m := st.opts.light.measure engine, shapes := pic.shapes, pics } : Cx)
  let (cxLight, cxDark) := (cx st.opts.light st.pics.1, cx st.opts.dark st.pics.2)
  let (placed, light) := drawMarks pic cxLight unit
  let (darkPlaced, dark) := drawMarks pic cxDark unit
  -- the scopes in a change, each as it is drawn: a morph, a replacement, writing, moved parts
  let (changed, changeErrors, matchings) :=
    changedShapes { cxLight with matchings := (← get).matchings } placed light
  let (changedDark, _, _) := changedShapes { cxDark with matchings } darkPlaced dark
  modify fun m => { m with matchings }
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
          clip := some ((out.getD {}).transform st.toFile, .nonZero)
        else clip := some (o.transform st.toFile, rule)
      | none => errors := errors ++ [s!"{g.id}: the clip path of the scope has no outline"]
    knots := knots.insert g.id { opacity := (g.opacity.map Exact.toFloat).getD 1, clip }
  let mut marks : Array (Int × List (String × Knot) × Array Item) := #[]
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
    let items := itemsOf { parts, turned } st.toFile s!"{mark.layer.rank}|{name}|" ls ds
    marks := marks.push (mark.layer.rank, groups, items)
  let ordered := marks.toList.mergeSort fun a b => a.1 ≤ b.1
  let items := distinctKeys (knotTrees (ordered.map (·.2)))
  let view := match pic.view with
    | some ((x₀, y₀), (x₁, y₁)) =>
      let mid := fun (a b : K) => unit * (approx a + approx b) / 2
      let across := unit * (approx x₁ - approx x₀).abs
      (st.toFile.apply ⟨mid x₀ x₁, mid y₀ y₁⟩,
        if across > 0 then st.size.1 / across / st.toFile.a else 1)
    | none => (⟨0, 0⟩, 1)
  return { items, index := indexItems "" items {}, view, shape := shapeHash items
           errors }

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

end PILean.Scene
