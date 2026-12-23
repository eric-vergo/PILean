/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Canvas
import PILean.Graph.Draw
import PILean.Panel.Basic
import PILean.Picture.Place
import PILean.Plane.Draw
import PILean.Plot.Figure

/-!
# Finished drawings as panels

A plot (`Plot.Figure`), a plane figure (`Plane.Figure`) and a laid-out graph (`Graph.Layout`) hold
floating-point numbers and draw themselves on the vector canvas. `panel "name" x` puts such a
drawing beside the exact panels of a picture:

```
def fig : Picture Rat :=
  { Panel.row [panel "plot" { figure.drawn with perUnit := 40 }, panel "cd" square]
      |>.picture with unit := some 40 }
```

Any other value of `Canvas.Shape` is a panel by `Canvas.Drawn`, which adds the size of its page.

## What a drawn panel is

`Canvas.Shape.elems` translates the paths, the texts and the groups of a drawing to elements, in
the order of drawing. The corner of the page at the top left is the origin, `y` goes up, and
`perUnit` pixels of the drawing are one unit. Each number is the dyadic rational that the
floating-point number is (`Canvas.exactValue`); nothing is rounded. The transformations of groups
are applied first, by the arithmetic of the renderer of the canvas (`Canvas.renderAt`), so the
coordinates are those that the SVG document of the drawing rounds.

* The panel is a scope with the illustration "drawn in floating point". The kernel does not compute
  its numbers (`Canvas.Impl.number` is opaque), so a figure with a drawn panel is never `linked`
  or `linked-floating`: `figure_links` refuses it. `figure_links_weak` can link a theorem about it
  with the standing `partial`. Without a link it is an illustration, which a package that builds on
  PILean registers with `@[figure illustration]`; PILean's own package cannot register it, because
  the attribute walks the constants of the package of the figure.
* The colors are the fixed colors of the drawing, its background included. They do not follow the
  theme of the picture: pass a figure in the style `Style.dark` for a dark page.
* Texts, line widths and dashes are lengths on the page: a pixel of the drawing is a point, at any
  scale of the panel. They fit the geometry when `perUnit` is the unit of the picture
  (`Picture.unit`), as in the example. A picture without a `unit` is fitted to its width, and the
  texts then keep their sizes while the geometry is scaled.
* The texts are set by the text engine of the picture. The strings of a drawing whose engine takes
  plain text (`TextEngine.native`) are written as LaTeX (`Canvas.latexOf`), and a heavy text is in
  the bold face.
* A group with an id is a scope with that id as its name, with `-` in place of a dot; a second one
  of the same name in a scope, and one with a name of the box of a panel, gets the ending `-2`,
  `-3`, …. Other shapes have no name. An accessible title, a description, a class and the name of a
  declaration have no place in an element and are left out.
* A gradient and a text do not turn with a panel that is turned.
* The core draws each subpath of a line alone, and the canvas all of them at once. Where two
  subpaths of one line meet, as at the ends of an error bar, a pixel at the edge can be lighter.

A drawing with a number that is infinite or not a number, or with groups nested deeper than the
canvas draws, is not drawn in part: the element is `misused`, a problem of the picture.

## Main definitions

* `Canvas.exactValue`: the rational number that a floating-point number is.
* `Canvas.Shape.elems`: the elements of a drawing.
* `Canvas.Drawn`: a drawing with its page; `Plot.Figure.drawn`, `Plane.Figure.drawn`,
  `Graph.Layout.drawn`; `Canvas.Drawn.picture`, the drawing alone.
* The instances of `ToPanel` for the four types.

## Main results

* `Canvas.coords_pathOf`, `Canvas.place_eq`: the coordinates of a translated path are the exact
  values of the numbers of its control points, in order.
* `Canvas.Shape.pathOf_mem_elems`: each path and each clip path of a drawing, under the
  transformations of its groups, is among the elements.
-/

namespace PILean

open Picture (Elem Leaf Scope Coord Seg StyleDelta ToPanel)

/-! ### The paths of elements -/

mutual

/-- The paths in an element, in order: those of its leaves, and the clip paths of its scopes. -/
def Picture.Elem.paths {K : Type} : Elem K → List (Picture.Path (Coord K))
  | .leaf l => leafPaths l
  | .scope s body => s.clip.toList ++ Picture.Elem.pathsList body
where
  /-- The path of a leaf that is one. -/
  leafPaths : Leaf K → List (Picture.Path (Coord K))
    | .path _ p _ _ => [p]
    | .misused _ l => leafPaths l
    | _ => []

/-- The paths in a list of elements, in order. -/
def Picture.Elem.pathsList {K : Type} : List (Elem K) → List (Picture.Path (Coord K))
  | [] => []
  | e :: es => Picture.Elem.paths e ++ Picture.Elem.pathsList es

end

namespace Canvas

/-! ### Numbers -/

/-- The rational number that a floating-point number is, by Lean's model of `Float`: the mantissa
times a power of two. It is zero for an infinity and for a value that is not a number. -/
def exactValue (x : Float) : Rat :=
  match x.toModel.unpack with
  | .finite sign m e _ =>
    let n : Int := match sign with
      | .positive => m
      | .negative => -m
    if 0 ≤ e then (n * 2 ^ e.toNat : Int) else mkRat n (2 ^ (-e).toNat)
  | _ => 0

/-- `exactValue`, which the kernel does not compute: a picture with such a number does not rebuild
from its value, so no theorem is linked to it as to an exact picture. -/
opaque Impl.exactly : { f : Float → Rat // f = exactValue } := ⟨exactValue, rfl⟩

/-- The rational number that a floating-point number is, as an opaque value. -/
def Impl.number (x : Float) : Rat := Impl.exactly.1 x

/-- The number in the picture is the exact value of the number in floating point. -/
theorem Impl.number_eq (x : Float) : Impl.number x = exactValue x :=
  congrFun Impl.exactly.2 x

/-- The point of the picture for a point of the canvas: `perUnit` pixels to a unit, `y` up. -/
def place (perUnit : Rat) (p : Point) : Rat × Rat :=
  (Impl.number p.x / perUnit, -Impl.number p.y / perUnit)

/-- The coordinates of a placed point are the exact values of the numbers, in units. -/
theorem place_eq (u : Rat) (p : Point) :
    place u p = (exactValue p.x / u, -exactValue p.y / u) := by
  simp only [place, Impl.number_eq]

/-! ### Paths -/

/-- The commands of an outline, with the move to the origin that an outline without a first move
starts with. -/
def Impl.started (o : Outline) : List OutlineCmd :=
  match o.cmds.toList with
  | [] => []
  | .move p :: cs => .move p :: cs
  | cs => .move ⟨0, 0⟩ :: cs

/-- The segment of a path for a command of an outline. -/
def Impl.segOf (u : Rat) : OutlineCmd → Seg (Coord Rat)
  | .move p => .move (.pt (place u p))
  | .line p => .line (.pt (place u p))
  | .quad c p => .quad (.pt (place u c)) (.pt (place u p))
  | .cubic c1 c2 p => .cubic (.pt (place u c1)) (.pt (place u c2)) (.pt (place u p))
  | .close => .close

/-- The path of a picture for an outline of the canvas: a segment for each command. -/
def pathOf (u : Rat) (o : Outline) (rule : Picture.FillRule := .nonzero) :
    Picture.Path (Coord Rat) :=
  .segs ((Impl.started o).map (Impl.segOf u)) rule

/-- The coordinates of a translated path are the placed control points of the outline, in order. -/
theorem coords_pathOf (u : Rat) (o : Outline) (r : Picture.FillRule) :
    (pathOf u o r).coords =
      ((Impl.started o).flatMap OutlineCmd.points).map fun p => .pt (place u p) := by
  simp only [pathOf, Picture.Path.coords, List.map_flatMap]
  induction Impl.started o with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    cases c <;> rfl

/-- The fill rule of a picture for the one of the rasterizer. -/
def Impl.ruleOf : Raster.FillRule → Picture.FillRule
  | .nonZero => .nonzero
  | .evenOdd => .evenOdd

/-- True if the coordinates of an outline are finite. -/
def Impl.finiteOutline (o : Outline) : Bool :=
  o.cmds.all fun c => c.points.all Point.isFinite

/-- What is misused when a drawing has a number that is infinite or not a number. -/
def Impl.notFinite : String :=
  "a number that is infinite or not a number, in a drawing in floating point,"

/-- What is misused when the groups of a drawing are nested deeper than the canvas draws. -/
def Impl.tooDeep : String :=
  "a group nested deeper than the canvas draws, in a drawing in floating point,"

/-! ### Styles -/

/-- The change of style with no line and no fill, to which the parts of a shape are added. -/
def Impl.bare : StyleDelta := { stroked := some false, fill := some .none }

/-- The style `st` with the line `l`, its lengths scaled by `k`, in the ink `ink`. -/
def Impl.lineOf (st : StyleDelta) (l : Line) (k : Float) (ink : Rgba) : StyleDelta :=
  { st with
    stroked := some true
    stroke := some (.rgba ink)
    width := some (Impl.number (l.width * k))
    cap := some (match l.cap with
      | "round" => .round | "square" => .square | _ => .butt)
    join := some (match l.join with
      | "round" => .round | "bevel" => .bevel | _ => .miter)
    miterLimit := some ((l.miterLimit.map Impl.number).getD 4)
    dash := some (if l.dash.isEmpty then .solid
      else .pattern (l.dash.toList.map fun d => Impl.number (d * k))
        (Impl.number (l.dashOffset * k))) }

/-- True if the numbers of a line, scaled by `k`, are finite. -/
def Impl.finiteLine (l : Line) (k : Float) : Bool :=
  (l.width * k).isFinite && (l.dashOffset * k).isFinite && l.dash.all (fun d => (d * k).isFinite) &&
    (l.miterLimit.getD 4).isFinite

/-- A scope that draws the elements together at an opacity below 1; the elements for another
opacity. -/
def Impl.atOpacity (o : Float) (es : List (Elem Rat)) : List (Elem Rat) :=
  if o < 1 then [.scope { opacity := some (Impl.number (max 0 o)) } es] else es

/-! ### Gradients -/

/-- The gradient `g` as a shading of a square that holds the box `b`: the square, by its center and
half its side, and the shading. A shading of a picture goes across the box of its region, so the
square is chosen such that it holds the gradient from its first to its last color. A gradient
without an extent is one color, and a gradient without colors is `none`. -/
def Impl.shadingOf (g : Raster.Paint) (b : Box) : Option (Point × Float × Picture.Paint) :=
  let c : Point := ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩
  let half := max (b.width / 2) (b.height / 2)
  let far := fun (p q : Point) => max (p.x - q.x).abs (p.y - q.y).abs
  let stops := fun (ss : Array Raster.Stop) (f : Float → Float) =>
    ss.toList.map fun s =>
      (Impl.number (f (max 0 (min 1 s.offset))), Picture.Ink.rgba s.color)
  match g with
  | .solid col => some (c, half + 1, .flat (.rgba col) true)
  | .linear p q ss =>
    ss[0]?.map fun first =>
      let v := q - p
      let len := v.norm
      if !(len > 0) then (c, half + 1, .flat (.rgba first.color) true)
      else
        let h := max half (max (far p c) (far q c)) + 1
        let reach := h * (v.x.abs + v.y.abs) / len
        let start := ((p.x - c.x) * v.x + (p.y - c.y) * v.y) / len
        let turn := Float.atan2 (-v.y) v.x / 6.283185307179586
        (c, h, .shade (.axis (stops ss fun t => 0.5 + (start + t * len) / (2 * reach))
          (Impl.number turn)))
  | .radial o r ss =>
    ss.back?.map fun last =>
      if !(r > 0) then (c, half + 1, .flat (.rgba last.color) true)
      else
        let h := max (half + far o c) r + 1
        (o, h, .shade (.radial (stops ss fun t => t * r / (h * Float.sqrt 2))))

/-- The square about `c` with the half side `h`, filled with `p`. -/
def Impl.square (u : Rat) (c : Point) (h : Float) (p : Picture.Paint) : Elem Rat :=
  .leaf (.path "" (pathOf u (Outline.rect (c.x - h) (c.y - h) (2 * h) (2 * h)))
    { Impl.bare with fill := some p })

/-! ### Shapes -/

/-- The elements of a path of the canvas with its lengths scaled by `k`; `o` has the
transformations of its groups. A gradient is a shaded square clipped to the path. A translucent
line of several subpaths is one opaque line in a translucent scope, as the canvas draws all the
subpaths at once and the core each subpath alone. -/
def Impl.pathElems (u : Rat) (k : Float) (m : Affine) (o : Outline) (fill : Option Fill)
    (line : Option Line) (opacity : Float) (rule : Raster.FillRule) : List (Elem Rat) :=
  let path := pathOf u o (Impl.ruleOf rule)
  let leaf := fun (st : StyleDelta) => Elem.leaf (.path "" path st)
  let filled := fun (c : Rgba) => { Impl.bare with fill := some (.flat (.rgba c) true) }
  let gradient := match fill with
    | some (.paint g) => some (Canvas.renderAt.transformPaint m g)
    | _ => none
  let base := match fill with
    | some (.solid c) => filled c
    | _ => Impl.bare
  let finite := Impl.finiteOutline o && (line.map (Impl.finiteLine · k)).getD true
  if !finite then [.leaf (.misused Impl.notFinite (.path "" path))]
  else Impl.atOpacity opacity <|
    match gradient, line with
    | none, none => [leaf base]
    | none, some l =>
      if l.ink.a < 255 && (o.cmds.filter fun | .move _ => true | _ => false).size > 1 then
        [leaf base, .scope { opacity := some (Impl.number (l.ink.a.toNat.toFloat / 255)) }
          [leaf (Impl.lineOf Impl.bare l k { l.ink with a := 255 })]]
      else [leaf (Impl.lineOf base l k l.ink)]
    | some g, _ =>
      .scope { clip := some path }
          ((o.bounds.bind (Impl.shadingOf g)).toList.map fun (c, h, p) => Impl.square u c h p) ::
        (line.map fun l => leaf (Impl.lineOf Impl.bare l k l.ink)).toList

/-- A character of a plain text in LaTeX. -/
def Impl.latexChar (c : Char) : String :=
  match c with
  | '\\' => "\\textbackslash{}"
  | '~' => "\\textasciitilde{}"
  | '^' => "\\textasciicircum{}"
  | '{' | '}' | '$' | '%' | '&' | '#' | '_' => "\\" ++ c.toString
  | c => c.toString

/-- The LaTeX of a string of the canvas, for a text engine: a string of an engine that takes plain
text has the signs of LaTeX escaped, and a string above the weight `TextEngine.boldWeight` is in
the bold face. -/
def latexOf (e : TextEngine) (s : String) (weight : Float := 1) : String :=
  let t := if e.native then String.join (s.toList.map Impl.latexChar) else s
  if weight > TextEngine.boldWeight then "\\textbf{" ++ t ++ "}" else t

/-- The elements of a text of the canvas: a node without room around its text, with its anchor at
the anchor point. A turned text is set along a path that is not drawn, by a decoration, which keeps
its direction also where a sloped label would be turned over; the width by which the anchor moves
it is that of the engine `e`. -/
def Impl.textElems (e : TextEngine) (u : Rat) (str : String) (p : Point) (size : Float)
    (ink : Rgba) (anchor : Svg.Anchor) (weight rotation : Float) : List (Elem Rat) :=
  let text := latexOf e str weight
  let style : StyleDelta := { textSize := some (Impl.number size), textInk := some (.rgba ink) }
  if str.isEmpty then []
  else if !(p.isFinite && size.isFinite && rotation.isFinite) then
    [.leaf (.misused Impl.notFinite (.node "" (.pt (0, 0)) text))]
  else if rotation == 0 then
    let a : Picture.Anchor := match anchor with
      | .start => .baseWest | .middle => .base | .finish => .baseEast
    [.leaf (.node "" (.pt (place u p)) text a
      { style with shape := some .plain, innerSep := some 0, outerSep := some 0,
                   minSize := some (0, 0) })]
  else
    let dx := anchorOffset anchor (e.width str size weight)
    let dir : Point := ⟨rotation.cos, rotation.sin⟩
    let a := place u (p + (dx * dir))
    let b := place u ((8 : Float) * dir)
    [.leaf (.path "" (.segment (.pt a) (.pt (a.1 + b.1, a.2 + b.2)))
      { style with stroked := some true, fill := some .none,
                   decoration := some { kind := .text text } })]

/-- The name of the scope of a group with the id `id`: the id as SVG writes it (`safeToken`), with
`-` for the separator of names. -/
def Impl.nameOf (id : String) : String := (safeToken id).map fun c => if c == '.' then '-' else c

/-- The elements of a shape under the transformation `m`, for the engine `e`, with `u` pixels to a
unit; the recursion follows `Canvas.renderAt`. -/
def Impl.elemsAt (e : TextEngine) (u : Rat) : Nat → Affine → Shape → List (Elem Rat)
  | 0, _, _ => [.scope { misused := [Impl.tooDeep] } []]
  | fuel + 1, m, s => match s with
    | .path p fill line opacity rule =>
      Impl.pathElems u m.maxScale m (p.transform m) fill line opacity rule
    | .text str at_ size ink anchor weight rotation =>
      Impl.textElems e u str (m.apply at_) (size * m.maxScale) ink anchor weight rotation
    | .group children t opacity clip clipRule =>
      let m' := m.comp t
      let inner := children.toList.flatMap (Impl.elemsAt e u fuel m')
      match clip with
      | none => Impl.atOpacity opacity inner
      | some c =>
        let o := c.transform m'
        [.scope { clip := some (pathOf u o (Impl.ruleOf clipRule))
                  misused := if Impl.finiteOutline o then [] else [Impl.notFinite] }
          (Impl.atOpacity opacity inner)]
    | .tagged info child =>
      let inner := Impl.elemsAt e u fuel m child
      if info.id.isEmpty then inner else [.scope { name := Impl.nameOf info.id } inner]

/-! ### Names -/

/-- The name `n`, or the first of `n-2`, `n-3`, … that is not used. -/
def Impl.fresh (used : Std.HashSet String) (n : String) : String :=
  if used.contains n then
    ((List.range (used.size + 1)).findSome? fun i =>
      let n' := s!"{n}-{i + 2}"
      if used.contains n' then none else some n').getD n
  else n

mutual

/-- The element with the names of its scopes made distinct from the names `used` around it, and the
names used after it. -/
def Impl.distinct (used : Std.HashSet String) : Elem Rat → Std.HashSet String × Elem Rat
  | .leaf l => (used, .leaf l)
  | .scope s body =>
    if s.name.isEmpty then
      let (used, body) := Impl.distinctList used body
      (used, .scope s body)
    else
      let n := Impl.fresh used s.name
      (used.insert n, .scope { s with name := n } (Impl.distinctList {} body).2)

/-- The elements with the names of their scopes made distinct (`Impl.distinct`). -/
def Impl.distinctList (used : Std.HashSet String) :
    List (Elem Rat) → Std.HashSet String × List (Elem Rat)
  | [] => (used, [])
  | e :: es =>
    let (used, e) := Impl.distinct used e
    let (used, es) := Impl.distinctList used es
    (used, e :: es)

end

/-- The elements of a drawing, `perUnit` pixels to a unit, with the origin at the origin of the
canvas and `y` up (see the module docstring). `engine` is the text engine of the drawing: it tells
whether the strings are plain text, and it measures the turned texts. -/
def Shape.elems (s : Shape) (engine : TextEngine := .tex) (perUnit : Rat := 1) :
    List (Elem Rat) :=
  (Impl.distinctList (.ofList (Picture.Panel.boxNames.map (·.1)))
    (Impl.elemsAt engine perUnit 256 Affine.id s)).2

/-! ### Every path of the drawing is there -/

/-- The outlines of a shape as the canvas draws them, nested at most `fuel` deep: the paths and the
clip paths, under the transformation `m` and those of their groups. -/
def outlinesAt : Nat → Affine → Shape → List Outline
  | 0, _, _ => []
  | fuel + 1, m, s => match s with
    | .path p .. => [p.transform m]
    | .text .. => []
    | .group children t _ clip _ =>
      (clip.map (·.transform (m.comp t))).toList ++
        children.toList.flatMap (outlinesAt fuel (m.comp t))
    | .tagged _ child => outlinesAt fuel m child

/-- The outlines of a shape as the canvas draws them (`outlinesAt`). -/
def Shape.outlines (s : Shape) : List Outline := outlinesAt 256 Affine.id s

private theorem Impl.pathsList_append (xs ys : List (Elem Rat)) :
    Elem.pathsList (xs ++ ys) = Elem.pathsList xs ++ Elem.pathsList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Elem.pathsList, ih]

private theorem Impl.mem_pathsList_flatMap {α : Type} {f : α → List (Elem Rat)} {xs : List α}
    {x : α}
    (hx : x ∈ xs) {p : Picture.Path (Coord Rat)} (hp : p ∈ Elem.pathsList (f x)) :
    p ∈ Elem.pathsList (xs.flatMap f) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.flatMap_cons, Impl.pathsList_append, List.mem_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl hp
    · exact .inr (ih hx)

private theorem Impl.pathsList_atOpacity (o : Float) (es : List (Elem Rat)) :
    Elem.pathsList (Impl.atOpacity o es) = Elem.pathsList es := by
  unfold Impl.atOpacity
  split <;> simp [Elem.pathsList, Elem.paths]

private theorem Impl.mem_pathElems (u : Rat) (k : Float) (m : Affine) (o : Outline)
    (fill : Option Fill)
    (line : Option Line) (opacity : Float) (rule : Raster.FillRule) :
    pathOf u o (Impl.ruleOf rule) ∈
      Elem.pathsList (Impl.pathElems u k m o fill line opacity rule) := by
  unfold Impl.pathElems
  dsimp only
  split
  · simp [Elem.pathsList, Elem.paths, Elem.paths.leafPaths]
  · rw [Impl.pathsList_atOpacity]
    split
    · simp [Elem.pathsList, Elem.paths, Elem.paths.leafPaths]
    · split <;> simp [Elem.pathsList, Elem.paths, Elem.paths.leafPaths]
    · simp [Elem.pathsList, Elem.paths]

private theorem Impl.mem_elemsAt (e : TextEngine) (u : Rat) (n : Nat) (m : Affine) (s : Shape)
    {o : Outline} (h : o ∈ outlinesAt n m s) :
    ∃ r, pathOf u o r ∈ Elem.pathsList (Impl.elemsAt e u n m s) := by
  induction n generalizing m s with
  | zero => cases h
  | succ n ih =>
    cases s with
    | path p fill line opacity rule =>
      obtain rfl := List.mem_singleton.1 h
      exact ⟨_, Impl.mem_pathElems ..⟩
    | text => cases h
    | tagged info child =>
      obtain ⟨r, hr⟩ := ih m child h
      refine ⟨r, ?_⟩
      simp only [Impl.elemsAt]
      split
      · exact hr
      · simpa [Elem.pathsList, Elem.paths] using hr
    | group children t opacity clip clipRule =>
      simp only [outlinesAt, List.mem_append, List.mem_flatMap] at h
      simp only [Impl.elemsAt]
      cases clip with
      | none =>
        obtain h | ⟨c, hc, h⟩ := h
        · cases h
        obtain ⟨r, hr⟩ := ih _ c h
        exact ⟨r, by rw [Impl.pathsList_atOpacity]; exact Impl.mem_pathsList_flatMap hc hr⟩
      | some q =>
        obtain h | ⟨c, hc, h⟩ := h
        · obtain rfl := List.mem_singleton.1 h
          exact ⟨Impl.ruleOf clipRule, by simp [Elem.pathsList, Elem.paths]⟩
        obtain ⟨r, hr⟩ := ih _ c h
        refine ⟨r, ?_⟩
        simp only [Elem.pathsList, Elem.paths, Impl.pathsList_atOpacity, List.append_nil]
        exact List.mem_append_right _ (Impl.mem_pathsList_flatMap hc hr)

mutual

private theorem Impl.paths_distinct (used : Std.HashSet String) :
    (e : Elem Rat) → (Impl.distinct used e).2.paths = e.paths
  | .leaf l => rfl
  | .scope s body => by
    unfold Impl.distinct
    split <;> simp [Elem.paths, Impl.pathsList_distinctList]

private theorem Impl.pathsList_distinctList (used : Std.HashSet String) :
    (es : List (Elem Rat)) → Elem.pathsList (Impl.distinctList used es).2 = Elem.pathsList es
  | [] => rfl
  | e :: es => by
    simp [Impl.distinctList, Elem.pathsList, Impl.paths_distinct used e,
      Impl.pathsList_distinctList _ es]

end

/-- Each path and each clip path of a drawing, under the transformations of its groups, is a path or
a clip path of its elements. With `coords_pathOf` and `place_eq`, its coordinates are the exact
values of the numbers of the drawing. -/
theorem Shape.pathOf_mem_elems (s : Shape) (engine : TextEngine) (perUnit : Rat) {o : Outline}
    (h : o ∈ s.outlines) : ∃ r, pathOf perUnit o r ∈ Elem.pathsList (s.elems engine perUnit) := by
  obtain ⟨r, hr⟩ := Impl.mem_elemsAt engine perUnit 256 Affine.id s h
  exact ⟨r, by rw [Shape.elems, Impl.pathsList_distinctList]; exact hr⟩

/-! ### Drawings with a page -/

/-- A finished drawing: a shape of the canvas with the size of its page. -/
structure Drawn where
  /-- The shape. -/
  shape : Shape
  /-- The width of the page in pixels. -/
  width : Float
  /-- The height of the page in pixels. -/
  height : Float
  /-- The text engine of the drawing: it tells whether the strings are plain text, and it measures
  the turned texts. The text engine of the picture sets the texts. -/
  engine : TextEngine := .tex
  /-- The pixels of the drawing to a unit of the picture. A pixel is a point, and the texts and the
  lines fit the geometry, when it is the unit of the picture (`Picture.unit`). -/
  perUnit : Rat := 1

namespace Drawn

/-- The lower left corner of the page. -/
def lo (d : Drawn) : Rat × Rat := place d.perUnit ⟨0, d.height⟩

/-- The upper right corner of the page. -/
def hi (d : Drawn) : Rat × Rat := place d.perUnit ⟨d.width, 0⟩

/-- The drawing as one element: a scope that is declared an illustration. -/
def elem (d : Drawn) : Elem Rat :=
  let size := if d.width.isFinite && d.height.isFinite then [] else [Impl.notFinite]
  .scope { illustration := some "drawn in floating point", misused := size }
    (d.shape.elems d.engine d.perUnit)

/-- The drawing alone, on its page, a pixel to the point. -/
def picture (d : Drawn) (title : String := "") : Picture Rat :=
  { elems := [d.elem], unit := some d.perUnit, view := some (d.lo, d.hi), title }

end Drawn

end Canvas

/-- A plot as a finished drawing, in the colors of its style. -/
def Plot.Figure.drawn (fig : Plot.Figure) : Canvas.Drawn where
  shape := fig.draw
  width := fig.width
  height := fig.height
  engine := fig.style.text

/-- A plane figure as a finished drawing, in the colors of its style. -/
def Plane.Figure.drawn (fig : Plane.Figure) : Canvas.Drawn where
  shape := fig.draw
  width := fig.frame.width
  height := fig.frame.height
  engine := fig.style.text

/-- A laid-out graph as a finished drawing in the style `st`, the style of its layout. -/
def Graph.Layout.drawn (l : Graph.Layout) (st : Style := {}) : Canvas.Drawn where
  shape := l.draw st
  width := l.width
  height := l.height
  engine := st.text

/-! ### Panels -/

/-- A finished drawing is a panel with the box of its page. -/
instance : ToPanel Canvas.Drawn Rat where
  toPanel name d := { name, body := [d.elem], lo := d.lo, hi := d.hi }

/-- A plot is the panel of its drawing. -/
instance : ToPanel Plot.Figure Rat := ⟨fun name f => Picture.panel name f.drawn⟩

/-- A plane figure is the panel of its drawing. -/
instance : ToPanel Plane.Figure Rat := ⟨fun name f => Picture.panel name f.drawn⟩

/-- A laid-out graph is the panel of its drawing in the default style; `Graph.Layout.drawn` takes
another style. -/
instance : ToPanel Graph.Layout Rat := ⟨fun name l => Picture.panel name l.drawn⟩

end PILean
