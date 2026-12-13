/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Data.HashMap
import PILean.Picture.Faithful
import PILean.Picture.Boolean
import PILean.Picture.Region
import PILean.Picture.Theme

/-!
# The places of a picture on the page

The first step of the drawing of a picture. The resolved picture (`Picture.resolve`) has exact
positions: a point of the picture and an offset on the page. A layout (`Layout`) gives the length
of a world unit in points, and `Layout.place` gives the point of the page of an exact position:

`place p = unit · p.world + p.page`.

The page has its lengths in points and `y` up, as the offsets of a position have.

**The agreement of the drawing with the resolution.** `Picture.placed` is the resolved picture
with every exact position mapped by `Layout.place`, and with nothing else changed
(`ResolvedOf.map`). The modules that draw a picture read only this value. So:

* every exact location of a mark is drawn at `Layout.place` of its resolved position
  (`Picture.placed_marks`, `Picture.placed_locs`, `Picture.placed_center?`,
  `Picture.placed_pathOf?`);
* the transformation of the scopes of a mark (`Mark.frame`) is not applied to an exact location:
  `Layout.place` does not have it (`Picture.placed_frame` states that the frame is kept as it is,
  for the locations that are left to the renderer).

These statements are about the places that the drawing starts from. That the written file has an
outline through those places is tested (`PILeanTest.PictureRender`), not proved.

A location that is left to the renderer (`LocOf.deferred`) is evaluated in floating point by
`OnPage.coord`, in the transformation of its frame, by the rules of `Coord.run`. No theorem speaks
about such a point.

## Main definitions

* `Approx`: a number of the field of a picture as a floating-point number.
* `Layout`, `Layout.place`, `Placed`, `Picture.placed`.
* `NodeGeom`, `NodeGeom.anchor`, `NodeGeom.border`, `NodeGeom.outline`: a node on the page.
* `OnPage`, `OnPage.coord`, `OnPage.loc`, `OnPage.frame`: the evaluation of the locations that
  are left to the renderer.
* `Impl.segCmds`, `OnPage.outline`: the outline on the page of a resolved path.

## Main results

* `Picture.placed_marks`, `Picture.placed_locs`, `Picture.placed_frame`,
  `Picture.placed_center?`, `Picture.placed_pathOf?`.
-/

namespace PILean.Picture

open PILean.Exact Impl

/-- A number of the field of a picture as a floating-point number, for the drawing. -/
class Approx (K : Type) where
  /-- The floating-point number nearest to the number, or near it. -/
  approx : K → Float

instance : Approx Rat := ⟨toFloat⟩

instance {d : Nat} : Approx (QSqrt d) := ⟨fun x => toFloat x.a + toFloat x.b * d.toFloat.sqrt⟩

instance : Approx Float := ⟨id⟩

export Approx (approx)

/-- A layout: the length in points of one world unit. -/
structure Layout where
  /-- The length of a world unit. -/
  unit : Float
  deriving Inhabited, Repr

/-- The point of the page (in points, `y` up) of an exact position: its world point times the
unit, moved by its offset on the page. It is the only way from an exact position to the page. -/
def Layout.place {K : Type} [Approx K] (L : Layout) (p : Pos K) : Point :=
  ⟨L.unit * approx p.world.1 + toFloat p.page.1, L.unit * approx p.world.2 + toFloat p.page.2⟩

/-- A location of a placed picture: a point of the page, or a coordinate left to the renderer. -/
abbrev PLoc (K : Type) := LocOf Point K

/-- A mark of a placed picture. -/
abbrev PlacedMark (K : Type) := MarkOf Point NodeBox K

/-- A placed picture: the resolved picture with every exact position made a point of the page. -/
abbrev Placed (K : Type) := ResolvedOf Point NodeBox K

/-- The picture placed on the page by the measure `m` and the layout `L`: its resolved form with
every exact position mapped by `Layout.place`. -/
def placed {K : Type} [Scalar K] [Approx K] (pic : Picture K) (m : Measure)
    (L : Layout) : Placed K := (pic.resolve m).map L.place id

section Agreement

variable {K : Type}

/-- The marks of the placed picture are the marks of the resolved picture, in order, each with
its exact positions mapped by `Layout.place` and nothing else changed. -/
theorem placed_marks [Scalar K] [Approx K] (pic : Picture K) (m : Measure) (L : Layout) :
    (pic.placed m L).marks = (pic.resolve m).marks.map (·.map L.place id) := rfl

/-- The locations of a placed mark are the locations of the resolved mark, each exact position
at its place on the page: an exact location `p` is `Layout.place p`, and a location left to the
renderer is as resolution left it. -/
theorem placed_locs [Approx K] (L : Layout) (mk : Mark K) :
    (mk.map L.place id).shape.locs = mk.shape.locs.map (LocOf.map L.place) :=
  Mark.ShapeOf.locs_map ..

/-- The place of an exact location is `Layout.place` of its position. -/
theorem placed_exact [Approx K] (L : Layout) (p : Pos K) :
    (LocOf.exact p : Loc K).map L.place = .exact (L.place p) := rfl

/-- A placed mark keeps the transformation of its scopes as resolution gave it, with its id, its
style and its groups: placement applies the transformation to nothing. -/
theorem placed_frame [Approx K] (L : Layout) (mk : Mark K) :
    (mk.map L.place id).frame = mk.frame ∧ (mk.map L.place id).id = mk.id ∧
      (mk.map L.place id).style = mk.style ∧ (mk.map L.place id).groups = mk.groups :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The center of a node or the point of a coordinate, read back from the placed picture, is its
resolved location at its place. -/
theorem placed_center? [Scalar K] [Approx K] (pic : Picture K) (m : Measure) (L : Layout)
    (id : String) :
    (pic.placed m L).center? id = ((pic.resolve m).center? id).map (LocOf.map L.place) :=
  ResolvedOf.center?_map ..

/-- A named path, read back from the placed picture, is its resolved path with each exact
position at its place. -/
theorem placed_pathOf? [Scalar K] [Approx K] (pic : Picture K) (m : Measure) (L : Layout)
    (id : String) :
    (pic.placed m L).pathOf? id =
      ((pic.resolve m).pathOf? id).map (·.map (LocOf.map L.place)) :=
  ResolvedOf.pathOf?_map ..

end Agreement

/-! ### Paths of points of the page -/

/-- The commands of the segment `s` of points of the page (`y` up), from the current point `cur`
of a subpath that started at `start`, and the two points after it. -/
def Impl.segCmds (s : Seg Point) (cur start : Point) : Array OutlineCmd × Point × Point :=
  match s with
  | .move c => (#[.move c], c, c)
  | .line c => (#[.line c], c, start)
  | .hv c => (#[.line ⟨c.x, cur.y⟩, .line c], c, start)
  | .vh c => (#[.line ⟨cur.x, c.y⟩, .line c], c, start)
  | .quad c1 c => (#[.quad c1 c], c, start)
  | .cubic c1 c2 c => (#[.cubic c1 c2 c], c, start)
  | .conic c1 c w => (Curve.conic cur c1 c (toFloat w), c, start)
  | .bend c t => (#[.quad (cur.mid c + ((2 * toFloat t) * Curve.perp (c - cur))) c], c, start)
  | .outIn c o i loose =>
    let d := (c - cur).norm * 0.3915 * toFloat loose
    let uo := FloatField.unit o
    let ui := FloatField.unit i
    (#[.cubic (cur + (d * (⟨uo.1, uo.2⟩ : Point))) (c + (d * (⟨ui.1, ui.2⟩ : Point))) c], c, start)
  | .arc o to ccw =>
    let (cmds, e) := Curve.arcToward o cur to ccw
    (cmds, e, start)
  | .arcBy o sweep =>
    let cmds := Curve.arcBy o cur sweep
    let e := match cmds.back? with
      | some (.cubic _ _ e) => e
      | _ => cur
    (cmds, e, start)
  | .circle o c ccw => (Curve.circle o c ccw, c, c)
  | .ellipse o a b => (Curve.ellipse o a b, a, a)
  | .close => (#[.close], start, start)

/-- The outline of segments of points of the page. A path that does not start with a `move`
starts at the origin. -/
def Impl.segsOutline (ss : List (Seg Point)) : Outline := Id.run do
  let mut cmds : Array OutlineCmd := #[]
  let mut cur : Point := ⟨0, 0⟩
  let mut start : Point := ⟨0, 0⟩
  for s in ss do
    let (cs, c, st) := segCmds s cur start
    cmds := cmds ++ cs
    cur := c
    start := st
  return ⟨cmds⟩

/-- The fill rule of the rasterizer for a fill rule of a picture. -/
def FillRule.raster : FillRule → Raster.FillRule
  | .nonzero => .nonZero
  | .evenOdd => .evenOdd

/-! ### Nodes on the page -/

/-- A node on the page: its center, the half sizes and the lines of its box in points, its
outline, and the room around its outline at which a path that is attached to it ends. -/
structure NodeGeom where
  /-- The center. -/
  center : Point := ⟨0, 0⟩
  /-- The half width. -/
  hw : Float := 0
  /-- The half height. -/
  hh : Float := 0
  /-- The height of the center above the baseline of the text. -/
  axis : Float := 0
  /-- The height of the anchor `mid` above the center. -/
  mid : Float := 0
  /-- The half width of the text alone. -/
  textHalf : Float := 0
  /-- The outline. -/
  shape : NodeShape := .plain
  /-- The room between the outline and what is attached to it. -/
  grow : Float := 0
  deriving Inhabited, Repr

namespace NodeGeom

/-- The node of a measured box at a center. -/
def ofBox (center : Point) (b : NodeBox) (shape : NodeShape) (grow : Float := 0) : NodeGeom :=
  { center, hw := toFloat b.halfWidth, hh := toFloat b.halfHeight, axis := toFloat b.axis,
    mid := toFloat b.mid, textHalf := toFloat b.textHalfWidth, shape, grow }

/-- A point of the box: fractions of its half sizes from the center, plus an offset. -/
def boxPt (g : NodeGeom) (b : BoxPt) : Point :=
  ⟨g.center.x + toFloat b.fx * g.hw + toFloat b.dx, g.center.y + toFloat b.fy * g.hh + toFloat b.dy⟩

/-- The outline of the node on the page, made larger by `by_` points on every side. -/
def outline (shapes : List (String × ShapeDef)) (g : NodeGeom) (by_ : Float := 0) : Outline :=
  let c := g.center
  let w := g.hw + by_
  let h := g.hh + by_
  match g.shape with
  | .circle | .dot => ⟨Curve.circle c ⟨c.x + w, c.y⟩⟩
  | .ellipse => ⟨Curve.ellipse c ⟨c.x + w, c.y⟩ ⟨c.x, c.y + h⟩⟩
  | .diamond _ =>
    ⟨#[.move ⟨c.x + w, c.y⟩, .line ⟨c.x, c.y + h⟩, .line ⟨c.x - w, c.y⟩, .line ⟨c.x, c.y - h⟩,
      .close]⟩
  | .rounded r => Outline.roundedRect (c.x - w) (c.y - h) (2 * w) (2 * h) (toFloat r + by_)
  | .named n =>
    match shapes.lookup n with
    | some d => segsOutline (d.outline.map (·.map g.boxPt))
    | none => Outline.rect (c.x - w) (c.y - h) (2 * w) (2 * h)
  | .plain | .rect | .point => Outline.rect (c.x - w) (c.y - h) (2 * w) (2 * h)

/-- The point where the ray from the center of the node toward `toward` leaves its outline, made
larger by the room of the node. The center for a ray without a direction. -/
def border (shapes : List (String × ShapeDef)) (g : NodeGeom) (toward : Point) : Point :=
  let d := toward - g.center
  let a := g.hw + g.grow
  let b := g.hh + g.grow
  if !((d.norm > 1e-9) && a > 0 && b > 0) then g.center
  else
    let rectT := 1 / max (d.x.abs / a) (d.y.abs / b)
    match g.shape with
    | .circle | .dot => g.center + (a * Curve.unit d)
    | .ellipse => g.center + ((1 / ((d.x / a) * (d.x / a) + (d.y / b) * (d.y / b)).sqrt) * d)
    | .diamond _ => g.center + ((1 / (d.x.abs / a + d.y.abs / b)) * d)
    | .point => g.center
    | .plain | .rect => g.center + (rectT * d)
    | .rounded _ | .named _ =>
      let far := g.center + ((4 * (a + b) + 1) * Curve.unit d)
      let ray : Outline := ⟨#[.move g.center, .line far]⟩
      match (Intersect.meets ray (g.outline shapes g.grow) 0.002).back? with
      | some p => p
      | none => g.center + (rectT * d)

/-- The anchor `a` of the node on the page. An anchor that the box gives is the center moved by
its offset (as `anchorOffset?` gives it); an anchor on a curved outline is the point of the
outline in its direction. -/
def anchor (shapes : List (String × ShapeDef)) (g : NodeGeom) (a : Anchor) : Point :=
  let c := g.center
  let rectangular := match g.shape with
    | .plain | .rect | .rounded _ | .named _ | .point => true
    | _ => false
  let side := fun (x y : Float) => (⟨c.x + x, c.y + y⟩ : Point)
  let level := fun (y : Float) (sign : Float) =>
    if rectangular then side (sign * g.hw) y
    else
      let far : Point := ⟨c.x + sign * (4 * (g.hw + g.hh) + 1), c.y + y⟩
      let ray : Outline := ⟨#[.move ⟨c.x, c.y + y⟩, .line far]⟩
      ((Intersect.meets ray (g.outline shapes) 0.002).back?).getD (side (sign * g.hw) y)
  match a with
  | .center => c
  | .north => side 0 g.hh
  | .south => side 0 (-g.hh)
  | .east => side g.hw 0
  | .west => side (-g.hw) 0
  | .base => side 0 (-g.axis)
  | .mid => side 0 g.mid
  | .text => side (-g.textHalf) (-g.axis)
  | .baseWest => level (-g.axis) (-1)
  | .baseEast => level (-g.axis) 1
  | .midWest => level g.mid (-1)
  | .midEast => level g.mid 1
  | .angle t =>
    let u := FloatField.unit t
    { g with grow := 0 }.border shapes ⟨c.x + u.1, c.y + u.2⟩
  | .named n =>
    match g.shape with
    | .named s =>
      (((shapes.lookup s).bind fun d => d.anchors.lookup n).map g.boxPt).getD c
    | _ => c
  | .northEast | .southEast | .southWest | .northWest =>
    let (fx, fy) : Float × Float := match a with
      | .northEast => (1, 1) | .southEast => (1, -1) | .southWest => (-1, -1) | _ => (-1, 1)
    if rectangular then side (fx * g.hw) (fy * g.hh)
    else match g.shape with
      | .diamond _ => side (fx * g.hw / 2) (fy * g.hh / 2)
      | _ => { g with grow := 0 }.border shapes (side (fx * g.hw) (fy * g.hh))

end NodeGeom

/-! ### Locations left to the renderer -/

/-- What the evaluation of a location that is left to the renderer reads: the layout, the names
of the placed picture, and the nodes and the outlines of the paths that are placed already, by
their ids. -/
structure OnPage (K : Type) where
  /-- The layout. -/
  L : Layout
  /-- What the ids stand for. -/
  names : Trie (EntryOf Point NodeBox K) := .nil
  /-- The node shapes of the picture. -/
  shapes : List (String × ShapeDef) := []
  /-- The nodes and the fitted boxes on the page. -/
  nodes : Std.HashMap String NodeGeom := {}
  /-- The outlines of the paths on the page. -/
  paths : Std.HashMap String Outline := {}
  /-- The depth to which the evaluation of a location follows names and the steps of frames.
  The drawing sets it from the longest frame of the picture. A location that needs more has no
  point, which is an error of the drawing: nothing is drawn at a wrong place. -/
  depth : Nat := 256

section Eval

variable {K : Type} [Scalar K] [Approx K]

/-- The point of a pair of numbers of the field. -/
def Impl.pointOf (p : K × K) : Point := ⟨approx p.1, approx p.2⟩

/-- The affine map of a step that is not an `origin` step, in floating point. -/
def Impl.stepAffine : Xform.Step K → Affine
  | .shift v => Affine.translate (approx v.1) (approx v.2)
  | .scale sx sy => Affine.scale (approx sx) (approx sy)
  | .rotate t o =>
    let u := FloatField.unit t
    let c := pointOf o
    let rot : Affine := { a := u.1, b := u.2, c := -u.2, d := u.1 }
    ((Affine.translate c.x c.y).comp rot).comp (Affine.translate (-c.x) (-c.y))
  | .reflect p q =>
    let a := pointOf p
    let v := pointOf q - a
    let n := Curve.dot v v
    if !(n > 0) then Affine.id
    else
      let diag := (v.x * v.x - v.y * v.y) / n
      let off := 2 * v.x * v.y / n
      let l : Affine := { a := diag, b := off, c := off, d := -diag }
      ((Affine.translate a.x a.y).comp l).comp (Affine.translate (-a.x) (-a.y))
  | .matrix a b c d => { a := approx a, b := approx b, c := approx c, d := approx d }
  | .origin _ => Affine.id

mutual

/-- The point of the page of the coordinate `c`, whose world points are in the coordinates of the
map `F` to the page: the rules of `Coord.run`, in floating point. A name gives its place as it
is placed. `none` for a name that has no place, and when the depth `fuel` is used up. -/
def OnPage.coord (g : OnPage K) : Nat → Affine → Coord K → Option Point
  | 0, _, _ => none
  | fuel + 1, F, c =>
    match c with
    | .pt p => some (F.apply (pointOf p))
    | .anchor n a =>
      match g.nodes[n]? with
      | some nd => some (nd.anchor g.shapes a)
      | none =>
        match g.names.find? (keyOf n) with
        | some (.coord l) => g.loc fuel l
        | _ => none
    | .border n toward =>
      match g.nodes[n]? with
      | some nd => (g.coord fuel F toward).map (nd.border g.shapes)
      | none =>
        match g.names.find? (keyOf n) with
        | some (.coord l) => g.loc fuel l
        | _ => none
    | .shift c v => (g.coord fuel F c).map (· + F.applyVector (pointOf v))
    | .nudge c d => (g.coord fuel F c).map (· + ⟨toFloat d.1, toFloat d.2⟩)
    | .between a b t =>
      match g.coord fuel F a, g.coord fuel F b with
      | some p, some q => some (p.lerp q (toFloat t))
      | _, _ => none
    | .corner a b =>
      match g.coord fuel F a, g.coord fuel F b with
      | some p, some q => some ⟨p.x, q.y⟩
      | _, _ => none
    | .polar c r t =>
      let u := FloatField.unit t
      (g.coord fuel F c).map (· + F.applyVector ⟨approx r * u.1, approx r * u.2⟩)
    | .foot p a b =>
      match g.coord fuel F p, g.coord fuel F a, g.coord fuel F b with
      | some p, some a, some b =>
        let v := b - a
        let n := Curve.dot v v
        if n > 0 then some (a + ((Curve.dot (p - a) v / n) * v)) else none
      | _, _, _ => none
    | .lineMeet a b c d =>
      match g.coord fuel F a, g.coord fuel F b, g.coord fuel F c, g.coord fuel F d with
      | some a, some b, some c, some d =>
        let r := b - a
        let s := d - c
        let den := Curve.cross r s
        if den.abs > 1e-300 then some (a + ((Curve.cross (c - a) s / den) * r)) else none
      | _, _, _, _ => none
    | .meet p q k =>
      match g.paths[p]?, g.paths[q]? with
      | some op, some oq => (Intersect.meets op oq 0.0005)[k]?
      | _, _ => none
    | .along path t =>
      match g.paths[path]? with
      | some o =>
        (Curve.subs o)[0]?.map fun s =>
          let t := toFloat (if t < 0 then 0 else if t > 1 then 1 else t)
          (s.pointAt (t * s.length)).1
      | none => none

/-- The point of the page of a location: its place when it is exact, and the evaluation of its
coordinate in its frame when it is left to the renderer. `none` for a location that has a
problem. -/
def OnPage.loc (g : OnPage K) : Nat → PLoc K → Option Point
  | _, .exact p => some p
  | 0, .deferred .. => none
  | fuel + 1, .deferred why c frame =>
    if why == .unresolved then none
    else (g.frame fuel frame.steps).bind fun F => g.coord fuel F c

/-- The map from the coordinates of a frame to the page, for the steps of the frame in their
order (the first step is applied first, so the steps after a step are those of the scopes
around it). An `origin` step is the last step of its scope (`fullSteps`): it puts the origin at
the place of its coordinate, which is in the coordinates of the steps after it, and it keeps
the linear part of those steps. `none` when the depth `fuel` is used up before the last step, or
when the coordinate of an `origin` step has no point. -/
def OnPage.frame (g : OnPage K) : Nat → List (Xform.Step K) → Option Affine
  | _, [] => some (Affine.scale g.L.unit g.L.unit)
  | 0, _ => none
  | fuel + 1, s :: outer =>
    match g.frame fuel outer with
    | none => none
    | some F =>
      match s with
      | .origin c => (g.coord fuel F c).map fun p => { F with e := p.x, f := p.y }
      | s => some (F.comp (stepAffine s))

end

/-- The point of the page of a location, to the depth of `g`. -/
def OnPage.point (g : OnPage K) (l : PLoc K) : Option Point := g.loc g.depth l

/-- The segments of points of the page of the resolved segments `ss`, from the current point
`cur` of a subpath that started at `start`; `none` when a location has no point. A curved
segment that the transformation of its scope does not carry to its kind (`Reason.frame`) is
built in the coordinates of its frame and carried to the page as cubic curves. -/
def OnPage.segs (g : OnPage K) : List (Seg (PLoc K)) → Point → Point → Option (List (Seg Point))
  | [], _, _ => some []
  | s :: ss, cur, start =>
    match s.traverse g.point with
    | none => none
    | some sp =>
      let framed : Option Affine := match s.coords.head? with
        | some (.deferred .frame _ frame) => g.frame g.depth frame.steps
        | _ => none
      let (here, cur', start') : List (Seg Point) × Point × Point :=
        match framed.bind (fun F => F.inverse?.map (F, ·)) with
        | some (F, Fi) =>
          let (cmds, _, _) := segCmds (sp.map Fi.apply) (Fi.apply cur) (Fi.apply start)
          let segs := cmds.toList.map fun c => match c.transform F with
            | .move p => Seg.move p
            | .line p => Seg.line p
            | .quad c p => Seg.quad c p
            | .cubic c1 c2 p => Seg.cubic c1 c2 p
            | .close => Seg.close
          let (_, c, st) := segCmds sp cur start
          (segs, c, st)
        | none =>
          let (_, c, st) := segCmds sp cur start
          ([sp], c, st)
      (g.segs ss cur' start').map (here ++ ·)

/-- A bent edge between two nodes: one bent segment from a cut at the border of a node to a cut
at the border of another. Each end is where the curve itself leaves its node: the cut is toward
the control point of the curve, not toward the center of the other node. The control point is
that of the bend between the two cuts (`Seg.bend`), so the cuts and the control point depend on
each other: they are found by four steps from the cuts toward the centers, which is enough for
the page. `none` for other segments. -/
def OnPage.bentEdge? (g : OnPage K) : List (Seg (PLoc K)) → Option (List (Seg Point))
  | [.move (.deferred .border (.border a _) _), .bend (.deferred .border (.border b _) _) t] =>
    match g.nodes[a]?, g.nodes[b]? with
    | some na, some nb =>
      let control := fun (a b : Point) => a.mid b + ((2 * toFloat t) * Curve.perp (b - a))
      let (a, b) := (List.range 4).foldl (fun (ab : Point × Point) _ =>
          let c := control ab.1 ab.2
          (na.border g.shapes c, nb.border g.shapes c))
        (na.border g.shapes nb.center, nb.border g.shapes na.center)
      some [.move a, .quad (control a b) b]
    | _, _ => none
  | _ => none

/-- The path of points of the page of a resolved path; `none` when a location has no point. -/
def OnPage.pagePath (g : OnPage K) : Path (PLoc K) → Option (Path Point)
  | .segs ss r =>
    match g.bentEdge? ss with
    | some bent => some (.segs bent r)
    | none => (g.segs ss ⟨0, 0⟩ ⟨0, 0⟩).map (.segs · r)
  | .ofName n => some (.ofName n)
  | .op o p q =>
    match g.pagePath p, g.pagePath q with
    | some p, some q => some (.op o p q)
    | _, _ => none

end Eval

/-- The operation on regions of a Boolean operation of a path. -/
def BoolOp.region : BoolOp → Region.Op
  | .union => .union
  | .inter => .inter
  | .diff => .diff
  | .xor => .xor

/-- The outline on the page, with its fill rule, of a path of points of the page:

* segments are drawn as they are;
* the outline of a named element is the outline of the path, or the border of the node, as it is
  placed (`paths`, `nodes`);
* a Boolean operation is drawn by the outline that `Path.outline?` gives for it in floating
  point (two disks, two convex polygons), and in every other case by `Region.combine?`.

`none` when a Boolean operation has operands of more sides than `Region.maxSides`. -/
def Impl.pathOutline (shapes : List (String × ShapeDef)) (nodes : Std.HashMap String NodeGeom)
    (paths : Std.HashMap String Outline) : Path Point → Option (Outline × Raster.FillRule)
  | .segs ss r => some (segsOutline ss, r.raster)
  | .ofName n =>
    match paths[n]?, nodes[n]? with
    | some o, _ => some (o, .nonZero)
    | none, some nd => some (nd.outline shapes, .nonZero)
    | none, none => some ({}, .nonZero)
  | .op o p q =>
    let pair := fun (x : Point) => ((x.x, x.y) : Float × Float)
    let exact : Option (Path Point) :=
      ((Path.op o p q).map pair).outline?.map (·.map fun (x : Float × Float) => ⟨x.1, x.2⟩)
    match exact with
    | some (.segs ss r) => some (segsOutline ss, r.raster)
    | _ =>
      match pathOutline shapes nodes paths p, pathOutline shapes nodes paths q with
      | some (a, ra), some (b, rb) =>
        (Region.combine? o.region a b ra rb).map fun out => (out, Raster.FillRule.nonZero)
      | _, _ => none

/-- The outline on the page, with its fill rule, of a resolved path; `none` when a location has
no point, and when a Boolean operation has too many sides. -/
def OnPage.outline {K : Type} [Scalar K] [Approx K] (g : OnPage K) (p : Path (PLoc K)) :
    Option (Outline × Raster.FillRule) :=
  (g.pagePath p).bind (pathOutline g.shapes g.nodes g.paths)

end PILean.Picture
