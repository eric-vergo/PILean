/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Animation
import PILean.Scene.Drawn
import PILean.Scene.Track

/-!
# A scene as one animated SVG file

`Scene.web` writes a scene as one SVG file that plays by itself: SMIL animations on one clock that
starts at 0 s, no script, nothing fetched. The file shows `Scene.at t` at every time `t` of the
scene, to within a small part of a pixel, in the light and in the dark theme.

**How it is made.** The scene is drawn at many times (`Stage.at`). The items of the drawings are
matched by their keys, so that each shape of the file stands for one shape of the scene through
time. For each property of a shape, the writer looks for the form that the browser can interpolate
from few key frames and that is the drawing at all tested times (`fit`):

* a **move** is a translation, a **turn** a rotation about a center, each an `animateTransform` in
  a group of its own; shapes that move alike share the groups. A text that stays upright while its
  object turns turns back about its own center;
* a **scaling**, a **linear map** or any other change of an outline is an animation of its path
  data. It is linear in the progress of a scaling or of a linear map, and the widths of lines and
  the texts do not scale, as `Scene.at` has it;
* a **line that is drawn in part** is the whole line with a dash that moves (`pathLength`,
  `stroke-dashoffset`); a dashed line in part is its path data;
* a **fade** is an opacity, of the shape or, for a scope, of its group as a whole;
* a **paint** is the shape in the new color over the shape in the old one, the upper one fading in;
  a group around the two has their opacity. So the file has no color animation, and one file has
  both themes;
* a change of **layer**, and every other change of the list of shapes, is two shapes at two places
  of the file of which one is shown at a time;
* the **camera** is a scaling about the center of the page and a translation inside it, around
  everything.

What no such form gives (a place on a curve, a function of time, an element that depends on others)
is **sampled**: key frames close enough that the straight line between two of them is within the
tolerance (`WebOptions.tolerance`). `WebData.sampled` lists the objects.

**Colors.** A shape has its light color as an attribute and a class that says the role of the
color, or the two colors; the style sheet of the file has the dark color of each class. It applies
under `prefers-color-scheme: dark` and under `data-theme="dark"` on the root of the page, and
`data-theme="light"` keeps the light colors. The names of classes are made of their colors, so
that two files in one page agree.

**The cycle.** The scene plays from 0 to its duration. A scene that loops with a cut starts again
there; with a crossfade, its picture fades out and the first one fades in during the seam. A scene
that does not loop plays once and stays on its last picture (`fill="freeze"`); a page with a player
offers to play it again. Under `prefers-reduced-motion: reduce` the file shows its poster, a still: the
picture at `Scene.poster`, by default the last one that is not empty.

**Seams for other parts.** A morph and a change of formula are what `Scene.at` draws between their
ends: `PILean.Scene.morphElem`, now a crossfade, is the one function to replace. The camera is read
from the view of the picture at each time, so a camera that follows an object needs nothing here
beyond the view that `Scene.at` gives.

## Main definitions

* `Scene.web`: the file and what a page needs with it (`WebData`), or why there is none.
* `WebData.svg`, `WebData.live`: the file, and the file without its poster, for a page that has a
  player.
* `WebData.pauses`, `WebData.poster`: the pause points with their captions and stills, the poster.
* `WebOptions`: the themes, the text engine, the prefix of ids, the tolerance.
-/

namespace PILean.Scene

open Picture Picture.Impl Canvas Svg Anim

/-! ### The state of the writer -/

/-- What the writer has gathered. -/
structure Writer where
  /-- The drawings and the texts. -/
  memory : Memory
  /-- The clip paths and the gradients. -/
  defs : Array Node := #[]
  /-- The number of the next of them. -/
  next : Nat := 0
  /-- The classes of colors: the property that each sets, and the color. -/
  hues : Std.HashMap String (String × Hue) := {}
  /-- The names of the classes, in the order found. -/
  names : Array String := #[]
  /-- The objects of which some property is sampled. -/
  sampled : Array String := #[]

/-- The writer as a computation. -/
abbrev Write := StateM Writer

section Read

variable {K : Type} [Scalar K] [Approx K]

/-- The scene drawn at the time `t`. -/
def drawnAt (st : Stage K) (t : Rat) : Write Drawn :=
  modifyGet fun w =>
    let memory := w.memory
    let w := { w with memory := { engine := memory.engine } }
    let (d, memory) := (st.at t).run memory
    (d, { w with memory })

/-- The shape with the path `path` at the time `t`. -/
def leafAt (st : Stage K) (path : String) (t : Rat) : Write (Option Leaf) := do
  match (← drawnAt st t).index[path]? with
  | some (.leaf _ l) => return some l
  | _ => return none

/-- The group with the path `path` at the time `t`. -/
def knotAt (st : Stage K) (path : String) (t : Rat) : Write (Option Knot) := do
  match (← drawnAt st t).index[path]? with
  | some (.knot _ k _) => return some k
  | _ => return none

end Read

/-! ### The intervals of the cycle -/

/-- An interval of the cycle in which the list of shapes does not change and no clip starts, ends
or has a knot of its rate. -/
structure Interval where
  /-- The start, in seconds. -/
  u : Rat
  /-- The end. -/
  v : Rat
  /-- The time that stands for the start: a moment after it, so that a jump at the start is over. -/
  left : Rat
  /-- The time that stands for the end. -/
  right : Rat
  /-- True if the file rests on the picture at `left`. -/
  still : Bool := false
  deriving Inhabited, Repr

/-- The times at which the scene can change its course: its boundaries, and the knots of the rates
of its clips. -/
def courseTimes {K : Type} (s : Scene K) : List Rat :=
  boundariesOf s.dur (s.cues.flatMap fun q =>
    [q.start, q.stop] ++ match q.run? with
      | some r => r.rate.knots.map fun k => r.start + r.dur * k.time
      | none => match q.clip with
        | .motion _ m => m.keys.map (q.start + ·)
        | _ => [])

/-- The seconds between the start of an interval and the time that stands for it. -/
def moment : Rat := 1 / 8388608

/-- The precision, in seconds, with which a change of the list of shapes inside a clip is found. -/
def switchPrecision : Rat := 1 / 16384

/-- The time at which the last picture gives way to the first one, and the length of the cycle. A
scene that does not loop ends its only cycle with its last picture. A scene of no duration has a
still file and no cycle. -/
def webClock {K : Type} (s : Scene K) : Rat × Rat :=
  let d := s.dur
  if d ≤ 0 then (0, 0) else
  match s.loop with
  | some (.crossfade c) => (d + max c 0 / 2, d + max c 0)
  | some .cut | none => (d, d)

section Intervals

variable {K : Type} [Scalar K] [Approx K]

/-- The time in `[lo, hi]` at which the list of shapes stops being the one at `lo`, between two
times that are close to each other. -/
def switchTime (st : Stage K) (h : UInt64) : Nat → Rat → Rat → Write (Rat × Rat)
  | 0, lo, hi => return (lo, hi)
  | n + 1, lo, hi => do
    if hi - lo ≤ switchPrecision then return (lo, hi)
    let mid := (lo + hi) / 2
    if (← drawnAt st mid).shape == h then switchTime st h n mid hi
    else switchTime st h n lo mid

/-- How long the file shows the picture at the start of a clip when the picture a moment later has
other shapes (the tip of an arrow that starts to be drawn): a player that stands at that time then
shows the picture there. -/
def startRest : Rat := 1 / 20000

/-- The intervals of the span from `u` to `v` of the scene, in which no clip starts or ends, found
by the drawings at the start, at the times `inner` and at the end. -/
def intervalsBy (st : Stage K) (u v : Rat) (inner : List Rat) : Write (Array Interval) := do
  let ε := min moment ((v - u) / 16)
  let mut out : Array Interval := #[]
  let mut start := u
  let mut left := u + ε
  let mut prev := u + ε
  let first ← drawnAt st prev
  let mut h := first.shape
  if (← drawnAt st u).seen != first.seen && startRest < v - u then
    out := out.push { u, v := u + startRest, left := u, right := u, still := true }
    start := u + startRest
    left := start
  for t in inner ++ [v - ε] do
    let h' := (← drawnAt st t).shape
    -- every change between the two times, one after the other
    for _ in [0:64] do
      if h' == h then break
      let (a, b) ← switchTime st h 64 prev t
      if start < a then out := out.push { u := start, v := a, left, right := a }
      start := max start a
      left := b
      prev := b
      h := (← drawnAt st b).shape
    prev := t
    h := h'
  return out.push { u := start, v := v, left, right := v - ε }

/-- The intervals of the span from `u` to `v` of the scene, in which no clip starts or ends. Where
the list of shapes changes, it is followed closely, so that a shape that is there for a short time
is not missed. -/
def intervalsOf (st : Stage K) (u v : Rat) : Write (Array Interval) := do
  let coarse ← intervalsBy st u v ((testFractions (v - u)).map (u + (v - u) * ·))
  if (coarse.filter (!·.still)).size ≤ 1 then return coarse
  let n := max 8 (min 1024 ((v - u) * 256).ceil.toNat)
  intervalsBy st u v ((List.range (n - 1)).map fun (i : Nat) => u + (v - u) * ((i : Rat) + 1) / n)

/-- The intervals of the cycle of the file. -/
def intervals (st : Stage K) : Write (Array Interval) := do
  let s := st.scene
  let d := st.prep.dur
  let (turn, cycle) := webClock s
  let mut out : Array Interval := #[]
  for (u, v) in spansOf (courseTimes s) do
    if u < v then out := out ++ (← intervalsOf st u v)
  -- the last picture: until it gives way to the first one or, when the scene does not loop, from
  -- the end on, where a clip of no duration may still change it
  if d < turn || s.loop.isNone then
    out := out.push { u := d, v := turn, left := d, right := d, still := true }
  if turn < cycle then
    out := out.push { u := turn, v := cycle, left := 0, right := 0, still := true }
  return out

end Intervals

/-! ### Tracks over the cycle -/

/-- What all tracks of a file read. -/
structure Course (K : Type) where
  /-- The scene. -/
  stage : Stage K
  /-- The intervals of the cycle. -/
  ivs : Array Interval
  /-- The clips that have a rate. -/
  runs : List Run
  /-- The length of the cycle. -/
  cycle : Rat
  /-- Whether the file plays one cycle and stays at its end. -/
  once : Bool
  /-- The tolerance of a track of positions, in the pixels of the file. -/
  tol : Float
  /-- The decimals of a coordinate. -/
  decimals : Nat

/-- The intervals in which an item is shown, by their places. -/
abbrev Shown := Array Bool

section Tracks

variable {K : Type}

/-- The spans of a quantity over the cycle: in each interval that `shown` has, the fit of `get`; no
value in the others. -/
def Course.track (c : Course K) (shown : Shown) (tol : Float) (get : Rat → Write (Option Vec)) :
    Write (Array Span) := do
  let mut out : Array Span := #[]
  for h : i in [0:c.ivs.size] do
    let iv := c.ivs[i]
    if !shown.getD i false then out := out.push ⟨iv.u, iv.v, none, none, .linear⟩
    else if iv.still then
      let x ← get iv.left
      out := out.push ⟨iv.u, iv.v, x, x, .linear⟩
    else out := out ++ (← fit get tol c.runs 16 iv.u iv.v iv.left iv.right)
  return settle (tol / 2) out

/-- True if the spans have a run of straight pieces that follows a curve: three in a row that
change, none of them eased, inside one interval. -/
def Course.follows (c : Course K) (spans : Array Span) : Bool :=
  c.ivs.any fun iv =>
    let inner := spans.filter fun s => iv.u ≤ s.t0 && s.t1 ≤ iv.v
    3 ≤ (inner.filter fun s => match s.x0, s.x1 with
      | some a, some b => !Vec.near 1e-9 a b
      | _, _ => false).size && inner.any fun s => match s.ease with
        | .linear => true
        | _ => false

/-- The attribute `name` of the element `tag` with the values of `spans`: its attribute, and its
animation when it changes. -/
def Course.attribute (c : Course K) (name : String) (spans : Array Span) (write : Vec → String) :
    (String × String) × Array Node :=
  let k := keyFrames write spans
  match k.const? with
  | some v => ((name, v), #[])
  | none => ((name, k.first), #[k.animate c.cycle c.once "animate" #[("attributeName", name)]])

/-- The nodes in a group with the transformation `kind` whose values are `spans`; the nodes as they
are when the values are all `rest`. -/
def Course.carry (c : Course K) (kind : String) (rest : String → Bool) (spans : Array Span)
    (write : Vec → String) (nodes : Array Node) : Array Node :=
  let k := keyFrames write spans
  if k.keys.isEmpty || (k.const?.map rest).getD false then nodes
  else
    #[el "g" #[] (#[k.animate c.cycle c.once "animateTransform"
      #[("attributeName", "transform"), ("type", kind)]] ++ nodes)]

end Tracks

/-! ### Colors -/

/-- The name of the color among the roles of the themes, or `mix`. -/
def Hue.role (o : WebOptions) (c : Hue) : String :=
  let is := fun (r : Role) => o.light.color r == c.light && o.dark.color r == c.dark
  let n := max o.light.accents.size o.light.series.size
  let roles := [("page", Role.page), ("ink", .ink), ("faint", .faint)] ++
    (List.range n).map (fun k => (s!"accent{k}", Role.accent k)) ++
    (List.range n).map (fun k => (s!"series{k}", Role.series k)) ++
    o.light.named.map fun (m, _) => (safeToken m, Role.named m)
  ((roles.find? fun (_, r) => is r).map (·.1)).getD "mix"

/-- The attributes that paint the property `prop` (`fill`, `stroke`, `stop-color`) in the color. -/
def paintHue (o : WebOptions) (prop : String) (c : Hue) : Write (Array (String × String)) := do
  let hex := fun (x : Rgba) => (x.rgbHex.drop 1).toString ++
    (if x.a == 255 then "" else s!"-{x.a}")
  let name := s!"pilean-{prop}-{c.role o}-{hex c.light}-{hex c.dark}"
  modify fun w =>
    if w.hues.contains name then w
    else { w with hues := w.hues.insert name (prop, c), names := w.names.push name }
  return #[("class", name)] ++ hueAttrs prop c.light
where
  /-- The attributes of one color. -/
  hueAttrs (prop : String) (x : Rgba) : Array (String × String) :=
    #[(prop, x.rgbHex)] ++ if x.a == 255 then #[] else
      #[(if prop == "stop-color" then "stop-opacity" else prop ++ "-opacity",
        fmtNum (x.a.toNat.toFloat / 255) 3)]

/-- The declarations that paint the property `prop` in the color `x`. -/
def declare (prop : String) (x : Rgba) : String :=
  ";".intercalate ((paintHue.hueAttrs prop x).toList.map fun (k, v) => k ++ ":" ++ v)

/-! ### Shapes -/

/-- The points of an outline, one after the other. -/
def pointsOf (o : Outline) : Array Point := o.cmds.flatMap fun c => c.points.toArray

/-- The outline with the commands of `o` and the points `ps`. -/
def withPoints (o : Outline) (ps : Array Point) : Outline := Id.run do
  let mut i := 0
  let mut out : Array OutlineCmd := #[]
  let p := fun (k : Nat) => ps.getD k ⟨0, 0⟩
  for c in o.cmds do
    match c with
    | .move _ => out := out.push (.move (p i)); i := i + 1
    | .line _ => out := out.push (.line (p i)); i := i + 1
    | .quad .. => out := out.push (.quad (p i) (p (i + 1))); i := i + 2
    | .cubic .. => out := out.push (.cubic (p i) (p (i + 1)) (p (i + 2))); i := i + 3
    | .close => out := out.push .close
  return ⟨out⟩

/-- The points as numbers. -/
def vecOf (ps : Array Point) : Vec := ps.flatMap fun p => #[p.x, p.y]

/-- The numbers as points. -/
def pointsOfVec (v : Vec) : Array Point :=
  (Array.range (v.size / 2)).map fun i => ⟨v.getD (2 * i) 0, v.getD (2 * i + 1) 0⟩

/-- The mean of the points. -/
def meanPoint (ps : Array Point) : Point :=
  let n := max 1 ps.size.toFloat
  let s := ps.foldl (· + ·) ⟨0, 0⟩
  ⟨s.x / n, s.y / n⟩

/-- The point turned about the origin by the angle whose cosine and sine are `r`. -/
def spinBy (r : Point) (p : Point) : Point := ⟨r.x * p.x - r.y * p.y, r.y * p.x + r.x * p.y⟩

/-- The direction of the angle `a`, in radians. -/
def direction (a : Float) : Point := ⟨a.cos, a.sin⟩

/-- Half a turn, in radians. -/
def halfTurn : Float := 3.141592653589793

/-- The attributes of a line but for what varies. -/
def penAttrs (p : Pen) : Array (String × String) :=
  (if p.cap != "butt" then #[("stroke-linecap", p.cap)] else #[]) ++
    (if p.join != "miter" then #[("stroke-linejoin", p.join)] else #[]) ++
    #[("stroke-miterlimit", fmtNum p.miter)]

/-- The next id of a definition. -/
def freshId (o : WebOptions) : Write String :=
  modifyGet fun w => (s!"{safeToken o.idPrefix}-{w.next}", { w with next := w.next + 1 })

/-- The definition added. -/
def define (n : Node) : Write Unit := modify fun w => { w with defs := w.defs.push n }

/-- A gradient of the stops with the attributes `geometry` and the animations `anims` of them; its
id. -/
def gradientDef (o : WebOptions) (radial : Bool) (stops : Array (Float × Hue))
    (geometry : Array (String × String)) (anims : Array Node) : Write String := do
  let id ← freshId o
  let mut nodes : Array Node := #[]
  for (at_, c) in stops do
    nodes := nodes.push (el "stop" (#[("offset", fmtNum at_ 4)] ++ (← paintHue o "stop-color" c)))
  define (el (if radial then "radialGradient" else "linearGradient")
    (#[("id", id), ("gradientUnits", "userSpaceOnUse")] ++ geometry) (anims ++ nodes))
  return id

/-- The attributes of a gradient and how each is read from its two points. -/
def gradientGeometry (radial : Bool) : Array (String × (Point → Point → Float)) :=
  if radial then #[("cx", fun a _ => a.x), ("cy", fun a _ => a.y), ("r", fun a b => (b - a).norm)]
  else #[("x1", fun a _ => a.x), ("y1", fun a _ => a.y), ("x2", fun _ b => b.x),
    ("y2", fun _ b => b.y)]

/-- The group of the attribute `clip-path` for the outline whose path data are `d` (with its
animation). -/
def clipDef (o : WebOptions) (d : (String × String) × Array Node) (rule : Raster.FillRule) :
    Write (Array (String × String)) := do
  let id ← freshId o
  define (el "clipPath" #[("id", id)] #[el "path" (#[d.1] ++
    (if rule == .evenOdd then #[("clip-rule", "evenodd")] else #[])) d.2])
  return #[("clip-path", s!"url(#{id})")]

/-! ### The motion of a shape -/

/-- The motion of a shape: its outline at a time is `shape`, turned by `turn` about its center, then
moved by `shift`. -/
structure Motion where
  /-- The shifts, in pixels. -/
  shift : Array Span := #[]
  /-- The turns: the angle in degrees and the center. -/
  turn : Array Span := #[]
  /-- The points of the outline, and then those of its gradient. -/
  shape : Array Span := #[]
  /-- For a shape that stays upright while its object turns: its own center, about which it turns
  back by the same angle. -/
  upright : Option Point := none

/-- The center of the turn of a motion in an interval, from samples: the direction `r` of the
angle, the shift `m` that a turn about the origin would leave, and the progress `f` of the angle.
It is the center for which the shift that is left is constant, or, if there is none, for which it
is proportional to the progress. -/
def turnCenter (tol : Float) (xs : Array (Point × Point × Float)) : Point :=
  let n := max 1 xs.size.toFloat
  let mean := fun (g : Point × Point × Float → Point) => meanPoint (xs.map g)
  -- the best center when what is left of `r` and `m` after a regression on `f` cancels
  let solve := fun (slope : Bool) => Id.run do
    let r₀ := mean (·.1)
    let m₀ := mean (·.2.1)
    let f₀ := xs.foldl (fun a x => a + x.2.2) 0 / n
    let ff := xs.foldl (fun a x => a + (x.2.2 - f₀) * (x.2.2 - f₀)) 0
    let along := fun (g : Point × Point × Float → Point) (g₀ : Point) =>
      if !slope || ff < 1e-12 then (⟨0, 0⟩ : Point)
      else (1 / ff) * xs.foldl (fun a x => a + ((x.2.2 - f₀) * (g x - g₀))) ⟨0, 0⟩
    let rs := along (·.1) r₀
    let ms := along (·.2.1) m₀
    let mut num : Point := ⟨0, 0⟩
    let mut den : Float := 0
    let mut rest : Array (Point × Point) := #[]
    for x in xs do
      let r := x.1 - r₀ - ((x.2.2 - f₀) * rs)
      let m := x.2.1 - m₀ - ((x.2.2 - f₀) * ms)
      num := num + ⟨r.x * m.x + r.y * m.y, r.x * m.y - r.y * m.x⟩
      den := den + r.x * r.x + r.y * r.y
      rest := rest.push (r, m)
    let k : Point := if den < 1e-12 then ⟨0, 0⟩ else ⟨-num.x / den, -num.y / den⟩
    let off := rest.foldl (fun a (r, m) => max a (m + spinBy r k).norm) 0
    return (k, off)
  let (k, off) := solve false
  let (k', off') := solve true
  let far := fun (p : Point) => !p.isFinite || p.norm > 1e5
  let k := if off ≤ tol && !far k then k else if off' ≤ tol && !far k' then k' else ⟨0, 0⟩
  let r := fun (x : Float) => (x * 10000).round / 10000
  ⟨r k.x, r k.y⟩

section Moves

variable {K : Type} [Scalar K] [Approx K]

/-- The points of a shape and of its gradient. -/
def Leaf.points (l : Leaf) : Array Point := pointsOf l.outline ++ l.anchors

/-- The times at which the motion of a shape is looked at, by interval. -/
def Course.samples (c : Course K) (shown : Shown) : Array (Nat × Rat) :=
  (Array.range c.ivs.size).flatMap fun i =>
    let iv := c.ivs.getD i default
    if !shown.getD i false then #[]
    else if iv.still then #[(i, iv.left)]
    else (#[iv.left] ++
      ((testFractions (iv.v - iv.u)).map (iv.u + (iv.v - iv.u) * ·)).toArray.filter
      (fun t => iv.left < t && t < iv.right) ++ #[iv.right]).map (i, ·)

/-- The number that `a` is, changed by whole turns to be the nearest to `b` (in radians). -/
def nearestTurn (a b : Float) : Float := a + 2 * halfTurn * ((b - a) / (2 * halfTurn)).round

/-- The motion of the shape with the path `path`. -/
def Course.motion (c : Course K) (path : String) (shown : Shown) : Write Motion := do
  let st := c.stage
  let times := c.samples shown
  let mut leaves : Array (Nat × Rat × Leaf) := #[]
  for (i, t) in times do
    if let some l ← leafAt st path t then leaves := leaves.push (i, t, l)
  let some (_, _, l₀) := leaves[0]? | return {}
  let n := (pointsOf l₀.outline).size
  let center := fun (l : Leaf) => meanPoint (pointsOf l.outline)
  let ps₀ := l₀.points
  let m₀ := center l₀
  let tol := c.tol
  -- the shape seen from its own center
  let own := fun (l : Leaf) => let m := center l; l.points.map (· - m)
  let own₀ := own l₀
  let nearOwn := fun (r : Point) (l : Leaf) =>
    let ps := own l
    ps.size == own₀.size && (List.range ps.size).all fun i =>
      let d := ps.getD i default - spinBy r (own₀.getD i default)
      d.x.abs ≤ tol / 2 && d.y.abs ≤ tol / 2
  let rests := leaves.all fun (_, _, l) => (l.points.zip ps₀).all fun (p, q) =>
    (p.x - q.x).abs ≤ tol / 2 && (p.y - q.y).abs ≤ tol / 2
  let whole := fun (v : Vec) => c.ivs.map fun iv => (⟨iv.u, iv.v, some v, some v, .linear⟩ : Span)
  if rests then return { shape := whole (vecOf ps₀) }
  let shiftOnly := leaves.all fun (_, _, l) => nearOwn ⟨1, 0⟩ l
  -- the angle by which the shape is turned from its first drawing, as the scene has it
  let named := fun (l : Leaf) => -2 * halfTurn * (l.turned - l₀.turned)
  let turns := leaves.any fun (_, _, l) => (named l).abs > 1e-9
  -- the angle as the drawing has it
  let seen := fun (l : Leaf) =>
    let (x, y) := ((own l).zip own₀).foldl (init := ((0 : Float), (0 : Float)))
      fun (x, y) (p, q) => (x + q.x * p.x + q.y * p.y, y + q.x * p.y - q.y * p.x)
    if x.abs + y.abs < 1e-9 then 0 else Float.atan2 y x
  let rigid := !shiftOnly && !turns && l₀.anchors.isEmpty &&
    leaves.all fun (_, _, l) => nearOwn (direction (seen l)) l
  let table : Array (Rat × Float) := if !rigid then #[] else
    leaves.foldl (init := #[]) fun acc (_, t, l) =>
      acc.push (t, nearestTurn (seen l) ((acc.back?.map (·.2)).getD 0))
  let angle := fun (t : Rat) (l : Leaf) =>
    if turns then named l
    else if rigid then
      let near := table.foldl (init := ((1000000 : Rat), (0 : Float))) fun (d, a) (t', a') =>
        let d' := if t < t' then t' - t else t - t'
        if d' < d then (d', a') else (d, a)
      nearestTurn (seen l) near.2
    else 0
  -- the center of the turn in each interval; one that does not turn keeps the center before it
  let mut centers : Array (Option Point) := #[]
  for i in [0:c.ivs.size] do
    let xs := (leaves.filter (·.1 == i)).map fun (_, t, l) => (angle t l, l)
    let a := (xs[0]?.map (·.1)).getD 0
    let b := (xs.back?.map (·.1)).getD 0
    let varies := xs.any fun (x, _) => (x - a).abs > 1e-9
    centers := centers.push <| if !varies then none else
      let top := xs.foldl (fun m (x, _) => if (x - a).abs > m.abs then x - a else m) (b - a)
      some (turnCenter (tol / 4) (xs.map fun (x, l) =>
        let r := direction x
        (r, center l - spinBy r m₀, (x - a) / top)))
  let mut last := ((centers.findSome? fun x => x).getD ⟨0, 0⟩)
  let mut filled : Array Point := #[]
  for x in centers do
    last := x.getD last
    filled := filled.push last
  let ivs := c.ivs
  let shiftFor := fun (k : Point) (t : Rat) (l : Leaf) =>
    let r := direction (angle t l)
    center l - spinBy r m₀ + spinBy r k - k
  let shapeOf := fun (t : Rat) (l : Leaf) =>
    let a := angle t l
    let r := direction (-a)
    let m := center l
    vecOf (l.points.map fun p => m₀ + spinBy r (p - m))
  let get := fun (f : Rat → Leaf → Vec) (t : Rat) => do
    return (← leafAt st path t).map (f t)
  let turning := turns || rigid
  let slid ← if shiftOnly then c.track shown tol (get fun _ l => vecOf #[center l - m₀])
    else pure #[]
  if !turning && !shiftOnly then
    -- the outline as it is, or seen from its center when that takes fewer key frames
    let plain ← c.track shown tol (get fun _ l => vecOf l.points)
    if plain.size ≤ 2 * ivs.size + 8 then return { shape := plain }
    let shape ← c.track shown tol (get shapeOf)
    let shift ← c.track shown tol (get fun _ l => vecOf #[center l - m₀])
    if shape.size * (2 * n + 8) + shift.size * 10 < plain.size * (2 * n + 8) then
      return { shape, shift }
    return { shape := plain }
  let shape ← if shiftOnly || rigid then pure (whole (vecOf ps₀))
    else c.track shown tol (get shapeOf)
  if !turning then return { shape, shift := slid }
  -- the turn and the shift, interval by interval, since their center is the interval's
  let mut turn : Array Span := #[]
  let mut shift : Array Span := #[]
  for i in [0:ivs.size] do
    let iv := ivs.getD i default
    let k := filled.getD i ⟨0, 0⟩
    let reach := max 1 (ps₀.foldl (fun a p => max a (p - k).norm) 0)
    let one := { c with ivs := #[iv] }
    let on := #[shown.getD i false]
    let a ← one.track on tol (get fun t l => #[angle t l * reach])
    turn := turn ++ a.map fun s =>
      let f := fun (x : Vec) => (#[x.getD 0 0 / reach * 180 / halfTurn, k.x, k.y] : Vec)
      { s with x0 := s.x0.map f, x1 := s.x1.map f }
    shift := shift ++ (← one.track on tol (get fun t l => vecOf #[shiftFor k t l]))
  shift := settle (tol / 2) shift
  if shiftOnly then
    if slid.size ≤ turn.size + shift.size then return { shape, shift := slid }
    return { shape, turn, shift, upright := some m₀ }
  return { shape, turn, shift }

end Moves

/-! ### The colors of a shape -/

/-- A stretch of time in which a shape goes from the color `a` to the color `b`: the spans of the
fraction of the way. -/
structure Fade where
  /-- The color at the start. -/
  a : Hue
  /-- The color at the end. -/
  b : Hue
  /-- The start. -/
  t0 : Rat
  /-- The end. -/
  t1 : Rat
  /-- The fraction; empty for no change. -/
  spans : Array Span := #[]
  deriving Inhabited

/-- The channels of a color in both themes. -/
def Hue.channels (c : Hue) : Vec :=
  (#[c.light.r, c.light.g, c.light.b, c.light.a, c.dark.r, c.dark.g, c.dark.b, c.dark.a]).map
    (·.toNat.toFloat)

/-- The fraction of the way from `a` to `b` at which the color `x` is nearest to `x`, and its
distance from it in levels of a channel. -/
def Hue.fraction (a b x : Hue) : Float × Float :=
  let (va, vb, vx) := (a.channels, b.channels, x.channels)
  let d := (va.zip vb).map fun (p, q) => q - p
  let den := d.foldl (fun s y => s + y * y) 0
  let f := if den == 0 then 0 else
    max 0 (min 1 (((vx.zip va).zip d).foldl (fun s ((p, q), y) => s + (p - q) * y) 0 / den))
  (f, ((Vec.lerp va vb f).zip vx).foldl (fun m (p, q) => max m (p - q).abs) 0)

section Paints

variable {K : Type} [Scalar K] [Approx K]

/-- The color of the shape with the path `path` at the time `t`. -/
def flatAt (st : Stage K) (path : String) (t : Rat) : Write (Option Hue) := do
  match ← leafAt st path t with
  | some { coat := .flat c, .. } => return some c
  | _ => return none

/-- The fades of a shape in an interval: one when its color goes straight from the first to the
last, else those of the two halves, at most `depth` cuts deep. -/
def fadesIn (c : Course K) (path : String) :
    (depth : Nat) → (u v left right : Rat) → Write (Array Fade)
  | depth, u, v, left, right => do
    let get := flatAt c.stage path
    let some a ← get left | return #[]
    let some b ← get right | return #[]
    let mut inner : Array Hue := #[]
    for f in testFractions (v - u) do
      let t := u + (v - u) * f
      if left < t && t < right then
        if let some x ← get t then inner := inner.push x
    -- the channels of a color are whole numbers, so one level is no change
    if inner.all (fun x => (Hue.fraction a a x).2 ≤ 1) && (Hue.fraction a a b).2 ≤ 1 then
      return #[⟨a, a, u, v, #[]⟩]
    let mid := (u + v) / 2
    match depth, inner.all fun x => (Hue.fraction a b x).2 ≤ 1.5 with
    | depth + 1, false =>
      return (← fadesIn c path depth u mid left mid) ++ (← fadesIn c path depth mid v mid right)
    | _, _ =>
      let range := (a.channels.zip b.channels).foldl (fun m (p, q) => max m (p - q).abs) 1
      let spans ← fit (fun t => do
        return (← get t).map fun x => #[(Hue.fraction a b x).1]) (max 0.004 (1.5 / range)) c.runs 8
          u v left right
      -- the ends of a fade are its two colors
      let last := spans.size - 1
      let spans := spans.mapIdx fun i s =>
        let s := if i == 0 then { s with x0 := some #[0] } else s
        if i == last then { s with x1 := some #[1] } else s
      return #[⟨a, b, u, v, spans⟩]

/-- The colors of a shape, in the order in which it takes them, each with the spans of the opacity
of its copy: a copy is over the ones before it, appears as the shape goes to its color, and is
hidden when the next one covers it. -/
def Course.copies (c : Course K) (path : String) (shown : Shown) :
    Write (Array (Hue × Array Span)) := do
  let mut fades : Array Fade := #[]
  for i in [0:c.ivs.size] do
    let iv := c.ivs.getD i default
    if !shown.getD i false then continue
    if iv.still then
      if let some a ← flatAt c.stage path iv.left then fades := fades.push ⟨a, a, iv.u, iv.v, #[]⟩
    else fades := fades ++ (← fadesIn c path 8 iv.u iv.v iv.left iv.right)
  -- each copy with the time at which it is needed, how it comes, and when it is covered
  let mut copies : Array (Hue × Array Span × Rat) := #[]
  for f in fades do
    let same := fun (x : Hue) => match copies.back? with
      | some (y, _) => (Hue.fraction x x y).2 ≤ 1
      | none => false
    if !same f.a then copies := copies.push (f.a, #[], f.t0)
    if !f.spans.isEmpty then copies := copies.push (f.b, f.spans, f.t1)
  let mut out : Array (Hue × Array Span) := #[]
  for i in [0:copies.size] do
    let (hue, rise, full) := copies.getD i default
    let covered := (copies[i + 1]?.map (·.2.2)).getD c.cycle
    let flat := fun (a b : Rat) (x : Float) =>
      if a < b then #[(⟨a, b, some #[x], some #[x], .linear⟩ : Span)] else #[]
    let begins := if i == 0 then 0 else (rise[0]?.map (·.t0)).getD full
    out := out.push (hue, flat 0 begins 0 ++ rise ++
      flat (if i == 0 then 0 else full) covered 1 ++ flat covered c.cycle 0)
  return out

end Paints

/-! ### The tree -/

/-- The parts of a group that only carries its children: its animation, and the other children. -/
def carrier? : Node → Option (Node × Array Node)
  | Node.element "g" #[] kids =>
    match kids[0]? with
    | some (Node.element "animateTransform" as cs) =>
      some (Node.element "animateTransform" as cs, kids.extract 1 kids.size)
    | _ => none
  | _ => none

/-- True if the two animations are the same text. -/
def sameAnimation : Node → Node → Bool
  | .element a as _, .element b bs _ => a == b && as == bs
  | _, _ => false

/-- The nodes with neighbors that are carried alike put in one group, and so the groups inside
it. -/
partial def shareCarriers (nodes : Array Node) : Array Node := Id.run do
  let mut out : Array Node := #[]
  let mut open_ : Option (Node × Array Node) := none
  let close := fun (out : Array Node) (o : Option (Node × Array Node)) => match o with
    | some (a, kids) => out.push (el "g" #[] (#[a] ++ shareCarriers kids))
    | none => out
  for n in nodes do
    match carrier? n, open_ with
    | some (a, kids), some (b, before) =>
      if sameAnimation a b then open_ := some (b, before ++ kids)
      else
        out := close out open_
        open_ := some (a, kids)
    | some (a, kids), none => open_ := some (a, kids)
    | none, _ =>
      out := (close out open_).push n
      open_ := none
  return close out open_

/-- The nodes in the group `g` with the attributes `attrs`. A group without a clip whose children
are carried alike goes inside what carries them, so that its neighbors can share it. -/
partial def groupNodes (attrs : Array (String × String)) (anims nodes : Array Node) :
    Array Node :=
  let nodes := shareCarriers nodes
  if attrs.isEmpty && anims.isEmpty then nodes
  else match (if nodes.size == 1 then nodes[0]?.bind carrier? else none) with
    | some (a, kids) =>
      if attrs.any (·.1 == "clip-path") then #[el "g" attrs (anims ++ nodes)]
      else #[el "g" #[] (#[a] ++ groupNodes attrs anims kids)]
    | none => #[el "g" attrs (anims ++ nodes)]

section Tree

variable {K : Type} [Scalar K] [Approx K]

/-- The object `name` noted as sampled when one of the tracks follows a curve. -/
def Course.note (c : Course K) (name : String) (tracks : List (Array Span)) : Write Unit :=
  if name.isEmpty || !tracks.any c.follows then return
  else modify fun w => if w.sampled.contains name then w
    else { w with sampled := w.sampled.push name }

/-- The nodes of the shape with the path `path` of the object `owner`. -/
def Course.leaf (c : Course K) (path owner : String) (shown : Shown) : Write (Array Node) := do
  let st := c.stage
  let o := st.opts
  -- the opacity, zero where the shape is not drawn
  let ivs := c.ivs
  let mut alpha ← c.track shown 0.004 fun t => do
    return (← leafAt st path t).map fun l => #[l.alpha]
  let hiddenIn := fun (s : Span) => (List.range ivs.size).any fun i =>
    let iv := ivs.getD i default
    !shown.getD i false && iv.u ≤ s.t0 && s.t1 ≤ iv.v
  alpha := alpha.map fun s => if hiddenIn s then { s with x0 := some #[0], x1 := some #[0] } else s
  let write1 := fun (d : Nat) (v : Vec) => fmtNum (v.getD 0 0) d
  let opacity := keyFrames (write1 4) alpha
  if opacity.const? == some "0" then return #[]
  -- the intervals in which something is seen; elsewhere nothing else of the shape matters
  let visible : Shown := (Array.range ivs.size).map fun i =>
    let iv := ivs.getD i default
    shown.getD i false && alpha.any fun s =>
      iv.u ≤ s.t0 && s.t1 ≤ iv.v && ((s.x0.map (·.getD 0 0)).getD 0 > 0 ||
        (s.x1.map (·.getD 0 0)).getD 0 > 0)
  let some first := (List.range ivs.size).find? (visible.getD · false) | return #[]
  let some l₀ ← leafAt st path (ivs.getD first default).left | return #[]
  let m ← c.motion path visible
  let n := (pointsOf l₀.outline).size
  let data := fun (v : Vec) =>
    pathData (withPoints l₀.outline ((pointsOfVec v).extract 0 n)) c.decimals
  let (d, dAnims) := c.attribute "d" m.shape data
  let mut attrs := #[d]
  let mut anims := dAnims
  let mut tracks := [m.shape, m.shift, m.turn]
  -- the line
  if let some pen := l₀.pen then
    let get := fun (f : Pen → Vec) (t : Rat) => do
      return (← leafAt st path t).bind fun l => l.pen.map f
    let width ← c.track visible (c.tol / 2) (get fun p => #[p.width])
    let (a, as) := c.attribute "stroke-width" width (write1 3)
    attrs := attrs ++ #[("fill", "none"), a] ++ penAttrs pen
    anims := anims ++ as
    if !pen.dash.isEmpty then
      let list := fun (v : Vec) => " ".intercalate (v.toList.map (fmtNum · 3))
      let dash ← c.track visible (c.tol / 2) (get (·.dash))
      let (a, as) := c.attribute "stroke-dasharray" dash list
      let offset ← c.track visible (c.tol / 2) (get fun p => #[p.offset])
      let (b, bs) := c.attribute "stroke-dashoffset" offset (write1 3)
      attrs := attrs ++ #[a, b]
      anims := anims ++ as ++ bs
    if l₀.part.isSome then
      -- the part of the line, as a dash on a line of the length 1
      let long := max 1 ((Curve.subs l₀.outline).foldl (fun a s => a + s.length) 0)
      let part ← c.track visible (c.tol / 2) fun t => do
        return (← leafAt st path t).bind fun l => l.part.map fun (a, b) => #[a * long, b * long]
      tracks := part :: tracks
      attrs := attrs.push ("pathLength", "1")
      let fromStart := part.all fun s => [s.x0, s.x1].all fun x => match x with
        | some v => (v.getD 0 0).abs < 1e-6
        | none => true
      if fromStart then
        let (b, bs) := c.attribute "stroke-dashoffset" part fun v =>
          fmtNum (1 - v.getD 1 0 / long) 6
        attrs := attrs ++ #[("stroke-dasharray", "1 2"), b]
        anims := anims ++ bs
      else
        let (a, as) := c.attribute "stroke-dasharray" part fun v =>
          fmtNum (max 0 ((v.getD 1 0 - v.getD 0 0) / long)) 6 ++ " 2"
        let (b, bs) := c.attribute "stroke-dashoffset" part fun v => fmtNum (-(v.getD 0 0) / long) 6
        attrs := attrs ++ #[a, b]
        anims := anims ++ as ++ bs
  else if l₀.rule == .evenOdd then attrs := attrs.push ("fill-rule", "evenodd")
  c.note owner tracks
  -- the paint
  let prop := if l₀.pen.isSome then "stroke" else "fill"
  let body ← match l₀.coat with
    | .gradient radial stops => do
      let mut geometry : Array (String × String) := #[]
      let mut moves : Array Node := #[]
      for (name, f) in gradientGeometry radial do
        let (a, as) := c.attribute name m.shape fun v =>
          let ps := pointsOfVec v
          fmtNum (f (ps.getD n ⟨0, 0⟩) (ps.getD (n + 1) ⟨0, 0⟩)) 3
        geometry := geometry.push a
        moves := moves ++ as
      let id ← gradientDef o radial stops geometry moves
      pure #[(attrs.push (prop, s!"url(#{id})"), (none : Option KeyFrames))]
    | .flat _ => do
      let copies ← c.copies path visible
      copies.mapM fun (hue, spans) => do
        let k := keyFrames (write1 4) spans
        return (attrs ++ (← paintHue o prop hue), if k.const? == some "1" then none else some k)
  let fade := fun (k : KeyFrames) => match k.const? with
    | some v => (#[("opacity", v)], (#[] : Array Node))
    | none =>
      (#[("opacity", k.first)], #[k.animate c.cycle c.once "animate" #[("attributeName", "opacity")]])
  let solid := opacity.const? == some "1"
  let nodes := match body with
    | #[(as, none)] =>
      let (f, fs) := if solid then (#[], #[]) else fade opacity
      #[el "path" (as ++ f) (anims ++ fs)]
    | copies =>
      let paths := copies.map fun (as, k) => match k with
        | some k => let (f, fs) := fade k; el "path" (as ++ f) (anims ++ fs)
        | none => el "path" as anims
      let (f, fs) := if solid then (#[], #[]) else fade opacity
      groupNodes f fs paths
  let deg := fun (v : Vec) =>
    s!"{fmtNum (v.getD 0 0) 5} {fmtNum (v.getD 1 0) 4} {fmtNum (v.getD 2 0) 4}"
  let nodes := match m.upright with
    | none => nodes
    | some p => c.carry "rotate" (·.startsWith "0 ") m.turn
        (fun v => deg #[-(v.getD 0 0), p.x, p.y]) nodes
  let turned := c.carry "rotate" (·.startsWith "0 ") m.turn deg nodes
  let xy := fun (v : Vec) => s!"{fmtNum (v.getD 0 0) 3} {fmtNum (v.getD 1 0) 3}"
  return c.carry "translate" (· == "0 0") m.shift xy turned

/-- The keys of the lists `seqs` in one order that each list agrees with, when there is one. -/
def mergeOrder (order seq : Array String) : Option (Array String) := Id.run do
  let mut out := order
  let mut at_ := 0
  for k in seq do
    match out.findIdx? (· == k) with
    | some j =>
      if j < at_ then return none
      at_ := j + 1
    | none =>
      out := out.insertIdxIfInBounds at_ k
      at_ := at_ + 1
  return some out

/-- The nodes of the items under the path `path` of the object `owner`. Items keep the order of
drawing: where two intervals have two orders, an item has two places in the file, one for each. -/
partial def Course.children (c : Course K) (path owner : String) (shown : Shown) :
    Write (Array Node) := do
  let st := c.stage
  let mut orders : Array (Array String × Shown) := #[]
  let mut keys : Array (Array String) := #[]
  for i in [0:c.ivs.size] do
    if !shown.getD i false then keys := keys.push #[]; continue
    let d ← drawnAt st (c.ivs.getD i default).left
    let items := if path.isEmpty then d.items else match d.index[path]? with
      | some (.knot _ _ cs) => cs
      | _ => #[]
    let seq := items.map Item.key
    keys := keys.push seq
    let mut placed := false
    for j in [0:orders.size] do
      let (order, on) := orders.getD j default
      if let some order' := mergeOrder order seq then
        orders := orders.set! j (order', on.set! i true)
        placed := true
        break
    if !placed then
      orders := orders.push (seq, (c.ivs.map fun _ => false).set! i true)
  let mut out : Array Node := #[]
  for (order, on) in orders do
    for k in order do
      let on' : Shown := (Array.range c.ivs.size).map fun i =>
        on.getD i false && (keys.getD i #[]).contains k
      let some i := (List.range c.ivs.size).find? (on'.getD · false) | continue
      let p := path ++ "\n" ++ k
      match (← drawnAt st (c.ivs.getD i default).left).index[p]? with
      | some (.leaf ..) => out := out ++ (← c.leaf p owner on')
      | some (.knot _ g _) => out := out ++ (← knot p g on')
      | none => pure ()
  return out
where
  /-- The nodes of the group with the path `p`. -/
  knot (p : String) (g : Knot) (shown : Shown) : Write (Array Node) := do
    let st := c.stage
    let owner := if g.object.isEmpty then owner else g.object
    let spans ← c.track shown 0.002 fun t => do return (← knotAt st p t).map fun g => #[g.opacity]
    let k := keyFrames (fun v => fmtNum (v.getD 0 0) 4) spans
    if k.const? == some "0" then return #[]
    let inner ← c.children p owner shown
    if inner.isEmpty then return #[]
    let mut attrs : Array (String × String) := #[]
    let mut anims : Array Node := #[]
    if !g.object.isEmpty then attrs := attrs.push ("data-object", g.object)
    if let some (o, rule) := g.clip then
      let clip ← c.track shown c.tol fun t => do
        return (← knotAt st p t).bind fun g => g.clip.map fun (o, _) => vecOf (pointsOf o)
      c.note owner [clip]
      attrs := attrs ++ (← clipDef st.opts (c.attribute "d" clip fun v =>
        pathData (withPoints o (pointsOfVec v)) c.decimals) rule)
    if k.const? != some "1" then
      attrs := attrs.push ("opacity", k.first)
      if k.const?.isNone then
        anims := anims.push (k.animate c.cycle c.once "animate" #[("attributeName", "opacity")])
    return groupNodes attrs anims inner

end Tree

/-! ### Stills -/

/-- The nodes of the items of a still. -/
partial def stillNodes (o : WebOptions) (items : Array Item) : Write (Array Node) := do
  let mut out : Array Node := #[]
  for i in items do
    match i with
    | .knot _ g cs =>
      if g.opacity ≤ 0 then continue
      let inner ← stillNodes o cs
      if inner.isEmpty then continue
      let mut attrs : Array (String × String) := #[]
      if !g.object.isEmpty then attrs := attrs.push ("data-object", g.object)
      if let some (c, rule) := g.clip then
        attrs := attrs ++ (← clipDef o (("d", pathData c), #[]) rule)
      if g.opacity != 1 then attrs := attrs.push ("opacity", fmtNum g.opacity 4)
      out := out ++ groupNodes attrs #[] inner
    | .leaf _ l =>
      if l.alpha ≤ 0 then continue
      let mut attrs := #[("d", pathData l.outline)]
      if let some p := l.pen then
        attrs := attrs ++ #[("fill", "none"), ("stroke-width", fmtNum p.width)] ++ penAttrs p
        if !p.dash.isEmpty then
          attrs := attrs ++ #[("stroke-dasharray", " ".intercalate (p.dash.toList.map (fmtNum ·))),
            ("stroke-dashoffset", fmtNum p.offset)]
      else if l.rule == .evenOdd then attrs := attrs.push ("fill-rule", "evenodd")
      let prop := if l.pen.isSome then "stroke" else "fill"
      match l.coat with
      | .flat c => attrs := attrs ++ (← paintHue o prop c)
      | .gradient radial stops =>
        let a := l.anchors.getD 0 ⟨0, 0⟩
        let b := l.anchors.getD 1 ⟨0, 0⟩
        let id ← gradientDef o radial stops
          ((gradientGeometry radial).map fun (n, f) => (n, fmtNum (f a b))) #[]
        attrs := attrs.push (prop, s!"url(#{id})")
      if l.alpha != 1 then attrs := attrs.push ("opacity", fmtNum l.alpha 4)
      out := out.push (el "path" attrs)
  return out

section Stills

variable {K : Type} [Scalar K] [Approx K]

/-- The nodes of the picture of the scene at the time `t`, as the camera shows it then. -/
def stillAt (st : Stage K) (t : Rat) : Write (Array Node) := do
  let (c, z) := (← drawnAt st t).view
  let view : Affine := { a := z, d := z, e := -z * c.x, f := -z * c.y }
  let toFile := view.comp st.toFile
  let d ← modifyGet fun w =>
    let memory := w.memory
    let w := { w with memory := { engine := memory.engine } }
    let (d, memory) := (({ st with toFile } : Stage K).draw t false).run memory
    (d, { w with memory })
  stillNodes st.opts d.items

end Stills

/-! ### The file -/

/-- How a file shows the two themes. -/
inductive Mode where
  /-- Both, as the reader or the page asks. -/
  | auto
  /-- The light theme. -/
  | light
  /-- The dark theme. -/
  | dark
  deriving BEq, Repr, Inhabited

/-- What one SVG file is made of, before a theme is chosen. -/
structure Sheet where
  /-- The width in pixels. -/
  width : Float
  /-- The height. -/
  height : Float
  /-- The title, as text without the marks of formulas (`plainText`). -/
  title : String := ""
  /-- The description. -/
  description : String := ""
  /-- The page, a rectangle. -/
  page : Node
  /-- The definitions. -/
  defs : Array Node := #[]
  /-- The classes of colors: the name, the property and the color of each. -/
  hues : Array (String × String × Hue) := #[]
  /-- The drawing. -/
  body : Array Node := #[]
  /-- For a drawing that moves: the still that is shown under reduced motion in its place. -/
  poster : Option (Array Node) := none
  deriving Inhabited

/-- The node with the light or the dark colors as attributes, and no classes. -/
partial def Sheet.fixed (hues : Std.HashMap String (String × Hue)) (dark : Bool) : Node → Node
  | .text s => .text s
  | .element n as cs =>
    let cls := (as.find? (·.1 == "class")).bind fun (_, c) => hues[c]?
    let as := match cls with
      | none => as
      | some (prop, h) =>
        let own := paintHue.hueAttrs prop (if dark then h.dark else h.light)
        (as.filter fun (k, _) => k != "class" && k != prop && !own.any (·.1 == k)) ++ own
    .element n as (cs.map (Sheet.fixed hues dark))

/-- The style sheet of the colors for both themes, and, with a poster, the rules that show it under
reduced motion. -/
def Sheet.style (s : Sheet) (mode : Mode) (poster : Bool) : Array Node :=
  let rules := fun (scope : String) (pick : Hue → Rgba) =>
    String.join (s.hues.toList.filterMap fun (name, prop, c) =>
      if c.light == c.dark then none
      else some s!"{scope}.{name}\{{declare prop (pick c)}}")
  let colors := if mode != .auto then "" else
    let dark := rules ":root:not([data-theme=light]) " (·.dark)
    if dark.isEmpty then "" else
      rules "" (·.light) ++ "@media (prefers-color-scheme:dark){" ++ dark ++ "}" ++
        rules ":root[data-theme=dark] " (·.dark)
  let motion := match poster, Animation.reducedMotionStyle with
    | true, .element _ _ #[.text t] => t
    | _, _ => ""
  let text := colors ++ motion
  if text.isEmpty then #[] else #[el "style" #[] #[.text text]]

/-- The sheet as the nodes of an SVG document; with its poster when `poster` is true and it has
one. -/
def Sheet.root (s : Sheet) (mode : Mode := .auto) (poster : Bool := true) : Node :=
  let still := if poster then s.poster else none
  let (w, h) := (fmtNum s.width, fmtNum s.height)
  let names := (if s.title.isEmpty then #[] else #[el "title" #[] #[.text s.title]]) ++
    (if s.description.isEmpty then #[] else #[el "desc" #[] #[.text s.description]])
  let body := match still with
    | some nodes =>
      #[el "g" #[("class", Animation.liveClass)] s.body,
        el "g" #[("class", Animation.posterClass)] nodes]
    | none => s.body
  let nodes := (if s.defs.isEmpty then #[] else #[el "defs" #[] s.defs]) ++ #[s.page] ++ body
  let hues : Std.HashMap String (String × Hue) :=
    s.hues.foldl (fun m (n, x) => m.insert n x) {}
  let nodes := if mode == .auto then nodes else nodes.map (Sheet.fixed hues (mode == .dark))
  el "svg" #[("xmlns", "http://www.w3.org/2000/svg"), ("width", w), ("height", h),
      ("viewBox", s!"{fmtNum (-s.width / 2)} {fmtNum (-s.height / 2)} {w} {h}"), ("role", "img")]
    (names ++ s.style mode still.isSome ++ nodes)

/-- The sheet as an SVG document. -/
def Sheet.toSvg (s : Sheet) (mode : Mode := .auto) (poster : Bool := true) : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++ render 0 (s.root mode poster) ++ "\n"

/-- A pause point of a scene, for a page. -/
structure WebPause where
  /-- The name. -/
  name : String
  /-- The time, in seconds from the start of the scene and of the file. -/
  time : Rat
  /-- The caption, a text with mathematics between dollar signs. -/
  caption : String
  /-- The picture there. -/
  still : Sheet
  deriving Inhabited

/-- A scene for the web: its animated file, and what a page needs to show it with a player. All
times are in seconds from the start of the file. -/
structure WebData where
  /-- The title of the scene. -/
  title : String
  /-- The description. -/
  description : String
  /-- The width of the page in pixels. -/
  width : Float
  /-- The height. -/
  height : Float
  /-- The animated file. -/
  sheet : Sheet
  /-- The duration of the scene: from here the file stays on the last picture, or starts again. -/
  dur : Rat
  /-- The length of the cycle: the `dur` of every animation of the file. -/
  cycle : Rat
  /-- Whether the file starts again after each cycle. If not, it plays once and stays on its last
  picture. -/
  loops : Bool
  /-- The pause points, in order. -/
  pauses : Array WebPause
  /-- The time of the poster. -/
  posterTime : Rat
  /-- The poster: the still that stands for the scene where nothing moves. -/
  poster : Sheet
  /-- The objects of which some property is sampled. -/
  sampled : Array String
  deriving Inhabited

/-- The animated file: it plays by itself, and shows the poster under reduced motion. -/
def WebData.svg (w : WebData) (mode : Mode := .auto) : String := w.sheet.toSvg mode

/-- The animated file for a page whose player moves its clock: it has no poster of its own, so that
a reader who asks for reduced motion can still play it. -/
def WebData.live (w : WebData) (mode : Mode := .auto) : String := w.sheet.toSvg mode false

section Web

variable {K : Type} [Scalar K] [Approx K]

/-- What the writer has gathered and the nodes `body`, as a sheet. -/
def Stage.sheet (st : Stage K) (w : Writer) (page : Node) (body : Array Node) : Sheet :=
  { width := st.size.1, height := st.size.2, title := plainText st.scene.title
    description := plainText st.scene.description, page, defs := w.defs
    hues := w.names.filterMap fun n => (w.hues[n]?).map (n, ·), body }

/-- The page of the file. -/
def Stage.pageNode (st : Stage K) : Write Node := do
  let (w, h) := st.size
  let color ← paintHue st.opts "fill" ⟨st.opts.light.page, st.opts.dark.page⟩
  return el "rect" (#[("x", fmtNum (-w / 2)), ("y", fmtNum (-h / 2)), ("width", fmtNum w),
    ("height", fmtNum h)] ++ color)

/-- The writer with nothing gathered but the drawings and the texts. -/
def Writer.afresh (w : Writer) : Writer := { memory := w.memory }

/-- The picture of the scene at the time `t` as a sheet that does not move. -/
def Stage.still (st : Stage K) (t : Rat) : Write Sheet := do
  modify Writer.afresh
  let page ← st.pageNode
  let body ← stillAt st t
  return st.sheet (← get) page body

/-- The animated sheet of the scene, with the poster at the time `poster`; the length of its cycle
and its sampled objects. -/
def Stage.film (st : Stage K) (poster : Rat) : Write (Sheet × Rat × Array String) := do
  modify Writer.afresh
  let (turn, cycle) := webClock st.scene
  let once := st.scene.loop.isNone
  if cycle ≤ 0 then return (← st.still 0, 0, #[])
  let ivs ← intervals st
  let zoom ← ivs.foldlM (init := (1 : Float)) fun z iv => do
    return max z (max (← drawnAt st iv.left).view.2 (← drawnAt st iv.right).view.2)
  let c : Course K :=
    { stage := st, ivs, runs := st.scene.cues.filterMap Cue.run?, cycle, once
      tol := st.opts.tolerance / zoom, decimals := 2 + (zoom.log10).ceil.toUInt64.toNat }
  let all : Shown := ivs.map fun _ => true
  let page ← st.pageNode
  let nodes := shareCarriers (← c.children "" "" all)
  -- the camera: a scaling about the center of the page, and a translation inside it
  let reach := (st.size.1 + st.size.2) / 2
  let shift ← c.track all c.tol fun t => do
    let (p, _) := (← drawnAt st t).view
    return some #[-p.x, -p.y]
  let scale ← c.track all st.opts.tolerance fun t => do
    return some #[(← drawnAt st t).view.2 * reach]
  let moved := c.carry "translate" (· == "0 0") shift
    (fun v => s!"{fmtNum (v.getD 0 0) (c.decimals + 1)} {fmtNum (v.getD 1 0) (c.decimals + 1)}")
    nodes
  let seen := c.carry "scale" (· == "1") scale (fun v => fmtNum (v.getD 0 0 / reach) 6) moved
  -- the seam: the last picture fades out and the first one fades in
  let level := fun (a b : Rat) (x y : Float) =>
    if a < b then #[(⟨a, b, some #[x], some #[y], .linear⟩ : Span)] else #[]
  let seam := keyFrames (fun v => fmtNum (v.getD 0 0) 4)
    (level 0 st.prep.dur 1 1 ++ level st.prep.dur turn 1 0 ++ level turn cycle 0 1)
  let body := if turn < cycle && cycle > 0 then
      #[el "g" #[] (#[seam.animate cycle once "animate" #[("attributeName", "opacity")]] ++ seen)]
    else seen
  let still ← stillAt st poster
  let sheet := { st.sheet (← get) page body with poster := some still }
  return (sheet, cycle, (← get).sampled)

/-- The time of the poster of a scene that names none: its end or, when nothing is left there, the
last boundary at which something is seen. -/
def Stage.posterTime (st : Stage K) : Write Rat := do
  let d := st.prep.dur
  for t in d :: st.scene.boundaries.reverse do
    if seenHash (← drawnAt st t).items != seenHash #[] then return t
  return d

/-- The errors of the pictures of the scene at the times `ts`, each with its first time. -/
def Stage.errors (st : Stage K) (ts : List Rat) : List String :=
  let found := ts.flatMap fun t =>
    let d := (st.picture t).drawing { theme := st.opts.light, engine := st.opts.engine }
    d.errors.map fun e => (e, t)
  (found.map (·.1)).eraseDups.map fun e => s!"at {(found.lookup e).getD 0} s: {e}"

/-- The scene as an animated SVG file, with what a page needs to show it (`WebData`), or the reasons
that there is none: a problem of the scene (`Scene.check`; among them a loop with a cut whose last
picture is not its first one), or an error of its picture at a boundary. -/
def _root_.PILean.Scene.web [DecidableEq K] (s : Scene K) (opts : WebOptions := {}) :
    Except String WebData := do
  let refuse := fun (es : List String) =>
    (throw ("the scene is not written: " ++ "; ".intercalate es) : Except String Unit)
  let problems := s.check
  if !problems.isEmpty then refuse (problems.map fun p => (repr p).pretty)
  let st := Stage.of s opts
  let d := st.prep.dur
  let errors := st.errors s.boundaries
  if !errors.isEmpty then refuse errors
  let run : Write WebData := do
    let posterTime ← match s.poster with
      | some t => pure (max 0 (min t d))
      | none => st.posterTime
    let (sheet, cycle, sampled) ← st.film posterTime
    let poster ← st.still posterTime
    let mut pauses : Array WebPause := #[]
    for (name, time, caption) in s.pauses do
      pauses := pauses.push { name, time, caption, still := ← st.still time }
    return { title := s.title, description := s.description, width := st.size.1
             height := st.size.2, sheet, dur := d, cycle
             loops := s.loop.isSome, pauses, posterTime, poster, sampled }
  return (run.run { memory := st.memory }).1

end Web

end PILean.Scene
