/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.SmilEval
import PILean.Scene.Web
import PILean.Svg.Inert
import PILeanTest.Morphs
import PILeanTest.Scenes

/-!
# Checks of the web output of scenes

The animated file of a scene (`Scene.web`) is evaluated at a time without a browser and compared
with the picture of the scene at that time, drawn directly (`Picture.drawing`).

`seenInFile` reads the tree of the file as a browser does: `Smil.snapshot` gives each animated
attribute its value, and what is left is flattened: transformations, opacities, clips, the colors
that the style sheet gives to the classes, and the part of a line that a dash shows. Two copies of
a shape over each other, by which the file paints, are one shape of the mixed color. `seenInPicture`
flattens the shapes of the drawing in the same terms. `difference?` compares the two lists: the same
shapes in the same order, each point within 0.05 pixels, each channel of a color within 3 of 255
levels, each opacity within 0.01. Neither side uses the tracks of the writer.

**Insets, trails and numbers** (`settled`). A file leaves out what is outside of the box of an
inset, it may draw one line in pieces that join, the last piece of a trail by itself, and a text
that changes is one shape for each glyph. So on both sides the shapes outside of the box are left
out, the lines that go on from one another are one line, and each glyph is a shape. The opacity of
what is in an inset, of a line that is joined and of a glyph is compared as a whole, with that of
the groups around it.

A scene is compared at every boundary and just before and after it, at times inside every clip that
are not multiples of the times that the writer tests, after the end when it does not loop, and in
the seam.

## Main definitions

* `webScenes`: scenes for what the samples of `PILeanTest.Scenes` do not have.
* `fileProblems`: what is wrong with the file of a scene.
* `checks`: the checks, by name; `defects`: changes of a file that `fileProblems` must report.
* `writeFiles`: the files of the scenes, for a browser.
-/

namespace PILeanTest.SceneWeb

open PILean PILean.Picture PILean.Scene PILean.Svg PILean.Anim PILeanTest.Scenes

/-! ### What is seen -/

/-- What a shape is painted with: a color, or a gradient by its numbers and its stops. -/
inductive Look where
  /-- One color. -/
  | flat (c : Array Float)
  /-- A gradient: its geometry, and each stop with its place and its channels. -/
  | gradient (geometry : Array Float) (stops : Array (Float × Array Float))
  deriving Inhabited, Repr

/-- A shape as it is seen, in the pixels of the page, with the origin at its center. -/
structure Seen where
  /-- The outline; for a line, the part that is drawn. -/
  outline : Outline
  /-- The width of the line; `none` for a fill. -/
  width : Option Float
  /-- The dash pattern and its offset. -/
  dash : Array Float := #[]
  /-- The cap, the join and the miter limit of the line. -/
  ends : String × String × Float := ("butt", "miter", 4)
  /-- What it is painted with. -/
  look : Look
  /-- The opacity of the shape by itself. -/
  alpha : Float
  /-- The opacity of the groups around it. -/
  around : Float := 1
  /-- The clips, from the outside in. -/
  clips : Array Outline := #[]
  /-- Whether an even-odd rule fills it. -/
  evenOdd : Bool := false
  /-- How much farther than `0.05` pixels a point may be. -/
  room : Float := 0
  /-- True if its opacity counts as a whole, with that of the groups around it. -/
  loose : Bool := false
  /-- True if it reaches less than `0.2` pixels into the box of its inset. -/
  touches : Bool := false
  /-- For a line with flat ends that is made of lines that meet: the corners at which they meet. -/
  gaps : Array Point := #[]
  /-- The corners of the line at which a joint is drawn by itself (`jointOf?`), and those at which a
  dash with flat or square ends or pointed joins ends (`cornersAtEnds`). -/
  joints : Array Point := #[]
  deriving Inhabited

/-- The channels of a color. -/
def channels (c : Rgba) : Array Float := #[c.r, c.g, c.b].map (·.toNat.toFloat)

/-- The value of an attribute. -/
def attr? (as : Array (String × String)) (k : String) : Option String := Smil.attr? as k

/-- The first number of an attribute. -/
def num? (as : Array (String × String)) (k : String) : Option Float :=
  (attr? as k).bind fun v => (Smil.numbers v)[0]?

/-- The colors that the style sheet gives to each class under `scope`: the text between
`scope.name{` and `}` for each rule of that scope. -/
def rulesOf (css scope : String) : Std.HashMap String Rgba :=
  ((css.splitOn (scope ++ ".pilean-")).tail).foldl (init := {}) fun m piece =>
    let rule := (piece.splitOn "}").headD ""
    match rule.splitOn "{" with
    | [name, body] =>
      match ((body.splitOn "#").getD 1 "").take 6 |>.toString |> (Rgba.ofHex? <| "#" ++ ·) with
      | some c => if name.contains ' ' then m else m.insert ("pilean-" ++ name) c
      | none => m
    | _ => m

/-- The first element with the name in the tree. -/
partial def findElement (name : String) : Node → Option Node
  | .text _ => none
  | n@(.element m _ cs) => if m == name then some n else cs.findSome? (findElement name)

/-- The elements with ids in the tree. -/
partial def byId (acc : Std.HashMap String Node) : Node → Std.HashMap String Node
  | .text _ => acc
  | n@(.element _ as cs) =>
    let acc := match attr? as "id" with
      | some i => acc.insert i n
      | none => acc
    cs.foldl byId acc

/-- The map of a `transform` attribute with one function. -/
def affineOf (v : String) : Affine :=
  let xs := Smil.numbers v
  let x := fun i => xs.getD i 0
  if v.startsWith "translate" then .translate (x 0) (x 1)
  else if v.startsWith "scale" then .scale (x 0) (x 0)
  else
    let a := x 0 * 3.141592653589793 / 180
    ((Affine.translate (x 1) (x 2)).comp (.rotate a)).comp (.translate (-x 1) (-x 2))

/-- What the reading of a file needs. -/
structure Page where
  /-- The colors of the classes. -/
  colors : Std.HashMap String Rgba
  /-- The definitions. -/
  defs : Std.HashMap String Node

/-- The id in `url(#id)`. -/
def urlId (v : String) : String := ((v.drop 5).dropEnd 1).toString

/-- The paint of an element for the property `prop`. -/
def Page.look (p : Page) (as : Array (String × String)) (m : Affine) (prop : String) : Look :=
  let color := fun (as : Array (String × String)) (prop : String) =>
    channels <| ((attr? as "class").bind fun c => p.colors[c]?).getD
      (((attr? as prop).bind Rgba.ofHex?).getD ⟨255, 0, 255, 255⟩)
  match attr? as prop with
  | some v =>
    if v.startsWith "url(#" then
      match p.defs[urlId v]? with
      | some (.element n gs cs) =>
        let x := fun k => (num? gs k).getD 0
        let stops := cs.filterMap fun
          | .element "stop" as _ => some ((num? as "offset").getD 0, color as "stop-color")
          | _ => none
        let k := m.maxScale
        if n == "radialGradient" then
          let c := m.apply ⟨x "cx", x "cy"⟩
          .gradient #[c.x, c.y, x "r" * k] stops
        else
          let a := m.apply ⟨x "x1", x "y1"⟩
          let b := m.apply ⟨x "x2", x "y2"⟩
          .gradient #[a.x, a.y, b.x, b.y] stops
      | _ => .flat #[]
    else .flat (color as prop)
  | none => .flat #[]

/-- The part of the outline (of one line) between two fractions of its length. -/
def partOf (o : Outline) (lo hi : Float) : Outline :=
  match (Curve.subs o)[0]? with
  | some s =>
    let len := s.length
    if lo ≤ 0 && hi ≥ 1 then o
    else Curve.ofSubs #[{ s with closed := false }.cut (max 0 lo * len) (min 1 hi * len)]
  | none => o

/-- The corners inside of the outline (of one line) at which the part between two fractions of its
length starts or ends, by the measure of a browser: browsers paint the whole joint there.
They measure straight pieces well and curves to about half a pixel. The values between two key frames
are read here with six decimals. -/
def cornersAtEnds (o : Outline) (lo hi : Float) : Array Point := Id.run do
  let some s := (Curve.subs o)[0]? | return #[]
  let (a, b) := (lo * s.length, hi * s.length)
  let room := if s.pieces.all (·.pts.size == 2) then min 0.0015 (0.0000015 * s.length)
    else 0.5
  let mut at_ : Float := 0
  let mut out : Array Point := #[]
  let mut before : Option Point := none
  for p in s.pieces do
    if p.length ≤ 1e-9 then continue
    if let some u := before then
      if Curve.dot u (Curve.unit (p.dir 0)) < 0.99 && a < b &&
          ((a - at_).abs ≤ room || (b - at_).abs ≤ room) then out := out.push p.first
    before := some (Curve.unit (p.dir 1))
    at_ := at_ + p.length
  return out

/-- True if the two outlines have the same commands and points within `tol`. -/
def sameOutline (tol : Float) (a b : Outline) : Bool :=
  a.cmds.size == b.cmds.size && (a.cmds.zip b.cmds).all fun (c, d) =>
    let ps := c.points
    let qs := d.points
    ps.length == qs.length && (ps.zip qs).all fun (p, q) => (p - q).norm ≤ tol

/-- The color `b` at the opacity `beta` over the color `a` at the opacity `alpha`: the color and the
opacity of the two. -/
def over (a : Array Float) (alpha : Float) (b : Array Float) (beta : Float) : Array Float × Float :=
  let o := 1 - (1 - alpha) * (1 - beta)
  if o ≤ 0 then (b, 0)
  else ((a.zip b).map fun (x, y) => (y * beta + x * alpha * (1 - beta)) / o, o)

/-- The list with one more shape: a shape with the outline of the one before it, inside the same
group, is a coat of paint over it. -/
def addSeen (out : Array Seen) (s : Seen) (first : Nat) : Array Seen :=
  if s.alpha ≤ 0 then out
  else match out.back? with
    | some b =>
      if out.size > first && b.width == s.width && sameOutline 1e-9 b.outline s.outline
      then match b.look, s.look with
        | .flat c, .flat d =>
          let (e, a) := over c b.alpha d s.alpha
          out.pop.push { s with look := .flat e, alpha := a }
        | .gradient g s₁, .gradient h s₂ =>
          if g == h && s₁.map (·.1) == s₂.map (·.1) then
            let stops := (s₁.zip s₂).map fun ((o, c), (_, d)) => (o, (over c b.alpha d s.alpha).1)
            let (_, a) := over #[] b.alpha #[] s.alpha
            out.pop.push { s with look := .gradient g stops, alpha := a }
          else out.push s
        | _, _ => out.push s
      else out.push s
    | none => out.push s

/-- The shapes of a group whose own opacity is `o`, added to `out`: the opacity of a group of one
shape is that of the shape. -/
def closeGroup (out inner : Array Seen) (o : Float) : Array Seen :=
  if o ≤ 0 then out
  else if inner.size == 1 then out ++ inner.map fun s => { s with alpha := s.alpha * o }
  else out ++ inner.map fun s => { s with around := s.around * o }

/-- The shapes that are seen of a node under the map `m`. -/
partial def Page.read (p : Page) (m : Affine) (clips : Array Outline) (out : Array Seen) :
    Node → Array Seen
  | .text _ => out
  | .element n as cs =>
    let o := (num? as "opacity").getD 1
    match n with
    | "defs" | "style" | "title" | "desc" => out
    | "g" =>
      if attr? as "class" == some Animation.posterClass then out else
      let m := match attr? as "transform" with
        | some v => m.comp (affineOf v)
        | none => m
      let clips := match (attr? as "clip-path").bind fun v => p.defs[urlId v]? with
        | some (.element _ _ #[.element _ ds _]) =>
          clips.push ((Raster.parsePathData ((attr? ds "d").getD "")).transform m)
        | _ => clips
      let plain := (attr? as "opacity").isNone && (attr? as "clip-path").isNone
      if plain then cs.foldl (fun out c => p.read m clips out c) out
      else closeGroup out (cs.foldl (fun out c => p.read m clips out c) #[]) o
    | _ =>
      let d := if n == "rect" then
          let x := fun k => (num? as k).getD 0
          -- from the lower left corner, as the page of a picture is drawn
          Outline.rect (x "x") (x "y" + x "height") (x "width") (-x "height")
        else Raster.parsePathData ((attr? as "d").getD "")
      let k := m.maxScale
      let fill := (attr? as "fill").getD "none" != "none"
      if fill then
        addSeen out { outline := d.transform m, width := none, look := p.look as m "fill"
                      alpha := o, clips, evenOdd := attr? as "fill-rule" == some "evenodd" } 0
      else
        let dash := Smil.numbers ((attr? as "stroke-dasharray").getD "")
        let offset := (num? as "stroke-dashoffset").getD 0
        let width := (num? as "stroke-width").getD 1 * k
        let part := (attr? as "pathLength").isSome
        -- a line without a dash pattern is drawn whole
        let line := if !part || dash.isEmpty then d
          else partOf d (-offset) (dash.getD 0 1 - offset)
        if line.cmds.isEmpty then out else
        -- a round end is over the round joint
        let round := ["stroke-linecap", "stroke-linejoin"].all (attr? as · == some "round")
        addSeen out { outline := line.transform m, width := some width
                      joints := if !part || round then #[] else
                        (cornersAtEnds d (-offset) (dash.getD 0 1 - offset)).map m.apply
                      dash := if part then #[] else (dash.push offset).map (· * k)
                      look := p.look as m "stroke", alpha := o, clips
                      ends := ((attr? as "stroke-linecap").getD "butt",
                        (attr? as "stroke-linejoin").getD "miter",
                        (num? as "stroke-miterlimit").getD 4) } 0

/-- The body of the first block of the style sheet that starts with `head`, up to the end of its
last rule. -/
def blockOf (css head : String) : Option String :=
  match css.splitOn (head ++ "{") with
  | _ :: rest :: _ => (rest.splitOn "}}").head?.map (· ++ "}")
  | _ => none

/-- What is wrong with the style sheet of the file: the dark colors of a page that asks for them are
not those of a reader whose system does, or the rules for reduced motion are not there. -/
def styleProblems (root : Node) : List String :=
  let css := match findElement "style" root with
    | some (.element _ _ #[.text s]) => s
    | _ => ""
  let colors := fun (m : Std.HashMap String Rgba) =>
    (m.toList.map fun (n, c) => (n, c.rgbHex, c.a)).mergeSort fun a b => a.1 ≤ b.1
  let asked := colors (rulesOf css ":root[data-theme=dark] ")
  let system := colors (((blockOf css "@media (prefers-color-scheme:dark)").map
    (rulesOf · ":root:not([data-theme=light]) ")).getD {})
  let still := (blockOf css "@media (prefers-reduced-motion: reduce)").getD ""
  let has := fun (s t : String) => (s.splitOn t).length > 1
  (if asked == system then [] else ["the dark colors of the system are not those of the page"]) ++
    if (byClass Animation.posterClass root) == 0 || (byClass Animation.liveClass root == 1 &&
      has css ("." ++ Animation.posterClass ++ "{display:none}") &&
      has still ("." ++ Animation.posterClass ++ "{display:inline}") &&
      has still ("." ++ Animation.liveClass ++ "{visibility:hidden;opacity:0}")) then []
    else ["the poster is not shown under reduced motion"]
where
  /-- The number of elements with the class. -/
  byClass (c : String) : Node → Nat
    | .text _ => 0
    | .element _ as cs => (if attr? as "class" == some c then 1 else 0) +
        (cs.attach.map fun ⟨n, _⟩ => byClass c n).sum

/-- A line without a dash pattern along several contours as one line for each contour: the file draws
the contours of a letter that is being written with a dash for each. -/
def Seen.contours (s : Seen) : Array Seen :=
  if s.width.isNone || s.dash.any (· != 0) then #[s] else
  let subs := Curve.subs s.outline
  if subs.size ≤ 1 then #[s] else subs.map fun c => { s with outline := Curve.ofSubs #[c] }

/-- What is seen of the file `root` at the time `t` in the light or the dark theme. -/
def seenInFile (root : Node) (dark : Bool) (t : Float) : Except String (Array Seen) := do
  let now ← Smil.snapshot 256 root t
  let css := match findElement "style" root with
    | some (.element _ _ #[.text s]) => s
    | _ => ""
  let colors := if dark then rulesOf css ":root[data-theme=dark] "
    else rulesOf ((css.splitOn "@media").headD "") ""
  let page : Page := { colors, defs := byId {} now }
  let .element _ _ kids := now | throw "no root"
  return (kids.foldl (fun out n => page.read {} #[] out n) #[]).flatMap Seen.contours

/-- What is seen of a shape of a drawing under the map `m`, at the scale of its lines. -/
partial def readShape (m : Affine) (clips : Array Outline) (out : Array Seen) :
    Canvas.Shape → Array Seen
  | .path p fill line op rule =>
    let q := p.transform m
    let k := m.maxScale
    let out := match fill with
      | some (.solid c) => addSeen out
          { outline := q, width := none, look := .flat (channels c),
            alpha := op * c.a.toNat.toFloat / 255, clips, evenOdd := rule == .evenOdd } out.size
      | some (.paint g) =>
        let stops := fun (s : Array Raster.Stop) =>
          (Raster.sampledStops s).map fun (o, c) => (o, channels c)
        let look : Look := match g with
          | .solid c => .flat (channels c)
          | .linear a b s =>
            let a := m.apply a
            let b := m.apply b
            .gradient #[a.x, a.y, b.x, b.y] (stops s)
          | .radial c r s => let c := m.apply c; .gradient #[c.x, c.y, r * k] (stops s)
        addSeen out { outline := q, width := none, look, alpha := op, clips
                      evenOdd := rule == .evenOdd } out.size
      | none => out
    match line with
    | some l => addSeen out
        { outline := q, width := some (l.width * k), look := .flat (channels l.ink)
          dash := if l.dash.isEmpty then #[0] else (l.dash.push l.dashOffset).map (· * k)
          ends := (l.cap, l.join, l.miterLimit.getD 4)
          alpha := op * l.ink.a.toNat.toFloat / 255, clips } out.size
    | none => out
  | .text .. => out
  | .tagged _ c => readShape m clips out c
  | .group cs t op clip _ =>
    let m := m.comp t
    let clips := match clip with
      | some c => clips.push (c.transform m)
      | none => clips
    if op == 1 && clip.isNone then cs.foldl (fun out c => readShape m clips out c) out
    else closeGroup out (cs.foldl (fun out c => readShape m clips out c) #[]) op

/-- What is seen of a picture. A clip to its view is the edge of the file. -/
def seenInPicture (pic : Picture Rat) (theme : Theme) : Array Seen :=
  let d := pic.drawing { theme }
  let m := Affine.translate (-d.width / 2) (-d.height / 2)
  let page := (Outline.rect 0 0 d.width d.height).controlBounds.map fun b =>
    ({ b with x0 := b.x0 - d.width / 2, x1 := b.x1 - d.width / 2, y0 := b.y0 - d.height / 2,
              y1 := b.y1 - d.height / 2 } : Box)
  let isPage := fun (o : Outline) => o.cmds.size ≤ 5 && match o.controlBounds, page with
    | some a, some b => [a.x0 - b.x0, a.y0 - b.y0, a.x1 - b.x1, a.y1 - b.y1].all (·.abs < 0.001)
    | _, _ => false
  ((readShape m #[] #[] d.shape).map fun s =>
    { s with clips := s.clips.filter (!isPage ·) }).flatMap Seen.contours

/-- The boxes of the insets of a scene, in the pixels of the page from its center. -/
def windowsOf (s : Scene Rat) : List Box :=
  if s.insets.isEmpty then [] else
  let d := (s.at 0).drawing {}
  let f := Exact.toFloat
  s.insets.map fun i => ⟨(f i.lo.1 - 1 / 2) * d.width, (1 / 2 - f i.hi.2) * d.height,
    (f i.hi.1 - 1 / 2) * d.width, (1 / 2 - f i.lo.2) * d.height⟩

/-- True if the line `b` goes on where the line `a` ends, with the same looks. -/
def goesOn (a b : Seen) : Bool :=
  let same := fun (x y : Array Float) =>
    x.size == y.size && (x.zip y).all fun (p, q) => (p - q).abs ≤ 1
  a.width.isSome && a.width == b.width && a.ends == b.ends && a.dash.all (· == 0) &&
    b.dash.all (· == 0) && (a.alpha * a.around - b.alpha * b.around).abs ≤ 0.002 &&
    a.clips.size == b.clips.size && (match a.look, b.look with
      | .flat c, .flat d => same c d
      | _, _ => false) &&
    match ((Curve.subs a.outline).filter (!·.pieces.isEmpty)).back?,
      (Curve.subs b.outline)[0]? with
    | some p, some q => !p.closed && !q.closed && (p.last - q.first).norm ≤ 0.03
    | _, _ => false

/-- True if the directions differ by more than a hundredth of a turn. -/
def sharp (u v : Point) : Bool := Curve.dot u v < 0.998

/-- The corner of the joint `s` of the line `a`: two short segments that meet at an angle at the end
of a piece of the line, in its looks. -/
def jointOf? (a s : Seen) : Option Point :=
  match ((Curve.subs s.outline)[0]?.map (·.pieces)).getD #[] with
  | #[p, q] =>
    let ends := (Curve.subs a.outline).flatMap fun l => l.pieces.flatMap fun b => #[b.first, b.last]
    if a.width == s.width && a.ends == s.ends && p.length + q.length ≤ s.width.getD 0 &&
        (a.alpha * a.around - s.alpha * s.around).abs ≤ 0.002 &&
        sharp (Curve.unit (p.dir 1)) (Curve.unit (q.dir 0)) &&
        ends.any fun e => (e - p.last).norm ≤ 0.03 then some p.last else none
  | _ => none

/-- The line of `a` and `b`, of which the second goes on from the first. -/
def joined (a b : Seen) : Seen :=
  -- a move after the last piece of a line draws nothing
  let own := match a.outline.cmds.back? with
    | some (.move _) => a.outline.cmds.pop
    | _ => a.outline.cmds
  let gap := match (Curve.subs a.outline).back?.bind (·.pieces.back?),
      (Curve.subs b.outline)[0]?.bind (·.pieces[0]?) with
    | some p, some q => if a.ends.1 == "butt" &&
        sharp (Curve.unit (p.dir 1)) (Curve.unit (q.dir 0)) then #[p.last] else #[]
    | _, _ => #[]
  { a with gaps := a.gaps ++ gap ++ b.gaps, joints := a.joints ++ b.joints
           outline := ⟨own ++ b.outline.cmds.filter fun
      | .move _ => false
      | _ => true⟩
           alpha := a.alpha * a.around, around := 1, loose := true }

/-- The radius of the circle through three points, at most `100000`; `0` for points on a line. -/
def radiusThrough (p q r : Point) : Float :=
  let twice : Float := ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)).abs
  let sides : Float := (q - p).norm * (r - q).norm * (r - p).norm
  if twice < 1e-9 then 0 else min 100000 (sides / (2 * twice))

/-- The room for the points of a line with cubic pieces: `0.0003` of the greatest radius of the
circles through the ends and the middle of its pieces. A picture draws the arc of a trail that is on
its way in as many pieces as it takes then, and the file has the pieces of the whole arc; both leave
the circle by up to `0.00027` of its radius. -/
def arcRoom (o : Outline) : Float := Id.run do
  let mut room : Float := 0
  for s in Curve.subs o do
    for b in s.pieces do
      if b.pts.size == 4 then
        room := max room (0.0003 * radiusThrough b.first (b.at_ 0.5) b.last)
  return room

/-- What is seen with `windows` as the boxes of insets: without the shapes outside of the box of
their inset, the dashed lines there only near the box, lines that go on from one another as one
line, and each glyph of a filled outline by itself (see the module docstring). With `arcs`, a line
with curved pieces has the room `arcRoom`. -/
def settled (windows : List Box) (seen : Array Seen) (arcs : Bool := false) :
    Array Seen := Id.run do
  let mut out : Array Seen := #[]
  for s in seen do
    let window := (s.clips[0]?.bind (·.controlBounds)).bind fun b => windows.find? fun w =>
      [w.x0 - b.x0, w.y0 - b.y0, w.x1 - b.x1, w.y1 - b.y1].all fun x => x.abs ≤ 0.05
    let mut parts : Array Seen := #[s]
    if let some w := window then
      let some b := s.outline.controlBounds | continue
      let r := s.width.getD 0
      let depth := [w.x1 - (b.x0 - r), b.x1 + r - w.x0, w.y1 - (b.y0 - r), b.y1 + r - w.y0].foldl
        min (1 / 0)
      if depth < -0.2 then continue
      let s := { s with loose := true, touches := depth < 0.2 }
      let dash := s.dash.extract 0 (s.dash.size - 1)
      parts := if dash.isEmpty then #[s] else
        let line : Canvas.Line :=
          { ink := ⟨0, 0, 0, 255⟩, width := s.width.getD 1, dash
            dashOffset := s.dash.back?.getD 0, miterLimit := some s.ends.2.2 }
        match Picture.Impl.nearBox 8 w (.path s.outline none (some line)) with
        | .group cs .. => cs.filterMap fun
          | .path o _ (some l) .. =>
            some { s with outline := o, dash := dash.push l.dashOffset }
          | _ => none
        | _ => #[s]
    parts := parts.flatMap fun s => match s.width, s.look with
      | none, .flat _ =>
        let gs := glyphsOf s.outline
        if gs.size < 2 then #[s] else gs.map fun g => { s with outline := g, loose := true }
      | _, _ => #[if arcs then { s with room := arcRoom s.outline } else s]
    for s in parts do
      match out.back? with
      | some b => out := match jointOf? b s with
        | some p => out.pop.push { b with
            joints := b.joints.push p, alpha := b.alpha * b.around, around := 1, loose := true }
        | none => if goesOn b s then out.pop.push (joined b s) else out.push s
      | none => out := out.push s
  return out

/-! ### Comparison -/

/-- Points of the outline at equal fractions of the lengths of its subpaths. -/
def pointsAlong (o : Outline) : Array Point :=
  (Curve.subs o).flatMap fun s =>
    let len := s.length
    (Array.range 25).map fun i => (s.pointAt (len * i.toFloat / 24)).1

/-- The greatest distance of the points of two outlines. Outlines with different commands (a line
cut at the end of a piece or just after it) are compared at equal fractions of their lengths. -/
def outlineError (a b : Outline) : Float :=
  if sameOutline 0.05 a b then 0
  else
    let points := fun (o : Outline) =>
      if a.cmds.size == b.cmds.size then o.cmds.flatMap (·.points.toArray) else pointsAlong o
    let ps := points a
    let qs := points b
    let far := fun (ps qs : Array Point) =>
      if ps.size != qs.size then 1000 else (ps.zip qs).foldl (fun m (p, q) => max m (p - q).norm) 0
    let e := far ps qs
    -- lines of as many commands may still be cut at different places
    if e > 0.05 && a.cmds.size > 1 && a.cmds.size == b.cmds.size && !a.cmds.contains .close then
      min e (far (pointsAlong a) (pointsAlong b)) else e

/-- True if the numbers are as many and within `tol`. -/
def near (tol : Float) (a b : Array Float) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) => (x - y).abs ≤ tol

/-- What differs between a shape of the file and a shape of the picture. -/
def shapeDifference? (a b : Seen) : Option String :=
  let width := fun (s : Seen) => s.width.getD (-1)
  let near_ := fun (p q : Point) => (p - q).norm ≤ 0.05
  -- the corners inside of the line in the picture
  let corners := (Curve.subs b.outline).flatMap fun l => (l.pieces.extract 1 l.pieces.size).map
    (·.first)
  let e := outlineError a.outline b.outline
  if a.width.isSome != b.width.isSome then some "a fill and a line"
  else if a.gaps.any fun p => !a.joints.any (near_ p) then some "a corner has no joint"
  else if a.joints.any fun p => !corners.any (near_ p) then
    some "a joint is drawn, or a dash ends, at a corner that is not inside of the line"
  else if e == 1000 then
    some s!"a shape of {a.outline.cmds.size} commands, not of {b.outline.cmds.size}"
  else if e > 0.05 + max a.room b.room then some s!"a point is {e} pixels away"
  else if (width a - width b).abs > 0.02 then some s!"the width is {width a}, not {width b}"
  else if !near 0.05 a.dash b.dash && !(a.dash.all (· == 0) && b.dash.all (· == 0)) then
    some s!"the dashes are {a.dash}, not {b.dash}"
  else if a.width.isSome && (a.ends.1 != b.ends.1 || a.ends.2.1 != b.ends.2.1 ||
      (a.ends.2.2 - b.ends.2.2).abs > 0.001) then
    some s!"the ends and the corners of the line are {a.ends}, not {b.ends}"
  else if a.loose || b.loose then
    if (a.alpha * a.around - b.alpha * b.around).abs > 0.01 then
      some s!"the opacity as a whole is {a.alpha * a.around}, not {b.alpha * b.around}"
    else looks
  else if (a.alpha - b.alpha).abs > 0.01 then some s!"the opacity is {a.alpha}, not {b.alpha}"
  else if (a.around - b.around).abs > 0.01 then
    some s!"the opacity of the groups is {a.around}, not {b.around}"
  else looks
where
  /-- What differs in the rule, the clips and the paint. -/
  looks : Option String :=
  if a.evenOdd != b.evenOdd then some "another fill rule"
  else if a.clips.size != b.clips.size ||
      (a.clips.zip b.clips).any fun (c, d) => outlineError c d > 0.05 then some "another clip"
  else match a.look, b.look with
    | .flat c, .flat d =>
      -- a color that is almost clear is seen less
      if near (3 / max 0.05 (a.alpha * a.around)) c d then none
      else some s!"the color is {c}, not {d}"
    | .gradient g s, .gradient h t =>
      if near 0.06 g h && s.size == t.size &&
        (s.zip t).all (fun ((o, c), (q, d)) => (o - q).abs < 0.001 && near 3 c d) then none
      else
        let far := fun (a b : Array Float) =>
          (a.zip b).foldl (fun (m : Float) (x, y) => max m (x - y).abs) 0
        some s!"another gradient: {far g h} pixels, {s.size} and {t.size} stops, places off by \
          {far (s.map (·.1)) (t.map (·.1))}, colors by \
          {far (s.flatMap (·.2)) (t.flatMap (·.2))} levels"
    | _, _ => some "a color and a gradient"

/-- The first difference of two lists of shapes. A shape that is almost clear, almost no line or
almost outside of its inset may be in one list only. -/
def difference? : (fuel : Nat) → List Seen → List Seen → Option String
  | 0, _, _ => some "too many shapes"
  | n + 1, a, b =>
    let faint := fun (s : Seen) => s.touches || s.alpha * s.around ≤ 0.012 ||
      (s.width.isSome && (Curve.lengths s.outline).foldl (· + ·) 0 ≤ 0.05)
    match a, b with
    | [], [] => none
    | x :: xs, y :: ys =>
      match shapeDifference? x y with
      | none => difference? n xs ys
      | some e => if faint x then difference? n xs (y :: ys)
        else if faint y then difference? n (x :: xs) ys else some e
    | x :: xs, [] =>
      if faint x then difference? n xs [] else some "a shape that is not in the picture"
    | [], y :: ys =>
      if faint y then difference? n [] ys else some "a shape of the picture is missing"

/-! ### The checks of a file -/

/-- The time `t`, or the frame of the file before it when a text of the scene changes faster than the
frames of a screen around `t`: the file has the pictures of such a clip at its frames, sixty a
second, and `cuts` are the times at which a text changes, in spans of the scene between `times`. -/
def atFrame (times : List Rat) (cuts : Array Rat) (t : Rat) : Rat :=
  match (times.zip times.tail).find? fun (u, v) => u ≤ t && t < v with
  | none => t
  | some (u, v) =>
    let inside := cuts.filter fun c => u < c && c < v
    if !(inside.zip (inside.extract 8 inside.size)).any fun (a, b) => b - a < 8 * frameTime then t
    else
      let n : Rat := (((v - u) / frameTime).ceil.toNat : Rat)
      u + (v - u) * (((t - u) * n / (v - u)).floor : Rat) / n

/-- The time at which the scene and its file are compared for the time `t`: `t` itself, or a frame of
the file (`atFrame`). -/
def comparedAt (s : Scene Rat) : Rat → Rat :=
  let st := Stage.of s {}
  if st.numbers.size < 9 then id else atFrame st.times st.numbers

/-- The times at which the file of a scene is compared: each boundary, just before and after it,
times inside each segment and, for a scene that does not loop, times after its end, where it stays
on its last picture. Where the file has the pictures of its frames alone, the times are those of
frames (`atFrame`). -/
def fileTimes (s : Scene Rat) : List Rat :=
  let d := s.dur
  List.map (comparedAt s) <|
  s.boundaries.flatMap (fun t => [t, t - 1 / 500, t + 1 / 500].filter fun x => 0 ≤ x && x ≤ d) ++
    (s.segments.flatMap fun (a, b) =>
      [1 / 97, 5 / 61, 11 / 53, 17 / 47, 23 / 43, 29 / 41, 31 / 37, 71 / 73].map
        (fun f => a + (b - a) * f)) ++
    if s.loop.isNone && 0 < d then [d + 1, 2 * d + 1 / 3, 7 * d] else []

/-- The times, as parts of the cycle, at which an animation of the file goes from one value to
another at one moment. -/
partial def switches (acc : Array Float := #[]) : Node → Array Float
  | .text _ => acc
  | .element _ as cs =>
    let own := if attr? as "calcMode" == some "discrete" then
      (((attr? as "keyTimes").getD "").splitOn ";").toArray.filterMap (Smil.numbers · |>.back?)
      else #[]
    cs.foldl (init := acc ++ own) fun acc c => switches acc c

/-- Times a thousandth of a second before and after up to 12 of the switches of the file, evenly
spread over all of them, with the times of the scene (`comparedAt`). Next to a time at which a clip or
a piece of a trail starts, nearer than the time for which the file holds the picture there
(`startRest`), the file is not that of the scene. `fileTimes` has times just outside for the clips. -/
def switchTimes (s : Scene Rat) (cycle : Rat) (root : Node) : List Rat :=
  let ts := (((switches #[] root).map fun x =>
    ((x * 1e8).round.toUInt64.toNat : Rat) / 100000000 * cycle).qsort (· < ·)).toList.eraseReps
  let ts := (ts.filter fun t => 1 / 1000 < t && t + 1 / 1000 < s.dur).toArray
  let n := min 12 ts.size
  let starts := (Stage.of s {}).times
  ((List.range n).flatMap fun i =>
    let t := ts.getD (i * ts.size / n) 0
    [t - 1 / 1000, t + 1 / 1000].filter fun x => starts.all fun b =>
      startRest cycle ≤ x - b || startRest cycle ≤ b - x).map (comparedAt s)

/-- True if the file has an animation of a single value, which WebKit does not apply. -/
partial def hasLoneValue : Node → Bool
  | .text _ => false
  | .element _ as cs =>
    (attr? as "values").any (fun v => (v.splitOn ";").length < 2) || cs.any hasLoneValue

/-- What is wrong with the tree `root` as the file of the scene `s`, at the times `ts` of the scene:
an animation on another clock, a time at which something is seen that is not the picture of the
scene there. -/
def treeProblems (s : Scene Rat) (cycle : Rat) (root : Node) (ts : List Rat)
    (themes : List (Bool × Theme) := [(false, .light), (true, .dark)]) : List String := Id.run do
  if let some e := Smil.cycleProblem? root then return [e]
  let allowed := Smil.animatedAttributes ++ Smil.drawnAttributes
  if let some e := Smil.invariantProblemOf? allowed 256 root then return [e]
  if hasLoneValue root then return ["an animation has a single value"]
  if (Smil.clocks 256 root).any (·[0]? != some (some (Smil.durText cycle))) then
    return ["an animation with another duration than the cycle"]
  let once := s.loop.isNone
  if (Smil.clocks 256 root).any (·[4]? != some (some (if once then "1" else "indefinite"))) then
    return ["an animation that repeats, or does not, against the loop of the scene"]
  let mut out : List String := styleProblems root
  let windows := windowsOf s
  for (t, pic) in ts.zip (s.atAll ts) do
    for (dark, theme) in themes do
      match seenInFile root dark (Exact.toFloat t) with
      | .error e => out := out ++ [s!"at {t}: {e}"]
      | .ok seen =>
        let settled := settled windows (arcs := s.trails.any (·.fade.isNone))
        if let some e := difference? 100000 (settled seen).toList
            (settled (seenInPicture pic theme)).toList then
          out := out ++ [s!"at {Exact.toFloat t} s{if dark then " (dark)" else ""}: {e}"]
    if out.length > 4 then return out
  return out

/-- The opacity of everything but the page in the file at the time `t`: that of the outermost
group. -/
def seamLevel (root : Node) (t : Rat) : Option Float := do
  let now := (Smil.snapshot 256 root (Exact.toFloat t)).toOption
  let .element _ _ kids := now.getD (.text "") | none
  let isGroup : Node → Bool := fun
    | .element "g" .. => true
    | _ => false
  let some (Node.element _ _ inner) := kids.find? isGroup | none
  match inner[0]? with
  | some (Node.element "g" as _) => (attr? as "opacity").bind fun v => (Smil.numbers v)[0]?
  | _ => none

/-- What is wrong with the file `file` of the scene, also around its switches if `closely`. -/
def problemsOf (s : Scene Rat) (file : Except String WebData) (closely : Bool := true) :
    List String :=
  match file with
  | .error e => [e]
  | .ok w =>
    let svg := w.svg
    let root := w.sheet.root
    (match inertProblem? svg with
      | some e => [s!"the file is not inert: {e}"]
      | none => []) ++
    (if w.cycle == (webClock s).2 && w.loops == s.loop.isSome then []
      else ["the cycle is not that of the scene"]) ++
    treeProblems s w.cycle root
      (fileTimes s ++ if closely then switchTimes s w.cycle root else [])

/-- What is wrong with the file of the scene. -/
def fileProblems (s : Scene Rat) (opts : WebOptions := {}) (closely : Bool := true) : List String :=
  problemsOf s (s.web opts) closely

/-! ### Scenes for what the samples do not have -/

/-- Two overlapping disks in one scope: the scope fades as one whole. The middle one of three boxes
goes to the front. -/
def fadesAndLayers : Scene Rat where
  title := "A scope fades as a whole, and a box comes to the front"
  stage :=
    [ scope [disk at(-4, 0) 1 |>.paint (.flat (.accent 0) true),
        disk at(-3, 0) 1 |>.paint (.flat (.accent 1) true)] |>.named "pair",
      box (0, -1) (2, 1) |>.paint (.flat (.accent 0) true) |>.named "a",
      box (1, 0) (3, 2) |>.paint (.flat (.accent 1) true) |>.named "b",
      box (2, -1) (4, 1) |>.paint (.flat (.accent 2) true) |>.named "c" ]
  play :=
    [ fade "pair" (3 / 10), toLayer "b" .foreground,
      together [slide "b" (0, -1), fade "pair" 1], toLayer "b" .background, paint "b" .ink,
      together [fadeOut "pair", turn "a" (1 / 3)], appear "pair", wait (1 / 4), vanish "c",
      wait (1 / 4) ]

/-- Turns of a group with a text and a node: about its center while it slides, about another point,
two turns at one time, more than a full turn. -/
def turnsOfAGroup : Scene Rat where
  title := "Turns that meet slides, with texts that stay upright"
  stage :=
    [ scope [box (-1, -1) (1, 1) |>.tint,
        node "t" "$x^2$" |>.pos at(1, 1) |>.shape .circle |>.tint (.accent 1),
        segment at(-1, 0) at(1, 0) |>.dashed |>.label "side"] |>.named "g",
      polygon [at(3, 0), at(4, 0), at(3, 2)] |>.accent 1 |>.named "tri" ]
  play :=
    [ together [turnAbout "g" (0, 0) (1 / 4), slide "g" (-2, 0)],
      turnAbout "g" (1, 1) (3 / 2) |>.during 2 |>.rate .easeOut,
      together [turnAbout "tri" (3, 0) (1 / 3), turnAbout "tri" (0, 0) (-1 / 5) |>.during 2],
      together [turnAbout "tri" (0, 0) (1 / 8), scaleAbout "tri" (0, 0) (1 / 2)] ]

/-- Lines drawn in part: with tips, dashed, closed, from the middle, a double line with a halo. -/
def drawnInPart : Scene Rat where
  title := "Lines are drawn"
  stage :=
    [ arrow at(-6, 2) at(-2, 3) |>.named "arrow",
      circle at(0, 2) at(1, 2) |>.dashed |>.named "dashed",
      polygon [at(2, 1), at(5, 1), at(4, 3)] |>.tint |>.thick |>.join .round |>.named "closed",
      draw (Path.start at(-6, -2) |>.cubicTo at(-4, 0) at(-3, -4) at(-1, -2)) |>.double |>.halo
        |>.named "double",
      draw (Path.start at(1, -2) |>.quadTo at(3, 0) at(5, -2)) |>.accent 1 |>.named "curve" ]
  play :=
    [ lagged (1 / 4) [create "arrow", create "dashed", create "closed", create "double"],
      trim "curve" (1 / 4) (3 / 4), trim "curve" (1 / 2) (1 / 2 + 1 / 10), trim "curve" 0 1,
      lagged (1 / 4) [uncreate "arrow", uncreate "dashed", uncreate "closed"] ]

/-- Linear maps of a group with a shaded region, a clip that moves with its scope, and rates that
leave the unit interval. -/
def mapsAndClips : Scene Rat where
  title := "Linear maps, shadings and clips"
  stage :=
    [ box (-5, -1) (-3, 1) |>.shade (.axis [(0, .accent 0), (1, .page)]) |>.named "axis",
      disk at(0, 2) 1 |>.shade (.ball (.accent 1)) |>.named "ball",
      scope [grid (2, -2) (6, 2) (8, 8) |>.faint, disk at(4, 0) 1 |>.tint (.accent 2)]
        |>.clip (Path.circle at(4, 0) at(11 / 2, 0)) |>.named "window",
      box (-1, -3) (1, -2) |>.hatch |>.named "hatched" ]
  play :=
    [ together [slide "axis" (1, 0), slide "ball" (0, -1)],
      together [applyMatrix "axis" 1 0 1 1, slide "window" (-1, 0)] |>.rate .overshoot,
      together [slide "hatched" (1 / 2, 0), turnAbout "axis" (-4, 0) (1 / 8)],
      together [wiggle "ball", scaleAbout "window" (3, 0) (1 / 2)] ]

/-- A camera that zooms in on a text and out again, during other moves. -/
def cameraWork : Scene Rat where
  title := "The camera zooms while an object moves"
  frame := { center := (1, 0), height := 6 }
  stage :=
    [ node "w" "zoom" |>.pos at(2, 1) |>.shape .rect |>.tint |>.shadow,
      circle at(0, 0) at(1, 0) |>.accent 0 |>.named "c" ]
  play :=
    [ together [cameraTo (2, 1) (3 / 2), slide "w" (1 / 2, 0)], pan (-1, 0),
      together [zoom (1 / 2), turnAbout "c" (1, 1) (1 / 2)], cameraTo (1, 0) 6 ]
  loop := some (.crossfade 1)

/-- Changes of one object into another, and functions of time whose shapes change their number. -/
def replacements : Scene Rat where
  title := "Replacements and functions of time"
  stage :=
    [ box (-5, -1) (-3, 1) |>.tint |>.named "a",
      circle at(-4, 0) at(-3, 0) |>.tint (.accent 1) |>.named "b",
      formula "f" "x + y" |>.pos at(0, 2) ]
  play :=
    [ replace "a" "b", matchTo "f" "y + x",
      become "b" (box (-5, 0) (-4, 1)), wait (1 / 4),
      custom "many" 2 (fun t => polyline ((List.range (2 + (4 * t).floor.toNat)).map fun i : Nat =>
        .pt ((i : Rat) / 2, t * i / 8 * (if i % 2 = 0 then 1 else -1)))),
      custom "spin" 2 (fun t => polygon [at(3, -2), at(5, -2), at(3, -1)] |>.accent 1
        |>.rotate (t * t / 2) (3, -2)) ]

/-- A group with a text goes along a curve and turns on it, and a segment follows its text. -/
def onPaths : Scene Rat where
  title := "A group on a path"
  stage :=
    [ draw (Path.start at(-5, 0) |>.cubicTo at(-2, 5) at(2, -5) at(5, 0)) |>.faint |>.named "road",
      scope [box (-1 / 2, -1 / 4) (1 / 2, 1 / 4) |>.tint, node "n" "car" |>.pos at(0, 1 / 2)]
        |>.named "car",
      segment "car.n" at(0, 3) |>.accent 1 |>.named "link" ]
  play :=
    [ alongPart "car" "road" 0 0 |>.during 0,
      together [along "car" "road" |>.during 3, turnAbout "car" (0, 0) 1 |>.during 3] ]

/-- A dependent element that turns by a tracked value: 72 turns in a minute, then 40 in 4 seconds,
back in 1, and 1001 the other way in 7. Equal steps would see some of these turns stand still or go
the other way. -/
def fastTurns : Scene Rat where
  title := "Fast turns that a value drives"
  trackers := [("x", 0)]
  stage := [disk at(0, 0) (1 / 8)]
  derived := [fun v => segment at(0, 0) at(3, 0) |>.rotate (v "x") |>.named "hand"]
  play := [set "x" 72 |>.during 60 |>.rate .linear, set "x" 112 |>.during 4 |>.rate .linear,
    set "x" 72 |>.rate .smooth, set "x" (-929) |>.during 7 |>.rate .linear]

/-- A long clip in which something else is there for a twentieth of a second. -/
def shortEvent : Scene Rat where
  title := "A large disk for a moment"
  trackers := [("x", 0)]
  derived := [fun v => (if 21 / 2 < v "x" && v "x" < 211 / 20 then disk at(0, 0) 2
    else disk at(0, 0) (1 / 8)) |>.named "flash"]
  play := [set "x" 20 |>.during 20 |>.rate .linear]

/-- A gradient whose stops change their places and one its color with a tracked value, and lines and
opacities that follow the value on a curve. -/
def valuesInPaint : Scene Rat where
  title := "A value moves the stops of a shading, widens a line and clears a box"
  trackers := [("x", 0)]
  derived :=
    [ fun v => box (-5, -1) (-3, 1) |>.shade
        (.axis [(0, .accent 0), (1 / 10 + 8 / 10 * v "x", .accent 1), (1, .page)])
        |>.named "places",
      fun v => box (-2, -1) (0, 1) |>.shade
        (.axis [(0, .mix (.accent 0) .page (v "x")), (1, .page)]) |>.named "colors",
      fun v => segment at(1, -1) at(1, 1) |>.width (1 + 10 * v "x" * v "x") |>.named "line",
      fun v => box (2, -1) (4, 1) |>.tint |>.opacity (v "x" * v "x" * v "x") |>.named "clear" ]
  play := [set "x" 1 |>.during 2 |>.rate .easeIn, wait (1 / 4), set "x" (1 / 2)]

/-- Pauses at thirds of a second, where a jump falls on the pause or just after it: a disk that
appears, a change of layer, a paint of a part, and a morph and a function of time that take another
color a moment after they start. -/
def jumpsAtPauses : Scene Rat where
  title := "Pauses at jumps"
  stage :=
    [ scope [box (-5, -1) (-3, 1) |>.named "a"] |>.named "s",
      box (-1, -1) (1, 1) |>.tint |>.named "m",
      box (0, 0) (2, 2) |>.paint (.flat (.accent 2) true) |>.named "top",
      disk at(4, 0) 1 |>.tint |>.named "d" ]
  play :=
    [ wait (5 / 3), appear "d", toLayer "m" .foreground, pause "there" "The disk is there.",
      wait (4 / 3), together [paint "s" (.accent 3), paint "m" (.accent 1)] |>.during (1 / 3),
      pause "painted" "The boxes are painted.",
      together [paint "s.a" (.accent 1), morph "m" (disk at(0, 0) 1),
        custom "new" 1 fun t => box (-5, 2) (-3, 3)
          |>.paint (.flat (.accent (if t = 0 then 2 else 1)) true)], pause "end" "" ]

/-- Forty disks that slide and fade in one after the other. -/
def staggered : Scene Rat where
  title := "Many disks, one after the other"
  stage := (List.range 40).map fun i : Nat =>
    disk at(((i % 10 : Nat) : Rat) - 5, ((i / 10 : Nat) : Rat) - 3) (1 / 4) |>.tint
      |>.named s!"d{i}"
  play := [lagged (1 / 12) ((List.range 40).map fun i : Nat =>
    together [slide s!"d{i}" (1 / 2, 1), paint s!"d{i}" (.accent (i % 4))])]

/-- The scenes of this module by name. -/
def webScenes : List (String × Scene Rat) :=
  [("fadesAndLayers", fadesAndLayers), ("turnsOfAGroup", turnsOfAGroup),
    ("drawnInPart", drawnInPart), ("mapsAndClips", mapsAndClips), ("cameraWork", cameraWork),
    ("replacements", replacements), ("onPaths", onPaths), ("fastTurns", fastTurns),
    ("shortEvent", shortEvent), ("valuesInPaint", valuesInPaint), ("jumpsAtPauses", jumpsAtPauses),
    ("staggered", staggered)]

/-- The scenes with morphs, matching formulas and writing (`Morphs.samples`), with names for files. -/
def morphScenes : List (String × Scene Rat) :=
  Morphs.samples.map fun (n, s) => ("morph-" ++ n.replace " " "-" |>.replace "," "", s)

/-- A pause just before a color that jumps, after `d` seconds in which nothing happens. -/
def lateJump (d : Rat) : Scene Rat where
  title := "A jump late in a long scene"
  stage := [box (0, 0) (1, 1) |>.named "m"]
  play := [wait d, slide "m" (1, 0), pause "late" "",
    custom "new" 1 fun t => box (-5, 2) (-3, 3)
      |>.paint (.flat (.accent (if t = 0 then 2 else 1)) true), wait]

/-- Two turns by `n`, after `d` seconds in which nothing happens: the center jumps when the second
one starts, and the box turns on at once. -/
def turnAfterTurn (d n : Rat) : Scene Rat where
  title := "A turn that follows another at once"
  stage := [box (-1, -1) (1, 1) |>.named "a"]
  play := [wait d, turnAbout "a" (-4, 0) n |>.rate .linear, pause "between" "",
    turnAbout "a" (4, 0) n |>.rate .linear, wait]

/-! ### Scenes at which a wrong direction shows -/

/-- A hand that turns at once by `turn`, `n` times, once in each `beat` seconds, the first time
after the part `phase` of a beat. -/
def ticking (turn : Rat) (n : Nat) (beat phase : Rat) : Scene Rat where
  title := "A hand that ticks"
  trackers := [("x", 0)]
  stage := []
  derived := [fun v => segment at(0, 0) at(0, 3)
    |>.rotate (((v "x" + 1 - phase).floor : Rat) * turn) |>.named "hand"]
  play := [set "x" n |>.during (n * beat) |>.rate .linear]

/-- An arrow from a dot at rest to a dot that passes it at the height `y` in `d` seconds. -/
def passing (y d : Rat) : Scene Rat where
  title := "An arrow whose tip passes its tail"
  stage := [dot at(0, 0) |>.named "b", dot at(-3, y) |>.named "a", arrow "b" "a" |>.named "link"]
  play := [slide "a" (6, 0) |>.during d]

/-- A vector that runs through zero to `-e` times itself. -/
def reversed (e : Rat) (r : Rate) : Scene Rat where
  title := "A vector that turns around"
  trackers := [("x", 1)]
  stage := []
  derived := [fun v => arrow at(0, 0) (.pt (2 * v "x", v "x")) |>.named "vector"]
  play := [set "x" (-e) |>.rate r]

/-- Scenes in which the direction of a line or an arrow jumps, at many times of a clip: at a time
that no clip gives, a jump must not be taken for a turn that is too fast. While an arrow of almost no
length turns around, its file can be wrong for a part of a frame of a screen, so these files are not
compared around their switches (`docs/design/scenes.md`). -/
def jumpsOfDirection : List (Scene Rat) :=
  ([1 / 8, 1 / 4, 1 / 3, 2 / 5, 1 / 2].flatMap fun turn =>
    [(1, 1), (7 / 5, 5 / 13), (2 / 3, 3 / 11), (5, 547 / 1009)].map fun (beat, phase) =>
      ticking turn 3 beat phase) ++
  ((List.range 12).map fun (i : Nat) => ticking (1 / 4) 1 2 (((i : Rat) + 1) * 547 / 7919)) ++
  ([(0, 1), (0, 7 / 3), (0, 4), (0, 1 / 2), (1 / 20, 2), (1 / 20, 5), (-1 / 10, 5)].map
    fun (y, d) => passing y d) ++
  ([1 / 10, 13 / 17, 3 / 2, 4].flatMap fun e =>
    [Rate.smooth, .linear, .thereAndBack].map (reversed e))

/-- A hand that ticks by a twelfth of a turn, with a number that counts beside it when `counted` is
true. -/
def besideACounter (counted : Bool) : Scene Rat where
  title := "A hand beside a number"
  trackers := [("x", 0)]
  stage := []
  derived := [fun v => segment at(0, 0) at(0, 3) |>.rotate (-((v "x").floor : Rat) / 12)
      |>.named "hand",
    fun v => disk (.pt (((v "x").floor : Rat) / 2, -3)) (1 / 4)
      |>.tint (if v "x" < 2 then .accent 1 else .accent 2) |>.named "marker",
    fun v => disk (.pt (v "x", -2)) (1 / 4) |>.named "runner"] ++
    if counted then [fun v => node "n" (toString (v "x").floor) |>.pos at(3, 0)] else []
  play := [set "x" 4 |>.during 4 |>.rate .linear]

/-- A number that runs from 0 to `to` with `digits` decimals in `d` seconds, a disk that slides
beside it, and a dot that depends on the number. -/
def running (to : Rat) (digits : Nat) (d : Rat) : Scene Rat where
  title := "A number that runs"
  trackers := [("x", 0)]
  stage := [disk at(-4, 2) 1 |>.tint |>.named "disk"]
  derived := [fun v => disk (.pt (v "x" / to * 5, -2)) (1 / 5) |>.named "dot",
    fun v => node "number" (fmtNum (Exact.toFloat
      (((v "x" * 10 ^ digits).floor : Rat) / 10 ^ digits)) digits) |>.pos at(0, 0)]
  play := [together [set "x" to, slide "disk" (8, 0)] |>.during d]

/-- True if the file shows the pictures of the scene at the frames of its one clip, sixty a second
(`frameTime`), and the outlines of the last `n` shapes stay between a frame and the next. -/
def showsFrames (s : Scene Rat) (w : WebData) (n : Nat) : Bool :=
  let count := (s.dur / frameTime).ceil.toNat
  let time := fun (i : Nat) => s.dur * (i : Rat) / (count : Rat)
  let last := fun (seen : Array Seen) => seen.extract (seen.size - n) seen.size
  (treeProblems s w.cycle w.sheet.root ((List.range count).map time) [(false, .light)]).isEmpty &&
    [3, count / 2, count - 5].all fun i =>
      match seenInFile w.sheet.root false (Exact.toFloat (time i)),
          seenInFile w.sheet.root false (Exact.toFloat (time i + 1 / 100)) with
      | .ok a, .ok b => a.size == b.size && ((last a).zip (last b)).all fun (x, y) =>
          outlineError x.outline y.outline == 0
      | _, _ => false

/-! ### Planted defects -/

/-- The tree with `f` applied to every element, the children first. -/
partial def mapNode (f : Node → Node) : Node → Node
  | .text s => .text s
  | .element n as cs => f (.element n as (cs.map (mapNode f)))

/-- The tree with `f` applied to the first element (in the order of the file) that it changes. -/
partial def mapFirst (f : Node → Option Node) (n : Node) : Option Node :=
  match f n with
  | some m => some m
  | none => match n with
    | .text _ => none
    | .element m as cs => Id.run do
      for h : i in [0:cs.size] do
        if let some c := mapFirst f cs[i] then return some (.element m as (cs.set! i c))
      return none

/-- The attributes with the value of `k` changed by `g`. -/
def withAttr (as : Array (String × String)) (k : String) (g : String → String) :
    Array (String × String) := as.map fun (a, v) => (a, if a == k then g v else v)

/-- A change of the first animation of the attribute `target` (and, for a transformation, of the
kind `kind`) with more than one value. -/
def onAnimation (target : String) (kind : Option String)
    (g : Array (String × String) → Array (String × String)) : Node → Option Node := mapFirst fun
  | .element n as cs =>
    let values := ((attr? as "values").getD "").splitOn ";"
    if attr? as "attributeName" == some target && (kind.isNone || attr? as "type" == kind) &&
      values.eraseDups.length > 1 then some (.element n (g as) cs) else none
  | _ => none

/-- The attributes of an animation without its `n` key frames from the frame `i` on. -/
def dropFrames (i n : Nat) (as : Array (String × String)) : Array (String × String) :=
  let cut := fun (v : String) =>
    let vs := v.splitOn ";"
    ";".intercalate (vs.take i ++ vs.drop (i + n))
  withAttr (withAttr (withAttr as "values" cut) "keyTimes" cut) "keySplines" cut

/-- The attributes of an animation in linear time. -/
def linearTime (as : Array (String × String)) : Array (String × String) :=
  (withAttr as "calcMode" fun _ => "linear").filter (·.1 != "keySplines")

/-- The element without the attribute `k`, when it has it. -/
def without (k : String) : Node → Option Node
  | .element n as cs =>
    if (attr? as k).isSome then some (.element n (as.filter (·.1 != k)) cs) else none
  | _ => none

/-- The style sheet with the text `a` replaced by `b`. -/
def inStyle (a b : String) : Node → Option Node := mapFirst fun
  | .element "style" as #[.text t] =>
    if (t.splitOn a).length > 1 then some (.element "style" as #[.text (t.replace a b)]) else none
  | _ => none

/-- Changes of a file, each with the scene whose file it is made in: what a writer could get wrong.
Each must be reported. -/
def defects : List (String × Scene Rat × (Node → Option Node)) :=
  let numbersOf := fun (v : String) (g : Array Float → Array Float) =>
    ";".intercalate ((v.splitOn ";").map fun e =>
      " ".intercalate ((g (Smil.numbers e)).toList.map fun x => fmtNum x 4))
  [ ("a slide without its easing", movingAround, onAnimation "transform" "translate" linearTime),
    ("a turn about a center that is 1 pixel off", exactClock,
      onAnimation "transform" "rotate" fun as => withAttr as "values" fun v =>
        numbersOf v fun a => a.modify 1 (· + 1)),
    ("a turn the other way", spinningLine,
      onAnimation "transform" "rotate" fun as => withAttr as "values" fun v =>
        numbersOf v fun a => a.modify 0 (-·)),
    ("a gap in the key frames of a place on a curve", dotOnShapes,
      onAnimation "transform" "translate" (dropFrames 6 4)),
    ("a key frame that is missing in a sampled outline", linkedDots, onAnimation "d" none
      (dropFrames 2 1)),
    ("an animation that starts late", movingAround, onAnimation "transform" "translate"
      fun as => withAttr as "begin" fun _ => "0.1s"),
    ("an animation with another duration", movingAround, onAnimation "transform" "translate"
      fun as => withAttr as "dur" fun _ => "5s"),
    ("an animation that does not stay at its end", movingAround,
      onAnimation "transform" "translate" fun as => as.filter (·.1 != "fill")),
    ("an animation that repeats in a scene that plays once", movingAround,
      onAnimation "transform" "translate" fun as =>
        withAttr as "repeatCount" fun _ => "indefinite"),
    ("a fade that jumps", twoThemes, mapFirst fun
      | .element "animate" as cs =>
        -- a fade of a shape: its first value is 0
        if attr? as "attributeName" == some "opacity" &&
          ((attr? as "values").getD "").startsWith "0" then
          some (.element "animate" (withAttr as "calcMode" fun _ => "discrete") cs) else none
      | _ => none),
    ("a dash that runs the other way", squareToCircle, onAnimation "stroke-dashoffset" none
      fun as => withAttr as "values" fun v => ";".intercalate (v.splitOn ";").reverse),
    ("a line without the dash that draws it", squareToCircle, onAnimation "stroke-dashoffset" none
      fun as => withAttr as "values" fun v =>
        ";".intercalate ((v.splitOn ";").map fun _ => "0")),
    ("the camera without its scaling", tangent, onAnimation "transform" "scale"
      fun as => withAttr as "values" fun v => ";".intercalate ((v.splitOn ";").map fun _ => "1")),
    ("another color in the dark theme", twoThemes, mapFirst fun
      | .element "style" as #[.text t] =>
        some (.element "style" as #[.text (t.replace "fill:#463126" "fill:#46312a")])
      | _ => none),
    ("a class that the style sheet does not have", twoThemes, mapFirst fun
      | .element "path" as cs => if (attr? as "class").isSome then
          some (.element "path" (withAttr as "class" (· ++ "x")) cs) else none
      | _ => none),
    ("two objects in the other order", fadesAndLayers, mapFirst fun
      | .element n as cs =>
        let own := (List.range cs.size).filter fun i => match cs[i]? with
          | some (Node.element "g" bs _) => (attr? bs "data-object").isSome
          | _ => false
        match own with
        | _ :: i :: j :: _ => some (.element n as (cs.swapIfInBounds i j))
        | _ => none
      | _ => none),
    ("a shape that is not hidden on its old layer", fadesAndLayers, mapFirst fun
      | .element "animate" as cs =>
        if attr? as "calcMode" == some "discrete" && attr? as "attributeName" == some "opacity" then
          some (.element "animate" (withAttr as "values" fun v =>
            ";".intercalate ((v.splitOn ";").map fun _ => "1")) cs)
        else none
      | _ => none),
    ("a clip that stays where it was", mapsAndClips, mapFirst fun
      | .element "g" as cs => if (attr? as "clip-path").isSome then
          some (.element "g" (as.filter (·.1 != "clip-path")) cs) else none
      | _ => none),
    ("lines without their caps", drawnInPart, mapFirst (without "stroke-linecap")),
    ("a line in part without its dash pattern", drawnInPart,
      mapFirst (without "stroke-dasharray")),
    ("lines without their joins", drawnInPart, mapFirst (without "stroke-linejoin")),
    ("another miter limit", drawnInPart, mapFirst fun
      | .element "path" as cs => if (attr? as "stroke-miterlimit").isSome then
          some (.element "path" (withAttr as "stroke-miterlimit" fun _ => "1") cs) else none
      | _ => none),
    ("dark colors that the system cannot ask for", twoThemes, inStyle
      "prefers-color-scheme:dark" "prefers-color-scheme:none"),
    ("a poster that reduced motion does not show", movingAround, inStyle
      "prefers-reduced-motion: reduce" "prefers-reduced-motion: none"),
    ("moves that are off by 0.045 pixels in both directions", movingAround,
      onAnimation "transform" "translate" fun as => withAttr as "values" fun v =>
        numbersOf v fun a => a.map (· + 0.045)),
    ("stops of a gradient that keep their places", valuesInPaint, onAnimation "offset" none
      fun as => withAttr as "values" fun v => ";".intercalate ((v.splitOn ";").map fun _ => "0.1")),
    ("a gradient that stays where it was", mapsAndClips, onAnimation "x1" none
      fun as => withAttr as "values" fun v => ";".intercalate ((v.splitOn ";").map fun _ => "0")) ]

/-- The attributes of the animation elements of the tree, at most `fuel` elements deep. -/
def animations : Nat → Node → Array (Array (String × String))
  | 0, _ | _, .text _ => #[]
  | fuel + 1, .element n as cs =>
    (if Smil.isAnimation n then #[as] else #[]) ++ cs.flatMap (animations fuel)

/-- True if the change can be made in the file of the scene and is reported. -/
def caught (s : Scene Rat) (f : Node → Option Node) : Bool :=
  match s.web with
  | .error _ => false
  | .ok w => match f w.sheet.root with
    | none => false
    | some root => !(treeProblems s w.cycle root (fileTimes s ++ switchTimes s w.cycle root)).isEmpty

/-! ### The checks -/

/-- True if the file is refused with a reason that has the text. -/
def refused (s : Scene Rat) (reason : String) (opts : WebOptions := {}) : Bool :=
  match s.web opts with
  | .error e => (e.splitOn reason).length > 1
  | .ok _ => false

/-- The still of the sheet and the picture `pic` show the same in both themes; `windows` has the
boxes of the insets. -/
def stillShows (sheet : Sheet) (pic : Picture Rat) (windows : List Box := []) : Bool :=
  [(false, Theme.light), (true, Theme.dark)].all fun (dark, theme) =>
    match seenInFile sheet.root dark 0 with
    | .error _ => false
    | .ok seen => (difference? 100000 (settled windows seen).toList
        (settled windows (seenInPicture pic theme)).toList).isNone

/-- The seam of the file: at its middle nothing of the drawing is seen, before it the last picture
stays, at its end the first one is back. -/
def seamHolds (s : Scene Rat) : Bool :=
  match s.web with
  | .error _ => false
  | .ok w =>
    let (turn, cycle) := webClock s
    let rest := s.dur
    let root := w.sheet.root
    let level := fun (t : Rat) (x : Float) => match seamLevel root t with
      | some y => (y - x).abs < 0.002
      | none => false
    let shows := fun (t : Rat) (pic : Picture Rat) =>
      match seenInFile root false (Exact.toFloat t) with
      | .ok seen => (difference? 100000 seen.toList (seenInPicture pic .light).toList).isNone
      | .error _ => false
    level (rest / 2) 1 && level rest 1 && level ((rest + turn) / 2) 0.5 && level turn 0 &&
      level ((turn + cycle) / 2) 0.5 && shows rest (s.at s.dur) &&
      shows (cycle - 1 / 100000) (s.at 0)

/-- The scene with a pause in the middle and a poster that is not at its end. -/
def withPauses : Scene Rat where
  title := "Pauses"
  stage := [box (-1, -1) (1, 1) |>.tint |>.named "a"]
  poster := some (1 / 2)
  play := [slide "a" (2, 0), pause "moved" "The box has moved.", turn "a" (1 / 4)]

-- without this, the compiler makes constants of the parts, which every start of the test driver
-- computes, one after the other
set_option compiler.extract_closed false in
/-- The checks of the web output. Each scene is compared with its file, in both themes, and each of
`defects` is reported; these checks run side by side. A function, so that a run of the test driver
for another purpose does not compute them. -/
def checks (_ : Unit) : Array (String × Bool) :=
  let written := (scenes ++ webScenes).map fun (n, s) => (n, s, Task.spawn fun _ => s.web)
  let files := written.map fun (n, s, file) =>
    (s!"scene file: {n} plays what the scene shows at each boundary and inside each clip",
      file.map fun w => (problemsOf s w).isEmpty)
  let planted := defects.map fun (n, s, f) =>
    (s!"scene file: {n} is reported", Task.spawn fun _ => caught s f)
  ((files ++ planted).map fun (n, t) => (n, t.get)).toArray ++
  #[("scene file: a scene that does not loop plays once and stays on its last picture, also when a \
        clip of no duration makes it at the end",
      let vanishes : Scene Rat := { stage := [box (0, 0) (1, 1) |>.named "a",
          box (2, 0) (3, 1) |>.named "b"], play := [slide "a" (1, 1), vanish "b"] }
      [movingAround, vanishes].all fun s => (fileProblems s).isEmpty && match s.web with
        | .ok w => !w.loops && w.cycle == s.dur && (w.svg.splitOn "indefinite").length == 1 &&
            (w.svg.splitOn "fill=\"freeze\"").length > 1
        | .error _ => false),
    ("scene file: the title is text for a reader, without the marks of formulas",
      match ({ movingAround with title := "The map $x^2$" } : Scene Rat).web with
      | .ok w => (w.svg.splitOn "<title>The map x").length == 2 &&
          (w.svg.splitOn "$").length == 1
      | .error _ => false),
    ("scene file: the seam of a crossfade has its length, and a loop with a cut has none",
      seamHolds row && seamHolds cameraWork &&
        (match spinningLine.web with
          | .ok w => w.cycle == w.dur && (seamLevel w.sheet.root 0).isNone
          | .error _ => false)),
    ("scene file: the pauses have their names, times, captions and stills, the poster its time",
      match withPauses.web with
      | .error _ => false
      | .ok w => w.dur == 2 && w.posterTime == 1 / 2 && w.cycle == 2 && !w.loops &&
          w.pauses.toList.map (fun p => (p.name, p.time, p.caption)) == withPauses.pauses &&
          w.pauses.toList.map (·.time) == [1] &&
          stillShows w.poster (withPauses.at (1 / 2)) &&
          !stillShows w.poster (withPauses.at 1) &&
          w.pauses.all fun p => stillShows p.still (withPauses.at p.time)),
    ("scene file: the still of a pause is its slide, without a clip that jumps right after it",
      let s : Scene Rat :=
        { stage := [box (-1, -1) (1, 1) |>.tint |>.named "a"]
          play := [pause "whole" "The square.", vanish "a", pause "gone" "No square.", wait 1] }
      match s.web with
      | .error _ => false
      | .ok w => w.pauses.size == 2 &&
          stillShows (w.pauses[0]!).still (({ s with play := [] } : Scene Rat).at 0) &&
          (w.pauses.toList.zip s.slides).all (fun (p, q) => stillShows p.still q.2.2) &&
          !stillShows (w.pauses[0]!).still (s.at s.dur)),
    ("scene file: objects that come back after an exit of another kind, or that move back along \
        a path, are in the file as in the picture",
      let play (cs : List (Clip Rat)) : Scene Rat :=
        { stage := [segment at(-3, 2) at(3, 2) |>.named "w",
            box (-1, -1) (1, 1) |>.tint |>.named "a"], play := cs }
      [play [fadeOut "a", create "a", wait (1 / 2)], play [uncreate "a", fadeIn "a", wait (1 / 2)],
        play [shrinkTo "a" (2, 1), fadeIn "a", wait (1 / 2)],
        play [shrinkTo "a" (2, 1), slide "a" (1, 0), appear "a", wait (1 / 2)],
        play [along "a" "w", (along "a" "w").reverse, wait (1 / 2)],
        play [shrinkTo "a" (2, 1), (shrinkTo "a" (2, 1)).reverse, wait (1 / 2)],
        play [cameraTo (1, 0) 20 |>.rate (.overshoot (1 / 10)), wait (1 / 2)]].all fun s =>
          (fileProblems s).isEmpty),
    ("scene file: a scene that ends with an empty page has a poster that is not empty, and one \
        whose poster is an empty page keeps still under reduced motion",
      match row.web, ({ row with poster := some 0 } : Scene Rat).web with
      | .ok w, .ok v => 0 < w.posterTime && w.posterTime < w.dur &&
          stillShows w.poster (row.at w.posterTime) && !stillShows w.poster (row.at w.dur) &&
          v.posterTime == 0 && [w, v].all fun x =>
            (x.svg.splitOn "class=\"pilean-motion-live\"").length == 2 &&
              (x.svg.splitOn "prefers-reduced-motion").length == 2
      | _, _ => false),
    ("scene file: the file for a page with a player has no poster and no rule for reduced motion, \
        and the file by itself has both",
      match withPauses.web with
      | .error _ => false
      | .ok w =>
        let has := fun (s t : String) => (s.splitOn t).length > 1
        has w.svg Animation.posterClass && has w.svg "prefers-reduced-motion" &&
          !has w.live Animation.posterClass && !has w.live "prefers-reduced-motion"),
    ("scene file: the file of one theme has that theme alone, and shows the same",
      match twoThemes.web with
      | .error _ => false
      | .ok w =>
        let has := fun (s t : String) => (s.splitOn t).length > 1
        [(Mode.light, false), (.dark, true)].all fun (mode, dark) =>
          !has (w.svg mode) "prefers-color-scheme" && !has (w.svg mode) "pilean-fill" &&
            (inertProblem? (w.svg mode)).isNone &&
            [0, 1 / 3, 7 / 5, twoThemes.dur].all fun t =>
              match seenInFile (w.sheet.root mode) false (Exact.toFloat t) with
              | .ok seen => (difference? 100000 seen.toList (seenInPicture (twoThemes.at t)
                  (if dark then .dark else .light)).toList).isNone
              | .error _ => false),
    ("scene file: a loop with a cut that does not close is refused",
      refused { movingAround with loop := some .cut } "loops with a cut" &&
        refused { movingAround with play := [slide "nobody" (1, 0)] } "nobody"),
    ("scene file: numbers that run faster than sixty changes a second are taken at sixty frames a \
        second and listed, and what moves beside them has the key frames of its clips",
      [(1000, 0, 3), (100, 2, 2), (1000, 0, 1 / 2)].all fun (to, digits, d) =>
        let s := running to digits d
        match s.web with
        | .ok w => w.sampled.toList == ["number"] && showsFrames s w 1 &&
            ((animations 64 w.sheet.root).filter fun as => attr? as "type" == some "translate" &&
              attr? as "values" == some "0 0;720 0").size == 1
        | .error _ => false),
    ("scene file: an error of the picture inside a clip, too many changes of the list of shapes \
        and a turn that is too fast are refused, with the time",
      let on := fun (e : Rat → Elem Rat) (d : Rat) => ({ stage := [], play := [custom "e" d e] } :
        Scene Rat)
      refused (on (fun t => if 11 / 10 < t && t < 7 / 5 then segment "nowhere" at(1, 0)
          else segment at(0, 0) at(1, 0)) 2) "no point" &&
        refused (on (fun t => polyline ((List.range (2 + (100 * t).floor.toNat % 7)).map
          fun i : Nat => .pt ((i : Rat) / 100, 0))) 150) "e: the shapes change too often" &&
        refused (on (fun t => segment at(0, 0) at(1, 0) |>.rotate (200000 * t * t)) 2)
          "e: a turn at"),
    ("scene file: a direction that jumps, of a hand that ticks or an arrow whose tip passes its \
        tail, is a jump in the file at each length and phase of the clip, and not a turn too fast",
      let results := jumpsOfDirection.map fun s => Task.spawn fun _ =>
        (fileProblems s (closely := false)).isEmpty
      results.all (·.get)),
    ("scene file: what a value shows for a twentieth of a second in a long clip is in the file",
      match shortEvent.web with
      | .error _ => false
      | .ok w => (treeProblems shortEvent w.cycle w.sheet.root
          [1049 / 100, 10501 / 1000, 1052 / 100, 10549 / 1000, 1056 / 100]).isEmpty),
    ("scene file: a clock that is set to a pause and stands at the whole microsecond before it \
        shows the picture of the pause, and so does one at the nearest whole millisecond",
      [jumpsAtPauses, withPauses].all fun s => match s.web with
        | .error _ => false
        | .ok w => !s.pauses.isEmpty && s.pauses.all fun (_, t, _) =>
            let clocks : List Rat :=
              [(t * 1000000).floor / 1000000, (t * 1000 + 1 / 2).floor / 1000]
            clocks.all fun clock =>
              [(false, Theme.light), (true, Theme.dark)].all fun (dark, theme) =>
                match seenInFile w.sheet.root dark (Exact.toFloat clock) with
                | .ok seen =>
                  (difference? 100000 seen.toList (seenInPicture (s.at t) theme).toList).isNone
                | .error _ => false),
    ("scene file: a pause just before a jump shows the picture of the pause, however long the \
        scene is",
      [10, 390, 1200].all fun d => (fileProblems (lateJump d)).isEmpty),
    ("scene file: a movement that starts with a jump is not ahead of its time, in a fast turn and \
        late in a long scene",
      [(1, 77), (600, 1), (1200, 3)].all fun (d, n) => (fileProblems (turnAfterTurn d n)).isEmpty),
    ("scene file: the turns of a dependent element have the key frames of their clips, \
        and the slide of one of many staggered objects has the two of its clip",
      match fastTurns.web, staggered.web with
      | .ok w, .ok v =>
        let frames := fun (root : Node) (kind : String) => ((animations 64 root).filter fun as =>
          attr? as "type" == some kind).map fun as => ((attr? as "keyTimes").getD "").splitOn ";"
        (frames w.sheet.root "rotate").all (·.length == 5) &&
          (frames w.sheet.root "rotate").size == 1 &&
          (frames v.sheet.root "translate").size == 40 &&
          (frames v.sheet.root "translate").all (·.length ≤ 4) && v.svg.utf8ByteSize < 120000
      | _, _ => false),
    ("scene file: whether an object is listed as sampled does not depend on the objects beside it",
      match (besideACounter false).web, (besideACounter true).web with
      | .ok w, .ok v => w.sampled.toList == ["hand", "marker"] &&
          v.sampled.toList.filter (· != "n") == ["hand", "marker"]
      | _, _ => false),
    ("scene file: a morph, a replacement, a matching morph, writing and the acts on the parts of a \
        formula show at every time what the picture has; a formula whose letters start faster than \
        the frames of a screen shows it at each frame",
      let results := morphScenes.map fun (n, s) => Task.spawn fun _ =>
        if n != "morph-write" then (fileProblems s).isEmpty else
          match s.web with
          | .error _ => false
          | .ok w => (treeProblems s w.cycle w.sheet.root
              ((List.range 61).map fun i : Nat => (i : Rat) / 60 * s.dur)).isEmpty
      results.all (·.get)),
    ("scene file: only a place on a curve, an element that depends on others, a mix of moves, a \
        dashed line in part, a formula that is written or matched, and a number of shapes that \
        changes are sampled; the rest has key frames where a clip starts or ends",
      written.all fun (n, _, file) =>
        let sampled := ([("tangent", ["line", "P", "name"]),
          ("migration", ["title", "turn"]), ("pythagoras", ["eq"]),
          ("dotOnShapes", ["dot"]), ("linkedDots", ["link"]), ("minimumSeeker", ["P"]),
          ("rectangleUnderHyperbola", ["rectangle", "corner"]), ("turnsOfAGroup", ["g", "tri"]),
          ("drawnInPart", ["arrow", "dashed"]), ("mapsAndClips", ["axis", "hatched"]),
          ("replacements", ["many", "spin"]), ("onPaths", ["car", "car.n", "link"]),
          ("shortEvent", ["flash"]),
          ("valuesInPaint", ["colors", "line", "clear"])].lookup n).getD []
        match file.get with
        | .ok w => w.sampled.toList == sampled
        | .error _ => false),
    ("scene file: the objects that a function draws are listed with the longest time between two \
        looks, and so are those that change without a clip of their own",
      let functions := fun (s : Scene Rat) => match s.web with
        | .ok w => w.functions.toList
        | .error _ => []
      let within := fun (gap : Rat) (l : List (String × Rat)) =>
        l.all fun (_, g) => gap / 2 < g && g ≤ gap
      [(tangent, ["line", "P", "name"]), (onPaths, ["car", "link"]), (shortEvent, ["flash"]),
        (jumpsAtPauses, ["new"])].all (fun (s, names) =>
          (functions s).map (·.1) == names && within eventTime (functions s)) &&
        [(linkedDots, ["link"]), (passing 0 1, ["link"])].all (fun (s, names) =>
          (functions s).map (·.1) == names && within lookGap (functions s)) &&
        within frameTime (functions (running 1000 0 (1 / 2))) &&
        [movingAround, squareToCircle, exactClock, staggered].all fun s =>
          (functions s).isEmpty),
    ("scene file: an animation that a browser refuses is an error of the evaluation, not a value",
      let animate := fun (as : Array (String × String)) =>
        (.element "path" #[("d", "M0 0")] #[.element "animate" (#[("attributeName", "opacity"),
          ("dur", "2s"), ("begin", "0s"), ("repeatCount", "indefinite")] ++ as) #[]] : Node)
      let valid := fun as => (Smil.snapshot 8 (animate as) 1).toOption.isSome
      valid #[("values", "0;1"), ("keyTimes", "0;1")] &&
        !valid #[("values", "0;1;0"), ("keyTimes", "0;1")] &&
        !valid #[("values", "0;1;0"), ("keyTimes", "0;0.7;0.3")] &&
        !valid #[("values", "0;1"), ("keyTimes", "0;1"), ("calcMode", "spline"),
          ("keySplines", "0 0 1 1;0 0 1 1")] &&
        !valid #[("values", "0;1"), ("keyTimes", "0;1"), ("calcMode", "spline"),
          ("keySplines", "0 0 1 1.5")]),
    ("scene file: a scene in which nothing happens is a still file, also as a loop",
      let s : Scene Rat := { stage := [box (0, 0) (1, 1)], play := [] }
      [s, { s with loop := some .cut }].all fun s => match s.web with
        | .ok w => (fileProblems s).isEmpty && stillShows w.sheet (s.at 0)
        | .error _ => false),
    ("scene file: two files with two prefixes share no id, and the same scene gives the same file",
      match mapsAndClips.web { idPrefix := "a" }, mapsAndClips.web { idPrefix := "b" },
        mapsAndClips.web { idPrefix := "a" } with
      | .ok a, .ok b, .ok c =>
        let ids := fun (w : WebData) => (byId {} w.sheet.root).toList.map (·.1)
        !(ids a).isEmpty && (ids a).all (fun i => !(ids b).contains i) && a.svg == c.svg
      | _, _, _ => false)]

/-- The times at which a browser is asked to show the file: the pauses, at most `n` boundaries that
are spread over the scene, and one time inside the clip after each, in whole milliseconds, as the
clock of Firefox has them. -/
def browserTimes (s : Scene Rat) (n : Nat := 10) : List Rat :=
  let bs := s.boundaries
  let step := max 1 ((bs.length + n - 1) / n)
  let paused := fun (t : Rat) => s.pauses.any (·.2.1 == t)
  let picked := (bs.zipIdx.filter fun (t, i) => i % step == 0 || paused t).map (·.1)
  picked.flatMap fun a =>
    match bs.find? (a < ·) with
    | some b => [a, ((a + (b - a) * 23 / 61) * 1000).ceil / 1000]
    | none => [a]

/-- The time at which a browser shows the picture that the file has for the time `t`: `t` itself or,
where the file has the pictures of its frames alone, the frame before it. The file does this for a
text or a list of shapes (a formula that is written) that changes faster than the frames.
`intervals` are those of the file. -/
def shownAt (intervals : Array Interval) (t : Rat) : Rat :=
  match intervals.find? fun i => i.u ≤ t && t < i.v with
  | some i =>
    if i.frames && i.u < t then (#[i.u] ++ i.looks.filter (· ≤ t)).back?.getD t else t
  | none => t

/-- Writes the files of the scenes into the folder `dir`, for `tools/scene-browser-check.cjs`: the
animated file of each scene, and in `stills/` its pictures at some times, drawn directly in both
themes; `scenes.json` has the times. Where the file has the pictures of its frames alone, a time is that of a
frame (`shownAt`), and `frames` has the numbers of the times that differ for this from those of
`browserTimes`. Prints the size of each file, its objects that are sampled and, with `verify`, what
is wrong with it. `list` has the scenes with their names. -/
def writeFiles (dir : System.FilePath) (only : List String := []) (verify : Bool := false)
    (list : List (String × Scene Rat) := scenes ++ webScenes) : IO Unit := do
  IO.FS.createDirAll (dir / "stills")
  let mut entries : List String := []
  for (name, s) in list do
    if !only.isEmpty && !only.contains name then continue
    let start ← IO.monoMsNow
    match s.web { idPrefix := name } with
    | .error e => IO.println s!"{name}: {e}"
    | .ok w =>
      let svg := w.svg
      IO.FS.writeFile (dir / s!"{name}.svg") svg
      let stop ← IO.monoMsNow
      let asked := browserTimes s
      let stage := Stage.of s {}
      let shown := asked.map (shownAt ((intervals stage).run { memory := stage.memory }).1)
      let frames := ((asked.zip shown).zipIdx.filter fun ((a, b), _) => a != b).map (·.2)
      let times := shown ++ [s.dur, w.posterTime]
      for (t, i) in times.zipIdx do
        for (suffix, theme) in [("light", Theme.light), ("dark", Theme.dark)] do
          match (s.at t).toSvg { theme } with
          | .ok x => IO.FS.writeFile (dir / "stills" / s!"{name}-{i}-{suffix}.svg") x
          | .error e => IO.println s!"{name} at {t}: {e}"
      let numbers := ",".intercalate (times.map fun t => fmtNum (Exact.toFloat t) 15)
      let cycle := fmtNum (Exact.toFloat w.cycle) 15
      entries := entries ++ [s!"\{\"name\":\"{name}\",\"cycle\":{cycle},\
        \"loops\":{w.loops},\"times\":[{numbers}],\
        \"frames\":[{",".intercalate (frames.map toString)}]}"]
      let problems := if verify then fileProblems s { idPrefix := name } else []
      IO.println s!"{name}: {svg.utf8ByteSize} bytes in {stop - start} ms, sampled {w.sampled}\
        {if verify then s!", problems {problems}" else ""}"
  IO.FS.writeFile (dir / "scenes.json") ("[" ++ ",\n".intercalate entries ++ "]\n")

end PILeanTest.SceneWeb
