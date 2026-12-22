/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.SmilEval
import PILean.Scene.Web
import PILean.Svg.Inert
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

A scene is compared at every boundary and just before and after it, at times inside every clip that
are not multiples of the times that the writer tests, in the rest on the last picture, and in the
seam.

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
  deriving Inhabited

/-- The channels of a color. -/
def channels (c : Rgba) : Array Float := #[c.r, c.g, c.b].map (·.toNat.toFloat)

/-- The value of an attribute. -/
def attr? (as : Array (String × String)) (k : String) : Option String := Smil.attr? as k

/-- The first number of an attribute. -/
def num? (as : Array (String × String)) (k : String) : Option Float :=
  (attr? as k).bind fun v => (Smil.numbers v)[0]?

/-- The colors that the style sheet gives to each class under `scope`: the text between `scope.name{`
and `}` for each rule of that scope. -/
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

/-- True if the two outlines have the same commands and points within `tol`. -/
def sameOutline (tol : Float) (a b : Outline) : Bool :=
  a.cmds.size == b.cmds.size && (a.cmds.zip b.cmds).all fun (c, d) =>
    let ps := c.points
    let qs := d.points
    ps.length == qs.length && (ps.zip qs).all fun (p, q) =>
      (p.x - q.x).abs ≤ tol && (p.y - q.y).abs ≤ tol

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
        let line := if part then partOf d (-offset) (dash.getD 0 1 - offset) else d
        if line.cmds.isEmpty then out else
        addSeen out { outline := line.transform m, width := some width
                      dash := if part then #[] else (dash.push offset).map (· * k)
                      look := p.look as m "stroke", alpha := o, clips } 0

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
  return kids.foldl (fun out n => page.read {} #[] out n) #[]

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

/-- What is seen of a picture. The clip to its view is the edge of the file. -/
def seenInPicture (pic : Picture Rat) (theme : Theme) : Array Seen :=
  let d := pic.drawing { theme }
  let m := Affine.translate (-d.width / 2) (-d.height / 2)
  (readShape m #[] #[] d.shape).map fun s => { s with clips := s.clips.extract 1 s.clips.size }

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
    let ps := if a.cmds.size == b.cmds.size then a.cmds.flatMap (·.points.toArray) else pointsAlong a
    let qs := if a.cmds.size == b.cmds.size then b.cmds.flatMap (·.points.toArray) else pointsAlong b
    if ps.size != qs.size then 1000
    else (ps.zip qs).foldl (fun m (p, q) => max m (p - q).norm) 0

/-- True if the numbers are as many and within `tol`. -/
def near (tol : Float) (a b : Array Float) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) => (x - y).abs ≤ tol

/-- What differs between a shape of the file and a shape of the picture. -/
def shapeDifference? (a b : Seen) : Option String :=
  let width := fun (s : Seen) => s.width.getD (-1)
  let e := outlineError a.outline b.outline
  if a.width.isSome != b.width.isSome then some "a fill and a line"
  else if e == 1000 then
    some s!"a shape of {a.outline.cmds.size} commands, not of {b.outline.cmds.size}"
  else if e > 0.05 then some s!"a point is {e} pixels away"
  else if (width a - width b).abs > 0.02 then some s!"the width is {width a}, not {width b}"
  else if !near 0.05 a.dash b.dash && !(a.dash.all (· == 0) && b.dash.all (· == 0)) then
    some s!"the dashes are {a.dash}, not {b.dash}"
  else if (a.alpha - b.alpha).abs > 0.01 then some s!"the opacity is {a.alpha}, not {b.alpha}"
  else if (a.around - b.around).abs > 0.01 then
    some s!"the opacity of the groups is {a.around}, not {b.around}"
  else if a.evenOdd != b.evenOdd then some "another fill rule"
  else if a.clips.size != b.clips.size ||
      (a.clips.zip b.clips).any fun (c, d) => outlineError c d > 0.05 then some "another clip"
  else match a.look, b.look with
    | .flat c, .flat d =>
      -- a color that is almost clear is seen less
      if near (3 / max 0.05 (a.alpha * a.around)) c d then none else some s!"the color is {c}, not {d}"
    | .gradient g s, .gradient h t =>
      if near 0.06 g h && s.size == t.size &&
        (s.zip t).all (fun ((o, c), (q, d)) => (o - q).abs < 0.001 && near 1.5 c d) then none
      else some s!"another gradient ({g}, {h})"
    | _, _ => some "a color and a gradient"

/-- The first difference of two lists of shapes. A shape that is almost clear, or almost no line,
may be in one list only. -/
def difference? : (fuel : Nat) → List Seen → List Seen → Option String
  | 0, _, _ => some "too many shapes"
  | n + 1, a, b =>
    let faint := fun (s : Seen) => s.alpha * s.around ≤ 0.012 ||
      (s.width.isSome && (Curve.lengths s.outline).foldl (· + ·) 0 ≤ 0.05)
    match a, b with
    | [], [] => none
    | x :: xs, y :: ys =>
      match shapeDifference? x y with
      | none => difference? n xs ys
      | some e => if faint x then difference? n xs (y :: ys)
        else if faint y then difference? n (x :: xs) ys else some e
    | x :: xs, [] => if faint x then difference? n xs [] else some "a shape that is not in the picture"
    | [], y :: ys => if faint y then difference? n [] ys else some "a shape of the picture is missing"

/-! ### The checks of a file -/

/-- The times at which the file of a scene is compared: each boundary, just before and after it,
and times inside each segment. -/
def fileTimes (s : Scene Rat) : List Rat :=
  let d := s.dur
  s.boundaries.flatMap (fun t => [t, t - 1 / 3000, t + 1 / 3000].filter fun x => 0 ≤ x && x ≤ d) ++
    s.segments.flatMap fun (a, b) =>
      [1 / 97, 5 / 61, 11 / 53, 17 / 47, 23 / 43, 29 / 41, 31 / 37, 71 / 73].map fun f => a + (b - a) * f

/-- What is wrong with the tree `root` as the file of the scene `s`, at the times `ts` of the scene:
an animation on another clock, a time at which something is seen that is not the picture of the
scene there. -/
def treeProblems (s : Scene Rat) (cycle : Rat) (root : Node) (ts : List Rat)
    (themes : List (Bool × Theme) := [(false, .light), (true, .dark)]) : List String := Id.run do
  if let some e := Smil.cycleProblem? root then return [e]
  if let some e := Smil.invariantProblemOf? (Smil.animatedAttributes ++ Smil.drawnAttributes) 256 root then return [e]
  if (Smil.clocks 256 root).any (·[0]? != some (some (Smil.durText cycle))) then
    return ["an animation with another duration than the cycle"]
  let mut out : List String := []
  for (t, pic) in ts.zip (s.atAll ts) do
    for (dark, theme) in themes do
      match seenInFile root dark (Exact.toFloat t) with
      | .error e => out := out ++ [s!"at {t}: {e}"]
      | .ok seen =>
        if let some e := difference? 100000 seen.toList (seenInPicture pic theme).toList then
          out := out ++ [s!"at {Exact.toFloat t} s{if dark then " (dark)" else ""}: {e}"]
    if out.length > 4 then return out
  return out

/-- The opacity of everything but the page in the file at the time `t`: that of the outermost
group. -/
def seamLevel (root : Node) (t : Rat) : Option Float := do
  let .element _ _ kids := (Smil.snapshot 256 root (Exact.toFloat t)).toOption.getD (.text "") | none
  let isGroup : Node → Bool := fun
    | .element "g" .. => true
    | _ => false
  let some (Node.element _ _ inner) := kids.find? isGroup | none
  match inner[0]? with
  | some (Node.element "g" as _) => (attr? as "opacity").bind fun v => (Smil.numbers v)[0]?
  | _ => none

/-- What is wrong with the file of the scene. -/
def fileProblems (s : Scene Rat) (opts : WebOptions := {}) : List String :=
  match s.web opts with
  | .error e => [e]
  | .ok w =>
    let svg := w.svg
    let root := w.sheet.root
    (match inertProblem? svg with
      | some e => [s!"the file is not inert: {e}"]
      | none => []) ++
    (if w.cycle == (webClock s opts).2.2 then [] else ["the cycle is not that of the scene"]) ++
    treeProblems s w.cycle root (fileTimes s)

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

/-- The scenes of this module by name. -/
def webScenes : List (String × Scene Rat) :=
  [("fadesAndLayers", fadesAndLayers), ("turnsOfAGroup", turnsOfAGroup),
    ("drawnInPart", drawnInPart), ("mapsAndClips", mapsAndClips), ("cameraWork", cameraWork),
    ("replacements", replacements), ("onPaths", onPaths)]

/-- Writes the files of the scenes into the folder `dir`, and prints the size of each, its
objects that are sampled, and what is wrong with it. -/
def writeFiles (dir : System.FilePath) (only : List String := []) (verify : Bool := true) :
    IO Unit := do
  IO.FS.createDirAll dir
  for (name, s) in scenes ++ webScenes do
    if !only.isEmpty && !only.contains name then continue
    let start ← IO.monoMsNow
    match s.web { idPrefix := name } with
    | .error e => IO.println s!"{name}: {e}"
    | .ok w =>
      let svg := w.svg
      IO.FS.writeFile (dir / s!"{name}.svg") svg
      let stop ← IO.monoMsNow
      let problems := if verify then fileProblems s { idPrefix := name } else []
      IO.println s!"{name}: {svg.utf8ByteSize} bytes in {stop - start} ms, sampled {w.sampled}, \
        problems {problems}"

end PILeanTest.SceneWeb
