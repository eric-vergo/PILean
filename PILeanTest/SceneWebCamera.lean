/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.SceneCamera
import PILeanTest.SceneWeb

/-!
# Checks of the web output: insets, trails, numbers, effects and what is fixed to the page

The files of the scenes of `PILeanTest.SceneCamera` and of the scenes of this module are compared
with their pictures by `PILeanTest.SceneWeb`, and changes of these files must be reported.

## Main definitions

* `tipAndLine`: two circles whose common part has a tip near a line, and an inset that opens until
it is 25 times as near as the page, then follows the tip while the circles grow.
* `walkAtAWall`: a walk in two panels with its trail and a counter, and an inset 25 times as near.
* `magnifier`, `trailKinds`, `counters`, `pinnedNotes`: what those do not have.
* `jumpToAPath`: trails, one that fades and one that stays, of a dot that jumps to a path as it
  turns.
* `cornersThatFade`, `sharpCorners`: trails that rest at corners, with straight and curved pieces.
* `films`: the scenes by name.
* `checks`: the checks, by name; `defects`: changes that must be reported.
-/

namespace PILeanTest.SceneWebCamera

open PILean PILean.Picture PILean.Scene PILean.Svg PILean.Anim PILeanTest.SceneCamera
open PILeanTest.SceneWeb

/-! ### A tip and a line -/

/-- The step by which the second circle of `tipAndLine` is moved: a point near `(cos 72°, sin 72°)`.
-/
def step : Rat × Rat := (309017 / 1000000, 951057 / 1000000)

/-- The right corner of the common part of the disk of the radius `r / 2` about the origin and of
the same disk moved by `step`. -/
def tip (r : Rat) : Rat × Rat :=
  let q := (step.1 * step.1 + step.2 * step.2) / 4
  let h := Near.sqrt ((r * r / 4 - q) / (4 * q))
  (step.1 / 2 + h * step.2, step.2 / 2 - h * step.1)

/-- The place of the line for the radius `r`. -/
def lineAt (r : Rat) : Rat :=
  let φ := 1618034 / 1000000
  (2 * φ + 1) / 4 - (3 + φ - r * r) / 16

/-- Two circles have a common part with a tip, left of a line by `1 / 200` of a unit. An inset comes
in, goes nearer until it is 25 times as near as the page, and then follows the tip while the radius
goes back and grows again. The marks of the inset keep their lengths. -/
def tipAndLine : Scene Rat where
  title := "A tip near a line"
  frame := { center := (1 / 2, 1 / 4), height := 3 }
  trackers := [("r", 213 / 100)]
  stage := [dot at(0, 0) |>.faint |>.named "center"]
  derived :=
    [ fun v => circle at(0, 0) (.pt (v "r" / 2, 0)) |>.accent 0 |>.named "window",
      fun v => circle (.pt step) (.pt (step.1 + v "r" / 2, step.2)) |>.accent 1 |>.dashed
        |>.named "moved",
      fun v => segment (.pt (lineAt (v "r"), -1)) (.pt (lineAt (v "r"), 5 / 4)) |>.accent 2
        |>.named "line",
      fun v => dot (.pt (tip (v "r"))) |>.named "tip",
      fun v => number "radius" at(-2, 3 / 2) (v "r") 3 "r = " ]
  insets :=
    [inset "near" (tip (213 / 100)) (3 / 2) (13 / 20, 1 / 20) (49 / 50, 1 / 2) (16 / 9)
      { stroke := some .ink, width := some 1 }]
  pinned := ["radius"]
  play :=
    [ wait (1 / 2), fadeIn "near",
      (cameraTo (tip (213 / 100)) (27 / 500)).inView "near" |>.during 2,
      pause "tip" "The tip is left of the line.",
      set "r" (9 / 5) |>.during 0,
      (follow "tip" |>.during 0).inView "near",
      wait (1 / 2),
      together [set "r" (213 / 100) |>.during 3, (follow "tip" |>.during 3).inView "near"],
      wait (1 / 2), fadeOut "near" ]

/-! ### A walk at a wall -/

/-- The levels of the walk of `walkAtAWall`, step by step. -/
def walkStops : List (Rat × Rat) := [(-9 / 2, -5 / 2), (-3, -5 / 2), (-3 / 2, -7 / 2), (-3, -5 / 2),
  (-1, -3 / 2), (1, -5 / 2), (5 / 2, -1 / 2)]

/-- The upper panel has a strip and a comb of lines, one of which misses the strip by `1 / 400` of a
unit; an inset shows it 25 times as near as the page. In the lower panel a walker goes from stop to
stop, by slides and one turn, with its trail and a count of its steps. -/
def walkAtAWall : Scene Rat where
  title := "A walk meets a wall"
  frame := { height := 8 }
  trackers := [("steps", 0)]
  stage :=
    [ box (-11 / 20, 1) (11 / 20, 3) |>.tint |>.named "strip" ] ++
    ((List.range 7).map fun (i : Nat) =>
      let x : Rat := -221 / 400 + ((i : Rat) - 3) * 223 / 200
      segment (.pt (x, 1)) (.pt (x, 3)) |>.accent 1 |>.width 1 |>.named s!"comb{i}") ++
    ((List.range 4).map fun (i : Nat) =>
      let y : Rat := -7 / 2 + (i : Rat)
      segment (.pt (-5, y)) (.pt (3, y)) |>.faint |>.named s!"floor{i}") ++
    [ dot (.pt (walkStops.headD (0, 0))) |>.accent 2 |>.named "walker" ]
  derived := [readout "count" "steps" at(9 / 2, -5 / 2) 0 "steps: "]
  trails := [trail "walker" { stroke := some (.accent 2), width := some 2 }]
  insets := [inset "edge" (-11 / 20, 2) (3 / 25) (13 / 20, 11 / 20) (49 / 50, 24 / 25)]
  play :=
    [ wait (1 / 2), fadeIn "edge", pause "edge" "The line misses the strip." ] ++
    (((walkStops.zip walkStops.tail).zipIdx).map fun ((p, q), i) =>
      together [slide "walker" (q.1 - p.1, q.2 - p.2) |>.during (1 / 2),
        set "steps" ((i + 1 : Nat) : Rat) |>.during (1 / 2) |>.rate .linear]) ++
    [ turnAbout "walker" (3 / 2, -1 / 2) (1 / 2), fadeOut "edge", wait (1 / 2) ]

/-! ### The rest -/

/-- An inset with its marks magnified as its geometry is, over a clipped scope with a shading, a
dashed line and a turning node, while the scene's own camera goes. The inset fades to a half. -/
def magnifier : Scene Rat where
  title := "A magnifying glass"
  frame := { height := 6 }
  stage :=
    [ scope [box (-1, -1) (1, 1) |>.shade (.axis [(0, .accent 0), (1, .page)]),
        disk at(1, 0) (1 / 2) |>.tint (.accent 1)] |>.clip (Path.circle at(0, 0) at(1, 0))
        |>.named "clipped",
      segment at(-4, -1) at(4, 1) |>.dashed |>.named "dashes",
      node "n" "$a$" |>.pos at(1 / 2, 1 / 2) |>.shape .circle |>.tint (.accent 2) ]
  insets :=
    [(inset "glass" (0, 0) 2 (3 / 5, 1 / 20) (19 / 20, 9 / 20) (16 / 9)
      { stroke := some (.accent 1), width := some 2 }
      (some { stroke := some (.accent 1), width := some 1 })).magnifyMarks]
  play :=
    [ wait (1 / 4), together [turnAbout "n" (0, 0) (1 / 4), slide "clipped" (1 / 4, 0)],
      (cameraTo (1 / 2, 1 / 4) 1).inView "glass", fade "glass" (1 / 2), fade "glass" 1,
      together [cameraTo (1, 0) 4, paint "dashes" (.accent 0)] ]

/-- Trails: along a curve and fading, along a curve that is sampled, exact and translucent, dashed,
and one that starts and stops inside of the play and changes its color. -/
def trailKinds : Scene Rat where
  title := "Kinds of trails"
  stage :=
    [ draw (Path.start at(-6, 0) |>.cubicTo at(-4, 4) at(-2, -4) at(0, 0)) |>.faint |>.named "way",
      dot at(-6, 0) |>.accent 0 |>.named "a", dot at(1, 2) |>.accent 1 |>.named "b",
      dot at(5, -2) |>.accent 2 |>.named "c", dot at(-5, -3) |>.named "d" ]
  trails :=
    [ (trail "a" { stroke := some (.accent 0), width := some 4 }).fading (1 / 2),
      { trail "b" { stroke := some (.accent 1), width := some 6, strokeOpacity := some (1 / 2) }
        with samples := 6 },
      trail "c" { stroke := some (.accent 2), dash := some .dashed },
      { trail "d" { stroke := some .ink, width := some 3 } with start := 1 / 2, stop := some 2 } ]
  play :=
    [ together [along "a" "way" |>.during 2, turnAbout "b" (3, 2) 1 |>.during 3,
        slide "b" (0, -1) |>.during 3, turnAbout "c" (4, -2) 1 |>.during 3,
        seq [slide "d" (4, 0) |>.during 1, slide "d" (0, 1) |>.during 1, slide "d" (3, 0)]],
      paint (trailName "d") (.accent 0), fade (trailName "b") (1 / 4), vanish (trailName "d"),
      wait (1 / 4) ]

/-- Numbers of several signs and lengths, one after a power of a function, one that moves. -/
def counters : Scene Rat where
  title := "Numbers that change"
  trackers := [("x", -3 / 2), ("n", 0)]
  derived :=
    [ readout "x" "x" at(-3, 2) 1 "$x$ = ",
      fun v => number "square" at(-3, 1) (v "x" * v "x") 2 "square: ",
      fun v => number "run" (.pt (v "n" / 5, -1)) (v "n") 0 "" " steps" ]
  play :=
    [ set "x" (3 / 2) |>.during 3, together [set "n" 12 |>.during 2, set "x" 0], wait (1 / 4) ]

/-- A note and a disk keep their places on the page, the disk after a node with a text and as it
slides, while the camera goes and comes back. -/
def pinnedNotes : Scene Rat where
  title := "Notes fixed to the page"
  frame := { height := 6 }
  stage :=
    [ node "world" "world" |>.pos at(1, 1) |>.shape .rect |>.tint |>.named "world",
      node "note" "note" |>.pos at(-4, 2) |>.shape .rect |>.tint (.accent 1),
      disk at(4, -2) (1 / 2) |>.tint (.accent 2) |>.named "mark",
      circle at(0, 0) at(1, 0) |>.accent 0 |>.named "ring" ]
  pinned := ["note", "mark"]
  play :=
    [ cameraTo (1, 1) 2, together [slide "mark" (0, 1), slide "world" (0, 1 / 4)],
      together [cameraTo (0, 0) 6, fade "note" (1 / 2)] ]

/-- A dot in a scope is put on a path as it starts to turn. Neither of its trails has a line from
the place where it was. -/
def jumpToAPath : Scene Rat where
  title := "A dot jumps to a path"
  stage :=
    [ polyline [at(-6, -3), at(-6, 3), at(-2, 3)] |>.faint |>.named "road",
      scope [dot at(3, 0) |>.accent 1 |>.named "p"] |>.named "m" ]
  trails :=
    [ { trail "m.p" { stroke := some (.accent 1), width := some 3 } with name := "stays" },
      { trail "m.p" { stroke := some (.accent 0), width := some 5 } with
          name := "fades", fade := some (1 / 2), steps := 3, samples := 10 } ]
  play :=
    [ slide "m" (0, 1), wait (1 / 4),
      together [turnAbout "m.p" (0, 0) (-1 / 3), along "m" "road"], wait (1 / 4) ]

/-- Trails that fade: of a dot that rests at corners between segments, and of one that goes by turns
and slides. -/
def cornersThatFade : Scene Rat where
  title := "Corners of trails that fade"
  stage := [dot at(-3, -2) |>.accent 1 |>.named "p", dot at(1, 2) |>.accent 0 |>.named "q"]
  trails :=
    [ { trail "p" { stroke := some (.accent 1), width := some 4, join := some .miter } with
          fade := some 2, steps := 4 },
      { trail "q" { stroke := some (.accent 0), width := some 6 } with
          fade := some 1, steps := 3 } ]
  play :=
    [ together [slide "p" (3, 0) |>.rate .linear, turnAbout "q" (2, 2) (3 / 8) |>.rate .linear],
      wait (1 / 2),
      together [slide "p" (-2, 2) |>.rate .linear, slide "q" (-3 / 2, 1 / 4) |>.rate .linear],
      slide "q" (4, 1) |>.rate .linear, wait 1 ]

/-- Trails with pointed joins that stay: the tip rests at each corner. -/
def sharpCorners : Scene Rat where
  title := "Sharp corners of trails"
  stage := [dot at(-5, -3) |>.accent 1 |>.named "p", dot at(1, 2) |>.accent 0 |>.named "q"]
  trails :=
    [ trail "p" { stroke := some (.accent 1), width := some 8, join := some .miter },
      trail "q" { stroke := some (.accent 0), width := some 8, join := some .miter,
                  cap := some .butt } ]
  play :=
    [ together [slide "p" (0, 5), turnAbout "q" (2, 2) (3 / 8)], wait (1 / 2),
      together [slide "p" (2, -5), slide "q" (-3 / 2, -1)], wait (1 / 2), slide "p" (3, 5) ]

/-- The two scenes of the films, and the rest. -/
def films : List (String × Scene Rat) :=
  [("tipAndLine", tipAndLine), ("walkAtAWall", walkAtAWall), ("magnifier", magnifier),
    ("trailKinds", trailKinds), ("counters", counters), ("pinnedNotes", pinnedNotes),
    ("jumpToAPath", jumpToAPath), ("cornersThatFade", cornersThatFade),
    ("sharpCorners", sharpCorners)]

/-! ### Planted defects -/

/-- The change `f` inside the first group that stands for the object `name`. -/
def inObject (name : String) (f : Node → Option Node) : Node → Option Node := mapFirst fun
  | n@(.element "g" as _) => if attr? as "data-object" == some name then f n else none
  | _ => none

/-- The list of values `v` of an animation with the numbers of each value changed by `g`. -/
def numbersIn (v : String) (g : Array Float → Array Float) : String :=
  ";".intercalate ((v.splitOn ";").map fun e =>
    " ".intercalate ((g (Smil.numbers e)).toList.map fun x => fmtNum x 5))

/-- Changes of a file that must be reported, each with the scene whose file it is made in. -/
def defects : List (String × Scene Rat × (Node → Option Node)) :=
  [ ("an inset without its clip", walkAtAWall, inObject "edge" (mapFirst fun
      | .element "g" as cs => if (attr? as "clip-path").isSome then
          some (.element "g" (as.filter (·.1 != "clip-path")) cs) else none
      | _ => none)),
    ("an inset without the page under it", walkAtAWall, inObject "edge" (mapFirst fun
      | .element "g" as cs => if (attr? as "clip-path").isSome then
          some (.element "g" as (cs.extract 1 cs.size)) else none
      | _ => none)),
    ("an inset that is there from the start", walkAtAWall, inObject "edge" fun
      | .element n as cs => some (.element n (as.filter (·.1 != "opacity"))
          (cs.filter fun | .element "animate" .. => false | _ => true))
      | _ => none),
    ("an inset that shows a line 1 pixel off", walkAtAWall, inObject "edge" (inObject "comb3"
      (mapFirst fun
      | .element "path" as cs => some (.element "path" (withAttr as "d" fun d =>
          pathData ((Raster.parsePathData d).transform (.translate 1 0))) cs)
      | _ => none))),
    ("a place of an inset that WebKit does not apply", walkAtAWall, inObject "edge" (mapFirst fun
      | .element "animateTransform" as cs => some (.element "animateTransform"
          (withAttr (withAttr as "values" fun v => (v.splitOn ";").headD "") "keyTimes"
            fun _ => "0") cs)
      | _ => none)),
    ("an inset without the border of its region", tipAndLine, inObject "near" fun
      | .element n as cs => match cs.findIdx? fun
            | .element "animate" .. => false
            | _ => true with
          | some i => some (.element n as (cs.eraseIdxIfInBounds i))
          | none => none
      | _ => none),
    ("an inset with thicker lines", magnifier, inObject "glass" (onAnimation "transform"
      "scale" fun as => withAttr as "values" fun v => numbersIn v fun a => a.map (· * 1.01))),
    ("a trail that runs ahead", walkAtAWall, onAnimation "stroke-dashoffset" none fun as =>
      withAttr as "values" fun v => numbersIn v fun a => a.map fun x => max 0 (x - 0.002)),
    ("a trail that is whole from the start", dotWithTrail, onAnimation "stroke-dashoffset" none
      fun as => withAttr as "values" fun v => numbersIn v fun a => a.map fun _ => 0),
    ("a trail that does not fade", fadingTrail, onAnimation "stroke-dasharray" none fun as =>
      withAttr as "values" fun v => ";".intercalate ((v.splitOn ";").map fun _ => "1 2")),
    ("a dash that ends at a corner", cornersThatFade, some ∘ mapNode fun
      -- longer by the two thousandths of a pixel by which the dash stops before the corner
      | .element "animate" as cs => .element "animate" (if attr? as "attributeName" ==
          some "stroke-dasharray" then withAttr as "values" fun v => ";".intercalate <|
            (v.splitOn ";").map fun e => match Smil.numbers e with
              | #[x, y] => s!"{fmtNum (if 0 < x && x < 1 then x + 0.00000381 else x) 8} {y}"
              | _ => e else as) cs
      | t => t),
    ("a corner without its joint", cornersThatFade, some ∘ mapNode fun
      | .element "path" as cs =>
        let o := Raster.parsePathData ((attr? as "d").getD "")
        let short := (Curve.lengths o).foldl (· + ·) 0 < 2
        if short && (attr? as "pathLength").isSome then .element "g" #[] #[]
        else .element "path" as cs
      | t => t),
    ("a joint that is always shown", cornersThatFade, some ∘ mapNode fun
      | .element "path" as cs =>
        let o := Raster.parsePathData ((attr? as "d").getD "")
        let short := (Curve.lengths o).foldl (· + ·) 0 < 2
        if short && (attr? as "pathLength").isSome then
          .element "path" (as.filter (·.1 != "opacity")) #[]
        else .element "path" as cs
      | t => t),
    ("a digit that stays", counters, mapFirst fun
      | .element "animate" as cs =>
        if attr? as "calcMode" == some "discrete" && attr? as "attributeName" == some "opacity" then
          some (.element "animate" (withAttr as "values" fun v =>
            ";".intercalate ((v.splitOn ";").map fun _ => "1")) cs)
        else none
      | _ => none),
    ("digits that change 0.02 seconds late", counters, some ∘ mapNode fun
      | .element n as cs =>
        if attr? as "calcMode" == some "discrete" && attr? as "attributeName" == some "opacity" then
          .element n (withAttr as "keyTimes" fun v => ";".intercalate ((v.splitOn ";").map fun x =>
            match (Smil.numbers x)[0]? with
            | some y => if 0 < y && y < 0.99 then fmtNum (y + 0.004) 8 else x
            | none => x)) cs
        else .element n as cs
      | t => t),
    ("a note that moves with the camera", pinnedNotes, mapFirst fun
      | .element n as cs =>
        -- what is fixed to the page goes into the group of the camera before it
        let at_ := cs.findIdx? fun
          | .element "g" bs _ => attr? bs "data-object" == some "note"
          | _ => false
        match at_ with
        | some i => if i = 0 then none else match cs[i - 1]?, cs[i]? with
          | some (Node.element "g" bs ds), some m =>
            let cs := cs.set! (i - 1) (.element "g" bs (ds.push m))
            some (.element n as (cs.eraseIdxIfInBounds i))
          | _, _ => none
        | none => none
      | _ => none) ]

/-! ### The checks -/

set_option compiler.extract_closed false in
/-- The checks of this module: each scene is compared with its file, in both themes; each of
`defects` is reported; what is sampled is listed. -/
def checks (_ : Unit) : Array (String × Bool) :=
  let written := (cameraScenes ++ films).map fun (n, s) => (n, s, Task.spawn fun _ => s.web)
  let files := written.map fun (n, s, file) =>
    (s!"scene file: {n} plays what the scene shows at each boundary and inside each clip",
      file.map fun w => (problemsOf s w).isEmpty)
  let planted := defects.map fun (n, s, f) =>
    (s!"scene file: {n} is reported", Task.spawn fun _ => caught s f)
  ((files ++ planted).map fun (n, t) => (n, t.get)).toArray ++
  #[("scene file: a trail that fades and takes more than its bytes is refused",
      refused jumpToAPath "the outlines of the trail" { trailBytes := 1000 }),
    ("scene file: stills have the insets, the trails and what is fixed to the page",
      written.all fun (_, s, file) => match file.get with
        | .ok w => stillShows w.poster (s.at w.posterTime) (windowsOf s) &&
            (w.pauses.toList.zip s.slides).all fun (p, q) =>
              stillShows p.still q.2.2 (windowsOf s)
        | .error _ => false)]

end PILeanTest.SceneWebCamera
