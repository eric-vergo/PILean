/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Path.Tween
import PILean.Scene
import PILean.Picture.Hiding
import PILean.Picture.Render
import PILean.Image.Ops

/-!
# Checks of morphs, of the writing of formulas and of their parts

The matcher (`PILean.Morph.match?`) gives two outlines with the same commands that draw what the
two given outlines draw, and the shapes between them do not twist: the area of the shape between
two shapes about one center does not fall under a part of the smaller area, holes stay holes, and
the result does not depend on the starts and the directions of the contours. The scenes with
morphs, replacements, matching formulas, writing and acts on parts are the given pictures at the
ends of every clip, and their drawing goes to those pictures without a jump.

The checks named "planted" give a check an input with a defect, which the check must refuse.

## Main definitions

* `checks`: the checks, by name.
* `samples`: the scenes, by name.
* `writeStrips`: a strip of eight frames of each scene as a PNG file (`lake test -- --morph-out
  DIR`), to look for twists, flips and jumps by eye.
-/

namespace PILeanTest.Morphs

open PILean PILean.Picture PILean.Scene

/-! ### Outlines -/

/-- The point at the turn `t` of the circle of the radius `r` about the origin. -/
def onCircle (r : Float) (t : Rat) : Point := let u := FloatField.unit t; ⟨r * u.1, r * u.2⟩

/-- A regular polygon with `n` corners, the first at the turn `t`; a star when `inner` is less
than 1. -/
def polygonOf (n : Nat) (r : Float) (t : Rat := 1 / 4) (inner : Float := 1) : Outline :=
  (Outline.polyline ((List.range n).toArray.map fun (i : Nat) =>
    onCircle (if i % 2 == 1 then inner * r else r) (t + (i : Rat) / (n : Rat)))).close

/-- A circle about `(x, y)`, from the turn 0 or from the turn `1 / 4`, in one of the two
directions. -/
def circleOf (x y r : Float) (top : Bool := false) (ccw : Bool := true) : Outline :=
  ⟨Curve.circle ⟨x, y⟩ (if top then ⟨x, y + r⟩ else ⟨x + r, y⟩) ccw⟩

/-- A square of half the side `r` about the origin that starts at the corner `k`, in one of the two
directions. -/
def squareOf (r : Float) (k : Nat := 0) (ccw : Bool := true) : Outline :=
  let cs : Array Point := #[⟨-r, -r⟩, ⟨r, -r⟩, ⟨r, r⟩, ⟨-r, r⟩]
  (Outline.polyline ((List.range 4).toArray.map fun i =>
    cs[(if ccw then k + i else k + 4 - i) % 4]!)).close

/-- A ring. -/
def ring (r s : Float) : Outline := (circleOf 0 0 r).append (circleOf 0 0 s)

/-- The five lines of a pentagram, which cross. -/
def pentagram (r : Float) : Outline :=
  (Outline.polyline (#[0, 2, 4, 1, 3].map fun (i : Nat) =>
    onCircle r (1 / 4 + (i : Rat) / 5))).close

/-- A segment. -/
def segmentOf (p q : Point) : Outline := (Outline.moveTo {} p).lineTo q

/-- A region that the rule `rule` fills. -/
def filled (o : Outline) (rule : Raster.FillRule := .nonZero) : Morph.Region := ⟨o, true, rule⟩

/-- A line. -/
def line (o : Outline) : Morph.Region := ⟨o, false, .nonZero⟩

/-- The pairs of outlines that are matched, by name. -/
def pairs : List (String × Morph.Region × Morph.Region) :=
  [("a square and a circle", filled (squareOf 25), filled (circleOf 0 0 28)),
    ("a square and a circle the other way round", filled (squareOf 25),
      filled (circleOf 0 0 28 true false)),
    ("a triangle and a heptagon", filled (polygonOf 3 32), filled (polygonOf 7 32)),
    ("a pentagon and a twelve-sided polygon", filled (polygonOf 5 30 0), filled (polygonOf 12 30)),
    ("a star and a circle", filled (polygonOf 10 34 (1 / 4) 0.4), filled (circleOf 0 0 28)),
    ("a ring and a square", filled (ring 32 15) .evenOdd, filled (squareOf 25)),
    ("a ring and a ring of the other rule", filled (ring 32 15) .evenOdd,
      filled ((squareOf 30).append (squareOf 12 1 false))),
    ("a square and two circles", filled (squareOf 25),
      filled ((circleOf (-20) 0 15).append (circleOf 20 0 15))),
    ("three circles and a triangle", filled (((circleOf (-24) 0 10).append (circleOf 0 0 10)).append
      (circleOf 24 0 10)), filled (polygonOf 3 30)),
    ("a pentagram and a triangle", filled (pentagram 32) .evenOdd, filled (polygonOf 3 32)),
    ("a segment and a circle", line (segmentOf ⟨-35, -20⟩ ⟨35, 20⟩), line (circleOf 0 0 28)),
    ("a square and a segment", line (squareOf 25), line (segmentOf ⟨-35, -20⟩ ⟨35, 20⟩)),
    ("two segments and one", line ((segmentOf ⟨-30, 10⟩ ⟨30, 10⟩).append
      (segmentOf ⟨-30, -10⟩ ⟨30, -10⟩)), line (segmentOf ⟨0, -30⟩ ⟨0, 30⟩)),
    ("nothing and a circle", filled {}, filled (circleOf 0 0 28))]

/-- The image of a region: its fill, or its line. -/
def imageOf (r : Morph.Region) : Image :=
  let ink : Rgba := ⟨0, 0, 0, 255⟩
  let s : Canvas.Shape := .path r.outline (if r.filled then some (.solid ink) else none)
    (if r.filled then none else some { ink, width := 3 }) 1 r.rule
  (Canvas.Shape.group #[s] (Affine.translate 45 45)).toImage 90 90 TextEngine.lettering
    ⟨255, 255, 255, 255⟩

/-- The greatest difference of a channel of two images, and the part of the pixels that differ by
more than 40; the images are taken as different when their sizes are. -/
def difference (a b : Image) : Nat × Float := Id.run do
  if a.width != b.width || a.height != b.height then return (255, 1)
  let mut most := 0
  let mut far := 0
  for y in [0:a.height] do
    for x in [0:a.width] do
      let p := a.getpixel x y
      let q := b.getpixel x y
      let d := fun (u v : UInt8) => if u < v then (v - u).toNat else (u - v).toNat
      let e := max (max (d p.r q.r) (d p.g q.g)) (max (d p.b q.b) (d p.a q.a))
      most := max most e
      if e > 40 then far := far + 1
  return (most, far.toFloat / (max 1 (a.width * a.height)).toFloat)

/-- True if the images show the same drawing, up to the rounding of the edges of its shapes. -/
def alike (a b : Image) (most : Nat := 12) : Bool := (difference a b).1 ≤ most

/-- True if the image `b` has the ink and the paper of the image `a` away from the edges of its
shapes. At an edge the copies of a contour that lie on each other cover more of a pixel than one
contour does, and a closed line that is cut open has a seam. -/
def sameInside (a b : Image) : Bool :=
  a.width == b.width && a.height == b.height &&
    (List.range a.height).all fun y => (List.range a.width).all fun x =>
      let p := (a.getpixel x y).r.toNat
      let q := (b.getpixel x y).r.toNat
      (0 < p && p < 255) || (p - q) + (q - p) ≤ 70

/-- Twice the area inside each contour of the outline, positive for a counterclockwise one. -/
def areas (o : Outline) : Array Float := (Morph.contours o).map (·.area2)

/-- The fractions between the ends at which a pair is looked at. -/
def inside : List Rat := (List.range 15).map fun (i : Nat) => ((i : Rat) + 1) / 16

/-- True if no shape between the two outlines of the pair is twisted: the outer contour keeps its
direction and at least half of the smaller of its two areas. -/
def untwisted (m : Morph.Pair) : Bool :=
  let first := fun (o : Outline) => ((areas o)[0]?).getD 0
  let least := min (first m.src) (first m.dst)
  least > 0 && inside.all fun p => first (m.at p) > 0.5 * least

/-- The pair `m` with the second outline started half way round: what a matcher that does not
choose the start would give for two polygons. -/
def halfRound (n : Nat) : Morph.Pair :=
  ⟨polygonOf n 30, polygonOf n 30 (3 / 4), .nonZero⟩

/-! ### Scenes -/

/-- An element filled and stroked in the color of a role. -/
def inRole (e : Elem Rat) (r : Role) : Elem Rat :=
  e.style { fill := some (.flat (.role r) false), stroke := some (.role r) }

/-- A scene in a frame of the height `h`. -/
def sceneOf (stage : List (Elem Rat)) (play : List (Clip Rat)) (h : Rat := 3) : Scene Rat :=
  { stage, play, frame := { height := h }, width := 240 }

/-- A square on the left and a triangle on the right. -/
def two : List (Elem Rat) :=
  [inRole (box (-2, -1) (-1, 0)) (.accent 1) |>.named "a",
    inRole (polygon [at(1, 0), at(2, 0), at(3 / 2, 1)]) (.accent 2) |>.named "b"]

/-- The scenes with morphs, replacements, matching formulas, writing and acts on parts. -/
def samples : List (String × Scene Rat) :=
  [("square to circle", sceneOf [inRole (box (-1, -1) (1, 1)) (.accent 1) |>.named "a"]
      [morph "a" (inRole (circle at(0, 0) at(1, 0)) (.accent 2))]),
    ("replacement", sceneOf two [replace "a" "b"]),
    ("replacement with a turn", sceneOf two [(replace "a" "b").turning (1 / 4)]),
    ("copy", sceneOf two [copyTo "a" "b"]),
    ("fade transform", sceneOf two [(replace "a" "b").fading]),
    ("groups", sceneOf
      [scope [inRole (circle at(-1, 0) at(-1 / 2, 0)) (.accent 1) |>.named "left",
          inRole (box (1 / 2, -1 / 2) (3 / 2, 1 / 2)) (.accent 2) |>.named "right"] |>.named "a"]
      [morph "a" (scope [inRole (box (1 / 2, 1 / 4) (3 / 2, 5 / 4)) (.accent 2) |>.named "right",
          inRole (polygon [at(-1, -1), at(0, -1), at(-1 / 2, 0)]) (.accent 1) |>.named "left"])]),
    ("groups by fades", sceneOf
      [scope [inRole (circle at(-1, 0) at(-1 / 2, 0)) (.accent 1) |>.named "left",
          inRole (box (1 / 2, -1 / 2) (3 / 2, 1 / 2)) (.accent 2) |>.named "right"] |>.named "a"]
      [(morph "a" (scope [inRole (box (1 / 2, 1 / 4) (3 / 2, 5 / 4)) (.accent 2) |>.named "right",
        inRole (polygon [at(-1, -1), at(0, -1), at(-1 / 2, 0)]) (.accent 1)
          |>.named "left"])).fadingPieces]),
    ("one to three", sceneOf [inRole (box (-1 / 2, -1 / 2) (1 / 2, 1 / 2)) (.accent 1) |>.named "a"]
      [morph "a" (scope [inRole (circle at(-3 / 2, 0) at(-1, 0)) (.accent 1),
        inRole (circle at(0, 0) at(1 / 2, 0)) (.accent 2),
        inRole (circle at(3 / 2, 0) at(2, 0)) (.accent 0)])]),
    ("paint during a morph", sceneOf [inRole (box (-1, -1) (1, 1)) (.accent 1) |>.named "a"]
      [together [morph "a" (inRole (circle at(0, 0) at(1, 0)) (.accent 1)),
        paint "a" (.accent 2)]]),
    ("half transparent", sceneOf
      [inRole (box (-1, -1) (1, 1)) (.accent 1) |>.groupOpacity (1 / 2) |>.named "a"]
      [morph "a" (inRole (circle at(0, 0) at(1, 0)) (.accent 2))]),
    ("clipped", sceneOf
      [inRole (box (-1, -1) (1, 1)) (.accent 1)
        |>.clip (Path.circle at(0, 0) at(5 / 4, 0)) |>.named "a"]
      [morph "a" (inRole (circle at(0, 0) at(1 / 2, 0)) (.accent 2))]),
    ("a clipped scope", sceneOf
      [.scope { name := "a", clip := some (Path.circle at(0, 0) at(5 / 4, 0)) }
        [inRole (box (-1, -1) (1, 1)) (.accent 1)]]
      [morph "a" (.scope { clip := some (Path.circle at(1, 0) at(3 / 2, 0)) }
        [inRole (box (0, -1) (2, 1)) (.accent 2)])]),
    ("a pattern and a shading", sceneOf
      [box (-2, -1) (-1, 0)
          |>.style { fill := some (.pattern (.checkerboard 4) (.role (.accent 1))) } |>.named "a",
        box (0, 0) (1, 1) |>.style { fill := some (.shade (.axis
          [(0, .role (.accent 1)), (1, .role (.accent 2))] 0)) } |>.named "b"]
      [together [morph "a" (inRole (circle at(-1, 0) at(-1 / 2, 0)) (.accent 2)),
        morph "b" (inRole (circle at(1, 0) at(3 / 2, 0)) (.accent 2))]]),
    ("dashes and tips", sceneOf [arrow at(-1, -1) at(1, 1) |>.dashed |>.named "a"]
      [morph "a" (arrow at(-1, 1) at(1, 0))]),
    ("a letter to a circle", sceneOf [formula "a" "\\pi" |>.textSize 30]
      [morph "a" (inRole (circle at(0, 0) at(1, 0)) (.accent 2))]),
    ("equation", sceneOf [formula "eq" "a^2 + b^2 = c^2" |>.textSize 20]
      [matchTo "eq" "a^2 = c^2 - b^2"] 2),
    ("quadratic formula", sceneOf [formula "eq" "a x^2 + b x + c = 0" |>.textSize 14]
      [matchTo "eq" "x = \\frac{-b \\pm \\sqrt{b^2 - 4 a c}}{2 a}"] 2),
    ("keys", sceneOf [formula "eq" "x^2 = 9" |>.textSize 20]
      [matchTo "eq" "x = \\sqrt{9}" [("x^2", "x")]] 2),
    ("fraction", sceneOf [formula "eq" "\\frac{a}{b} = c" |>.textSize 16]
      [(matchTo "eq" "a = \\frac{b c d}{d}").turning (-1 / 4)] 2),
    ("write", sceneOf [formula "eq" "x = \\frac{-b \\pm \\sqrt{b^2 - 4 a c}}{2 a}" |>.textSize 14]
      [write "eq"] 2),
    ("write a scope", sceneOf
      [scope [inRole (box (-1, -1) (1, 1)) (.accent 1), formula "" "x"] |>.named "a"]
      [write "a", unwrite "a"]),
    ("parts", sceneOf [formula "eq" "a^2 + b^2 = c^2" |>.textSize 20]
      [indicate (part "eq" "b^2"), paint (part "eq" "c^2") (.accent 2),
        together [slide (part "eq" "a^2") (0, 1 / 4), fade (part "eq" "+") (1 / 4)]] 2),
    ("a box from part to part", sceneOf
      [formula "eq" "a^2 + b^2 = c^2" |>.textSize 20, fit "k" [part "eq" "a^2"] 2]
      [morph "k" (fit "" [part "eq" "c^2"] 2)] 2),
    ("a painted part travels", sceneOf [formula "eq" "a^2 + b^2 = c^2" |>.textSize 20]
      [paint (part "eq" "b^2") (.accent 1), matchTo "eq" "a^2 = c^2 - b^2",
        paint (part "eq" "a^2") (.accent 2)] 2),
    ("letters one by one", sceneOf [node "t" "Morphing" |>.textSize 20]
      [lagged (1 / 4) (["M", "o", "r", "p", "h", "i", "n", "g"].map fun c =>
        fadeIn (part "t" c))] 2),
    ("write a part", sceneOf [formula "eq" "a^2 + b^2 = c^2" |>.textSize 20]
      [write (part "eq" "b^2"), unwrite (part "eq" "c^2")] 2)]

/-- The image of the scene at the time `t`, or the errors of its drawing. -/
def still (s : Scene Rat) (t : Rat) (engine : TextEngine := .tex) : Except String Image := do
  let d := (s.at t).drawing { engine }
  if !d.errors.isEmpty then throw (toString d.errors)
  d.toImage 1

/-- The strip of `n` frames of the scene, `cols` to a row. -/
def strip (s : Scene Rat) (n cols : Nat) : Except String ByteArray := do
  let ims ← (List.range n).mapM fun (i : Nat) =>
    still s (s.dur * (i : Rat) / (((n - 1 : Nat) : Rat)))
  let w := (ims.map (·.width)).foldl max 0
  let h := (ims.map (·.height)).foldl max 0
  let rows := (n + cols - 1) / cols
  let mut out := Image.new .rgba ((w + 4) * cols + 4) ((h + 4) * rows + 4) ⟨128, 128, 128, 255⟩
  for (im, i) in ims.zipIdx do
    out := out.paste im (4 + (i % cols) * (w + 4) : Nat) (4 + (i / cols) * (h + 4) : Nat)
  match out.writePng with
  | .ok b => pure b
  | .error _ => throw "the strip is not written"

/-- Writes the strip of each scene into the folder `dir`. -/
def writeStrips (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, s) in samples do
    match strip s 8 4 with
    | .ok b => IO.FS.writeBinFile (dir / s!"{name.replace " " "-"}.png") b
    | .error e => IO.println s!"{name}: {e}"
    IO.println s!"{name}: {repr s.problems}"

/-! ### The checks -/

/-- True if the drawing of the scene has no jump at the ends of its clips: a moment before and a
moment after each boundary it is nearly the picture at the boundary. -/
def smooth (s : Scene Rat) (engine : TextEngine := .tex) : Bool :=
  let e : Rat := 1 / 2000
  s.boundaries.all fun b => [b - e, b + e].all fun t =>
    t < 0 || s.dur < t ||
      match still s b engine, still s t engine with
      | .ok x, .ok y => (difference x y).2 < 1 / 100
      | _, _ => false

/-- True if the picture of the scene at the time `t` draws what the elements `es` draw as a stage of
their own. -/
def shows (s : Scene Rat) (t : Rat) (es : List (Elem Rat)) : Bool :=
  match still s t, still { s with stage := es, play := [] } 0 with
  | .ok x, .ok y => alike x y 0
  | _, _ => false

/-- The sample with the name. -/
def sample (name : String) : Scene Rat := (samples.lookup name).getD { play := [] }

/-- The tweens of the drawing of the scene at the time `t`. -/
def tweensAt (s : Scene Rat) (t : Rat) : Array Morph.Tween :=
  ((s.at t).drawing {}).tweens.flatMap (·.2.2)

/-- The number of tweens that go from an outline to an outline, that fade in place, and that move a
fading shape. -/
def countTweens (ts : Array Morph.Tween) : Nat × Nat × Nat :=
  let n := fun (f : Morph.Tween → Bool) => (ts.filter f).size
  let still := fun (a b : Box) => a == b
  (n fun | .shape .. => true | _ => false,
    n fun | .carry _ _ a b .. => still a b | _ => false,
    n fun | .carry _ _ a b .. => !still a b | _ => false)

/-- The errors of the drawing of the elements. -/
def errorsOf (es : List (Elem Rat)) (engine : TextEngine := .tex) : List String :=
  (Picture.drawing ({ elems := es } : Picture Rat) { engine }).errors

/-- The checks, by name. -/
def checks : Array (String × Bool) := #[
  ("morph: the two outlines of every pair have the same commands",
    pairs.all fun (_, a, b) => match Morph.match? a b with
      | some m => Morph.compatible m.src m.dst
      | none => false),
  ("morph: the outlines of a pair draw what the two given outlines draw",
    pairs.all fun (_, a, b) => match Morph.match? a b with
      | some m =>
        -- an outline without a contour is a set of points, of which nothing is seen
        (a.outline.cmds.isEmpty || sameInside (imageOf a) (imageOf ⟨m.src, a.filled, m.rule⟩)) &&
          sameInside (imageOf b) (imageOf ⟨m.dst, b.filled, m.rule⟩)
      | none => false),
  ("morph: planted: an outline of a pair that is a little smaller than the given one is refused",
    (Morph.match? (filled (squareOf 25)) (filled (circleOf 0 0 26))).any fun m =>
      !sameInside (imageOf (filled (circleOf 0 0 28))) (imageOf (filled m.dst))),
  ("morph: no shape between two closed shapes is twisted",
    (pairs.filter fun (_, a, b) => a.filled && !a.outline.cmds.isEmpty && b.rule == .nonZero &&
      a.outline.cmds.size != 6).all fun (_, a, b) =>
        (Morph.match? a b).any untwisted),
  ("morph: a closed line is not turned over by the direction in which it is written",
    [true, false].all fun ccw => [true, false].all fun d =>
      (Morph.match? (line (squareOf 25 0 ccw)) (line (circleOf 0 0 28 false d))).any untwisted),
  ("morph: planted: a pair that starts half way round is twisted",
    !untwisted (halfRound 6) && !untwisted (halfRound 4) &&
      (Morph.match? (filled (polygonOf 6 30)) (filled (polygonOf 6 30 (3 / 4)))).any untwisted),
  ("morph: a pair does not depend on the starts and the directions of its contours",
    let mid := fun (a b : Outline) => (Morph.match? (filled a) (filled b)).map fun m =>
      imageOf (filled (m.at (1 / 2)))
    match mid (squareOf 25) (circleOf 0 0 28) with
    | none => false
    | some ref => (List.range 4).all fun k => [true, false].all fun ccw =>
        [true, false].all fun d => (mid (squareOf 25 k ccw) (circleOf 0 0 28 (k % 2 == 0) d)).any (alike ref · 40)),
  ("morph: a square goes to itself, whatever its start and its direction are, and stays in place",
    (List.range 4).all fun k => [true, false].all fun ccw =>
      (Morph.match? (filled (squareOf 25)) (filled (squareOf 25 k ccw))).any fun m =>
        inside.all fun p => alike (imageOf (filled (squareOf 25))) (imageOf (filled (m.at p)))),
  ("morph: a hole stays a hole, and closes to a point when the other shape has none",
    let holed := fun (o : Outline) => (areas o).size == 2 && ((areas o)[1]?).any (· < 0)
    (Morph.match? (filled (ring 32 15) .evenOdd)
      (filled ((squareOf 30).append (squareOf 12 1 false)))).any (fun m =>
        m.rule == .nonZero && inside.all fun p => holed (m.at p)) &&
      (Morph.match? (filled (ring 32 15) .evenOdd) (filled (squareOf 25))).any fun m =>
        holed (m.at (1 / 2)) && ((areas (m.at (15 / 16)))[1]?).any (fun a => a.abs < 20)),
  ("morph: a shape goes to several shapes by copies of itself",
    (Morph.match? (filled (squareOf 25))
      (filled ((circleOf (-20) 0 15).append (circleOf 20 0 15)))).any fun m =>
        (areas m.src).size == 2 && (areas m.src).all fun a => (a - 5000).abs < 200),
  ("morph: an open line that is written backward goes to the other one without turning over",
    (Morph.match? (line (segmentOf ⟨-30, 0⟩ ⟨30, 0⟩)) (line (segmentOf ⟨30, 10⟩ ⟨-30, 10⟩))).any
      fun m => ((m.at (1 / 2)).bounds.map (·.width)).any (· > 59)),
  ("morph: an outline with a point that is not a number, and two fills that no rule fills, have \
      no pair",
    (Morph.match? (filled (segmentOf ⟨0 / 0, 0⟩ ⟨1, 1⟩)) (filled (squareOf 1))).isNone &&
      (Morph.match? (filled (pentagram 30) .evenOdd) (filled (pentagram 30))).isNone),
  ("morph: two sizes of one outline are paired as they are",
    let g := polygonOf 10 20 (1 / 4) 0.4
    let h := g.transform { a := 0.7, d := 0.7, e := 13, f := -4 }
    (Morph.match? (filled g) (filled h)).any fun m =>
      m.src.cmds.size == g.cmds.size &&
        (Morph.similar? g h).any fun (k, _) => (k - 0.7).abs < 1e-6),
  ("morph: a turn goes along the arc counterclockwise and ends exactly at the end",
    let q := Morph.arcPoint (1 / 2) (1 / 2) ⟨0, 0⟩ ⟨2, 0⟩
    let r := Morph.arcPoint (1 / 2) (-1 / 2) ⟨0, 0⟩ ⟨2, 0⟩
    let e := Morph.arcPoint 1 (1 / 3) ⟨0, 0⟩ ⟨2, 0⟩
    (q - ⟨1, -1⟩).norm < 1e-9 && (r - ⟨1, 1⟩).norm < 1e-9 && (e - ⟨2, 0⟩).norm < 1e-9 &&
      ((Morph.arcPoint (1 / 2) 1 ⟨0, 0⟩ ⟨2, 0⟩) - ⟨1, 0⟩).norm < 1e-9),
  ("morph: an outline that is carried on an arc goes to the side of the arc and does not turn",
    let m : Morph.Pair := ⟨squareOf 5, (squareOf 5).transform (Affine.translate 100 0), .nonZero⟩
    let box := fun (o : Outline) (a b c d : Float) => o.bounds.any fun k =>
      (k.x0 - a).abs < 1e-6 && (k.y0 - b).abs < 1e-6 && (k.x1 - c).abs < 1e-6 &&
        (k.y1 - d).abs < 1e-6
    box (m.carriedAt (1 / 2) (1 / 2)) 45 (-55) 55 (-45) &&
      box (m.carriedAt (1 / 2) (-1 / 2)) 45 45 55 55 && box (m.carriedAt 1 (1 / 2)) 95 (-5) 105 5),
  ("scene: the glyphs of a formula on arcs stay upright",
    let ts := tweensAt (sample "fraction") (1 / 2)
    !ts.isEmpty && ts.all fun | .shape _ _ _ q carried => q == -1 / 4 && carried | _ => true),
  ("scene: the scenes with morphs and parts have no problem and draw without an error",
    samples.all fun (_, s) => s.problems.isEmpty &&
      [0, s.dur / 3, s.dur / 2, s.dur * 4 / 5, s.dur].all fun t => (still s t).toBool),
  ("scene: at the end of a morph and of a replacement the picture is the given one",
    shows (sample "square to circle") 0 [inRole (box (-1, -1) (1, 1)) (.accent 1)] &&
      shows (sample "square to circle") 1 [inRole (circle at(0, 0) at(1, 0)) (.accent 2)] &&
      shows (sample "replacement") 0 (two.take 1) && shows (sample "replacement") 1 (two.drop 1) &&
      shows (sample "replacement with a turn") 1 (two.drop 1) &&
      shows (sample "fade transform") 1 (two.drop 1) && shows (sample "copy") 1 two &&
      shows (sample "equation") 1 [formula "eq" "a^2 = c^2 - b^2" |>.textSize 20] &&
      shows (sample "write") 1
        [formula "eq" "x = \\frac{-b \\pm \\sqrt{b^2 - 4 a c}}{2 a}" |>.textSize 14]),
  ("scene: no scene jumps at the start or at the end of a clip",
    samples.all fun (_, s) => smooth s),
  ("scene: planted: an object that is exchanged for another at the end of a clip is a jump",
    !smooth (sceneOf two [wait 1, together [vanish "a", appear "b"], wait 1])),
  ("scene: inside a morph the picture has the shapes between, and no copy of the two ends",
    countTweens (tweensAt (sample "square to circle") (1 / 2)) == (2, 0, 0) &&
      countTweens (tweensAt (sample "fade transform") (1 / 2)) == (0, 0, 2) &&
      (tweensAt (sample "square to circle") 0).isEmpty &&
      (tweensAt (sample "square to circle") 1).isEmpty),
  ("scene: inside a morph, a replacement, a writing and a move of a part, the scene does not \
      claim an exact picture, and at the ends of a morph it does",
    ["square to circle", "replacement", "copy", "write", "equation"].all fun n =>
      !((sample n).standingAt (1 / 2)).exact &&
        !((sample n).at (1 / 2)).inexact.isEmpty && ((sample n).standingAt 1).exact),
  ("scene: a move of a part is an illustration, and its paint is not",
    let f := formula "eq" "a + b"
    let s := sceneOf [f] [slide (part "eq" "a") (1, 0), paint (part "eq" "b") .highlight]
    s.table.map (·.whys) == [[.glyphs], []] && !(s.standingAt (1 / 2)).exact &&
      !((s.at 1).inexact).isEmpty &&
      ((sceneOf [f] [paint (part "eq" "b") .highlight]).standingAt (1 / 2)).exact),
  ("scene: the parts of a formula that both formulas have travel, and the others fade in place",
    -- `a^2`, `b^2`, `c^2` and `=` are seven glyphs; `+` leaves and `-` enters
    countTweens (tweensAt (sample "equation") (1 / 2)) == (7, 2, 0)),
  ("scene: a key pairs two parts with different names",
    -- `x`, `=` and `9` travel; the exponent leaves and the root enters
    let ts := tweensAt (sample "keys") (1 / 2)
    (countTweens ts).1 == 3 &&
      (tweensAt (sceneOf [formula "eq" "p = q"] [matchTo "eq" "r = q" [("p", "r")]]) (1 / 2)
        |> countTweens) == (3, 0, 0) &&
      (tweensAt (sceneOf [formula "eq" "p = q"] [matchTo "eq" "r = q"]) (1 / 2)
        |> countTweens) == (2, 2, 0)),
  ("scene: a copy leaves its object as it is, and a fade of the object at the same time is no \
      overlap",
    ((sample "copy").deltaAt "a" 1).present &&
      (sceneOf two [together [copyTo "a" "b", fade "a" (1 / 2)]]).problems.isEmpty &&
      !(sceneOf two [together [replace "a" "b", fade "a" (1 / 2)]]).problems.isEmpty),
  ("scene: a paint, a layer and an opacity during a morph are those of both ends of it",
    let s := sceneOf [inRole (box (-1, -1) (1, 1)) (.accent 1) |>.named "a"]
      [paint "a" (.accent 2), morph "a" (inRole (circle at(0, 0) at(1, 0)) (.accent 1))]
    smooth s),
  ("part: a painted part has its own ink and leaves the rest of the text as it is",
    let plain := still (sceneOf [formula "eq" "a + b" |>.textSize 20] []) 0
    let s := sceneOf [formula "eq" "a + b" |>.textSize 20] [paint (part "eq" "b") (.accent 1)]
    match plain, still s 1 with
    | .ok x, .ok y =>
      let differing := (List.range x.height).flatMap fun v => (List.range x.width).filter fun u =>
        x.getpixel u v != y.getpixel u v
      !differing.isEmpty && differing.all fun u => u > x.width / 2
    | _, _ => false),
  ("part: a text drawn piece by piece is the text drawn as one",
    ["$a^2 + b^2 = c^2$", "$x = \\frac{-b \\pm \\sqrt{b^2 - 4 a c}}{2 a}$", "Two words"].all
      fun t =>
      let one := still (sceneOf [node "t" t |>.textSize 16] []) 0
      let many := still (sceneOf [(node "t" t |>.textSize 16).part
        (if t.startsWith "T" then "T" else "@") {}] []) 0
      match one, many with
      | .ok x, .ok y => alike x y
      | .ok _, .error _ => !t.startsWith "T"
      | _, _ => false),
  ("part: a paint of a part starts at the ink that the text has",
    let s := sceneOf [formula "eq" "a + b" |>.textSize 20 |>.textInk (.role (.accent 2))]
      [paint (part "eq" "b") (.accent 1)]
    let t := sceneOf [scope [formula "eq" "a + b" |>.textSize 20]
        |>.style { textInk := some (.role (.accent 2)) }]
      [paint (part "eq" "b") (.accent 1)]
    [s, t].all fun s => match still s 0, still s (1 / 2000) with
      | .ok x, .ok y => alike x y
      | _, _ => false),
  ("part: the text of the picture has the part, or the drawing has an error that names it",
    errorsOf [(formula "eq" "a + b").part "a" { textInk := some (.role .highlight) }] == [] &&
      errorsOf [(formula "eq" "a + b").part "z" { textInk := some (.role .highlight) }] ==
        ["eq: the text has no part z"] &&
      errorsOf [formula "eq" "a + b", fit "k" [part "eq" "b"]] == [] &&
      !(errorsOf [formula "eq" "a + b", fit "k" [part "eq" "z"]]).isEmpty),
  ("part: an act on a part that no text of the node has is reported, and so is an act that a part \
      does not take",
    (sceneOf [formula "eq" "a + b"] [paint (part "eq" "z") .highlight]).problems ==
        [.unknownObject 0 "eq.z"] &&
      (sceneOf [formula "eq" "a + b"] [morph (part "eq" "a") (box (0, 0) (1, 1))]).problems ==
        [.partAct 0 "eq.a"] &&
      (sceneOf [formula "eq" "a + b"]
        [matchTo "eq" "a + z", paint (part "eq" "z") .highlight]).problems == []),
  ("part: a part with a dot in its name is a part of the longest node",
    let s := sceneOf [formula "eq" "x + 0.5"] [paint (part "eq" "0.5") .highlight]
    s.problems.isEmpty && (still s 1).toBool),
  ("part: a part keeps its paint through a matching morph, also under a key, and a part that is \
      gone needs none",
    let s := sceneOf [formula "eq" "p + q"] [paint (part "eq" "p") .highlight,
      paint (part "eq" "+") (.accent 1), matchTo "eq" "r = q" [("p", "r")]]
    (still s (5 / 2)).toBool && (still s 3).toBool && smooth s &&
      ((s.at 3).find? "eq").map (fun
        | .leaf (.node _ _ _ _ _ _ ps) => ps.map (·.1)
        | _ => []) == some ["r"]),
  ("part: a box around a part is around that part, and is not an exact place",
    let pic : Picture Rat := { elems := [formula "eq" "a + b", fit "k" [part "eq" "b"] 1] }
    let whole : Picture Rat := { elems := [formula "eq" "a + b", fit "k" ["eq"] 1] }
    let box? := fun (p : Picture Rat) => ((p.drawing {}).items.find? (·.id == "k")).bind
      (·.outline.bounds)
    match box? pic, box? whole with
    | some a, some b => a.x0 > b.x0 + 5 && a.x1 ≤ b.x1 + 1 && !pic.inexact.isEmpty &&
        whole.inexact.isEmpty
    | _, _ => false),
  ("write: a formula is written glyph after glyph, and a part of it is drawn at each time",
    let s := sample "write"
    let ink : Rat → Float := fun t => match still s t, still s 0 with
      | .ok x, .ok y => (difference x y).2
      | _, _ => 0
    ink 0 == 0 && ink (1 / 4) > 0 && ink (1 / 4) < ink (1 / 2) && ink (1 / 2) < ink 1),
  ("write: the first glyphs are written first",
    match still (sample "write") (1 / 5), still (sample "write") 0 with
    | .ok x, .ok y =>
      let inked := (List.range x.width).filter fun u =>
        (List.range x.height).any fun v => x.getpixel u v != y.getpixel u v
      !inked.isEmpty && inked.all fun u => u < x.width / 2
    | _, _ => false),
  ("write: the border of a fill is drawn before the fill, and a fill with its line is one drawing",
    let ink : Rgba := ⟨0, 0, 0, 255⟩
    let fill : Canvas.Shape := .path (squareOf 25) (some (.solid ink)) none 1 .nonZero
    let border : Canvas.Shape := .path (squareOf 25) none (some { ink, width := 1 }) 1 .nonZero
    let drawn := fun (is : Array Canvas.Shape) (p : Rat) =>
      Morph.written (is.map fun shape => { shape }) p
    let half := fun
      | #[.path o none (some _) _ _] => o.bounds == some ⟨-25, -25, 25, 25⟩ ||
          (Morph.contours o).all fun c => !c.closed
      | (_ : Array Canvas.Shape) => false
    half (drawn #[fill] (1 / 4)) && half (drawn #[fill, border] (1 / 4)) &&
      (drawn #[fill, border] (3 / 4)).size == 1),
  ("write: a writing undone is the writing backward",
    let s := sample "write a scope"
    match still s (3 / 4), still s (5 / 4) with
    | .ok x, .ok y => alike x y 1
    | _, _ => false),
  ("lettering: the scenes draw with an engine that has no pieces, and end at the given pictures",
    ["equation", "write", "a letter to a circle", "a painted part travels", "parts"].all fun n =>
      let s := sample n
      [0, s.dur / 3, s.dur / 2, s.dur].all fun t => (still s t .lettering).toBool),
  ("change: a scope that leaves without one that enters, and one that enters without one that \
      leaves, are errors",
    !(errorsOf [.scope { change := some (.leave "x") } [box (0, 0) (1, 1)]]).isEmpty &&
      !(errorsOf [.scope { change := some (.enter "x" (1 / 2)) } [box (0, 0) (1, 1)]]).isEmpty),
  ("change: a picture with a change is not free of hidden features, and is not exact",
    let pic : Picture Rat := { elems := [.scope { change := some (.leave "x") } [box (0, 0) (1, 1)],
      .scope { change := some (.enter "x" (1 / 2)) } [box (2, 2) (3, 3)]] }
    pic.hidden.any (·.2 == .change) && pic.inexact.length ≥ 2)]

end PILeanTest.Morphs
