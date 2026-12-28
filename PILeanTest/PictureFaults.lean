/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom
import PILean.Euclid
import PILean.Graph.Check
import PILean.Graph.Fixed
import PILean.Hyperbolic
import PILean.Picture
import PILean.Scene.Semantics
import PILean.Topology
import PILeanTest.PictureRender

/-!
# Checks that a plane picture is what was asked for, or says that it is not

A picture that cannot be what its author wrote has a problem, or its drawing has an error, in
words that name the element; every other picture is drawn as written. The checks of this module are
the cases in which that is easily lost:

* `modifierChecks`: each modifier on each kind of element changes the drawing, or is reported.
* `claimChecks`: what a mark of geometry states holds after the transformations of its scopes.
* `transformChecks`: a transformation reaches every part of an element.
* `inkChecks`: an element that leaves nothing on the page is reported.
* `drawnChecks`: arrows, labels, regions and clip paths.
* `kindChecks`: convex hulls, geodesics, link diagrams, coverings and layouts of graphs.
-/

namespace PILeanTest.PictureFaults

open PILean PILean.Picture PILeanTest.PictureRender

/-- The picture of the elements over the rationals, with 40 points to a unit. -/
def pic (es : List (Elem Rat)) : Picture Rat := { unit := some 40, elems := es }

/-- The drawing of the elements over the rationals. -/
def drawn (es : List (Elem Rat)) : Drawing := (pic es).drawWith stub { background := false }

/-- The problems of the elements, in words. -/
def told (es : List (Elem Rat)) : List String := (pic es).problemTexts

/-- The drawing of the elements has an error, which has the words `what`. -/
def fails (es : List (Elem Rat)) (what : String) : Bool :=
  (drawn es).errors.any (has · what)

/-- The drawing of the elements has no error. -/
def fine (es : List (Elem Rat)) : Bool := (drawn es).errors.isEmpty

/-- The points at the ends of the commands of the element `id` in the drawing of the elements, in
units. -/
def corners (es : List (Elem Rat)) (id : String) : List Point :=
  match (drawn es).items.find? (·.id == id) with
  | some it => (ends it.outline).map fun p => ⟨p.x / 40, p.y / 40⟩
  | none => []

/-- The corners of the element `id` are the points `ps`. -/
def through (es : List (Elem Rat)) (id : String) (ps : List (Float × Float)) : Bool :=
  let cs := corners es id
  cs.length == ps.length && (cs.zip ps).all fun (c, p) => near c ⟨p.1, p.2⟩ 1e-6

/-- The color of the drawing of the elements at a point of the world. -/
def colorAt (es : List (Elem Rat)) (x y : Float) : List Nat :=
  let d := drawn es
  let im := d.image 1
  let q := d.toCanvas.apply ⟨40 * x, 40 * y⟩
  let i := 4 * (q.y.floor.toUInt64.toNat * im.width + q.x.floor.toUInt64.toNat)
  (List.range 4).map fun k => (im.data[i + k]?.getD 0).toNat

/-- The area of the ink of the drawing of the elements, in square units: the sum of the cover of
its pixels, of which 160 / 3 are a unit. -/
def inkArea (es : List (Elem Rat)) : Float := Id.run do
  let im := (drawn es).image 1
  let mut sum : Nat := 0
  for i in [0:im.width * im.height] do sum := sum + (im.data[4 * i + 3]?.getD 0).toNat
  return sum.toFloat / 255 / (160 / 3) ^ 2

/-! ### Modifiers -/

/-- One element of each kind, with the name `e`. None is at the origin, which a scale and a rotation
leave where it is. -/
def kinds : List (String × Elem Rat) :=
  let kind := fun (name : String) (e : Elem Rat) => (name, e.named "e")
  [kind "segment" (segment at(1, 0) at(3, 1)),
    kind "line with a corner" (polyline [at(1, 0), at(2, 0), at(3, 1)]),
    kind "polygon" (polygon [at(1, 0), at(3, 0), at(2, 2)]),
    kind "rectangle" (rect at(1, 0) at(3, 2)),
    kind "circle" (circle at(2, 1) at(3, 1)),
    kind "filled rectangle" (rect at(1, 0) at(3, 2) |>.tint),
    kind "labelled segment" (segment at(1, 0) at(3, 1) |>.label "f"),
    kind "text" (node "" "text" |>.pos at(1, 1)),
    kind "text in a box" (node "" "text" |>.pos at(1, 1) |>.shape .rect),
    kind "state" (state "" "text" |>.pos at(1, 1)),
    kind "dot" (dot at(1, 1)),
    kind "angle" (angleMark at(3, 1) at(1, 1) at(1, 3)),
    kind "right angle" (rightAngle at(3, 1) at(1, 1) at(1, 3)),
    kind "moved segment" (segment at(0, 0) at(3, 1) |>.shift (1, 0)),
    kind "moved text" (node "" "text" |>.pos at(0, 1) |>.shift (1, 0))]

/-- The modifiers of an element, each with a value that is not the one that the element has. -/
def modifiers : List (String × (Elem Rat → Elem Rat)) :=
  [("stroke", (·.stroke (.accent 3))), ("faint", (·.faint)), ("tint", (·.tint (.accent 2))),
    ("hatch", (·.hatch)), ("pattern", (·.pattern .bricks)), ("shade", (·.shade (.ball .ink))),
    ("dashed", (·.dashed)), ("dotted", (·.dotted)), ("thick", (·.thick)), ("thin", (·.thin)),
    ("width", (·.width 3)), ("noStroke", (·.noStroke)), ("double", (·.double)), ("halo", (·.halo)),
    ("cap", (·.cap .square)), ("join", (·.join .bevel)), ("rounded", (·.rounded 4)),
    ("opacity", (·.opacity (1 / 3))), ("strokeOpacity", (·.strokeOpacity (1 / 3))),
    ("fillOpacity", (·.fillOpacity (1 / 3))), ("shadow", (·.shadow)),
    ("tips", (·.tips { head := [{}] })), ("shorten", (·.shorten 5 5)),
    ("trim", (·.trim 0 (1 / 2))), ("decorate", (·.decorate { kind := .zigzag })),
    ("mirror", (·.mirror)), ("shape", (·.shape (.rounded 3))), ("innerSep", (·.innerSep 9)),
    ("minSize", (·.minSize 90 90)), ("textSize", (·.textSize 20)),
    ("textInk", (·.textInk (.accent 1))),
    ("accepting", (·.accepting)), ("restyle", (·.restyle "nothing" { width := some 9 })),
    ("use", (·.use "nothing")), ("bend", (·.bend)), ("label", (·.label "g")),
    ("shift", (·.shift (1, 1))), ("scale", (·.scale 2)), ("rotate", (·.rotate (1 / 4))),
    ("scaleXY", (·.scaleXY 2 1)), ("placedAt", (·.placedAt at(2, 1))),
    ("clip", (·.clip (.rect at(0, 0) at(1, 1)))), ("groupOpacity", (·.groupOpacity (1 / 2))),
    ("accent", (·.accent 4)), ("paint", (·.paint (.flat (.accent 2)))),
    ("dash", (·.dash (.dashDot .loose))), ("evenOdd", (·.evenOdd)), ("outerSep", (·.outerSep 9)),
    ("textWidth", (·.textWidth 9)), ("reflect", (·.reflect (0, 0) (0, 1))),
    ("matrix", (·.matrix 1 1 0 1)), ("clipOut", (·.clipOut (.rect at(0, 0) at(2, 1)))),
    ("pin", (·.pin "g")), ("part", (·.part "x" { width := some 3 }))]

/-- The pairs of a modifier and a kind of element that change nothing in the drawing and are not
reported. -/
def silent : List String :=
  -- a box that nothing changes, and an arrow to a node, whose tip shows the box of the node
  let with_ := fun (kind : String) (e : Elem Rat) =>
    [rect at(-9, -9) at(9, 9), e, node "r" "r" |>.pos at(-3, -3)] ++
      if ["text", "state", "dot"].any (has kind) then [arrow "r" "e"] else []
  kinds.flatMap fun (kind, e) =>
    let plain := (drawn (with_ kind e)).svg
    modifiers.filterMap fun (name, f) =>
      let d := drawn (with_ kind (f e))
      if d.errors.isEmpty && d.svg == plain then some s!"{name} of {kind}" else none

/-- The checks of the modifiers. -/
def modifierChecks : Array (String × Bool) :=
  let square : Elem Rat := rect at(0, 0) at(2, 2)
  let ring : Elem Rat := circle at(0, 0) at(1, 0)
  #[(s!"modifiers: each one changes the drawing or is reported {silent}", silent.isEmpty),
    ("modifiers: an element of each kind has no problem of its own",
      kinds.all fun (_, e) => fine [e]),
    ("modifiers: a tip and a shorter line need a line with an open end",
      [square, ring].all (fun e => fails [e.tips { head := [{}] }] "does not apply" &&
          fails [e.shorten 20 20] "does not apply") &&
        fine [segment at(0, 0) at(2, 0) |>.tips { head := [{}] } |>.shorten 3 3]),
    ("modifiers: a closed path of which `trim` draws a part has ends, with caps, tips and a \
      shorter line, and a whole one has none",
      let half : Elem Rat := ring.trim 0 (1 / 2) |>.width 6
      let bent : Elem Rat := square.trim 0 (3 / 4)
      let tipped : Tips := { head := [{}], tail := [{}] }
      let svg := fun (e : Elem Rat) => (drawn [rect at(-3, -3) at(3, 3), e]).svg
      -- the ink of the half circle at a place below its start and its end
      let below := fun (e : Elem Rat) (x : Float) => (colorAt [e] x (-0.05)).getD 3 0 > 100
      [half, bent].all (fun e => fine [e] &&
          [e.cap .round, e.tips tipped, e.shorten 5 5].all fun f => fine [f] && svg f != svg e) &&
        below (half.cap .round) 1 && below (half.cap .round) (-1) && !below half 1 &&
        [square, ring, ring.trim 0 1].all fun e => fails [e.cap .round] "the ends of a line" &&
          fails [e.tips tipped] "an arrow tip" && fails [e.shorten 5 5] "a shorter line"),
    ("modifiers: a change of a style that nothing uses is reported, and one that is used is not",
      fails [square.restyle "nothing" { width := some 2 }] "nothing" &&
        fails [scope [square] |>.restyle "wall" { width := some 2 }] "wall" &&
        fine [scope [square.use "wall"] |>.restyle "wall" { width := some 2 }] &&
        fine [scope [square] |>.restyle "every path" { width := some 2 }]),
    ("modifiers: a change of a style in a scope without elements is no fault",
      let nothing : List (Elem Rat) := []
      fine [square, scope nothing |>.restyle "wall" { width := some 2 }] &&
        fine [square, scope [scope nothing, scope [scope nothing]] |>.restyle "wall" {}] &&
        fails [scope [scope nothing, square] |>.restyle "wall" { width := some 2 }] "wall"),
    ("modifiers: mirror needs a label or a decoration",
      fails [segment at(0, 0) at(1, 0) |>.mirror] "mirror" &&
        fine [segment at(0, 0) at(1, 0) |>.label "f" |>.mirror])]

/-! ### Claims -/

/-- The checks of what a mark of geometry states. -/
def claimChecks : Array (String × Bool) :=
  let o : Rat × Rat := (0, 0)
  let angles := equalAngles [((4, 0), o, (3, 3)), ((0, 4), o, (3, 3))]
  let dotted := rightAngleDot (3, 0) o (0, 3)
  let ticks := equalLengths [(o, (2, 0)), (o, (0, 2))]
  let turn : Elem Rat → Elem Rat := (·.scaleXY 2 2 |>.reflect (0, 0) (1, 1) |>.shift (3, 1))
  let shear : Elem Rat → Elem Rat := (·.matrix 1 1 0 1)
  #[("claims: equal angles after a similarity, and not after a map that changes them",
      fine [angles] && fine [turn (scope [angles])] &&
        fails [scope [angles] |>.scaleXY 2 1] "equal angles" &&
        fails [scope [scope [angles]] |>.scaleXY 2 1] "equal angles" &&
        fails [angles.scaleXY 2 1] "equal angles"),
    ("claims: a dotted right angle is tested as a square one is",
      fine [turn dotted] && fails [shear dotted] "right angle" &&
        fails [shear (rightAngle at(3, 0) at(0, 0) at(0, 3))] "right angle"),
    ("claims: equal arcs and angles with strokes after a map that changes them",
      let arcs := equalArcs [(o, (2, 0), (0, 2)), ((5, 0), (7, 0), (5, 2))]
      let ticked := tickedAngles [((4, 0), o, (4, 3)), ((0, 4), o, (-3, 4))]
      fine [turn arcs] && fails [scope [arcs] |>.scaleXY 2 1] "marks equal arcs" &&
        fine [turn ticked] && fails [scope [ticked] |>.scaleXY 2 1] "marks equal angles"),
    ("claims: equal lengths after a map that changes them, and after one that does not",
      fine [turn ticks] && fails [ticks.scaleXY 2 1] "equal lengths" &&
        fine [ticks.matrix 1 1 1 (-1)]),
    ("claims: two maps that together are a similarity keep what a mark states",
      fine [scope [dotted.scaleXY 2 1] |>.scaleXY 1 2]),
    ("claims: a map that changes them, before or after a turn that the field does not hold",
      let square : Elem Rat := rightAngle at(3, 0) at(0, 0) at(0, 3)
      let ways : List (Elem Rat → Elem Rat) :=
        [(·.matrix 1 1 0 1 |>.rotate (1 / 12)), (·.rotate (1 / 7) |>.scaleXY 2 1),
          (·.scaleXY 2 1 |>.rotate (1 / 8) |>.scaleXY 2 1 |>.shift (100, 3)),
          (fun e => scope [e.matrix 1 1 0 1] |>.rotate (1 / 8) (1, 1))]
      let marks : List (Elem Rat × String) :=
        [(square, "right angle"), (scope [square], "right angle"), (dotted, "right angle"),
          (scope [ticks], "equal lengths"), (scope [angles], "equal angles"),
          (equalArcs [(o, (2, 0), (0, 2)), ((5, 0), (7, 0), (5, 2))], "equal arcs"),
          (scope [node "V" "v" |>.pos at(0, 0), coord "A" at(3, 0), coord "B" at(0, 3),
            rightAngle "A" "V" "B"], "right angle"),
          (scope [rightAngle at(3, 0) at(0, 0) (Coord.polar at(0, 0) 2 (1 / 5))], "right angle")]
      ways.all fun f => marks.all fun (e, what) => fails [f e] what),
    ("claims: a similarity and a turn that the field does not hold keep what a mark states",
      let square : Elem Rat := rightAngle at(3, 0) at(0, 0) at(0, 3)
      let ways : List (Elem Rat → Elem Rat) :=
        [(·.rotate (1 / 12)), (·.scaleXY 3 3 |>.rotate (1 / 7) (2, 1) |>.reflect (0, 0) (1, 2))]
      let holds := fun (e : Elem Rat) =>
        (pic [e]).problems.isEmpty && (pic [e]).inexact.all fun (_, why) => !why.contains .unchecked
      (ways.all fun f => [square, dotted, ticks].all fun e => holds (f (scope [e]))) &&
        -- two turns that are a quarter turn together, and a scaling along the axes
        [square, dotted].all fun e =>
          holds (scope [e] |>.rotate (1 / 8) |>.rotate (1 / 8) |>.scaleXY 2 1 |>.rotate (1 / 9))),
    ("claims: a mark that no arithmetic near the turn decides is not checked, and says so",
      -- the point of the circle over a diameter: the angle is right, in a field without the turn
      let thales : Elem Rat := rightAngle at(-1, 0) (Coord.polar at(0, 0) 1 (1 / 8)) at(1, 0)
      (pic [thales]).problems.isEmpty && (pic [thales]).inexact.any (·.2.contains .unchecked) &&
        fails [rightAngle at(-1, 0) (Coord.polar at(0, 0) (11 / 10) (1 / 8)) at(1, 0)]
          "right angle"),
    ("claims: a square angle mark and a mark of an angle need two sides",
      fails [rightAngle at(0, 0) at(0, 0) at(3, 1)] "two sides" &&
        fails [angleMark at(0, 0) at(0, 0) at(3, 1)] "two sides" &&
        fails [angleMark at(3, 1) at(0, 0) at(0, 0)] "two sides"),
    ("claims: a construction on data without a result is not drawn",
      let a : Rat × Rat := (1, 1)
      !fine [(Geo.altitude a (3, 0) (3, 0)).draw] &&
        fine [(Geo.altitude a (3, 0) (4, 0)).draw])]

/-! ### Transformations -/

/-- A square image: red and green above, blue and black below. -/
def fourColors : Pixels :=
  { width := 2, height := 2,
    rgba := ⟨#[255, 0, 0, 255, 0, 255, 0, 255, 0, 0, 255, 255, 0, 0, 0, 255]⟩ }

/-- The checks of transformations. -/
def transformChecks : Array (String × Bool) :=
  let step : Elem Rat := draw ((Path.start at(0, 0)).hvTo at(3, 1)) |>.named "s"
  let rise : Elem Rat := draw ((Path.start at(0, 0)).vhTo at(3, 1)) |>.named "s"
  let seg : Elem Rat := segment at(0, 0) at(1, 0) |>.named "s"
  let image : Elem Rat := raster at(0, 0) at(2, 2) fourColors
  let red := [255, 0, 0, 255]
  let green := [0, 255, 0, 255]
  let blue := [0, 0, 255, 255]
  let holed := fun (f : Elem Rat → Elem Rat) =>
    [f (fill (Path.segs [.circle at(0, 0) at(3, 0) true, .circle at(0, 0) at(2, 0) false])
      (.rgba ⟨0, 0, 0, 255⟩))]
  let clipped := fun (c : Coord Rat) =>
    [coord "c" at(0, 0), scope [fill (.rect at(-1, -1) at(1, 1))] |>.clip (.disk c 1)
      |>.shift (3, 0)]
  #[("transformations: the corner of a horizontal and a vertical line turns with them",
      through [step.rotate (1 / 4)] "s" [(0, 0), (0, 3), (-1, 3)] &&
        through [rise.rotate (1 / 4)] "s" [(0, 0), (-1, 0), (-1, 3)] &&
        through [step.matrix 1 1 0 1] "s" [(0, 0), (3, 3), (3, 4)] &&
        through [step.scaleXY 2 1] "s" [(0, 0), (6, 0), (6, 1)]),
    ("transformations: such a corner turns with a turn that the field does not hold",
      let h := 1 / (2 : Float).sqrt
      through [step.rotate (1 / 8)] "s" [(0, 0), (3 * h, 3 * h), (2 * h, 4 * h)]),
    ("transformations: a corner that depends on a node cannot turn, and says so",
      !fine [node "A" "A" |>.pos at(3, 1),
        draw ((Path.start at(0, 0)).hvTo "A") |>.rotate (1 / 4)] &&
        fine [node "A" "A" |>.pos at(3, 1),
          draw ((Path.start at(0, 0)).hvTo "A") |>.scaleXY 2 1]),
    ("transformations: the place of a scope follows the steps after it",
      through [seg.placedAt at(2, 1) |>.scale 2] "s" [(4, 2), (6, 2)] &&
        through [seg.placedAt at(2, 0) |>.rotate (1 / 4)] "s" [(0, 2), (0, 3)] &&
        through [seg.placedAt at(2, 1) |>.reflect (0, 0) (0, 1)] "s" [(-2, 1), (-3, 1)] &&
        through [seg.placedAt at(2, 1) |>.shift (1, 0)] "s" [(3, 1), (4, 1)] &&
        through [seg.scale 2 |>.placedAt at(2, 1)] "s" [(2, 1), (4, 1)] &&
        through [scope [seg] |>.placedAt at(2, 1) |>.scale 2] "s" [(4, 2), (6, 2)]),
    ("transformations: the resolved place is the drawn place",
      let es := [scope [coord "c" at(1, 0), seg] |>.placedAt at(2, 1) |>.scale 2 |>.rotate (1 / 4)
        |>.named "g"]
      (pic es).plan.center? "g.c" == some (.exact ⟨(-2, 6), 0⟩) &&
        through es "g.s" [(-2, 4), (-2, 6)]),
    ("transformations: a place given by a name moves with a translation and with nothing else",
      let base := node "A" "A" |>.pos at(2, 1)
      through [base, seg.placedAt "A" |>.shift (1, 0)] "s" [(3, 1), (4, 1)] &&
        fails [base, seg.placedAt "A" |>.scale 2] "does not apply"),
    ("transformations: a clockwise circle stays clockwise under an uneven scale",
      [id, (·.scale 2), (·.scaleXY 2 1), (·.scaleXY 2 (-1))].all fun f =>
        colorAt (holed f) 0.1 0.1 == [0, 0, 0, 0] && fine (holed f)),
    ("transformations: an image turns and is mirrored with its scope",
      colorAt [image] 0.5 1.5 == red && colorAt [image] 1.5 1.5 == green &&
        colorAt [image.rotate (1 / 4)] (-1.5) 0.5 == red &&
        colorAt [image.rotate (1 / 4)] (-1.5) 1.5 == green &&
        colorAt [image.scaleXY (-1) 1] (-0.5) 1.5 == red &&
        colorAt [image.scaleXY (-1) 1] (-1.5) 1.5 == green &&
        colorAt [image.rotate (1 / 8)] (-0.7) 1.4 == red &&
        colorAt [image.rotate (1 / 8)] 0 0.7 == blue),
    ("transformations: a clip path at a name does not move with its scope, and says so",
      !fine (clipped "c") && fine (clipped at(0, 0))),
    ("transformations: a reflection needs a line through two points",
      fails [seg.reflect (1, 1) (1, 1)] "two points" && fine [seg.reflect (1, 1) (1, 2)])]

/-! ### Ink -/

/-- The checks of elements that leave nothing on the page. -/
def inkChecks : Array (String × Bool) :=
  let short : Elem Rat := segment at(0, 0) at(1 / 4, 0)
  let line : Elem Rat := segment at(0, 0) at(4, 0)
  let ring : Elem Rat := circle at(0, 0) at(1, 0)
  #[("ink: a path whose points are one point is reported",
      [arrow at(0, 0) at(0, 0), segment at(1, 1) at(1, 1), circle at(1, 1) at(1, 1),
        polygon [at(1, 1)], draw (.segs [])].all fun e => !(told [e]).isEmpty),
    ("ink: an arrow from a node to itself is reported, and the words name the loop",
      fails [node "A" "A", arrow "A" "A"] "loop" && fine [node "A" "A", loop "A"]),
    ("ink: a line that is shortened to nothing is reported",
      fails [short.shorten 10 10] "shorten" && fine [short.shorten 2 2]),
    ("ink: a part from a greater fraction to a smaller one is reported",
      fails [line.trim (3 / 4) (1 / 4)] "trim" && fails [ring.trim (3 / 4) (1 / 4)] "trim" &&
        fine [line.trim (1 / 4) (3 / 4)] && fine [line.trim 0 0]),
    ("ink: a line of no length with round or square ends is a dot, and not a fault",
      [LineCap.round, .square].all (fun c => fine [segment at(1, 1) at(1, 1) |>.cap c]) &&
        fails [segment at(1, 1) at(1, 1) |>.cap .butt] "one point"),
    ("ink: in a picture of a scene, what moves can have no length",
      let still : List (Elem Rat) := [arrow at(1, 1) at(1, 1), short.shorten 10 10,
        angleMark at(1, 1) at(1, 1) at(1, 3)]
      still.all fun e => !fine [e] &&
        ((({ stage := [e], play := [] } : Scene Rat).at 0).drawWith stub).errors.isEmpty),
    ("ink: the first picture of a thing that grows is not a fault",
      fine [scope [segment at(0, 0) at(1, 0)] |>.scale 0, line])]

/-! ### Arrows, labels, regions -/

/-- The checks of the parts of a drawing that depend on places on the page. -/
def drawnChecks : Array (String × Bool) :=
  let states := fun (x : Rat) =>
    [state "A" "A", state "B" "B" |>.pos at(x, 0), (arrow "A" "B").named "e"]
  let big : Path (Coord Rat) := .polygon [at(-3, -3), at(3, -3), at(3, 3), at(-3, 3)]
  let black : Ink := .rgba ⟨0, 0, 0, 255⟩
  let frame : Elem Rat := rect at(-5, -5) at(5, 5)
  let inkAt := fun (e : Elem Rat) (x y : Float) => (colorAt [e, frame] x y).getD 3 0 > 0
  let notched : List (Coord Rat) := [at(0, 0), at(4, 0), at(4, 4), at(0, 4), at(2, 2)]
  let square : Path (Coord Rat) := .polygon [at(0, 0), at(4, 0), at(4, 4), at(0, 4)]
  let sloped := fun (a b : Coord Rat) (side : Side) =>
    [segment a b |>.stroke (.rgba ⟨0, 0, 0, 0⟩) |>.label "MMM" side (sloped := true)]
  let height := fun (es : List (Elem Rat)) =>
    (((drawn es).markInk.toList.filterMap (·.2.2)).map fun b => b.y0 + b.y1)
  let parts : Path (Coord Rat) :=
    .segs [.move at(0, 0), .line at(2, 0), .move at(0, 2), .line at(6, 2)]
  #[("arrows: nodes that overlap leave no room for an edge between them",
      let bent := fun (x : Rat) => (states x).map fun e =>
        match e with
        | .leaf (.path ..) => e.bend
        | _ => e
      fails (states (1 / 5)) "overlap" && fine (states 3) && fails (bent (1 / 5)) "overlap" &&
        fine (bent 3) &&
        match corners (states 3) "e" with
        | [a, b] => a.x < b.x
        | _ => false),
    ("arrows: an edge from a large node to a small one inside it is reported",
      fails [node "A" "A" |>.shape .rect |>.minSize 200 200, dot at(1, 0) |>.named "B",
        arrow "A" "B"] "node"),
    ("regions: the intersection with a star is the star, in both orders and from each corner",
      let ps : List (Coord Rat) := [at(0, 4), at(-2, -3), at(4, 1), at(-4, 1), at(2, -3)]
      (List.range 5).all fun i =>
        let turned : Path (Coord Rat) := .polygon (ps.drop i ++ ps.take i)
        [fill (big ∩ turned) black, fill (turned ∩ big) black].all fun e =>
          -- a point of the tip at the left, and one of the corner between two tips
          inkAt e (-2.5) 0.85 && !inkAt e (-2) (-1)),
    ("regions: the intersection with a square with a notch, from each corner and in both orders",
      (List.range 5).all fun i =>
        let turned : Path (Coord Rat) := .polygon (notched.drop i ++ notched.take i)
        [fill (square ∩ turned) black, fill (turned ∩ square) black].all fun e =>
          !inkAt e 0.5 2 && inkAt e 3 2 && inkAt e 2 0.5),
    ("regions: a convex polygon in both orders of its corners is clipped exactly",
      isConvex [((0, 0) : QPoint), (4, 0), (4, 4), (0, 4)] &&
        isConvex [((0, 4) : QPoint), (4, 4), (4, 0), (0, 0)] &&
        !isConvex [((0, 4) : QPoint), (-2, -3), (4, 1), (-4, 1), (2, -3)]),
    ("labels: above and below are sides of the page, whichever way the line goes",
      [(sloped at(4, 0) at(1, 0), 1), (sloped at(1, 0) at(4, 0), 1)].all (fun (f, s) =>
          (height (f .above)).any (· * s > 1) && !(height (f .above)).any (· * s < -1) &&
            (height (f .below)).any (· * s < -1) && !(height (f .below)).any (· * s > 1)) &&
        (height (sloped at(4, 0) at(1, 0) .left)).any (· < -1) &&
        (height (sloped at(1, 0) at(4, 0) .left)).any (· > 1)),
    ("labels: a label stands at the fraction of the whole length, as `Coord.along` does",
      let es := [draw parts |>.named "p" |>.label "L" .center (pos := 3 / 4),
        dot (.along "p" (3 / 4))]
      let boxes := (drawn es).markInk.toList.filterMap (·.2.2)
      -- the center of the box of the label and of the dot
      boxes.any (fun b => near ⟨(b.x0 + b.x1) / 80, (b.y0 + b.y1) / 80⟩ ⟨4, 2⟩ 0.2 &&
        b.x1 - b.x0 < 30) && !boxes.any fun b =>
          near ⟨(b.x0 + b.x1) / 80, (b.y0 + b.y1) / 80⟩ ⟨1.5, 0⟩ 0.4 && b.x1 - b.x0 < 30),
    ("rounded corners: a meeting point and a label are on the line that is drawn, and floating",
      -- a corner is a quadratic curve; its middle is at a quarter of the radius from both sides
      let round : Elem Rat := rect at(0, 0) at(4, 2) |>.rounded 10 |>.named "r"
      let across : Elem Rat := segment at(-1, -1) at(3, 3) |>.named "s"
      let bent : Elem Rat := polyline [at(0, 3), at(0, 0), at(3, 0)] |>.rounded 40 |>.named "r"
      let floats := fun (es : List (Elem Rat)) (id : String) =>
        (pic es).inexact.any fun (i, why) => i == id && !why.isEmpty
      let center := fun (es : List (Elem Rat)) (id : String) =>
        ((drawn es).items.find? (·.id == id)).bind (·.center)
      let is := fun (p : Option Point) (x y : Float) =>
        (p.map fun p => near ⟨p.x / 40, p.y / 40⟩ ⟨x, y⟩ 1e-3).getD false
      let dots := [round, across, dot (.meet "r" "s" 0) |>.named "p",
        dot (.meet "s" "r" 0) |>.named "q", dot (.meet "s" "r" 1) |>.named "t"]
      let label := [bent.label "f" .center]
      fine dots && ["p", "q", "t"].all (floats dots) && is (center dots "q") (1 / 16) (1 / 16) &&
        is (center dots "t") 2 2 &&
        (is (center dots "p") (1 / 16) (1 / 16) || is (center dots "p") 2 2) &&
        fine label && floats label "r.#l0" &&
        ((drawn label).markInk.toList.filterMap (·.2.2)).any (fun b =>
          near ⟨(b.x0 + b.x1) / 80, (b.y0 + b.y1) / 80⟩ ⟨1 / 4, 1 / 4⟩ 0.1 && b.x1 - b.x0 < 30)),
    ("fits: a round outline around nodes holds their boxes",
      [NodeShape.circle, .ellipse, .diamond 1].all fun s =>
        let d := drawn [node "A" "AAAA" |>.shape .rect, node "B" "B" |>.shape .rect
          |>.pos at(2, 2), fit "f" ["A", "B"] |>.shape s]
        let half : Float × Float := (40 + 15, 40 + 10)
        d.errors.isEmpty && match d.items.find? (·.id == "f") with
          | some it => match it.outline.bounds with
            | some b => (b.x1 - b.x0) / 2 > 1.2 * half.1 && (b.y1 - b.y0) / 2 > 1.2 * half.2
            | none => false
          | none => false),
    ("regions: the area of a difference, of a union and of what is outside of a clip path is the \
      same at each eighth of a turn",
      let box : Path (Coord Rat) := .rect at(-2, -2) at(2, 2)
      let quarter : Float := 0.7853981633974483
      let is := fun (e : Elem Rat) (a : Float) => (List.range 8).all fun k =>
        let es := [e.rotate ((k : Rat) / 8)]
        fine es && (inkArea es - a).abs < 0.01
      -- the disk of the diameter 1 inside the box, on a side of it and at a corner of it
      is (fill (box \ .disk at(0, 0) (1 / 2)) black) (16 - quarter) &&
        is (fill (box \ .disk at(2, 0) (1 / 2)) black) (16 - quarter / 2) &&
        is (fill (box \ .disk at(2, 2) (1 / 2)) black) (16 - quarter / 4) &&
        is (fill (box ∪ .disk at(2, 0) (1 / 2)) black) (16 + quarter / 2) &&
        is (fill (box ∪ .disk at(2, 2) (1 / 2)) black) (16 + 3 * quarter / 4) &&
        is (fill box black |>.clipOut (.disk at(0, 0) (1 / 2))) (16 - quarter) &&
        is (fill box black |>.clipOut (.disk at(2, 0) (1 / 2))) (16 - quarter / 2)),
    ("clips: the outside of a clip path is as large as what is clipped",
      has ((drawn [fill (.rect at(-1000, 0) at(1000, 100))
        |>.clipOut (.disk at(0, 50) 30)]).svg) "<clipPath" &&
        let d := drawn [fill (.rect at(-1000, 0) at(1000, 100)) |>.clipOut (.disk at(0, 50) 30)]
        d.width > 80000)]

/-! ### Kinds of picture -/

/-- The checks of hulls, geodesics, diagrams, coverings and graphs. -/
def kindChecks : Array (String × Bool) :=
  let one : List CompGeom.Pt := [(1, 1)]
  let up := fun (x y : Rat) => ((x, y) : Rat × Rat)
  let under := Topology.under
  let thru := Topology.thru
  let crossed : Topology.LinkDiagram :=
    ⟨[.loop [under 0 1, thru 1 0, thru 0 (-1)], .loop [under 0 1, thru 1 2, thru 0 3]]⟩
  let cover : Topology.RoseCover := { sheets := 3, perms := [[1, 1, 1], [0, 2, 1]] }
  let good : Topology.RoseCover := { sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] }
  let straight := fun (a b : Rat × Rat) =>
    (⟨a, (a.1 + (b.1 - a.1) / 3, a.2 + (b.2 - a.2) / 3),
      (a.1 + 2 * (b.1 - a.1) / 3, a.2 + 2 * (b.2 - a.2) / 3), b⟩ : Topology.Cubic)
  let middles := fun (l : Graph.Layout) => l.edges.map fun e =>
    match e.label with
    | some x => x.box
    | none => default
  let apart := fun (l : Graph.Layout) =>
    let bs := middles l
    (List.range bs.size).all fun i => (List.range i).all fun j =>
      !Graph.boxesMeet (bs.getD i default) (bs.getD j default)
  let labelled := fun (es : List (String × String × String)) =>
    let g : Graph := Graph.ofLabelled (es.map fun e => (e.1, e.2.1))
    ({ g with edges := g.edges.mapIdx fun i e =>
      { e with label := ((es[i]?).map (·.2.2)).getD "" } } : Graph)
  let three := labelled [("A", "B", "f"), ("A", "B", "g"), ("B", "A", "h")]
  let loops := labelled [("A", "A", "long text"), ("A", "B", "f"), ("A", "C", "g"), ("A", "A", "k"),
    ("B", "C", "m")]
  let level := Graph.ofPairs [(0, 1), (0, 2), (0, 3), (0, 4), (1, 4)]
  let distinct := fun (l : Graph.Layout) =>
    let ps := l.edges.map fun e => (e.path.bounds.map fun b => (b.x0.round, b.x1.round, b.y0.round,
      b.y1.round))
    (List.range ps.size).all fun i => (List.range i).all fun j =>
      !(ps.getD i none == ps.getD j none)
  let fixed := (Graph.ofPairs [(0, 1), (0, 1), (2, 2)]).fixedLayout
    #[⟨0, 0⟩, ⟨300, 0⟩, ⟨150, 8⟩] .aroundNodes
  #[("constructions: the forms with `?` have a value only for data with a result",
      let p := fun (x y : Rat) => ((x, y) : Rat × Rat)
      let line := [Geo.circumcenter? (p 1 0) (p 3 0) (p 5 0),
        Geo.orthocenter? (p 1 0) (p 3 0) (p 5 0),
        Geo.ninePointCenter? (p 1 0) (p 3 0) (p 5 0), Geo.foot? (p 1 2) (p 3 3) (p 3 3),
        Geo.reflectLine? (p 1 2) (p 3 3) (p 3 3)]
      line.all (·.isNone) && Geo.circumcenter? (p 0 0) (p 4 0) (p 0 2) == some (2, 1) &&
        Geo.orthocenter? (p 0 0) (p 4 0) (p 0 2) == some (0, 0) &&
        Geo.ninePointCenter? (p 0 0) (p 4 0) (p 0 2) == some (1, 1 / 2) &&
        Geo.foot? (p 1 2) (p 0 0) (p 4 0) == some (1, 0) &&
        Geo.reflectLine? (p 1 2) (p 0 0) (p 4 0) == some (1, -2)),
    ("hull: one point is a dot, and no point is a problem",
      fine [CompGeom.drawHull one] && (drawn [CompGeom.drawHull one]).markInk.any (·.2.1) &&
        !(told [CompGeom.drawHull []]).isEmpty),
    ("Voronoi: a diagram without a point is a problem",
      !(told [CompGeom.drawVoronoi (0, 0) (1, 1) []]).isEmpty),
    ("geodesics: two points of the plane are needed",
      [Hyperbolic.UHP.line (up 0 (-1)) (up 0 1), Hyperbolic.UHP.line (up 0 1) (up 0 1),
        Hyperbolic.UHP.segment (up 0 1) (up 0 1), Hyperbolic.UHP.polygon [],
        Hyperbolic.Disk.line (up 2 0) (up 0 0), Hyperbolic.Disk.segment (up 0 0) (up 0 0),
        Hyperbolic.Disk.polygon []].all (fun e => !(told [e]).isEmpty) &&
      [Hyperbolic.UHP.line (up 0 1) (up 0 2), Hyperbolic.UHP.segment (up 0 0) (up 0 1),
        Hyperbolic.Disk.line (up (1 / 2) 0) (up 0 0)].all fun e => fine [e]),
    ("links: data that is not a diagram is a problem in words",
      !crossed.problems.isEmpty && fails [crossed.draw] "does not cross" &&
        fails [crossed.drawColored fun _ => .ink] "does not cross" &&
        fine [Topology.LinkDiagram.draw (Topology.circleCover 3)]),
    ("links: curves that cross in the middle of both can meet, and curves with a common end cannot",
      (List.range 7).all fun n =>
        Topology.LinkDiagram.canMeet n (straight (-1, 0) (1, 0)) (straight (0, -1) (0, 1)) &&
          !Topology.LinkDiagram.canMeet n (straight (-1, 0) (0, 0)) (straight (0, 0) (0, 1))),
    ("coverings: lists that are not permutations are a problem in words",
      fails [cover.draw] "permutation" && fails [cover.drawCover] "permutation" &&
        fine [good.draw]),
    ("graphs: the edges between two nodes of a tree are beside each other, with their labels",
      [three.treeLayout 0 {} {}, three.circularLayout {} {},
        three.fixedLayout #[⟨0, 0⟩, ⟨0, 200⟩]].all fun l => distinct l && apart l),
    ("graphs: the loops of a node keep their labels, and nothing covers these",
      [loops.treeLayout 0 {} {}, loops.treeLayout 0 { direction := .leftToRight } {},
        loops.fixedLayout #[⟨0, 0⟩, ⟨0, 200⟩, ⟨200, 200⟩]].all fun l =>
        distinct l && apart l && l.edges.all (·.label.isSome)),
    ("graphs: in the circular layout the loops and their labels are clear of the edges",
      (List.range 7).all fun n => (List.range (n + 1)).all fun v =>
        let names := fun (i : Nat) => s!"N{i}"
        let ring := (List.range (n + 1)).map fun i => (names i, names ((i + 1) % (n + 1)), "")
        let g := labelled ((names v, names v, "loop") :: (names v, names v, "k") ::
          (if n < 2 then [] else ring))
        let l := g.circularLayout {} {}
        let own := l.edges.filter fun e => e.src == e.dst
        let others := l.edges.filter fun e => e.src != e.dst
        own.size == 2 && distinct l && apart l && own.all fun e =>
          let boxes := e.path.bounds.toArray ++ (e.label.map (·.box)).toArray
          l.nodes.all (fun nb => (e.label.map (!Graph.boxesMeet nb.box ·.box)).getD false) &&
            others.all (Graph.edgeIsClear · boxes #[] 0)),
    ("graphs: an edge outside the tree goes round the nodes of its level",
      Graph.clearanceProblems level (level.treeLayout 0 {} {}) == #[]),
    ("graphs: each of the edges between two nodes is clear of the nodes in their way",
      Graph.clearanceProblems (Graph.ofPairs [(0, 1), (0, 1), (2, 2)]) fixed == #[]),
    ("graphs: in the circular layout no other edge covers the label of a parallel edge",
      let ring := fun (n : Nat) => (List.range n).map fun i => (s!"{i}", s!"{(i + 1) % n}", "")
      [[("0", "1", "p"), ("0", "1", "q"), ("0", "2", ""), ("0", "3", ""), ("3", "4", "")],
        [("0", "1", "one"), ("1", "0", "two"), ("0", "1", "three"), ("0", "2", ""), ("1", "3", "")],
        ("0", "1", "p") :: ("1", "0", "q") :: ("0", "2", "") :: ring 9].all fun es =>
        let g := labelled es
        let l := g.circularLayout {} {}
        distinct l && apart l && l.edges.all fun e => match e.label with
          | none => true
          | some t => l.edges.all fun f =>
            f.index == e.index || Graph.edgeIsClear f #[t.box] #[] 0)]

/-- The layouts of a graph with many edges outside its tree and with many loops take a short time,
the best of three runs. -/
def layoutTime : IO (String × Bool) := do
  let n := 400
  let pairs := (List.range n).tail.map fun i => (i / 2, i)
  let more := (List.range n).map fun i => (i * 7 % n, (i * i + 31) % n)
  let g := Graph.ofPairs (pairs ++ more)
  let loops := Graph.ofPairs ((List.range n).map fun i => (i, i))
  let at_ : Array Point := (Array.range n).map fun i =>
    ⟨90 * (i % 20).toFloat, 70 * (i / 20).toFloat⟩
  let mut best := 1000000
  for k in [0:3] do
    let o : Graph.LayeredOptions := { nodeGap := 20 + k.toFloat }
    let t ← IO.monoMsNow
    let size := (g.treeLayout 0 o {}).edges.size +
      (g.fixedLayout at_ .aroundNodes (6 + k.toFloat)).edges.size +
      (loops.circularLayout o {}).edges.size
    if size < n then throw (.userError "a layout has lost its edges")
    best := min best ((← IO.monoMsNow) - t)
  return (s!"graphs: 400 nodes with 400 edges outside the tree take less than four seconds \
    ({best} ms)", best < 4000)

/-- The checks of the module that need a clock. -/
def ioChecks : IO (Array (String × Bool)) := return #[← layoutTime]

/-- The checks of the module. -/
def checks : Array (String × Bool) :=
  modifierChecks ++ claimChecks ++ transformChecks ++ inkChecks ++ drawnChecks ++ kindChecks

end PILeanTest.PictureFaults
