/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Panel.Drawn
import PILean.Trust.Attr
import PILeanTest.Examples

/-!
# Finished drawings as panels

* **Numbers.** `Canvas.exactValue` at normal, subnormal, extreme and non-finite numbers, by the
  kernel, and against an independent reading of the bits. Every number of every path of the figures
  of the gallery is the exact value of the number of the drawing.
* **Drawings compared as images.** The drawing of each figure as an element is compared with the
  drawing by its own renderer, at the same scale. `everything` has each feature of the canvas:
  gradients, fill rules, nested transformations, clips, opacities, dashes, and texts with each
  anchor at each kind of angle.
* **Names.** Groups with an id are scopes; equal ids, ids with a dot and the names of a box.
* **Planted defects.** A moved point, a changed color and a text that is left out are seen by the
  comparison; a drawing with a number that is not finite, and one that is nested too deep, are
  problems; a figure with a drawn panel is refused by the attribute in this package. Where
  another package registers it, `figure_links` refuses it, and a weak link makes it `partial`.

## Main definitions

* `checks`, `writeFiles` (`pilean-test --panel-drawn-out DIR`).
-/

namespace PILeanTest.PanelDrawn

open Lean Meta PILean PILean.Canvas PILean.Picture PILean.Trust

/-! ### Numbers -/

/-- The values of floating-point numbers, by the kernel. -/
theorem exactValue_values :
    exactValue 0.5 = 1 / 2 ∧ exactValue (-3) = -3 ∧ exactValue 0 = 0 ∧
    exactValue 0.1 = 3602879701896397 / 36028797018963968 ∧
    exactValue (.ofBits 1) = 1 / 2 ^ 1074 ∧
    exactValue (.ofBits 0x7fefffffffffffff) = (2 ^ 53 - 1) * 2 ^ 971 ∧
    exactValue .nan = 0 ∧ exactValue .inf = 0 := by decide +kernel

/-- The value of a finite number, read from its bits: the sign, the exponent and the fraction. -/
def bitsValue (x : Float) : Rat :=
  let b := x.toBits.toNat
  let e := b / 2 ^ 52 % 2048
  let f := b % 2 ^ 52
  let a : Rat := if e == 0 then mkRat (f : Nat) (2 ^ 1074)
    else mkRat ((2 ^ 52 + f) * 2 ^ e : Nat) (2 ^ 1075)
  if b / 2 ^ 63 == 1 then -a else a

/-! ### Drawings -/

/-- A square with the lower left corner `(x, y)` and the side `a`. -/
def box (x y a : Float) : Outline := Outline.rect x y a a

/-- A color. -/
def blue : Rgba := ⟨0, 90, 200, 255⟩

/-- Another color, translucent. -/
def red : Rgba := ⟨200, 40, 0, 120⟩

/-- The colors of a gradient. -/
def stops : Array Raster.Stop :=
  #[⟨0, ⟨255, 220, 0, 255⟩⟩, ⟨0.4, ⟨220, 0, 60, 255⟩⟩, ⟨1, ⟨0, 60, 160, 255⟩⟩]

/-- A drawing with each feature of the canvas. -/
def everything : Drawn where
  width := 360
  height := 260
  shape := .group #[
    .path (rect 0 0 360 260) (some (.solid ⟨250, 250, 245, 255⟩)),
    -- gradients, one shorter and one longer than its region, and with a line
    .path (rect 10 10 60 40) (some (.paint (.linear ⟨20, 20⟩ ⟨50, 40⟩ stops))),
    .path (rect 80 10 60 40) (some (.paint (.linear ⟨60, 0⟩ ⟨190, 90⟩ stops)))
      (some { ink := blue, width := 3 }),
    .path (circle ⟨180, 30⟩ 20) (some (.paint (.radial ⟨172, 24⟩ 26 stops))),
    .group #[.path (box 0 0 20) (some (.paint (.radial ⟨10, 10⟩ 8 stops)))]
      ((Affine.translate 215 10).comp (Affine.scale 2 2)),
    -- a turned group with an opacity, with a ring by the even-odd rule
    .group #[.path ((box (-20) (-20) 40).append (box (-10) (-10) 20)) (some (.solid blue))
        (some { ink := red, width := 4 }) (rule := .evenOdd),
      .path (circle ⟨15, 0⟩ 12) (some (.solid red))]
      ((Affine.translate 300 35).comp (Affine.rotate 0.4)) (opacity := 0.6),
    -- a clip in a clip
    .group #[.group #[.path (rect 0 60 200 60) (some (.solid ⟨0, 140, 90, 255⟩))] {} 0.8
        (some (rect 10 60 60 50)),
      .path (rect 40 80 40 40) (some (.solid blue))]
      (clip := some ((circle ⟨45, 85⟩ 26).append (circle ⟨45, 85⟩ 10))) (clipRule := .evenOdd),
    -- translucent lines that cross, dashes, ends and corners
    .path ((Outline.polyline #[⟨90, 70⟩, ⟨140, 110⟩]).append
      (Outline.polyline #[⟨90, 110⟩, ⟨140, 70⟩])) none (some { ink := red, width := 12 }),
    .path (Outline.polyline #[⟨155, 70⟩, ⟨175, 110⟩, ⟨195, 70⟩]) none
      (some { ink := blue, width := 5, join := "round", cap := "round" }),
    .path (Outline.polyline #[⟨205, 70⟩, ⟨212, 110⟩, ⟨219, 70⟩]) none
      (some { ink := blue, width := 5 }),
    .group #[.path (Outline.arc ⟨0, 0⟩ 10 0 4) none
      (some { ink := blue, width := 1, dash := #[3, 1, 1], dashOffset := 2 })]
      ((Affine.translate 255 90).comp (Affine.scale 2 2)),
    .path ⟨#[.line ⟨8, 130⟩, .quad ⟨30, 100⟩ ⟨4, 60⟩]⟩ none (some { ink := blue }),
    -- texts
    .text "start" ⟨20, 150⟩ 12 blue, .text "middle" ⟨120, 150⟩ 12 blue .middle,
    .text "finish" ⟨220, 150⟩ 12 blue .finish, .text "bold $x$" ⟨230, 150⟩ 12 blue .start 1.3,
    .text "$y^2$ up" ⟨20, 220⟩ 12 blue .middle 1 (-1.5707963267948966),
    .text "down" ⟨50, 220⟩ 12 blue .middle 1 1.5707963267948966,
    .text "over" ⟨130, 220⟩ 12 blue .start 1 2.6,
    .text "slope" ⟨190, 220⟩ 12 blue .finish 1.3 0.5,
    .group #[.text "in a group" ⟨0, 0⟩ 8 red .middle] ((Affine.translate 280 220).comp
      (Affine.scale 2 2)) ]

/-- The figures of the gallery as drawings, by name. -/
def gallery : Array (String × Drawn) :=
  (Examples.figures.map fun (n, f) => (n, f.drawn)) ++
  (Examples.PlaneFigures.figures.map fun (n, f) => (n, f.drawn)) ++
  (Examples.graphEntries.map fun e => (e.name, (e.layout {}).drawn)) ++
  #[("function-plot-dark", (Examples.dark Examples.functions).drawn)]

/-- The figures that the test driver compares, each with the most that it may differ at a place;
`writeFiles` compares the gallery. The core draws each subpath of a line alone, so a pixel at the
edge of two subpaths that meet, as at the ends of an error bar, is a little lighter. -/
def compared : Array (String × Drawn × Float) :=
  #[("everything", everything, (4 : Float))] ++ gallery.filterMap fun (n, d) =>
    if n == "error-bars" then some (n, d, (30 : Float))
    else if ["function-plot-dark", "stacked-bars", "plane-constructions",
      "graph-compiler"].contains n then some (n, d, 4)
    else none

/-! ### Comparison -/

/-- The drawing by the renderer of the canvas, at the scale of a picture. -/
def direct (d : Drawn) (w h : Nat) : Image :=
  (Shape.group #[d.shape] (Affine.scale pxPerPt pxPerPt)).toImage w h d.engine

/-- The drawing as an element of a picture, on the same page. -/
def asPicture (d : Drawn) : Except String Image :=
  (d.picture.drawing { engine := d.engine, background := false }).toImage 1

/-- The difference of two images of one size: the largest over the pixels of the mean difference of
the pixels in the 3 × 3 square around it, in levels of a channel over white, and the mean over the
image. The pixels at the border are left out: the page of a picture is a clip, so where it ends
inside a pixel, that pixel of the background is covered in part twice. -/
def difference (a b : Image) : Option (Float × Float) := Id.run do
  if a.width != b.width || a.height != b.height || a.data.size != b.data.size then return none
  let (w, h) := (a.width, a.height)
  let level := fun (im : Image) (p k : Nat) =>
    let al := im.data[4 * p + 3]!.toNat.toFloat / 255
    im.data[4 * p + k]!.toNat.toFloat * al + 255 * (1 - al)
  let mut d : FloatArray := FloatArray.emptyWithCapacity (w * h)
  let mut sum := 0
  for p in [0:w * h] do
    if p % w == 0 || p % w + 1 == w || p < w || p + w ≥ w * h then
      d := d.push 0
      continue
    let x := max (level a p 0 - level b p 0).abs
      (max (level a p 1 - level b p 1).abs (level a p 2 - level b p 2).abs)
    d := d.push x
    sum := sum + x
  let mut most := 0
  for y in [1:h - 1] do
    for x in [1:w - 1] do
      let mut s := 0
      for (i, j) in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)] do
        s := s + d[(y + i - 1) * w + x + j - 1]!
      most := max most (s / 9)
  return some (most, sum / (w * h).toFloat)

/-- The difference of a drawing from the same drawing as an element, or the reason that there is
none. -/
def compare (d : Drawn) (other : Drawn := d) : Except String (Float × Float) := do
  let im ← asPicture other
  match difference (direct d im.width im.height) im with
  | some r => return r
  | none => throw "the images have two sizes"

/-- True if two drawings count as one: they differ by at most `limit` at a place, and by a fiftieth
of a level in the mean. -/
def agree (r : Except String (Float × Float)) (limit : Float := 4) : Bool :=
  match r with
  | .ok (most, mean) => most ≤ limit && mean ≤ 0.02
  | .error _ => false

/-! ### Coordinates -/

/-- True if each path and each clip path of the drawing is among those of its elements, with the
values of its numbers read by `bitsValue`; and if there is a path. -/
def exactPaths (d : Drawn) : Bool :=
  let value := fun (p : Point) =>
    (Coord.pt (bitsValue p.x, -bitsValue p.y) : Coord Rat)
  let mine := d.shape.outlines.map fun o =>
    ((Canvas.Impl.started o).flatMap OutlineCmd.points).map value
  let paths := (Elem.pathsList (d.shape.elems d.engine)).map Picture.Path.coords
  -- the paths of the drawing are a sublist, in order, of the paths of the elements
  !mine.isEmpty && (paths.foldl (init := mine) fun rest p => match rest with
    | q :: rest' => if p == q then rest' else rest
    | [] => []).isEmpty

/-! ### Names -/

/-- Groups with ids: two of one name, one in another, one with a dot, and the name of a box. -/
def tagged : Drawn where
  width := 40
  height := 40
  shape :=
    let sq := fun (x : Float) => Shape.path (box x 10 5) (some (.solid blue))
    .tagged { title := "a title" } (.group #[.tagged { id := "a" } (sq 0),
      .tagged { id := "a" } (.group #[.tagged { id := "a" } (sq 10)]),
      .tagged { id := "b.c" } (sq 20), .group #[.tagged { id := "box" } (sq 30)] (opacity := 0.5)])

mutual

/-- The names of the scopes of an element, each before those in it. -/
def names : Elem Rat → List String
  | .leaf _ => []
  | .scope s body => (if s.name.isEmpty then [] else [s.name]) ++ namesIn body

/-- The names of the scopes of the elements. -/
def namesIn : List (Elem Rat) → List String
  | [] => []
  | e :: es => names e ++ namesIn es

end

/-! ### Panels and trust -/

/-- An exact panel beside a drawn one, with an arrow between their boxes. -/
def beside : Picture Rat :=
  { Panel.row [panel "exact" [disk at(1, 1) 1 |>.named "c"],
      panel "drawn" { tagged with perUnit := 20 }]
    |>.add [arrow "exact.box-e" "drawn.box-w" |>.named "link"]
    |>.picture with unit := some 20 }

/-- A drawing of one segment, with numbers that need no function that the kernel cannot compute. -/
def drawnSegment : Drawn where
  width := 1
  height := 1
  shape := .path ⟨#[.move ⟨0, 0⟩, .line ⟨1, 1⟩]⟩ none (some { ink := ⟨0, 0, 0, 255⟩ })

/-- A picture with a drawn panel. -/
def drawnFigure : Picture Rat := (panel "p" drawnSegment).picture

/-- The picture, by its value. -/
theorem drawnFigure_spec : drawnFigure = (panel "p" drawnSegment).picture := rfl

/--
error: @[figure] needs a figure whose picture is drawn from the value that the kernel checked, but PILean.Canvas.Impl.exactly is opaque, so the kernel cannot unfold it
-/
#guard_msgs in
attribute [figure] drawnFigure

/-- Runs the link command `cmd` where `drawnFigure` is a registered figure, as the attribute
registers it in a package that builds on PILean, reports the standing of the figure, and drops the
registration and the link. -/
def linkRegistered (cmd : Elab.Command.CommandElabM (TSyntax `command)) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  try
    recordFigure ``drawnFigure false
    Elab.Command.elabCommand (← cmd)
    for r in sortedFigures (← getEnv) do
      if r.decl == ``drawnFigure then
        let (st, _) ← Elab.Command.liftTermElabM (figureStandingDecls r)
        logInfo m!"{st.word}"
  finally setEnv env

/--
error: the picture PILeanTest.PanelDrawn.drawnFigure has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (PILeanTest.PanelDrawn.drawnFigure.hidden).isEmpty is true (`#eval PILeanTest.PanelDrawn.drawnFigure.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
---
info: illustration
-/
#guard_msgs in
run_cmd linkRegistered `(figure_links $(mkIdent ``drawnFigure) $(mkIdent ``drawnFigure_spec))

/-- info: partial -/
#guard_msgs in
run_cmd linkRegistered `(figure_links_weak $(mkIdent ``drawnFigure) $(mkIdent ``drawnFigure_spec))

/-- The number of a drawing is known by its equation; the kernel does not compute it. -/
example : Canvas.Impl.number 0.5 = 1 / 2 := by rw [Canvas.Impl.number_eq]; decide +kernel

/-! ### Planted defects -/

/-- A drawing of one square with a text. -/
def small (x : Float) (c : Rgba) (text : String) : Drawn where
  width := 60
  height := 40
  shape := .group #[.path (box x 10 15) (some (.solid c)), .text text ⟨30, 25⟩ 10 blue]

/-- A shape in `n` groups. -/
def nested (n : Nat) : Drawn where
  width := 10
  height := 10
  shape := n.repeat (fun s => .group #[s]) (.path (box 0 0 5) (some (.solid blue)))

/-- True if the picture has a problem and is not drawn. -/
def refused (d : Drawn) : Bool :=
  !d.picture.problems.isEmpty && (asPicture d).toOption.isNone

/-- The checks that run in compiled code. -/
def checks : Array (String × Bool) :=
  let nan : Float := 0 / 0
  let inf : Float := 1 / 0
  let line := fun (l : Line) => ({ everything with
    shape := .path (box 0 0 5) none (some l) } : Drawn)
  let good := small 5 blue "text"
  let ends := beside.plan
  let at_ := fun (n : String) => (ends.center? n).bind SLoc.world?
  #[("drawn: exactValue is the number of the bits, and toFloat gives it back",
      #[0.1, -2.5e-310, 1e300, 123456.789, -7, 5e-324].all fun x =>
        exactValue x == bitsValue x && Exact.toFloat (exactValue x) == x),
    ("drawn: the coordinates of every figure are the exact numbers of its drawing",
      (gallery.push ("everything", everything)).all (exactPaths ·.2)),
    ("drawn: a drawing alone has no problem",
      (gallery.push ("everything", everything)).all fun (_, d) => d.picture.problems.isEmpty),
    ("drawn: the names of groups", namesIn (tagged.shape.elems) ==
      ["a", "a-2", "a", "b-c", "box-2"]),
    ("drawn: a panel beside an exact panel", beside.problems.isEmpty &&
      ["exact.box-e", "drawn.box-w", "drawn.box-ne"].map at_ ==
        [some (2, 1), some (3, 1), some (5, 2)]),
    ("drawn: the panel is declared an illustration",
      beside.inexact.any (·.2.contains (.declared "drawn in floating point"))),
    ("drawn: plain text is escaped", latexOf .lettering "a_b {50%} \\ $x$" ==
      "a\\_b \\{50\\%\\} \\textbackslash{} \\$x\\$" && latexOf .tex "$x_1$" == "$x_1$" &&
      latexOf .tex "x" 1.3 == "\\textbf{x}"),
    ("drawn: a good drawing agrees", agree (compare good)),
    ("drawn: planted, a square moved by a pixel is seen",
      !agree (compare good (small 6 blue "text"))),
    ("drawn: planted, another color is seen",
      !agree (compare good (small 5 ⟨0, 90, 170, 255⟩ "text"))),
    ("drawn: planted, a text that is left out is seen", !agree (compare good (small 5 blue ""))),
    ("drawn: planted, a point that is not a number", refused (small nan blue "text")),
    ("drawn: planted, a page without an end", refused { good with width := inf }),
    ("drawn: planted, a line width and a dash that are not finite",
      refused (line { ink := blue, width := inf }) &&
        refused (line { ink := blue, dash := #[1, nan] })),
    ("drawn: planted, a clip and a text that are not finite",
      refused { good with shape := .group #[good.shape] (clip := some (box nan 0 5)) } &&
        refused { good with shape := .text "x" ⟨0, 0⟩ 10 blue (rotation := nan) }),
    ("drawn: planted, a drawing that is nested too deep", refused (nested 300) &&
      agree (compare (nested 40)))] ++
  compared.map fun (n, d, limit) =>
    (s!"drawn: {n} agrees with its renderer", agree (compare d) limit)

/-- Writes the drawings by their own renderers and as elements into the folder `dir`, to look at,
and prints how much they differ. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let write := fun (name : String) (im : Except String Image) => do
    match im.toOption.bind (·.writePng.toOption) with
    | some bytes => IO.FS.writeBinFile (dir / name) bytes
    | none => throw (.userError s!"{name} is not drawn")
  for (name, d) in #[("everything", everything)] ++ gallery do
    let im ← IO.ofExcept (asPicture d)
    write s!"{name}-element.png" (.ok im)
    write s!"{name}-direct.png" (.ok (direct d im.width im.height))
    match compare d with
    | .ok (most, mean) => IO.println s!"{name}: at most {most}, {mean} in the mean"
    | .error e => throw (.userError s!"{name}: {e}")
  write "beside.png" ((beside.drawing).toImage 2)

end PILeanTest.PanelDrawn
