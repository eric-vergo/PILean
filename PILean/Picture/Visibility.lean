/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Render

/-!
# Every mark is seen: the drawing checked by rendering

`Picture.hidden` judges the features of a picture's value by a list of rules that the kernel
computes. What those rules do not find, the drawing can still hide: a mark under another, a mark
too small or outside the page. `Picture.visibility` checks the drawing itself: it renders the
picture in the light and the dark theme at `Visibility.scale` pixels to a point, and for each mark
that draws anything it renders the same page without that mark. A pixel changes when it differs by
at least `Visibility.minLuma` of luma (the luma `(299 r + 587 g + 114 b) / 1000` of the 8-bit
values of the colors, as the contrast of the rules of `PILean.Picture.Hiding` reads them). The mark
is seen when at least `Visibility.minPixels` pixels change, and at least `Visibility.minArea`
pixels or a `Visibility.minShare`th of the pixels that the mark changes when it is drawn alone on
the page. Otherwise the mark is named. The share is what tells a mark under another from a small
mark: a mark that another covers changes only the smoothed pixels at the edges that the two share.
The area keeps a large mark that other marks cover in part, but not wholly, seen.

This is compiled code, not a proof: the result is that of PILean's renderer at that resolution.
The trust package refuses the standings `linked` and `linked-floating` to a picture with such a
mark (`PILean.Trust.standingRenderProblems` in the build, and the audit again with its own
renderer).

**Leaving one mark out.** The plain form renders the whole page twice for each mark. A mark's
pixels can change only inside a box that holds its ink (`Impl.markBox`; an opacity of a group
composes the marks inside it, and a clip only removes ink), so the check renders only that box,
with a margin of `Visibility.margin` pixels, and only the marks whose ink can reach it
(`Drawing.visibilityProblems`). A test compares the two forms on PILean's sample pictures
(`Drawing.leaveOneOut`): every mark has the same verdict, and the numbers of pixels agree but for
the rounding of the renderer where the smaller image cuts lines (`Drawing.formsAgree`).

A mark that draws nothing (a node without text and without an outline, a point) is not checked:
it has no ink to hide. A mark whose ink lies wholly outside the page is not seen. A mark is seen
when a large enough part of it is; a node's fill, outline and text are one mark, so a text that its
own node's fill hides is left to the rules (route `under`).

## Main definitions

* `Visibility.scale`, `Visibility.minLuma`, `Visibility.minPixels`, `Visibility.minShare`,
  `Visibility.minArea`, `Visibility.margin`.
* `Drawing.visibilityProblems`, `Drawing.leaveOneOut`, `Drawing.formsAgree`, `Picture.visibility`.
-/

namespace PILean.Picture

open PILean.Canvas

namespace Visibility

/-- The pixels to a point of the drawings that the check compares. -/
def scale : Nat := 4

/-- The least difference of luma, from 0 to 255, by which a pixel counts as changed: below the
least contrast of a fill that the rules of `PILean.Picture.Hiding` accept (16), so that a faint
fill that they accept is seen. -/
def minLuma : Float := 12

/-- The least number of changed pixels by which a mark is seen. -/
def minPixels : Nat := 4

/-- The least share of the pixels that a mark changes alone on the page that must change when it
is left out of the drawing, unless `minArea` pixels change: a quarter (`1 / minShare`). -/
def minShare : Nat := 4

/-- The number of changed pixels by which a mark is seen whatever share of its own pixels they are:
two square points at `scale`. -/
def minArea : Nat := 32

/-- The pixels around the box of a mark's ink that the check renders too (the edges that
smoothing draws). -/
def margin : Nat := 2

/-- The luma of the pixel at the byte `k` of the RGBA samples `data`, from 0 to 255. -/
def luma (data : ByteArray) (k : Nat) : Float :=
  let v := fun (j : Nat) => (data.get! (k + j)).toNat.toFloat
  (299 * v 0 + 587 * v 1 + 114 * v 2) / 1000

/-- The number of pixels at which the RGBA images `a` and `b`, of one size, differ by at least
`minLuma` of luma. -/
def changed (a b : Image) : Nat := Id.run do
  let mut n := 0
  for p in [0:a.width * a.height] do
    let k := 4 * p
    let d := luma a.data k - luma b.data k
    if d ≥ minLuma || -d ≥ minLuma then n := n + 1
  return n

/-- A rectangle of pixels: the columns from `x0` up to `x1`, the rows from `y0` up to `y1`. -/
structure Region where
  /-- The first column. -/
  x0 : Nat
  /-- The first row. -/
  y0 : Nat
  /-- The column after the last. -/
  x1 : Nat
  /-- The row after the last. -/
  y1 : Nat
  deriving BEq, Inhabited, Repr

/-- True if the region has no pixel. -/
def Region.isEmpty (r : Region) : Bool := r.x1 ≤ r.x0 || r.y1 ≤ r.y0

/-- True if the two regions share a pixel. -/
def Region.meets (r q : Region) : Bool :=
  r.x0 < q.x1 && q.x0 < r.x1 && r.y0 < q.y1 && q.y0 < r.y1

/-- The pixels of the box `b` of the page (points, `y` up) in an image of `w × h` pixels at `s`
pixels to a pixel of the canvas `toCanvas`, with `margin` pixels around, kept inside the image. -/
def region (toCanvas : Affine) (s : Nat) (w h : Nat) (b : Box) : Region :=
  let ps := #[toCanvas.apply ⟨b.x0, b.y0⟩, toCanvas.apply ⟨b.x1, b.y0⟩,
    toCanvas.apply ⟨b.x0, b.y1⟩, toCanvas.apply ⟨b.x1, b.y1⟩]
  let sf := s.toFloat
  let xs := ps.map (·.x * sf)
  let ys := ps.map (·.y * sf)
  let lo := fun (v : Float) => if v.isFinite && v > 0 then v.floor.toUInt64.toNat else 0
  let hi := fun (v : Float) (n : Nat) =>
    if !v.isFinite then n else if v ≤ 0 then 0 else min n v.ceil.toUInt64.toNat
  let x0 := lo (xs.foldl min xs[0]!)
  let y0 := lo (ys.foldl min ys[0]!)
  let x1 := hi (xs.foldl max xs[0]!) w
  let y1 := hi (ys.foldl max ys[0]!) h
  if x1 ≤ x0 || y1 ≤ y0 || x0 ≥ w || y0 ≥ h then ⟨0, 0, 0, 0⟩
  else ⟨x0 - min x0 margin, y0 - min y0 margin, min w (x1 + margin), min h (y1 + margin)⟩

/-- The shape `sh` of a canvas rendered at `s` pixels to a pixel of the canvas, the region `r`
only, on the color `bg`. -/
def render (sh : Shape) (s : Nat) (r : Region) (bg : Rgba) : Image :=
  let sf := s.toFloat
  let t : Affine := { a := sf, d := sf, e := -r.x0.toFloat, f := -r.y0.toFloat }
  (Shape.group #[sh] t).toImage (r.x1 - r.x0) (r.y1 - r.y0) TextEngine.lettering bg

/-- The region `r` of the image `img`. -/
def crop (img : Image) (r : Region) : Image := Id.run do
  let w := r.x1 - r.x0
  let mut out := ByteArray.emptyWithCapacity (4 * w * (r.y1 - r.y0))
  for y in [r.y0:r.y1] do
    out := img.data.copySlice (4 * (y * img.width + r.x0)) out out.size (4 * w)
  return { img with width := w, height := r.y1 - r.y0, data := out }

end Visibility

namespace Drawing

open Visibility

/-- For each mark of the drawing `d` on the page of the color `bg` (see the module docstring): the
number of pixels that change when it is left out, and the number that it changes when it is drawn
alone on the page. Each mark is drawn in the box of its ink, with the marks whose ink can reach
that box (`Region.meets`); the region of a mark whose ink has no box is the whole page. A mark that
draws nothing has `none`; a mark whose ink is wholly outside the page changes none. -/
def visibilityCounts (d : Drawing) (bg : Rgba) (s : Nat := scale) :
    Array (String × Option (Nat × Nat)) := Id.run do
  let (w, h) := Impl.imageSize d s
  let whole : Region := ⟨0, 0, w, h⟩
  let regions := d.markInk.map fun (_, drawn, box?) =>
    if !drawn then none else some ((box?.map (region d.toCanvas s w h)).getD whole)
  let full := render (d.select fun _ => true) s whole bg
  let blank := render (d.select fun _ => false) s whole bg
  let mut out := #[]
  for h : i in [0:d.markInk.size] do
    let (id, _, _) := d.markInk[i]
    match regions[i]?.join with
    | none => out := out.push (id, none)
    | some r =>
      if r.isEmpty then out := out.push (id, some (0, 0))
      else
        let near := fun (j : Nat) => match regions[j]?.join with
          | some q => q.meets r
          | none => false
        let without := render (d.select fun j => j != i && near j) s r bg
        let alone := render (d.select (· == i)) s r bg
        out := out.push (id, some (changed (crop full r) without, changed (crop blank r) alone))
  return out

/-- True if a mark that changes `left` pixels when it is left out, and `alone` pixels drawn alone,
is seen: at least `minPixels`, and at least `minArea` or a `minShare`th of `alone`. -/
def seen (left alone : Nat) : Bool :=
  left ≥ minPixels && (left ≥ minArea || left * minShare ≥ alone)

/-- The marks of the drawing `d` that are not seen on the page of the color `bg`
(`visibilityCounts`, `seen`), each with its id and the two numbers of pixels. -/
def visibilityProblems (d : Drawing) (bg : Rgba) : List (String × Nat × Nat) :=
  (d.visibilityCounts bg).toList.filterMap fun (id, n?) => n?.bind fun (n, a) =>
    if seen n a then none else some (id, n, a)

/-- True if the numbers `a` of one mark in the box and `b` on the whole page agree: the same
verdict (`seen`), and each number within 2 pixels and a two hundredth of the larger. Rendering a
smaller image moves the points where the renderer cuts the lines at its edges, and with them the
smoothed pixels of a line by a little. -/
def formsAgree (a b : Option (Nat × Nat)) : Bool :=
  let near := fun (x y : Nat) => max x y - min x y ≤ 2 + max x y / 200
  match a, b with
  | some (n, m), some (n', m') => seen n m == seen n' m' && near n n' && near m m'
  | none, none => true
  | _, _ => false

/-- The numbers of `visibilityCounts` drawn on the whole page for each mark: the plain form, for the
test that compares the two. -/
def leaveOneOut (d : Drawing) (bg : Rgba) (s : Nat := scale) :
    Array (String × Option (Nat × Nat)) :=
  let (w, h) := Impl.imageSize d s
  let whole : Region := ⟨0, 0, w, h⟩
  let full := render (d.select fun _ => true) s whole bg
  let blank := render (d.select fun _ => false) s whole bg
  (d.markInk.zipIdx).map fun ((id, drawn, _), i) =>
    if !drawn then (id, none)
    else (id, some (changed full (render (d.select (· != i)) s whole bg),
      changed blank (render (d.select (· == i)) s whole bg)))

end Drawing

variable {K : Type} [Scalar K] [Approx K]

/-- The marks of the picture that are not seen when it is drawn (`Drawing.visibilityProblems`), in
the light and in the dark theme with LeAnTeX: for each, a sentence that names the mark, the theme
and the pixels that change without it. A picture whose drawing has an error has none here; the
error is the drawing's. -/
def visibility (pic : Picture K) : List String :=
  [("light", Theme.light), ("dark", Theme.dark)].flatMap fun (name, th) =>
    let d := pic.drawing { theme := th }
    if !d.errors.isEmpty then []
    else (d.visibilityProblems th.page).map fun (id, n, a) =>
      s!"{id}: the mark is not seen in the {name} theme: without it, {n} pixels change by \
        {Visibility.minLuma.toUInt64} of luma at {Visibility.scale} pixels to a point, of the \
        {a} that it changes alone; it needs {Visibility.minPixels}, and {Visibility.minArea} or \
        a share of 1/{Visibility.minShare}"

end PILean.Picture
