/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean.Picture.Render

/-!
# Visibility of marks in a rendered picture

The build and the independent audit render the light and dark drawings at native size and
at four samples per canvas pixel along each axis. They remove each mark in turn. The difference
from the full drawing must reach half the area and 30 percent of the luma change of the isolated
mark. The latter comparison caps each pixel's contribution at its isolated change. A high contrast
edge cannot compensate for a hidden interior. Nodes and pins supply separate text samples.
The mark must also make the larger contribution on part of its footprint.
The check also rejects ink beyond an explicit view, before cropping can hide the missing part.

These samples are evidence about PILean's rasterization. They do not establish the meaning of
the marks, or readability at a different display size. Use `Drawing.displayProblems` to test
a measured width. The independent whole-page comparison in `PILeanTest.VisibilityChecks`
checks the optimization that restricts each comparison to a box around the mark.

-/

namespace PILean.Picture

open PILean.Canvas

namespace Visibility

/-- The samples per canvas pixel along each axis of the drawings that the check compares. -/
def scale : Nat := 4

/-- The least difference of luma, from 0 to 255, by which a pixel counts as changed: below the
least contrast of a fill that the rules of `PILean.Picture.Hiding` accept (16), so that a faint
fill that they accept is seen. -/
def minLuma : Float := 12

/-- The least number of changed pixels by which a mark is seen. -/
def minPixels : Nat := 4

/-- The required share of the isolated ink is one half. -/
def minShare : Nat := 2

/-- Minimum retained luma summed over all pixels. One full black-to-white change is 255. -/
def minSignal : Float := 255

/-- Minimum percentage of the isolated luma change. A point on intersecting curves can
remain distinct even where its center is the same color as those curves. -/
def minPercent : Float := 30

/-- A reference area for clients reporting pixel counts. No area waives the share requirement. -/
def minArea : Nat := 32

/-- Maximum area of one comparison surface in pixels. -/
def maxPixels : Nat := 16777216

/-- Maximum total area of the regions to compare in one drawing. -/
def maxWork : Nat := 67108864

/-- Count nodes and path commands or text bytes before selecting comparison layers. Stop
at the first excess, including in a tree with shared subtrees. -/
private def count : Nat → Shape → Nat × Nat → Except String (Nat × Nat)
  | 0, _, _ => throw "too many nested groups for a visibility comparison"
  | depth + 1, sh, (n, size) => do
    if n ≥ 16384 then throw "more than 16384 shape nodes"
    let size := size + match sh with
      | .text text .. => text.utf8ByteSize
      | .path p .. => p.cmds.size
      | .group _ _ _ clip _ => (clip.map (·.cmds.size)).getD 0
      | .tagged info _ => info.title.utf8ByteSize + info.id.utf8ByteSize
    if size > 1048576 then throw "more than 1048576 path commands and text bytes"
    match sh with
    | .group cs .. =>
      let mut acc := (n + 1, size)
      for c in cs do acc ← count depth c acc
      return acc
    | .tagged _ c => count depth c (n + 1, size)
    | _ => return (n + 1, size)

/-- Bound the drawing and its repeated traversals. This charges all nodes even when a
particular box can skip some paths. It is independent of the bound on raster area. -/
def checkShape (sh : Shape) (marks : Nat := 0) : Except String Unit := do
  let (n, size) ← count (Impl.maxGroupDepth + 1) sh (0, 0)
  if (n + size) * (2 + 2 * marks) > maxWork then
    throw "too much repeated shape traversal for visibility comparisons"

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

/-- Evidence of a mark's effect, in pixels and in summed differences of luma. -/
structure Evidence where
  /-- Pixels changed by removing the mark. -/
  left : Nat := 0
  /-- Pixels changed by drawing the mark alone. -/
  alone : Nat := 0
  /-- Luma change on the mark's footprint, capped at the isolated change at each pixel. -/
  retained : Float := 0
  /-- Total luma change on the isolated mark's footprint. -/
  total : Float := 0
  /-- Isolated pixels where removal changes more than the other marks combined. -/
  dominant : Nat := 0
  deriving Inhabited, Repr

/-- Compare the same rectangle with and without a mark and with and without its surroundings. -/
def measure (full without blank isolated : Image) : Evidence := Id.run do
  let mut e : Evidence := {}
  for p in [0:full.width * full.height] do
    let k := 4 * p
    let other := luma without.data k
    let page := luma blank.data k
    let u := (luma full.data k - other).abs
    let a := (page - luma isolated.data k).abs
    if u ≥ minLuma then e := { e with left := e.left + 1 }
    if a ≥ minLuma then
      -- Two coincident hairlines can each change most edge pixels. Neither supplies more
      -- change there than the other line alone. Allow two luma units for byte rounding.
      if u ≥ minLuma && u > (other - page).abs + 2 then
        e := { e with dominant := e.dominant + 1 }
      e := { e with alone := e.alone + 1, total := e.total + a
                    retained := e.retained + if u ≥ minLuma then min u a else 0 }
  return e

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
def renderWith (engine : TextEngine) (space : Raster.Space) (sh : Shape) (s : Nat)
    (r : Region) (bg : Rgba) : Image :=
  let sf := s.toFloat
  let t : Affine := { a := sf, d := sf, e := -r.x0.toFloat, f := -r.y0.toFloat }
  (Shape.group #[sh] t).toImage (r.x1 - r.x0) (r.y1 - r.y0) engine bg space

/-- The region of a picture. Its text already consists of outlines. -/
def render (sh : Shape) (s : Nat) (r : Region) (bg : Rgba) : Image :=
  renderWith TextEngine.lettering .linear sh s r bg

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

/-- Compare each mark with its isolated ink. Fail before rasterizing an oversized drawing. -/
def evidence (d : Drawing) (bg : Rgba) (s : Nat := scale)
    (engine : TextEngine := TextEngine.lettering) (space : Raster.Space := .linear) :
    Except String (Array (String × Option Evidence)) := do
  let render := renderWith engine space
  let (w, h) := Impl.imageSize d s
  let whole : Region := ⟨0, 0, w, h⟩
  if d.markInk.size > 4096 then throw "more than 4096 visibility comparisons"
  if !d.markInk.any (·.2.1) then throw "no ink to check"
  let regions := d.markInk.map fun (_, drawn, box?) =>
    if !drawn then none else some ((box?.map (region d.toCanvas s w h)).getD whole)
  if w * h > Visibility.maxPixels || w == 0 || h == 0 || s == 0 then
    throw s!"cannot check a {w} × {h} image (limit {Visibility.maxPixels} pixels)"
  let work := regions.foldl (fun n r => match r with
    | some q => n + (q.x1 - q.x0) * (q.y1 - q.y0)
    | none => n) 0
  if work > maxWork then throw s!"cannot check {work} mark pixels (limit {maxWork})"
  let shape := d.select fun _ => true
  Visibility.checkShape shape d.markInk.size
  let full := render shape s whole bg
  let blank := render (d.select fun _ => false) s whole bg
  let mut out := #[]
  for h : i in [0:d.markInk.size] do
    let (id, _, _) := d.markInk[i]
    match regions[i]?.join with
    | none => out := out.push (id, none)
    | some r =>
      if r.isEmpty then out := out.push (id, some {})
      else
        let near := fun (j : Nat) => match regions[j]?.join with
          | some q => q.meets r
          | none => false
        let without := render (d.select fun j => j != i && near j) s r bg
        let alone := render (d.select (· == i)) s r bg
        out := out.push (id, some (measure (crop full r) without (crop blank r) alone))
  return out

/-- Raw left-out and isolated counts. An over-budget drawing has no positive count. -/
def visibilityCounts (d : Drawing) (bg : Rgba) (s : Nat := scale) :
    Array (String × Option (Nat × Nat)) :=
  match d.evidence bg s with
  | .ok es => es.map fun (id, e) => (id, e.map fun m => (m.left, m.alone))
  | .error _ => d.markInk.map fun (id, ink, _) => (id, if ink then some (0, 0) else none)

/-- The count requirement. Both samples need enough ink, whatever their ratio. -/
def seen (left alone : Nat) : Bool :=
  left ≥ minPixels && alone ≥ minPixels && left * minShare ≥ alone

/-- The area and the luma tests must both pass. -/
def sufficient (e : Evidence) : Bool :=
  seen e.left e.alone && e.retained ≥ minSignal &&
    e.retained * 100 ≥ minPercent * e.total && e.dominant * 5 ≥ e.alone

/-- Failure counts at the high resolution, including failures of the luma test. -/
def visibilityProblems (d : Drawing) (bg : Rgba) : List (String × Nat × Nat) :=
  match d.evidence bg with
  | .error why => [(why, 0, 0)]
  | .ok es => es.toList.filterMap fun (id, e) => e.bind fun m =>
      if sufficient m then none else some (id, m.left, m.alone)

/-- Failed checks at a particular resolution, with the evidence for each mark. `say` tells the id of
a mark in words. -/
def sampleProblems (d : Drawing) (bg : Rgba) (s : Nat) (say : String → String := id) :
    List String :=
  match d.evidence bg s with
  | .error why => [why]
  | .ok es => es.toList.filterMap fun (id, e) => e.bind fun m =>
      if sufficient m then none else
        some s!"{say id}: {m.left} pixels change without the mark, {m.alone} in isolation, \
          retained luma {m.retained} of {m.total}, \
          {m.dominant} dominant pixels at scale {s}"

/-- Scale the canvas and its selectable marks to a measured width, preserving page geometry. -/
def atWidth? (d : Drawing) (width : Float) : Option Drawing := do
  let k := width / d.width
  guard (k.isFinite && k > 0)
  let t := Affine.scale k k
  return { d with width, height := d.height * k, toCanvas := t.comp d.toCanvas
                  shape := .group #[d.shape] t, imageShape := .group #[d.imageShape] t
                  select := fun keep => .group #[d.select keep] t }

/-- Check a uniformly scaled drawing at the given display width in pixels. -/
def displayProblems (d : Drawing) (bg : Rgba) (width : Float) : List String :=
  match d.atWidth? width with
  | none => ["invalid display width"]
  | some view => d.errors ++ d.inkProblems ++ view.sampleProblems bg 1

/-- True if the numbers `a` of one mark in the box and `b` on the whole page agree: the same
count verdict (`seen`), and each number within 2 pixels and a two hundredth of the larger. Rendering
a smaller image moves the points where the renderer cuts the lines at its edges, and with them the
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

/-- Failures of drawing, ink placement and visibility in either theme at both resolutions. A mark
without a name is told with the element next to it (`Picture.locate`). -/
def visibility (pic : Picture K) : List String :=
  [("light", Theme.light), ("dark", Theme.dark)].flatMap fun (name, th) =>
    let d := pic.drawing { theme := th }
    let issues := if !d.errors.isEmpty then d.errors else
      d.inkProblems ++ d.sampleProblems th.page 1 pic.locate ++
        d.sampleProblems th.page Visibility.scale pic.locate
    issues.map fun issue => s!"in the {name} theme: {issue}"

end PILean.Picture
