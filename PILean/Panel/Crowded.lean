/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Panel.Basic
import PILean.Picture.Visibility

/-!
# Panels whose ink overlaps

A layout places the boxes that panels declare. The texts at the edge of a panel, its line widths
and its arrow tips are outside that box, so the ink of two panels can overlap although their boxes
do not. `Picture.crowded` lists the pairs of panels for which it does, from the drawing: each panel
of a pair is drawn alone on the page of the whole picture, and the two images are compared.

This is a check in compiled code with floating-point numbers, for a test of the author. It draws
each pair of panels, so a build does not run it, and no theorem speaks about it. With the default
gap a long label of an axis reaches into the next panel: give the row a larger gap.

## Main definitions

* `Elem.panelsIn`: the panels among elements, as data.
* `Picture.crowded`: the pairs of panels whose drawn ink overlaps.
-/

namespace PILean.Picture

open Impl

variable {K : Type}

/-- True if the elements start with the points of the box of a panel (`Panel.boxPoints`). -/
def Impl.startsWithBox (body : List (Elem K)) : Bool :=
  (body.take Panel.boxNames.length).map Elem.name == Panel.boxNames.map (·.1)

mutual

/-- The panels in an element, each with the id of the panel around it (`""` for none). `outer` is
the id of the nearest scope with a name, and `around` that of the nearest panel. -/
def Elem.panelsOf (outer around : String) : Elem K → List (String × String)
  | .leaf _ => []
  | .scope s body =>
    let id := if s.name.isEmpty then outer else joinId outer s.name
    if !s.name.isEmpty && startsWithBox body then
      (id, around) :: Elem.panelsIn id id body
    else Elem.panelsIn id around body

/-- The panels in a list of elements, as `Elem.panelsOf` gives them, in the order of the list. -/
def Elem.panelsIn (outer around : String) : List (Elem K) → List (String × String)
  | [] => []
  | e :: es => Elem.panelsOf outer around e ++ Elem.panelsIn outer around es

end

/-- The least region that holds the regions; an empty region adds nothing. -/
def Impl.hullOf (rs : Array Visibility.Region) : Visibility.Region :=
  rs.foldl (init := ⟨0, 0, 0, 0⟩) fun a r =>
    if r.isEmpty then a else if a.isEmpty then r
    else ⟨min a.x0 r.x0, min a.y0 r.y0, max a.x1 r.x1, max a.y1 r.y1⟩

/-- True if the images `a` and `b` have a pixel in common at which both differ from `blank` by at
least `Visibility.minLuma` of luma. The three images have one size. -/
def Impl.shareInk (blank a b : Image) : Bool := Id.run do
  for p in [0:blank.width * blank.height] do
    let page := Visibility.luma blank.data (4 * p)
    if (Visibility.luma a.data (4 * p) - page).abs ≥ Visibility.minLuma &&
        (Visibility.luma b.data (4 * p) - page).abs ≥ Visibility.minLuma then return true
  return false

/-- The pairs of panels whose drawn ink overlaps, by their ids, in the order of the picture. Only
panels with the same panel around them are compared: an inset is on the panel that holds it by
design. An element that is in no panel, such as a link between two panels, does not count.

Each panel of a pair is drawn alone, without the rest of the picture, and the pair is listed when a
pixel has the ink of both. A pair whose common region is too large to draw
(`Visibility.maxPixels`) is listed too. -/
def crowded [Scalar K] [Approx K] (pic : Picture K)
    (opts : DrawOptions := {}) : List (String × String) := Id.run do
  let panels := Elem.panelsIn "" "" pic.elems
  if panels.length < 2 then return []
  let d : Drawing := pic.drawing opts
  let s := Visibility.scale
  let (w, h) := imageSize d s
  -- the marks of each panel, and the pixels that hold their ink
  let marks : Array (Array Bool) := panels.toArray.map fun (id, _) =>
    d.markInk.map fun (m, drawn, _) => drawn && m.startsWith (id ++ ".")
  let whole : Visibility.Region := ⟨0, 0, w, h⟩
  let regions : Array Visibility.Region := marks.map fun own =>
    hullOf ((own.zip d.markInk).map fun (mine, _, _, box?) =>
      if mine then (box?.map (Visibility.region d.toCanvas s w h)).getD whole else ⟨0, 0, 0, 0⟩)
  let mut out := #[]
  let bg := opts.theme.page
  for ((a, aroundA), i) in panels.zipIdx do
    for ((b, aroundB), j) in panels.zipIdx do
      if j ≤ i || aroundA != aroundB then continue
      let p := regions[i]?.getD whole
      let q := regions[j]?.getD whole
      let r : Visibility.Region := ⟨max p.x0 q.x0, max p.y0 q.y0, min p.x1 q.x1, min p.y1 q.y1⟩
      if r.isEmpty then continue
      if (r.x1 - r.x0) * (r.y1 - r.y0) > Visibility.maxPixels then
        out := out.push (a, b)
        continue
      let alone := fun (k : Nat) =>
        Visibility.render (d.select fun m => (marks[k]?.bind (·[m]?)).getD false) s r bg
      if shareInk (Visibility.render (d.select fun _ => false) s r bg) (alone i) (alone j) then
        out := out.push (a, b)
  return out.toList

end PILean.Picture
