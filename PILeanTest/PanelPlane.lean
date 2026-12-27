/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Panel.Plane
import PILean.Exact.Plane

/-!
# Plane geometry as elements of a picture

The checks of `PILean.Panel.Plane`:

* **Incidences.** Over the rationals, `ℚ(√3)` and `ℚ(√5)`: the ends of a cut line are
  on the line and on the border of the box; a tick starts at its point; a text is attached at the
  middle of its segment; the corners of a lens are on both circles. The sample pictures have no
  problem, no floating mark and no feature that can hide a mark.
* **Places against `Plane.Exact`.** The same line, ray, tick, lens, union, difference and text are
  drawn as elements of a picture and as items of a plane figure. The drawn points agree within
  `1e-6` world units (outlines of arcs within `1e-3`), and a text is on the same side.
* **Planted defects.** Each comparison refuses a wrong element: another line, the other side, a
  moved tick, exchanged disks. An element with nothing to draw is a problem of its picture.
* **What is seen.** Each mark of the sample pictures is seen in both themes.

## Main definitions

* `golden`, `chords`: the sample pictures.
* `checks`.
-/

namespace PILeanTest.PanelPlane

open PILean PILean.Exact PILean.Canvas PILean.Picture

/-! ### Incidences -/

/-- The page of the samples: four by three. -/
def page : (Rat × Rat) × (Rat × Rat) := ((0, 0), (4, 3))

/-- The same page over `ℚ(√d)`. -/
def pageIn (d : Nat) : (QSqrt d × QSqrt d) × (QSqrt d × QSqrt d) :=
  ((⟨0, 0⟩, ⟨0, 0⟩), (⟨4, 0⟩, ⟨3, 0⟩))

/-- True if `p` is in the box, and on one of its four sides. -/
def onBorder {K : Type} [Scalar K] (box : (K × K) × (K × K)) (p : K × K) : Bool :=
  Geo.inBox box p && (Vec.keq p.1 box.1.1 || Vec.keq p.1 box.2.1 || Vec.keq p.2 box.1.2 ||
    Vec.keq p.2 box.2.2)

/-- True if the cut of the line through `a` and `b` exists, and its ends are on the line and on the
border of the box. -/
def cutOnBorder {K : Type} [Scalar K] (box : (K × K) × (K × K)) (a b : K × K) : Bool :=
  match Geo.clipLine? box a b with
  | some (p, q) => Geo.collinear a b p && Geo.collinear a b q && onBorder box p && onBorder box q
  | none => false

/-! ### Sample pictures -/

/-- Two lines and a ray cut at the page over `ℚ(√5)`, with a tick and a text on one of them. -/
def golden : Picture (QSqrt 5) where
  title := "Lines cut at a page"
  unit := some 60
  elems :=
    let a : QSqrt 5 × QSqrt 5 := (⟨1, 0⟩, ⟨1, 0⟩)
    let b : QSqrt 5 × QSqrt 5 := (⟨2, 0⟩, ⟨3 / 2, 1 / 2⟩)
    [ lineIn (pageIn 5) a b |>.named "l",
      rayIn (pageIn 5) a (⟨2, 0⟩, ⟨1, 0⟩) |>.named "r",
      tickAt (Geo.midpoint a b) a b |>.named "t",
      labelBeside "$\\varphi$" a b |>.named "p" ]

/-- A lens with its two chords of symmetry. -/
def chords : Picture Rat where
  title := "A lens"
  unit := some 20
  elems :=
    [ lens (0, 0) (6, 0) 5 5 (.accent 0) |>.named "lens",
      segment at(3, -4) at(3, 4) |>.named "s",
      tickAt (3, 2) (3, 0) (3, 4) |>.named "t₁",
      tickAt (3, -2) (3, 0) (3, -4) |>.named "t₂" ]

/-- True if each problem of the picture of one element is `misused`, and there is one. -/
def misused (e : Elem Rat) : Bool :=
  let ps := ({ elems := [e] } : Picture Rat).problems
  !ps.isEmpty && ps.all fun
    | .misused .. => true
    | _ => false

/-- True if the picture of one element has no problem. -/
def fine (e : Elem Rat) : Bool := ({ elems := [e] } : Picture Rat).problems.isEmpty

/-! ### Places against `Plane.Exact` -/

/-- The pixels of a world unit in the plane figures, and the points of one in the pictures. -/
def unit : Float := 100

/-- The frame of a plane figure that shows `page`. -/
def env : Plane.Env :=
  { frame := { scale := unit, ox := 0, oy := 3 * unit, width := 4 * unit, height := 3 * unit },
    style := {} }

/-- The outlines of the paths of a shape, in the coordinates of its page. -/
partial def outlines (m : Affine) : Shape → Array Outline
  | .path o .. => #[o.transform m]
  | .group cs t .. => cs.flatMap (outlines (m.comp t))
  | .tagged _ c => outlines m c
  | .text .. => #[]

/-- The outlines that an item of a plane figure draws in the frame of `env`, in world units. -/
def oldLines (i : Plane.Item) : Array Outline :=
  (Plane.drawItem env i).flatMap fun s =>
    (outlines Affine.id s).map (·.transform { a := 1 / unit, d := -1 / unit, f := 3 })

/-- The drawing of one element with the unit of `env`. -/
def drawn (e : Elem Rat) : Drawing := ({ elems := [e], unit := some 100 } : Picture Rat).drawing

/-- The outlines that an element draws, in world units. -/
def newLines (e : Elem Rat) : Array Outline :=
  let d := drawn e
  -- the map from the page to the canvas is a scaling and a shift
  let k := d.toCanvas
  let back : Affine :=
    { a := 1 / (k.a * unit), d := 1 / (k.d * unit)
      e := -k.e / (k.a * unit), f := -k.f / (k.d * unit) }
  outlines back d.shape

/-- The first and the last point of an outline of straight pieces. -/
def tips (o : Outline) : Option (Point × Point) :=
  let ps := o.cmds.toList.filterMap fun
    | .move p | .line p => some p
    | _ => none
  match ps.head?, ps.getLast? with
  | some p, some q => some (p, q)
  | _, _ => none

/-- True if two points are within `tol` of each other. -/
def near (p q : Point) (tol : Float := 1e-6) : Bool := (p - q).norm < tol

/-- True if the element draws the straight piece of the item, from the same first point to the same
last point. -/
def samePiece (e : Elem Rat) (i : Plane.Item) : Bool :=
  match (oldLines i).filterMap tips with
  | #[(p, q)] => (newLines e).any fun o => match tips o with
    | some (p', q') => near p p' && near q q'
    | none => false
  | _ => false

/-- As `samePiece`, with the two ends in either order. -/
def samePiece' (e : Elem Rat) (i : Plane.Item) : Bool :=
  match (oldLines i).filterMap tips with
  | #[(p, q)] => (newLines e).any fun o => match tips o with
    | some (p', q') => (near p p' && near q q') || (near p q' && near q p')
    | none => false
  | _ => false

/-- The distance of the point `p` from the segment from `a` to `b`. -/
def toSegment (p a b : Point) : Float :=
  let d := b - a
  let n := d.x * d.x + d.y * d.y
  let t := if n > 0 then ((p.x - a.x) * d.x + (p.y - a.y) * d.y) / n else 0
  (p - (a + max 0 (min 1 t) * d)).norm

/-- The pieces of an outline, flattened. -/
def pieces (o : Outline) : Array (Point × Point) :=
  (o.flatten 1e-4).flatMap fun l => l.points.zip (l.points.drop 1)

/-- True if each vertex of the flattened outline `o` is within `tol` of the outline `o'`. -/
def within (o o' : Outline) (tol : Float) : Bool :=
  let ps := pieces o
  let qs := pieces o'
  !ps.isEmpty && ps.all fun (p, _) => qs.any fun (a, b) => toSegment p a b < tol

/-- True if the region of the element has the outline of the region of the item. -/
def sameRegion (e : Elem Rat) (i : Plane.Item) (tol : Float := 1e-3) : Bool :=
  let new := newLines e
  let old := oldLines i
  !old.isEmpty && !new.isEmpty &&
    old.all (fun o => new.any fun o' => within o o' tol && within o' o tol)

/-- The box of the ink of the text of an element, in world units. -/
def textBox (e : Elem Rat) : Option Box :=
  (drawn e).markInk.findSome? fun (_, _, b) => b.map fun b =>
    ⟨b.x0 / unit, b.y0 / unit, b.x1 / unit, b.y1 / unit⟩

/-- The left of the direction from `a` to `b` for the point `p`: the cross product. -/
def left (a b p : Point) : Float :=
  (b.x - a.x) * (p.y - a.y) - (b.y - a.y) * (p.x - a.x)

/-- True if the four corners of the ink of the text are on the left of the direction from `a` to
`b`, and the box is within `far` units of the middle. -/
def textLeft (e : Elem Rat) (a b : Rat × Rat) (far : Float := 1 / 3) : Bool :=
  let a := PlanePoint.toPoint a
  let b := PlanePoint.toPoint b
  let m := 0.5 * (a + b)
  match textBox e with
  | some x =>
    ([⟨x.x0, x.y0⟩, ⟨x.x0, x.y1⟩, ⟨x.x1, x.y0⟩, ⟨x.x1, x.y1⟩] : List Point).all fun p =>
      left a b p > 0 && near p m far
  | none => false

/-- The place of the text of an item of a plane figure and the point of its element. -/
def oldText : Plane.Item → Option (Point × Plane.Placement)
  | .shape (.label _ p place _) _ _ => some (p, place)
  | _ => none

/-- Directions into each quarter of the page and along its axes, from `(2, 3/2)`. -/
def around : List (Rat × Rat) :=
  [(3, 2), (2, 5 / 2), (1, 2), (1, 3 / 2), (1, 1), (2, 1 / 2), (3, 1), (3, 3 / 2)]

/-- The center of the page. -/
def center : Rat × Rat := (2, 3 / 2)

/-- Facts that are computed: places, names and lists. -/
def dataChecks : Array (String × Bool) :=
  #[
    -- The line through `(1, 0)` and `(2, 1)` leaves the page at `(1, 0)` and `(4, 3)`.
    ("panel plane: cut rat",
      decide (Geo.clipLine? page (1, 0) (2, 1) = some ((1, 0), (4, 3)))),
    -- In the other direction, the ends are exchanged.
    ("panel plane: cut reversed",
      decide (Geo.clipLine? page (2, 1) (1, 0) = some ((4, 3), (1, 0)))),
    -- A ray starts at its first point when that point is in the page.
    ("panel plane: cut ray",
      decide (Geo.clipRay? page (2, 1) (1, 0) = some ((2, 1), (1, 0)))),
    -- A ray that starts outside the page is cut at both ends.
    ("panel plane: cut ray outside",
      decide (Geo.clipRay? page (-1, 1) (0, 1) = some ((0, 1), (4, 1)))),
    -- The line through the origin with the slope `√3` leaves the page at `(√3, 3)`.
    ("panel plane: cut sqrt3",
      decide (Geo.clipLine? (pageIn 3) (⟨0, 0⟩, ⟨0, 0⟩) (⟨1, 0⟩, ⟨0, 1⟩) =
        some ((⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨3, 0⟩)))),
    -- A line with the golden ratio as its slope is cut on the border of the page.
    ("panel plane: cut golden",
      decide (cutOnBorder (pageIn 5) (⟨1, 0⟩, ⟨1, 0⟩) (⟨2, 0⟩, ⟨3 / 2, 1 / 2⟩) = true)),
    -- There is no cut for a line that misses the page, a line that only touches a corner, a line
    -- along no direction, a ray that leads away from the page, and a box whose corners are
    -- exchanged.
    ("panel plane: no cut",
      decide (Geo.clipLine? page (0, 4) (1, 4) = none ∧ Geo.clipLine? page (0, 0) (1, -1) = none ∧
          Geo.clipLine? page (1, 1) (1, 1) = none ∧ Geo.clipRay? page (-1, 1) (-2, 1) = none ∧
          Geo.clipLine? (page.2, page.1) (1, 0) (2, 1) = none)),
    -- The circles of the radius 5 about `(0, 0)` and `(6, 0)` meet at the corners `(3, 4)` and
    -- `(3, -4)` of their lens.
    ("panel plane: lens corners",
      decide (Geo.circleCircle? ((0, 0) : Rat × Rat) 25 (6, 0) 25 =
        some [(3, 4), (3, -4)])),
    -- The unit circles about `(0, 0)` and `(1, 0)` meet at `(1/2, ±√3/2)`.
    ("panel plane: lens corners sqrt3",
      decide (
        Geo.circleCircle? ((⟨0, 0⟩, ⟨0, 0⟩) : QSqrt 3 × QSqrt 3) ⟨1, 0⟩ (⟨1, 0⟩, ⟨0, 0⟩) ⟨1, 0⟩ =
          some [(⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩), (⟨1 / 2, 0⟩, ⟨0, -1 / 2⟩)])),
    ("panel plane: golden: no problem, no floating part, nothing that can hide a mark",
      decide (golden.problems = [] ∧ golden.inexact = [] ∧ golden.hidden = [])),
    -- In the plan of `golden`, the mark `t` starts at the middle `(3/2, 5/4 + √5/4)` of the two
    -- points.
    ("panel plane: golden tick",
      decide (((golden.plan.marks.find? (·.id == "t")).map fun m =>
        match m.shape with
        | .path (.segs (.move (.exact p) :: _) _) =>
          Vec.veq p.world (⟨3 / 2, 0⟩, ⟨5 / 4, 1 / 4⟩) && p.page.isZero
        | _ => false) = some true)),
    -- In a picture with a view, a text beside a segment has the route `view`: the place of its
    -- center is not decided without the size of the text. The label of the segment itself has not.
    ("panel plane: view texts",
      decide (
        let inView (e : Elem Rat) : Picture Rat :=
          { elems := [e], unit := some 60, view := some ((-1, -1), (5, 4)) }
        (inView (labelBeside "$x$" (0, 0) (1, 1))).hidden = [("picture", .view)] ∧
          (inView (segment at(0, 0) at(1, 1) |>.label "$x$")).hidden = [] ∧
          (inView (lineIn page (0, 0) (1, 1))).hidden = [] ∧
          (inView (tickAt (1, 1) (0, 0) (1, 1))).hidden = [])),
    ("panel plane: chords: no problem, no floating part, nothing that can hide a mark",
      decide (chords.problems = [] ∧ chords.inexact = [] ∧ chords.hidden = [])),
    -- A lens after a mark that it can cover is a feature that can hide a mark.
    ("panel plane: lens last",
      decide (({ elems := [segment at(3, -4) at(3, 4), lens (0, 0) (6, 0) 5 5] } :
        Picture Rat).hidden ≠ [])),
    -- An element with nothing to draw is a problem of its picture.
    ("panel plane: nothing to draw",
      decide (([lineIn page (0, 4) (1, 4), lineIn page (0, 0) (1, -1), lineIn page (1, 1) (1, 1),
          rayIn page (-1, 1) (-2, 1), lens (0, 0) (6, 0) 3 3, lens (0, 0) (6, 0) 2 3,
          lens (0, 0) (6, 0) 0 9, diskUnion (0, 0) (1, 0) (-1) 1, diskDifference (0, 0) (1, 0) 1 2,
          diskDifference (0, 0) (0, 0) 1 1, tickAt (0, 0) (1, 1) (1, 1),
          labelBeside "x" (1, 1) (1, 1)] : List (Elem Rat)).all misused = true)),
    -- Elements near those of `nothing_to_draw` that have something to draw.
    ("panel plane: something to draw",
      decide (([lineIn page (0, 3) (1, 3), lineIn page (0, 0) (1, 1), rayIn page (-1, 1) (0, 1),
          lens (0, 0) (6, 0) 3 4, lens (0, 0) (1, 0) 1 9, diskUnion (0, 0) (9, 0) 1 1,
          diskDifference (0, 0) (1, 0) 2 1, diskDifference (0, 0) (9, 0) 1 1,
          tickAt (0, 0) (1, 1) (2, 1), labelBeside "x" (1, 1) (2, 1)] : List (Elem Rat)).all fine =
          true))]

/-- The checks. -/
def checks : Array (String × Bool) :=
  dataChecks ++ (around.map fun b =>
    (s!"panel plane: the line, the ray and the tick toward {b} are at the places of Plane.Exact",
      samePiece (lineIn page center b) (Plane.Exact.line center b) &&
        samePiece (rayIn page center b) (Plane.Exact.ray center b) &&
        samePiece' (tickAt center center b 9) (Plane.Exact.tickAt center center b (some 9)))
    ).toArray ++
  (around.map fun b =>
    (s!"panel plane: the text beside the segment toward {b} is on its left, at its middle",
      textLeft (labelBeside "$x$" center b) center b &&
        textLeft (labelBeside "a wide text" center b 6 |>.style { textSize := some 6 }) center b
          (1 / 2) &&
        !textLeft (labelBeside "$x$" b center) center b &&
        ((oldText (Plane.Exact.labelBeside "x" center b)).map fun (p, _) =>
          near p (PlanePoint.toPoint (Geo.midpoint center b))) == some true)).toArray ++
  #[("panel plane: a line and a ray from outside the page are at the places of Plane.Exact",
      samePiece (lineIn page (-1, 1) (0, 2)) (Plane.Exact.line ((-1, 1) : Rat × Rat) (0, 2)) &&
        samePiece (rayIn page (-1, 1) (0, 2)) (Plane.Exact.ray ((-1, 1) : Rat × Rat) (0, 2))),
    ("panel plane: the comparison refuses another line, the other direction, a ray for a line, a \
        moved tick, a tick of another length and a tick along the line",
      !samePiece (lineIn page center (3, 2)) (Plane.Exact.line center (3, 21 / 10)) &&
        !samePiece (lineIn page (3, 2) center) (Plane.Exact.line center (3, 2)) &&
        !samePiece (rayIn page center (3, 2)) (Plane.Exact.line center (3, 2)) &&
        !samePiece' (tickAt (2, 1) center (3, 2) 9)
          (Plane.Exact.tickAt center center (3, 2) (some 9)) &&
        !samePiece' (tickAt center center (3, 2) 8)
          (Plane.Exact.tickAt center center (3, 2) (some 9)) &&
        !samePiece' (tickAt center center (1, 5 / 2) 9)
          (Plane.Exact.tickAt center center (3, 2) (some 9))),
    ("panel plane: the lens, the union and the difference have the outlines of Plane.Exact",
      let a : Rat × Rat := (3 / 2, 3 / 2)
      let b : Rat × Rat := (5 / 2, 3 / 2)
      let r : Rat := 1
      let s : Rat := 3 / 4
      sameRegion (lens a b r s) (Plane.Exact.lens a b r s) &&
        sameRegion (diskUnion a b r s) (Plane.Exact.diskUnion a b r s) &&
        sameRegion (diskDifference a b r s) (Plane.Exact.diskDifference a b r s)),
    ("panel plane: the comparison refuses another region, exchanged disks and another radius",
      let a : Rat × Rat := (3 / 2, 3 / 2)
      let b : Rat × Rat := (5 / 2, 3 / 2)
      let r : Rat := 1
      let s : Rat := 3 / 4
      !sameRegion (lens a b r s) (Plane.Exact.diskUnion a b r s) &&
        !sameRegion (diskDifference b a s r) (Plane.Exact.diskDifference a b r s) &&
        !sameRegion (lens a b r (s + 1 / 50)) (Plane.Exact.lens a b r s)),
    ("panel plane: the cut over Float agrees with Plane.clipLine",
      around.all fun b =>
        let p := PlanePoint.toPoint center
        let q := PlanePoint.toPoint b
        let box : Box := ⟨0, 0, 4, 3⟩
        [false, true].all fun ray =>
          let new := if ray then Geo.clipRay? ((0, 0), (4, 3)) (p.x, p.y) (q.x, q.y)
            else Geo.clipLine? ((0, 0), (4, 3)) (p.x, p.y) (q.x, q.y)
          match new, Plane.clipLine p q box ray with
          | some (u, v), some (u', v') => near ⟨u.1, u.2⟩ u' && near ⟨v.1, v.2⟩ v'
          | _, _ => false),
    ("panel plane: a tick in a turned scope turns with it",
      let e : Elem Rat := scope [tickAt (1, 0) (0, 0) (2, 0) 9] |>.rotate (deg 90)
      samePiece' e (Plane.Exact.tickAt ((0, 1) : Rat × Rat) (0, 0) (0, 2) (some 9))),
    ("panel plane: the sample pictures draw without an error",
      golden.drawing.errors.isEmpty && chords.drawing.errors.isEmpty),
    ("panel plane: each mark of the sample pictures is seen in both themes",
      golden.visibility.isEmpty && chords.visibility.isEmpty)]

end PILeanTest.PanelPlane
