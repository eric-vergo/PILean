/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Link

/-!
# Closed surfaces as line drawings

A `ClosedSurface` is a sphere with a number of handles and a number of crosscaps. It is drawn as an
outline with a hole for each handle, and the usual mark, a circle with a cross, for each crosscap.

The numbers of handles and crosscaps are the data, and the drawing has as many holes and marks as
they say (`ClosedSurface.holes_length`). The Euler characteristic is computed from them. The shape
of the lines is a convention: the outline of a surface in space is not computed.

## Main definitions

* `ClosedSurface`, `ClosedSurface.euler`, `sphere`, `torusSurface`, `genus`.
* `ClosedSurface.holes`, `marks`, `outline`, `meridian`, `longitude`: the lines.
* `ClosedSurface.draw`: the surface as an element of a picture.
-/

namespace PILean.Topology

open PILean.Picture

/-- A closed surface: a sphere with handles and crosscaps. -/
structure ClosedSurface where
  /-- The number of handles. -/
  handles : Nat
  /-- The number of crosscaps. -/
  crosscaps : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The sphere. -/
def sphere : ClosedSurface := ⟨0, 0⟩

/-- The orientable closed surface of genus `g`. -/
def genus (g : Nat) : ClosedSurface := ⟨g, 0⟩

/-- The torus. -/
def torusSurface : ClosedSurface := genus 1

/-- The connected sum of two surfaces. -/
instance : Add ClosedSurface := ⟨fun s t => ⟨s.handles + t.handles, s.crosscaps + t.crosscaps⟩⟩

namespace ClosedSurface

/-- True if the surface can be oriented. -/
def orientable (s : ClosedSurface) : Bool := s.crosscaps == 0

/-- The Euler characteristic, `2 - 2 g - k` for `g` handles and `k` crosscaps. -/
def euler (s : ClosedSurface) : Int := 2 - 2 * s.handles - s.crosscaps

/-- The surface in the list of the classification: a sphere with handles only, or with crosscaps
only. With a crosscap, a handle can be changed for two crosscaps. -/
def normal (s : ClosedSurface) : ClosedSurface :=
  if s.crosscaps = 0 then s else ⟨0, 2 * s.handles + s.crosscaps⟩

/-- The normal form has the same Euler characteristic, and it can be oriented when the surface
can. -/
theorem normal_euler (s : ClosedSurface) :
    s.normal.euler = s.euler ∧ s.normal.orientable = s.orientable := by
  simp only [normal, euler, orientable]
  split
  · simp
  · constructor
    · simp only [Int.natCast_add, Int.natCast_mul]; omega
    · next h =>
      have h' : 2 * s.handles + s.crosscaps ≠ 0 := by omega
      rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 h']

/-- The Euler characteristic of a connected sum. -/
theorem euler_add (s t : ClosedSurface) : (s + t).euler = s.euler + t.euler - 2 := by
  change (2 - 2 * ((s.handles + t.handles : Nat) : Int) - ((s.crosscaps + t.crosscaps : Nat) : Int))
    = _
  simp only [euler, Int.natCast_add]
  omega

/-! ### The lines -/

/-- The number of lobes of the drawing: one for each handle and each crosscap. -/
def lobes (s : ClosedSurface) : Nat := s.handles + s.crosscaps

/-- The abscissa of the middle of the lobe number `i` of `m`. -/
def lobeAt (m i : Nat) : Rat := (12 / 5) * ((i : Rat) - ((m : Rat) - 1) / 2)

/-- The outline: a circle for the sphere, and else a closed curve with a waist between two lobes. -/
def outline (s : ClosedSurface) : Strand :=
  let m := s.lobes
  if m = 0 then .loop [thru 1 0, thru 0 1, thru (-1) 0, thru 0 (-1)]
  else
    let x := fun i => lobeAt m i
    let left := x 0 - 8 / 5
    let right := x (m - 1) + 8 / 5
    let top := (List.range m).reverse.flatMap fun i =>
      thru (x i) 1 (some (-1, 0)) ::
        if i = 0 then [] else [thru (x i - 6 / 5) (4 / 5) (some (-1, 0))]
    let bottom := (List.range m).flatMap fun i =>
      thru (x i) (-1) (some (1, 0)) ::
        if i + 1 = m then [] else [thru (x i + 6 / 5) (-4 / 5) (some (1, 0))]
    .loop (thru right 0 (some (0, 1)) :: top ++ thru left 0 (some (0, -1)) :: bottom)

/-- The two lines of a hole with the middle `(x, 0)`: the lower one, and the upper one, whose ends
are on the lower one. -/
def hole (x : Rat) : Strand × Strand :=
  (.arc [thru (x - 31 / 50) (1 / 8), thru (x - 23 / 50) (-1 / 40), thru x (-1 / 5),
      thru (x + 23 / 50) (-1 / 40), thru (x + 31 / 50) (1 / 8)],
    .arc [thru (x - 23 / 50) (-1 / 40), thru x (17 / 100), thru (x + 23 / 50) (-1 / 40)])

/-- The holes of the handles, from the left. -/
def holes (s : ClosedSurface) : List (Strand × Strand) :=
  (List.range s.handles).map fun i => hole (lobeAt s.lobes i)

/-- The middles of the marks of the crosscaps, on the right of the handles. -/
def marks (s : ClosedSurface) : List QPoint :=
  (List.range s.crosscaps).map fun i => (lobeAt s.lobes (s.handles + i), 0)

/-- There is one hole for each handle and one mark for each crosscap. -/
theorem holes_length (s : ClosedSurface) :
    s.holes.length = s.handles ∧ s.marks.length = s.crosscaps := by
  simp [holes, marks]

/-- The meridian of the handle number `i`, round its tube below the hole: the half in front, and the
half behind. -/
def meridian (s : ClosedSurface) (i : Nat) : Strand × Strand :=
  let x := lobeAt s.lobes i
  (.arc [thru x (-1 / 5) (some (-1, -1 / 2)), thru (x - 3 / 20) (-3 / 5) (some (0, -1)),
      thru x (-1) (some (1, -1 / 2))],
    .arc [thru x (-1 / 5) (some (1, -1 / 2)), thru (x + 3 / 20) (-3 / 5) (some (0, -1)),
      thru x (-1) (some (-1, -1 / 2))])

/-- The longitude of the handle number `i`, an ellipse round its hole. It crosses the meridian one
time. -/
def longitude (s : ClosedSurface) (i : Nat) : List Cubic :=
  let c : QPoint := (lobeAt s.lobes i, 0)
  Cubic.half c (1, 0) (0, 1 / 2) ++ Cubic.half c (-1, 0) (0, -1 / 2)

section Draw

variable {K : Type} [Scalar K]

/-- The line of a strand that crosses nothing. -/
def lineOf (s : Strand) : Elem K := Picture.draw (Cubic.path s.curves s.closed)

/-- The region of the surface on the page: the outline without the openings of the holes. -/
def region (s : ClosedSurface) : Picture.Path (Coord K) :=
  let part := fun (zs : List Cubic) => match (Cubic.path zs : Picture.Path (Coord K)) with
    | .segs ss _ => ss
    | _ => []
  .segs (part s.outline.curves ++ s.holes.flatMap fun (low, up) =>
    part ((low.curves.drop 1).dropLast ++ up.curves.reverse.map Cubic.reverse)) .evenOdd

/-- The surface as an element of a picture. Its lobes are 2 units high and `12 / 5` units wide.

* `curves` draws a meridian and a longitude of each handle, in the first two accents. The half of a
  meridian behind the surface is dashed.
* `tint` tints the surface. -/
def draw (s : ClosedSurface) (curves : Bool := false) (tint : Option Ink := none) : Elem K :=
  let ground : List (Elem K) := match tint with
    | some i => [fill s.region i]
    | none => []
  let equator : List (Elem K) := if s.lobes = 0 then
      [Picture.draw (Cubic.path (Cubic.half (0, 0) (-1, 0) (0, -3 / 10))) |>.thin,
        Picture.draw (Cubic.path (Cubic.half (0, 0) (-1, 0) (0, 3 / 10))) |>.thin |>.dashed]
    else []
  let openings := s.holes.flatMap fun (low, up) => [lineOf low, lineOf up]
  let crosses := s.marks.flatMap fun (x, y) =>
    let r : Rat := 7 / 20
    let h := r * (12 / 17)
    [withReduced ((x, y), (x + r, y)) fun (p, q) => circle (pt p) (pt q),
      line (x - h, y - h) (x + h, y + h), line (x - h, y + h) (x + h, y - h)]
  let loops := if curves then (List.range s.handles).flatMap fun i =>
      let (front, back) := s.meridian i
      [lineOf front |>.accent 0, lineOf back |>.accent 0 |>.dashed,
        Picture.draw (Cubic.path (s.longitude i) true) |>.accent 1]
    else []
  .scope { style := { width := some (11 / 10), cap := some .round } }
    (ground ++ [lineOf s.outline] ++ equator ++ openings ++ crosses ++ loops)

end Draw

end ClosedSurface

end PILean.Topology
