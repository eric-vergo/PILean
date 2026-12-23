/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Build
import PILean.Picture.Lawful
import PILean.Picture.Resolve

/-!
# Panels: figures side by side on one canvas

A panel is a list of elements with a name and a box. `panel "name" x` makes one from any figure
`x` that has an instance of `ToPanel`; `Panel.row`, `Panel.column` and `Panel.inset` place panels
by their boxes; `Panel.add` draws elements over them, such as an arrow from one panel to another;
and `Panel.picture` ends the figure:

```
def fig : Picture Rat :=
  Panel.row [panel "left" [disk at(0, 0) 1 |>.named "c"],
             panel "right" [rect at(0, 0) at(2, 1) |>.named "r"]]
    |>.add [arrow "left.box-e" "right.box-w"]
    |>.picture
```

The result is a `Picture K` like any other: a panel in it is a scope with the name of the panel,
so the element `r` of the panel `right` is `right.r`.

## The box

The layout uses the boxes that the panels declare, which are exact, and not the sizes of the
texts, which are known only when the picture is drawn. So a place in a row does not depend on a
font. `Picture.crowded` (`PILean.Panel.Crowded`) tells which panels have ink that overlaps.

A panel with a name has nine named coordinates in front of its elements (`Panel.boxPoints`):
`box`, the center of its box, `box-n`, `box-e`, `box-s`, `box-w`, and the corners `box-ne`,
`box-se`, `box-sw`, `box-nw`. They draw nothing. An element of the panel with one of these names is
the problem `duplicateName`. A reference to a scope is a problem, so an arrow to a whole panel goes
to one of these points. A panel without a name, such as a row that is not an argument of `panel`,
adds no name, and has no such points.

The box of a list of elements (`Panel.boxOf`) is the box of the exact locations of its marks: a
circle or an ellipse counts as a rectangle that holds it; an arc, a bend and a curve by directions
count by their coordinates only; a named coordinate, a text and a location that is not an exact
world point do not count. An author who wants another box writes `{ panel "name" x with lo, hi }`.

## Main definitions

* `Panel`, `ToPanel`, `panel`.
* `Panel.boxOf`, `Panel.corner`, `Panel.boxPoints`, `Panel.elem`.
* `Panel.add`, `Panel.row`, `Panel.column`, `Panel.inset`, `Panel.scaled`, `Panel.picture`.
* `Panel.rowAt`, `Panel.columnAt`: the places of the panels of a row and of a column.

## Main results

* `Panel.row_getElem?`, `Panel.rowAt_succ`: panel `i` of a row is its scope moved to the abscissa
  `rowAt ps gap i`, one gap after the end of the panel before it.
* `Panel.column_getElem?`, `Panel.columnAt_succ`: the same for a column, from top to bottom.
* `Panel.placeAff_corner`: over the rationals, the map that places a panel at `c` with the scale
  `k` carries each point of its box to the same point of the box at `c` with `k` times the size.
* `Panel.insetScale_fits`, `Panel.insetScale_pos`: the scale of an inset makes it no wider and no
  higher than its box, and it is positive for a box of positive sides.
* `Panel.boxOf_holds`, `Panel.boxOf_holds_circle`, `Panel.boxOf_holds_ellipse`: the box of a list
  of elements holds each location that counts, and the circles and the ellipses.
-/

namespace PILean.Picture

open Vec

universe u

/-! ### Panels -/

/-- A figure with a box, to be placed beside others: elements in coordinates of their own, and the
corners of the box that the layout uses. -/
structure Panel (K : Type) where
  /-- The name: the name of element `a` of the panel is `name.a`. `""` is no name, and the
  elements then keep their names. -/
  name : String
  /-- The elements. -/
  body : List (Elem K)
  /-- The lower left corner of the box. -/
  lo : K × K
  /-- The upper right corner of the box. -/
  hi : K × K
  deriving DecidableEq, Repr

/-- The figures of the type `α` that can be a panel, in a picture over the numbers `K`. -/
class ToPanel (α : Type u) (K : outParam Type) where
  /-- The panel of a figure, with a name. -/
  toPanel : String → α → Panel K

/-- The panel `name` of the figure `x`: a list of elements, another panel, or a figure of a kind
with an instance of `ToPanel`. -/
def panel {α : Type u} {K : Type} [ToPanel α K] (name : String) (x : α) : Panel K :=
  ToPanel.toPanel name x

/-- A panel under another name. -/
instance {K : Type} : ToPanel (Panel K) K := ⟨fun name p => { p with name }⟩

/-- The element marked with the text `text` of a modifier that does not apply to it, or of a fault
(`Leaf.fault`): a problem of the picture. -/
def Elem.refuse {K : Type} (text : String) : Elem K → Elem K
  | .leaf l => .leaf (.misused text l)
  | .scope s body => scopeMisused text s body

namespace Panel

variable {K : Type} [Scalar K]

/-! ### The box of a list of elements -/

/-- The lesser of two numbers. -/
def Impl.least (a b : K) : K := if klt b a then b else a

/-- The greater of two numbers. -/
def Impl.greatest (a b : K) : K := if klt a b then b else a

/-- The absolute value of a number. -/
def Impl.size (a : K) : K := if Scalar.pos a then a else -a

/-- The box `b` made larger to hold the point `p`. -/
def Impl.hold (b : (K × K) × (K × K)) (p : K × K) : (K × K) × (K × K) :=
  ((Impl.least b.1.1 p.1, Impl.least b.1.2 p.2),
    (Impl.greatest b.2.1 p.1, Impl.greatest b.2.2 p.2))

/-- The least box that holds the points, as its lower left and its upper right corner; the origin
for no point. -/
def Impl.hull : List (K × K) → (K × K) × (K × K)
  | [] => (origin, origin)
  | p :: ps => ps.foldl Impl.hold (p, p)

/-- Two opposite corners of a box about `o` that holds the ellipse with the conjugate radii `u` and
`v`: its half sides are the sums of the sizes of the coordinates of `u` and `v`. The least box needs
a square root. -/
def Impl.spread (o u v : K × K) : List (K × K) :=
  let r := (Impl.size u.1 + Impl.size v.1, Impl.size u.2 + Impl.size v.2)
  [vsub o r, vadd o r]

/-- The points of a segment that count for a box: its exact world points, and for a circle or an
ellipse of such points two corners of a box that holds it. -/
def Impl.segBounds (s : Seg (SLoc K)) : List (K × K) :=
  s.coords.filterMap SLoc.world? ++
  match s with
  | .circle o c _ =>
    match o.world?, c.world? with
    | some o, some c => Impl.spread o (vsub c o) (vperp (vsub c o))
    | _, _ => []
  | .ellipse o a b =>
    match o.world?, a.world?, b.world? with
    | some o, some a, some b => Impl.spread o (vsub a o) (vsub b o)
    | _, _, _ => []
  | _ => []

/-- The points of a path that count for a box. -/
def Impl.pathBounds : Path (SLoc K) → List (K × K)
  | .segs ss _ => ss.flatMap Impl.segBounds
  | .ofName _ => []
  | .op _ p q => pathBounds p ++ pathBounds q

/-- The points of the shape of a mark that count for a box. -/
def Impl.shapeBounds {B : Type} : Mark.ShapeOf (SPos K) B K → List (K × K)
  | .path p => Impl.pathBounds p
  | s => s.locs.filterMap SLoc.world?

/-- The box of a list of elements, as its lower left and its upper right corner: the least box that
holds the exact world points of its marks, and a rectangle around each circle and each ellipse. The
box is the origin when no mark has such a point. -/
def boxOf (es : List (Elem K)) : (K × K) × (K × K) :=
  Impl.hull (({ elems := es } : Picture K).plan.marks.flatMap fun m => Impl.shapeBounds m.shape)

/-- A list of elements is a panel with the box `Panel.boxOf`. As a default instance of a priority
above that of the numerals, it gives the numerals of a list written in place,
`panel "a" [segment at(0, 0) at(1, 1)]`, the field of the picture. -/
@[default_instance 200]
instance : ToPanel (List (Elem K)) K where
  toPanel name body := let b := boxOf body; { name, body, lo := b.1, hi := b.2 }

/-! ### A panel as an element -/

/-- The width and the height of the box. -/
def size (p : Panel K) : K × K := vsub p.hi p.lo

/-- The point of the box at the fractions `sx` of its width and `sy` of its height. -/
def corner (p : Panel K) (sx sy : Rat) : K × K :=
  (p.lo.1 + Scalar.ofRat sx * p.size.1, p.lo.2 + Scalar.ofRat sy * p.size.2)

/-- The names of the points of a box, each with its fractions of the width and of the height. -/
def boxNames : List (String × Rat × Rat) :=
  [("box", 1 / 2, 1 / 2), ("box-n", 1 / 2, 1), ("box-e", 1, 1 / 2), ("box-s", 1 / 2, 0),
    ("box-w", 0, 1 / 2), ("box-ne", 1, 1), ("box-se", 1, 0), ("box-sw", 0, 0), ("box-nw", 0, 1)]

/-- The points of the box as named coordinates: `box`, the center, and the points of its border by
their directions, from `box-n` to `box-nw`. -/
def boxPoints (p : Panel K) : List (Elem K) :=
  boxNames.map fun (n, sx, sy) => coord n (.pt (p.corner sx sy))

/-- The panel as one element: the scope with its name, the points of its box and its elements. A
panel without a name is a scope without a name and without the points of the box. -/
def elem (p : Panel K) : Elem K :=
  if p.name.isEmpty then scope p.body else scope (p.boxPoints ++ p.body) |>.named p.name

omit [Scalar K] in
/-- The panel with the elements `es` drawn after its own. The box does not change. An element that
links two panels of a row or a column is added to the row or the column. -/
def add (p : Panel K) (es : List (Elem K)) : Panel K := { p with body := p.body ++ es }

/-- The steps that scale a box with the lower left corner `lo` by `k` and put that corner at `c`.
There is no step when nothing changes, so the elements can then name elements before the panel. -/
def Impl.placeSteps (lo c : K × K) (k : K) : List (Xform.Step K) :=
  if keq k (Scalar.ofRat 1) then
    if veq c lo then [] else [.shift (vsub c lo)]
  else [.shift (vneg lo), .scale k k, .shift c]

/-- The panel as one element, scaled by `k`, with the lower left corner of its box at `c`. -/
def placed (p : Panel K) (c : K × K) (k : K := Scalar.ofRat 1) : Elem K :=
  p.elem.xform ⟨Impl.placeSteps p.lo c k⟩

/-! ### Rows and columns -/

/-- The panels from the abscissa `x` on, each in the middle of the height `h`. -/
def Impl.rowFrom (gap : Rat) (h : K) : K → List (Panel K) → List (Elem K)
  | _, [] => []
  | x, p :: ps =>
    p.placed (x, Scalar.ofRat (1 / 2) * (h - p.size.2)) ::
      rowFrom gap h (x + p.size.1 + Scalar.ofRat gap) ps

/-- The abscissa of the left side of the box of panel `i` in a row. -/
def rowAt (ps : List (Panel K)) (gap : Rat) (i : Nat) : K :=
  (ps.take i).foldl (fun x p => x + p.size.1 + Scalar.ofRat gap) (Scalar.ofRat 0)

/-- The greatest height of the boxes: the height of a row. -/
def rowHeight (ps : List (Panel K)) : K :=
  ps.foldl (fun h p => Impl.greatest h p.size.2) (Scalar.ofRat 0)

/-- The panels from left to right, `gap` units of the picture between their boxes, each in the
middle of the height of the row. The row has no name (`panel` gives one), and the lower left corner
of its box is the origin. -/
def row (ps : List (Panel K)) (gap : Rat := 1) : Panel K where
  name := ""
  body := Impl.rowFrom gap (rowHeight ps) (Scalar.ofRat 0) ps
  lo := origin
  hi := (if ps.isEmpty then Scalar.ofRat 0 else rowAt ps gap ps.length - Scalar.ofRat gap,
    rowHeight ps)

/-- The panels from top to bottom, each in the middle of the width `w`, the last on the axis of the
abscissas, and the ordinate one gap above the first. -/
def Impl.columnFrom (gap : Rat) (w : K) : List (Panel K) → K × List (Elem K)
  | [] => (Scalar.ofRat 0, [])
  | p :: ps =>
    let (y, es) := columnFrom gap w ps
    (y + p.size.2 + Scalar.ofRat gap,
      p.placed (Scalar.ofRat (1 / 2) * (w - p.size.1), y) :: es)

/-- The ordinate one gap above the panels `ps` of a column that ends with them. -/
def Impl.columnTop (gap : Rat) (ps : List (Panel K)) : K :=
  ps.foldr (fun p y => y + p.size.2 + Scalar.ofRat gap) (Scalar.ofRat 0)

/-- The ordinate of the lower side of the box of panel `i` in a column. -/
def columnAt (ps : List (Panel K)) (gap : Rat) (i : Nat) : K := Impl.columnTop gap (ps.drop (i + 1))

/-- The greatest width of the boxes: the width of a column. -/
def columnWidth (ps : List (Panel K)) : K :=
  ps.foldl (fun w p => Impl.greatest w p.size.1) (Scalar.ofRat 0)

/-- The panels from top to bottom, `gap` units of the picture between their boxes, each in the
middle of the width of the column. The column has no name (`panel` gives one), and the lower left
corner of its box is the origin. -/
def column (ps : List (Panel K)) (gap : Rat := 1) : Panel K :=
  let (y, body) := Impl.columnFrom gap (columnWidth ps) ps
  { name := "", body, lo := origin
    hi := (columnWidth ps, if ps.isEmpty then Scalar.ofRat 0 else y - Scalar.ofRat gap) }

/-! ### Insets, scales and the picture -/

/-- The greatest scale at which a box of the size `s` is not larger than a box of the size `t`. A
side of `s` that is not positive has no part in it, and the scale is 1 when neither has. -/
def insetScale (s t : K × K) : K :=
  if Scalar.pos s.1 then
    if Scalar.pos s.2 then Impl.least (t.1 / s.1) (t.2 / s.2) else t.1 / s.1
  else if Scalar.pos s.2 then t.2 / s.2 else Scalar.ofRat 1

/-- The text in the problem `misused` of an inset whose box has no room for it. -/
def insetText : String :=
  Leaf.fault "its box for the inset has no size (give the lower left corner, then the upper right \
    one)"

/-- The text in the problem `misused` of a panel that is scaled by a number that is not positive. -/
def scaleText : String := Leaf.fault "it is scaled by a number that is not positive"

/-- The panel with `inner` drawn after its elements, scaled by one factor to fit the box from the
lower left corner `lo` to the upper right corner `hi`, and centered in it. Texts, line widths and
tips keep their sizes on the page. A box without room, such as one whose corners are in the other
order, is the problem `misused` (`Panel.insetText`). A scale below `Hide.minScale` is a feature that
can hide a mark (`Picture.hidden`): give the inner figure a smaller size instead. -/
def inset (p inner : Panel K) (lo hi : K × K) : Panel K :=
  let t := vsub hi lo
  let k := insetScale inner.size t
  let c := vadd lo (vsmul (Scalar.ofRat (1 / 2)) (vsub t (vsmul k inner.size)))
  let z : K := Scalar.ofRat 0
  let e := inner.placed c k
  p.add [if klt t.1 z || klt t.2 z || !Scalar.pos k then e.refuse insetText else e]

/-- The panel with its elements and its box scaled by the positive number `k` about the origin of
its coordinates. Texts, line widths and tips keep their sizes on the page. Another number is the
problem `misused` (`Panel.scaleText`). -/
def scaled (p : Panel K) (k : K) : Panel K :=
  let e := scope p.body |>.scale k
  { p with body := [if Scalar.pos k then e else e.refuse scaleText]
           lo := vsmul k p.lo, hi := vsmul k p.hi }

/-- The picture of the panel, `width` points wide. The names of the elements of a panel without a
name are at the top of the picture. -/
def picture (p : Panel K) (width : Rat := 360) (title : String := "") : Picture K :=
  { elems := if p.name.isEmpty then p.body else [p.elem], width, title }

/-! ### Where the panels of a row and of a column are -/

/-- The box of a panel of a row starts one gap after the end of the box before it. -/
theorem rowAt_succ (ps : List (Panel K)) (gap : Rat) (i : Nat) (p : Panel K)
    (h : ps[i]? = some p) :
    rowAt ps gap (i + 1) = rowAt ps gap i + p.size.1 + Scalar.ofRat gap := by
  simp [rowAt, List.take_add_one, h, List.foldl_append]

/-- The first panel of a row starts at the origin. -/
@[simp] theorem rowAt_zero (ps : List (Panel K)) (gap : Rat) :
    rowAt ps gap 0 = Scalar.ofRat 0 := rfl

/-- Element `i` of a row that starts at the abscissa `x` with the height `h` is panel `i`, placed
after the panels before it and their gaps, at half the height that it leaves free. -/
theorem Impl.rowFrom_getElem? (gap : Rat) (h : K) (ps : List (Panel K)) (x : K) (i : Nat) :
    (Impl.rowFrom gap h x ps)[i]? = ps[i]?.map fun p =>
      p.placed ((ps.take i).foldl (fun x p => x + p.size.1 + Scalar.ofRat gap) x,
        Scalar.ofRat (1 / 2) * (h - p.size.2)) := by
  induction ps generalizing x i with
  | nil => simp [Impl.rowFrom]
  | cons q ps ih =>
    cases i with
    | zero => simp [Impl.rowFrom]
    | succ i => simp [Impl.rowFrom, ih]

/-- Element `i` of a row is panel `i`, with the lower left corner of its box at the abscissa
`rowAt ps gap i` and at half the height that it leaves free. -/
theorem row_getElem? (ps : List (Panel K)) (gap : Rat) (i : Nat) :
    (row ps gap).body[i]? = ps[i]?.map fun p =>
      p.placed (rowAt ps gap i, Scalar.ofRat (1 / 2) * (rowHeight ps - p.size.2)) :=
  Impl.rowFrom_getElem? ..

/-- The box of a panel of a column ends one gap below the start of the box before it. -/
theorem columnAt_succ (ps : List (Panel K)) (gap : Rat) (i : Nat) (p : Panel K)
    (h : ps[i + 1]? = some p) :
    columnAt ps gap i = columnAt ps gap (i + 1) + p.size.2 + Scalar.ofRat gap := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  unfold columnAt
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- The first part of `columnFrom` is the height that `columnTop` gives. -/
theorem Impl.columnFrom_fst (gap : Rat) (w : K) (ps : List (Panel K)) :
    (Impl.columnFrom gap w ps).1 = Impl.columnTop gap ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Impl.columnFrom, Impl.columnTop, ih]

/-- Element `i` of a column of the width `w` is panel `i`, at half the width that it leaves free and
at the ordinate `columnAt ps gap i`. -/
theorem Impl.columnFrom_getElem? (gap : Rat) (w : K) (ps : List (Panel K)) (i : Nat) :
    (Impl.columnFrom gap w ps).2[i]? = ps[i]?.map fun p =>
      p.placed (Scalar.ofRat (1 / 2) * (w - p.size.1), columnAt ps gap i) := by
  induction ps generalizing i with
  | nil => simp [Impl.columnFrom]
  | cons q ps ih =>
    cases i with
    | zero => simp [Impl.columnFrom, columnAt, Impl.columnFrom_fst]
    | succ i => simp [Impl.columnFrom, ih, columnAt]

/-- Element `i` of a column is panel `i`, with the lower left corner of its box at the ordinate
`columnAt ps gap i` and at half the width that it leaves free. -/
theorem column_getElem? (ps : List (Panel K)) (gap : Rat) (i : Nat) :
    (column ps gap).body[i]? = ps[i]?.map fun p =>
      p.placed (Scalar.ofRat (1 / 2) * (columnWidth ps - p.size.1), columnAt ps gap i) :=
  Impl.columnFrom_getElem? ..

/-! ### The map that places a panel -/

/-- The steps that place a panel have an affine map over the rationals (`none` is the identity), and
the map carries each point of the box of `p` to the point at the same fractions of the box with the
lower left corner `c` and `k` times the size. -/
theorem placeAff_corner (p : Panel Rat) (c : Rat × Rat) (k : Rat) :
    ∃ m : Option (Aff Rat), stepsAff (Impl.placeSteps p.lo c k) none none = (.ok m, none) ∧
      ∀ sx sy : Rat, (m.elim (p.corner sx sy) fun a => a.apply (p.corner sx sy)) =
        (c.1 + sx * (k * p.size.1), c.2 + sy * (k * p.size.2)) := by
  have hz (a b : Rat) : keq a b = true ↔ a = b := by
    show (a - b == 0) = true ↔ a = b
    rw [beq_iff_eq]; constructor <;> intro h <;> grind
  have hq (q : Rat) : (Scalar.ofRat q : Rat) = q := rfl
  unfold Impl.placeSteps
  split
  · next hk =>
    rw [hz, hq] at hk
    split
    · next hc =>
      simp only [veq, Bool.and_eq_true, hz] at hc
      exact ⟨none, rfl, fun sx sy => by simp [corner, hq, hk, hc.1, hc.2]⟩
    · exact ⟨_, rfl, fun sx sy => by
        simp only [Option.elim, corner, Aff.apply, vsub, one, zero, hq, hk]
        ext <;> grind⟩
  · exact ⟨_, rfl, fun sx sy => by
      simp only [Option.elim, corner, Aff.apply, Aff.comp, vneg, one, zero, hq]
      ext <;> grind⟩

/-- The scale of an inset is not too large: a box of positive sides, scaled, is no wider and no
higher than the box that it goes in. -/
theorem insetScale_fits (s t : Rat × Rat) (h1 : 0 < s.1) (h2 : 0 < s.2) :
    insetScale s t * s.1 ≤ t.1 ∧ insetScale s t * s.2 ≤ t.2 := by
  have hp {a : Rat} (h : 0 < a) : Scalar.pos a = true := decide_eq_true h
  have hc {a b : Rat} (h : 0 < b) : a / b * b = a := Rat.div_mul_cancel (by grind)
  simp only [insetScale, hp h1, hp h2, ite_true, Impl.least]
  split
  · next h =>
    have h : t.2 / s.2 < t.1 / s.1 := by
      have := of_decide_eq_true h; grind
    refine ⟨?_, by rw [hc h2]; exact Rat.le_refl⟩
    have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) (Rat.le_of_lt h1)
    rwa [hc h1] at this
  · next h =>
    have h : t.1 / s.1 ≤ t.2 / s.2 := by
      have : ¬ 0 < t.1 / s.1 - t.2 / s.2 := fun h' => h (decide_eq_true h')
      grind
    refine ⟨by rw [hc h1]; exact Rat.le_refl, ?_⟩
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt h2)
    rwa [hc h2] at this

/-- The scale of an inset in a box of positive sides is positive, whatever the inner panel: the
inset is not turned over. `Panel.inset` refuses a scale that is not positive. -/
theorem insetScale_pos (s t : Rat × Rat) (h1 : 0 < t.1) (h2 : 0 < t.2) : 0 < insetScale s t := by
  have hd {a b : Rat} (ha : 0 < a) (hb : Scalar.pos b = true) : 0 < a / b := by
    have hb : 0 < b := of_decide_eq_true hb
    rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.2 hb)
  unfold insetScale Impl.least
  split
  · next h =>
    split
    · next h' =>
      split
      · exact hd h2 h'
      · exact hd h1 h
    · exact hd h1 h
  · split
    · next h' => exact hd h2 h'
    · exact (by decide : (0 : Rat) < 1)

/-! ### What the box of a list of elements holds -/

/-- The point `q` is in the box `b`, given by its lower left and its upper right corner. -/
def Holds (b : (Rat × Rat) × (Rat × Rat)) (q : Rat × Rat) : Prop :=
  b.1.1 ≤ q.1 ∧ b.1.2 ≤ q.2 ∧ q.1 ≤ b.2.1 ∧ q.2 ≤ b.2.2

/-- The box `b` extended to the point `p` holds `p` and every point that `b` holds. -/
theorem Impl.holds_hold (b : (Rat × Rat) × (Rat × Rat)) (p : Rat × Rat) :
    Holds (Impl.hold b p) p ∧ ∀ q, Holds b q → Holds (Impl.hold b p) q := by
  have hl (a b : Rat) : Impl.least a b ≤ a ∧ Impl.least a b ≤ b := by
    unfold Impl.least
    split
    · next h => have : 0 < a - b := of_decide_eq_true h; constructor <;> grind
    · next h =>
      have : ¬ 0 < a - b := fun h' => h (decide_eq_true h'); constructor <;> grind
  have hg (a b : Rat) : a ≤ Impl.greatest a b ∧ b ≤ Impl.greatest a b := by
    unfold Impl.greatest
    split
    · next h => have : 0 < b - a := of_decide_eq_true h; constructor <;> grind
    · next h =>
      have : ¬ 0 < b - a := fun h' => h (decide_eq_true h'); constructor <;> grind
  have h1 := hl b.1.1 p.1
  have h2 := hl b.1.2 p.2
  have h3 := hg b.2.1 p.1
  have h4 := hg b.2.2 p.2
  refine ⟨⟨h1.2, h2.2, h3.2, h4.2⟩, fun q hq => ?_⟩
  obtain ⟨q1, q2, q3, q4⟩ := hq
  exact ⟨Rat.le_trans h1.1 q1, Rat.le_trans h2.1 q2, Rat.le_trans q3 h3.1, Rat.le_trans q4 h4.1⟩

/-- A box extended to each point of a list holds the points that it held before and the points of
the list. -/
theorem Impl.holds_foldl (ps : List (Rat × Rat)) (b : (Rat × Rat) × (Rat × Rat)) :
    (∀ q, Holds b q → Holds (ps.foldl Impl.hold b) q) ∧
      ∀ q ∈ ps, Holds (ps.foldl Impl.hold b) q := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := ih (Impl.hold b p)
    obtain ⟨h3, h4⟩ := Impl.holds_hold b p
    refine ⟨fun q hq => h1 q (h4 q hq), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1 _ h3
    · exact h2 q hq

/-- The hull box of a list of points holds each point of the list. -/
theorem Impl.holds_hull {ps : List (Rat × Rat)} {q : Rat × Rat} (h : q ∈ ps) :
    Holds (Impl.hull ps) q := by
  cases ps with
  | nil => cases h
  | cons p ps =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (Impl.holds_foldl ps _).1 _ ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    · exact (Impl.holds_foldl ps _).2 _ h

/-- A box that holds two opposite corners holds the box between them. -/
theorem Impl.Holds.between {b : (Rat × Rat) × (Rat × Rat)} {l h q : Rat × Rat} (hl : Holds b l)
    (hh : Holds b h) (hq : Holds (l, h) q) : Holds b q :=
  ⟨Rat.le_trans hl.1 hq.1, Rat.le_trans hl.2.1 hq.2.1, Rat.le_trans hq.2.2.1 hh.2.2.1,
    Rat.le_trans hq.2.2.2 hh.2.2.2⟩

/-- The two corners of `Impl.spread` hold the parallelogram around the ellipse. -/
theorem Impl.holds_spread {b : (Rat × Rat) × (Rat × Rat)} {o u v : Rat × Rat} {x y : Rat}
    (h : ∀ q ∈ Impl.spread o u v, Holds b q) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    Holds b (o.1 + x * u.1 + y * v.1, o.2 + x * u.2 + y * v.2) := by
  have hs (x a : Rat) (hx : -1 ≤ x ∧ x ≤ 1) : -Impl.size a ≤ x * a ∧ x * a ≤ Impl.size a := by
    have pos (a : Rat) (ha : 0 ≤ a) : -a ≤ x * a ∧ x * a ≤ a := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hx.1 ha
      have h2 := Rat.mul_le_mul_of_nonneg_right hx.2 ha
      constructor <;> grind
    unfold Impl.size
    split
    · next h => exact pos a (Rat.le_of_lt (of_decide_eq_true h))
    · next h =>
      have : ¬ 0 < a := fun h' => h (decide_eq_true h')
      have := pos (-a) (by grind)
      constructor <;> grind
  have h1 := hs x u.1 hx
  have h2 := hs x u.2 hx
  have h3 := hs y v.1 hy
  have h4 := hs y v.2 hy
  refine Impl.Holds.between (h _ (List.mem_cons_self ..))
    (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?_
  simp only [Holds, vsub, vadd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Each exact world point among the coordinates of a path is one of the points that bound the path.
-/
theorem Impl.pathBounds_coords (p : Path (SLoc Rat)) {l : SLoc Rat} (hl : l ∈ p.coords)
    {w : Rat × Rat} (hw : l.world? = some w) : w ∈ Impl.pathBounds p := by
  induction p with
  | segs ss r =>
    obtain ⟨s, hs, hl⟩ := List.mem_flatMap.1 hl
    exact List.mem_flatMap.2 ⟨s, hs, List.mem_append_left _ (List.mem_filterMap.2 ⟨l, hl, hw⟩)⟩
  | ofName n => cases hl
  | op o p q hp hq =>
    rcases List.mem_append.1 hl with hl | hl
    · exact List.mem_append_left _ (hp hl)
    · exact List.mem_append_right _ (hq hl)

/-- The box of a list of elements holds every exact world point of its marks. -/
theorem boxOf_holds (es : List (Elem Rat)) {m : PMark Rat}
    (hm : m ∈ ({ elems := es } : Picture Rat).plan.marks) {l : SLoc Rat} (hl : l ∈ m.shape.locs)
    {w : Rat × Rat} (hw : l.world? = some w) : Holds (boxOf es) w := by
  refine Impl.holds_hull (List.mem_flatMap.2 ⟨m, hm, ?_⟩)
  have other : w ∈ m.shape.locs.filterMap SLoc.world? := List.mem_filterMap.2 ⟨l, hl, hw⟩
  revert hl other
  cases m.shape with
  | path p => exact fun hl _ => Impl.pathBounds_coords p hl hw
  | _ => exact fun _ other => other

/-- The box of a list of elements holds the points that bound each segment of a path among its
marks. -/
theorem Impl.boxOf_holds_seg (es : List (Elem Rat)) {m : PMark Rat}
    (hm : m ∈ ({ elems := es } : Picture Rat).plan.marks) {ss : List (Seg (SLoc Rat))}
    {r : FillRule} (hp : m.shape = .path (.segs ss r)) {s : Seg (SLoc Rat)} (hs : s ∈ ss)
    {q : Rat × Rat} (hq : q ∈ Impl.segBounds s) : Holds (boxOf es) q :=
  Impl.holds_hull (List.mem_flatMap.2 ⟨m, hm, by
    rw [hp]; exact List.mem_flatMap.2 ⟨s, hs, hq⟩⟩)

/-- The box of a list of elements holds each ellipse of exact points: with the center `o` and the
conjugate radii to `a` and to `b`, it holds `o + x (a - o) + y (b - o)` for `x` and `y` from -1 to
1. The points of the ellipse are those with `x² + y² = 1`. -/
theorem boxOf_holds_ellipse (es : List (Elem Rat)) {m : PMark Rat}
    (hm : m ∈ ({ elems := es } : Picture Rat).plan.marks) {ss : List (Seg (SLoc Rat))}
    {r : FillRule} (hp : m.shape = .path (.segs ss r)) {o a b : SLoc Rat}
    (hs : .ellipse o a b ∈ ss) {o' a' b' : Rat × Rat} (ho : o.world? = some o')
    (ha : a.world? = some a') (hb : b.world? = some b') {x y : Rat} (hx : -1 ≤ x ∧ x ≤ 1)
    (hy : -1 ≤ y ∧ y ≤ 1) :
    Holds (boxOf es) (o'.1 + x * (a'.1 - o'.1) + y * (b'.1 - o'.1),
      o'.2 + x * (a'.2 - o'.2) + y * (b'.2 - o'.2)) :=
  Impl.holds_spread (u := vsub a' o') (v := vsub b' o') (fun q hq =>
    Impl.boxOf_holds_seg es hm hp hs
      (List.mem_append_right _ (by simpa [ho, ha, hb] using hq))) hx hy

/-- The box of a list of elements holds each circle of exact points: with the center `o` and the
vector `d` to the point that the circle goes through, it holds `o + x d + y d'` for `x` and `y` from
-1 to 1, where `d'` is `d` turned a quarter turn. The points of the circle are those with
`x² + y² = 1`. -/
theorem boxOf_holds_circle (es : List (Elem Rat)) {m : PMark Rat}
    (hm : m ∈ ({ elems := es } : Picture Rat).plan.marks) {ss : List (Seg (SLoc Rat))}
    {r : FillRule} (hp : m.shape = .path (.segs ss r)) {o c : SLoc Rat} {ccw : Bool}
    (hs : .circle o c ccw ∈ ss) {o' c' : Rat × Rat} (ho : o.world? = some o')
    (hc : c.world? = some c') {x y : Rat} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    Holds (boxOf es) (o'.1 + x * (c'.1 - o'.1) + y * -(c'.2 - o'.2),
      o'.2 + x * (c'.2 - o'.2) + y * (c'.1 - o'.1)) :=
  Impl.holds_spread (u := vsub c' o') (v := vperp (vsub c' o')) (fun q hq =>
    Impl.boxOf_holds_seg es hm hp hs (List.mem_append_right _ (by simpa [ho, hc] using hq))) hx hy

end Panel

end PILean.Picture
