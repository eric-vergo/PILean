/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Basic
import PILean.Exact.Algebraic

/-!
# Venn diagrams of set expressions

A `SetExpr` is made from sets by union, intersection, difference and complement. Its Venn diagram
shades the regions of its points:

```
open scoped PILean.Logic.SetExpr

venn ["A", "B", "C"] (.set 0 ⊓ (.set 1 ⊔ .set 2))
```

The circles of two or three sets stand so that all their points of intersection are in ℚ(√3). Thus
the boundary of the shaded region is exact: its arcs are those between a region that is shaded and
one that is not.

A Venn diagram is a proof: two expressions of at most three sets that shade the same regions are the
same set for all choices of the sets, and the other way round (`SetExpr.regions_eq_iff`). So
`e.regions 3 = f.regions 3`, which the kernel decides, proves an identity.

| Part | Name |
|---|---|
| the shaded region | `region` |
| the circle of set `i` | `set0`, … |
| the name of set `i` | `name0`, … |
| a text in a region | `cell0`, … |
| the rectangle of all points | `all` |

## Main definitions

* `SetExpr`, `SetExpr.Mem`, `SetExpr.regions`.
* `venn`, `vennPicture`, `Venn.sides`, `Venn.boundary`.

## Main results

* `SetExpr.regions_eq_iff`.
-/

namespace PILean.Logic

open PILean.Picture PILean.Picture.Vec PILean.Topology PILean.Exact
open PILean.Algebra (refusal)

/-- An expression of sets, which are counted from 0. -/
inductive SetExpr where
  /-- Set number `i`. -/
  | set (i : Nat)
  /-- The empty set. -/
  | empty
  /-- The set of all points. -/
  | univ
  /-- The complement. -/
  | compl (e : SetExpr)
  /-- The intersection. -/
  | inter (e f : SetExpr)
  /-- The union. -/
  | union (e f : SetExpr)
  /-- The difference: the points of `e` that are not in `f`. -/
  | diff (e f : SetExpr)
  /-- The symmetric difference: the points of exactly one of the two. -/
  | symmDiff (e f : SetExpr)
  deriving DecidableEq, Repr, Inhabited

namespace SetExpr

@[inherit_doc] scoped infixl:70 " ⊓ " => SetExpr.inter
@[inherit_doc] scoped infixl:65 " ⊔ " => SetExpr.union
@[inherit_doc] scoped infixl:70 " ∖ " => SetExpr.diff
@[inherit_doc] scoped infixl:65 " ∆ " => SetExpr.symmDiff
@[inherit_doc] scoped postfix:max "ᶜ" => SetExpr.compl

/-- True if a point is in the set of the expression, when `s i` says if it is in set `i`. -/
def eval (s : Nat → Bool) : SetExpr → Bool
  | .set i => s i
  | .empty => false
  | .univ => true
  | .compl e => !e.eval s
  | .inter e f => e.eval s && f.eval s
  | .union e f => e.eval s || f.eval s
  | .diff e f => e.eval s && !f.eval s
  | .symmDiff e f => e.eval s != f.eval s

/-- The property that `x` is in the set of the expression, for the sets `S`. -/
def Mem {α : Type} (S : Nat → α → Prop) (x : α) : SetExpr → Prop
  | .set i => S i x
  | .empty => False
  | .univ => True
  | .compl e => ¬ e.Mem S x
  | .inter e f => e.Mem S x ∧ f.Mem S x
  | .union e f => e.Mem S x ∨ f.Mem S x
  | .diff e f => e.Mem S x ∧ ¬ f.Mem S x
  | .symmDiff e f => ¬ (e.Mem S x ↔ f.Mem S x)

/-- The property that the expression has only the first `n` sets. -/
def Below (n : Nat) : SetExpr → Prop
  | .set i => i < n
  | .empty | .univ => True
  | .compl e => e.Below n
  | .inter e f | .union e f | .diff e f | .symmDiff e f => e.Below n ∧ f.Below n

/-- The decision of `Below`. -/
def decideBelow (n : Nat) : (e : SetExpr) → Decidable (e.Below n)
  | .set i => inferInstanceAs (Decidable (i < n))
  | .empty | .univ => inferInstanceAs (Decidable True)
  | .compl e => decideBelow n e
  | .inter e f | .union e f | .diff e f | .symmDiff e f =>
    have := decideBelow n e
    have := decideBelow n f
    inferInstanceAs (Decidable (e.Below n ∧ f.Below n))

instance (n : Nat) (e : SetExpr) : Decidable (e.Below n) := decideBelow n e

/-- All regions of a diagram of `n` sets: for each set, true if the region is inside it. -/
def allRegions : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allRegions n).flatMap fun r => [r ++ [false], r ++ [true]]

/-- True if a point in the region `r` is in set `i`. -/
def inRegion (r : List Bool) (i : Nat) : Bool := r.getD i false

/-- The regions of a diagram of `n` sets that are in the set of the expression. -/
def regions (n : Nat) (e : SetExpr) : List (List Bool) :=
  (allRegions n).filter fun r => e.eval (inRegion r)

private theorem mem_allRegions (n : Nat) (s : Nat → Bool) :
    (List.range n).map s ∈ allRegions n := by
  induction n with
  | zero => simp [allRegions]
  | succ n ih =>
    rw [allRegions, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    rw [List.range_succ, List.map_append]
    cases h : s n <;> simp [h]

private theorem eval_congr {n : Nat} {s t : Nat → Bool} (h : ∀ i, i < n → s i = t i) :
    (e : SetExpr) → e.Below n → e.eval s = e.eval t
  | .set i, hi => h i hi
  | .empty, _ | .univ, _ => rfl
  | .compl e, he => by simp only [eval, eval_congr h e he]
  | .inter e f, he | .union e f, he | .diff e f, he | .symmDiff e f, he => by
    simp only [eval, eval_congr h e he.1, eval_congr h f he.2]

open Classical in
private theorem mem_iff_eval {α : Type} (S : Nat → α → Prop) (x : α) :
    (e : SetExpr) → (e.Mem S x ↔ e.eval (fun i => decide (S i x)) = true)
  | .set i => by simp [Mem, eval]
  | .empty | .univ => by simp [Mem, eval]
  | .compl e => by simp [Mem, eval, mem_iff_eval S x e]
  | .inter e f | .union e f | .diff e f => by
    simp [Mem, eval, mem_iff_eval S x e, mem_iff_eval S x f]
  | .symmDiff e f => by
    simp only [Mem, eval, mem_iff_eval S x e, mem_iff_eval S x f]
    cases e.eval _ <;> cases f.eval _ <;> simp

/-- Two expressions of the first `n` sets have the same regions exactly when they are the same set
for all choices of the sets. -/
theorem regions_eq_iff {n : Nat} {e f : SetExpr} (he : e.Below n) (hf : f.Below n) :
    e.regions n = f.regions n ↔
      ∀ (α : Type) (S : Nat → α → Prop) (x : α), e.Mem S x ↔ f.Mem S x := by
  classical
  constructor
  · intro h α S x
    rw [mem_iff_eval, mem_iff_eval]
    let s : Nat → Bool := fun i => decide (S i x)
    let r := (List.range n).map s
    have hr : ∀ i, i < n → s i = inRegion r i := by
      intro i hi
      simp [r, inRegion, List.getD, hi]
    have key : ∀ g : SetExpr, g.Below n → (r ∈ g.regions n ↔ g.eval s = true) := by
      intro g hg
      rw [regions, List.mem_filter, eval_congr hr g hg]
      exact ⟨fun h => h.2, fun h => ⟨mem_allRegions n s, h⟩⟩
    rw [← key e he, ← key f hf, h]
  · intro h
    refine List.filter_congr fun r _ => ?_
    have := h Unit (fun i _ => inRegion r i = true) ()
    rw [mem_iff_eval, mem_iff_eval] at this
    simp only [Bool.decide_eq_true] at this
    exact Bool.eq_iff_iff.2 this

end SetExpr

namespace Venn

/-! ### The circles -/

/-- The point `(a + b √3, c + d √3)` times a quarter of the unit. -/
def point (a b c d : Rat) : QSqrt 3 × QSqrt 3 := (⟨a / 4, b / 4⟩, ⟨c / 4, d / 4⟩)

/-- The centers of the circles of `n` sets. Their radius is 5/4. -/
def centers : Nat → List (QSqrt 3 × QSqrt 3)
  | 0 => []
  | 1 => [point 0 0 0 0]
  | 2 => [point (-3) 0 0 0, point 3 0 0 0]
  | _ => [point (-3) 0 0 1, point 3 0 0 1, point 0 0 0 (-2)]

/-- A part of a circle from a point to another one, counterclockwise. -/
structure ArcOf where
  /-- The number of the circle. -/
  circle : Nat
  /-- The first point. -/
  src : QSqrt 3 × QSqrt 3
  /-- The last point. -/
  tgt : QSqrt 3 × QSqrt 3
  /-- The sets with the arc inside, other than the one of the circle. -/
  others : List Nat

/-- The points where the circles of the sets `i` and `j` of three meet: the one outside of the third
circle for `s = 1`, and the one inside of it for `s = -1`. -/
def meet (i j : Nat) (s : Rat) : QSqrt 3 × QSqrt 3 :=
  match i + j with
  | 1 => point 0 0 (4 * s) 1
  | 2 => point (-3 / 2) (-2 * s) (-2 * s) (-1 / 2)
  | _ => point (3 / 2) (2 * s) (-2 * s) (-1 / 2)

/-- The arcs into which the circles of `n` sets are cut by the points where they meet. -/
def arcs : Nat → List ArcOf
  | 0 => []
  | 1 => [⟨0, point 5 0 0 0, point (-5) 0 0 0, []⟩, ⟨0, point (-5) 0 0 0, point 5 0 0 0, []⟩]
  | 2 =>
    let (p, q) := (point 0 0 4 0, point 0 0 (-4) 0)
    [⟨0, p, q, []⟩, ⟨0, q, p, [1]⟩, ⟨1, q, p, []⟩, ⟨1, p, q, [0]⟩]
  | _ => [(0, 2, 1), (2, 1, 0), (1, 0, 2)].flatMap fun (i, j, k) =>
    [⟨i, meet i k 1, meet i j 1, []⟩, ⟨i, meet i j 1, meet i k (-1), [j]⟩,
      ⟨i, meet i k (-1), meet i j (-1), [j, k]⟩, ⟨i, meet i j (-1), meet i k 1, [k]⟩]

/-- An arc of the boundary of a region: its circle, its ends and its direction, with the region on
its left. -/
structure Side where
  /-- The center of the circle. -/
  center : QSqrt 3 × QSqrt 3
  /-- The first point. -/
  src : QSqrt 3 × QSqrt 3
  /-- The last point. -/
  tgt : QSqrt 3 × QSqrt 3
  /-- True if the arc goes counterclockwise. -/
  ccw : Bool

/-- The arcs with the set of the expression on exactly one of their two sides. -/
def sides (n : Nat) (e : SetExpr) : List Side :=
  (arcs n).filterMap fun a =>
    let out := e.eval fun i => a.others.contains i
    let inn := e.eval fun i => i = a.circle || a.others.contains i
    let c := (centers n).getD a.circle (0, 0)
    if inn = out then none
    else if inn then some ⟨c, a.src, a.tgt, true⟩ else some ⟨c, a.tgt, a.src, false⟩

/-- The sides put one after the other: `p` is where the last one ended, and a new curve starts when
no side starts there. -/
def chain : Nat → Option (QSqrt 3 × QSqrt 3) → List Side → List (Seg (Coord (QSqrt 3)))
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, p, s :: ss =>
    match (s :: ss).findIdx? fun t => some t.src = p with
    | some k =>
      let t := (s :: ss).getD k s
      .arc (.pt t.center) (.pt t.tgt) t.ccw :: chain fuel (some t.tgt) ((s :: ss).eraseIdx k)
    | none => .move (.pt s.src) :: .arc (.pt s.center) (.pt s.tgt) s.ccw ::
        chain fuel (some s.tgt) ss

/-- The corners of the rectangle that stands for all points. -/
def frame : Nat → QPoint × QPoint
  | 0 | 1 => ((-2, -7 / 4), (2, 7 / 4))
  | 2 => ((-5 / 2, -7 / 4), (5 / 2, 7 / 4))
  | _ => ((-11 / 4, -11 / 4), (11 / 4, 2))

/-- The boundary of the set of the expression in a diagram of `n` sets, as one path that is filled
by the rule of even and odd. When the points in no set belong to it, the rectangle `all` is a
part. -/
def boundary (n : Nat) (e : SetExpr) (all : QPoint × QPoint := frame n) :
    Picture.Path (Coord (QSqrt 3)) :=
  let ss := sides n e
  let curve := chain (ss.length + 1) none ss
  if e.eval fun _ => false then
    let ((x0, y0), (x1, y1)) := all
    .segs (.move (pt (x0, y0)) :: .line (pt (x1, y0)) :: .line (pt (x1, y1)) ::
      .line (pt (x0, y1)) :: .close :: curve) (rule := .evenOdd)
  else .segs curve (rule := .evenOdd)

/-- A place in the region of the points that are in exactly the sets `r`. -/
def place (n : Nat) (r : List Nat) : QSqrt 3 × QSqrt 3 :=
  let s := ((if r.contains 0 then 1 else 0) + if r.contains 1 then 2 else 0) +
    if r.contains 2 then 4 else 0
  match n, s with
  | 0, _ | 1, 1 => point 0 0 0 0
  | 1, _ => point 6 0 (-11 / 2) 0
  | 2, 0 => point 8 0 (-11 / 2) 0
  | 2, 1 => point (-5) 0 0 0
  | 2, 2 => point 5 0 0 0
  | 2, _ => point 0 0 0 0
  | _, 0 => point 8 0 (-19 / 2) 0
  | _, 1 => point (-3) (-1) 1 1
  | _, 2 => point 3 1 1 1
  | _, 3 => point 0 0 (7 / 2) 0
  | _, 4 => point 0 0 (-2) (-2)
  | _, 5 => point 0 (-7 / 4) (-7 / 4) 0
  | _, 6 => point 0 (7 / 4) (-7 / 4) 0
  | _, _ => point 0 0 0 0

/-- The place of the name of set `i`, outside of all circles: the corner of the name that faces its
circle. A longer name goes away from the circle. -/
def namePlace : Nat → Nat → (QSqrt 3 × QSqrt 3) × Anchor
  | 0, _ | 1, _ => (point (-17 / 4) 0 (7 / 2) 0, .southEast)
  | 2, 0 => (point (-25 / 4) 0 (9 / 2) 0, .southEast)
  | 2, _ => (point (25 / 4) 0 (9 / 2) 0, .southWest)
  | _, 0 => (point (-31 / 4) 0 (11 / 4) 1, .southEast)
  | _, 1 => (point (31 / 4) 0 (11 / 4) 1, .southWest)
  | _, _ => (point (9 / 2) 0 (-7 / 2) (-2), .northWest)

/-- The rectangle that stands for all points, in a diagram of sets with the names `names`: that of
`frame`, and wider for long names. -/
def frameOf (names : List String) : QPoint × QPoint :=
  let n := names.length
  let ((x0, y0), (x1, y1)) := frame n
  names.zipIdx.foldl (init := ((x0, y0), (x1, y1))) fun ((x0, y0), (x1, y1)) (s, i) =>
    let (p, a) := namePlace n i
    let room := roomOf (Diagram.cdText s) + points 8
    if a = .southEast then ((min x0 (p.1.a - room), y0), (x1, y1))
    else ((x0, y0), (max x1 (p.1.a + room), y1))

end Venn

/-- What is wrong with the data: no set or more than three, or a set that has no name. -/
def vennProblems (names : List String) (shade : SetExpr) (cells : List (List Nat × String)) :
    List String :=
  let n := names.length
  (if 1 ≤ n ∧ n ≤ 3 then [] else [s!"{n} sets, but it can have one, two or three"]) ++
    (if shade.Below n then [] else [s!"the expression has a set that is not among the {n}"]) ++
    (cells.filter fun c => c.1.any (n ≤ ·)).map fun c =>
      s!"the text {c.2} is in a set that is not among the {n}"

/-- The elements of a Venn diagram (`venn`). -/
def vennElems (names : List String) (shade : SetExpr := .empty)
    (cells : List (List Nat × String) := []) (frame : Bool := false) : List (Elem (QSqrt 3)) :=
  match vennProblems names shade cells with
  | p :: _ => [refusal s!"the picture of a Venn diagram: {p}"]
  | [] =>
    let n := names.length
    let all := frame || shade.eval fun _ => false
    withReduced (Venn.frameOf names) fun box =>
    let region : List (Elem (QSqrt 3)) := if shade.regions n = [] then [] else
      [Picture.draw (Venn.boundary n shade box) |>.tint (.accent 0) |>.noStroke |>.named "region"
        |>.onLayer .background]
    region ++
      (if all then [rect (pt box.1) (pt box.2) |>.width (3 / 5)
        |>.named "all"] else []) ++
      (Venn.centers n).zipIdx.map (fun (c, i) =>
        circle (.pt c) (.pt (vadd c (Venn.point 5 0 0 0))) |>.named s!"set{i}") ++
      names.zipIdx.map (fun (s, i) =>
        let (p, a) := Venn.namePlace n i
        node s!"name{i}" (Diagram.cdText s) |>.innerSep 1 |>.pos (.pt p) a) ++
      cells.zipIdx.map fun ((r, s), i) =>
        node s!"cell{i}" (Diagram.cdText s) |>.innerSep 1 |>.pos (.pt (Venn.place n r))

/-- The Venn diagram of one, two or three sets with the names `names`, with the set of the
expression `shade` shaded. A member `(r, s)` of `cells` writes the text `s` in the region of the
points that are in exactly the sets `r`. With `frame := true` a rectangle stands for all points; it
is there too when points in no set are shaded. -/
def venn (names : List String) (shade : SetExpr := .empty) (cells : List (List Nat × String) := [])
    (frame : Bool := false) (name : String := "") : Elem (QSqrt 3) :=
  .scope { name } (vennElems names shade cells frame)

/-- The picture of a Venn diagram alone (`venn`). -/
def vennPicture (names : List String) (shade : SetExpr := .empty)
    (cells : List (List Nat × String) := []) (frame : Bool := false) (title : String := "")
    (description : String := "") : Picture (QSqrt 3) :=
  sheet (vennElems names shade cells frame) title description

end PILean.Logic
