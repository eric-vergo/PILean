/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Basic
import PILean.Picture.Build

/-!
# Lattices of subgroups and of fields

An `IndexLattice` has names, and for each cover its lower end, its upper end and a degree: the index
of a subgroup or the degree of a field extension. It is written as a list of extensions, the upper
one first:

```
IndexLattice.of [
  ("\\mathbb{Q}(\\sqrt{2}, i)", 2, "\\mathbb{Q}(\\sqrt{2})"),
  ("\\mathbb{Q}(\\sqrt{2}, i)", 2, "\\mathbb{Q}(i)"),
  ("\\mathbb{Q}(\\sqrt{2})", 2, "\\mathbb{Q}"),
  ("\\mathbb{Q}(i)", 2, "\\mathbb{Q}")]
```

The subgroups of a finite group are computed (`PILean.Diagram.FinMagma.subgroupLattice`). The
fields of a Galois extension are the dual lattice with other names (`IndexLattice.dual`).

## What is exact

`IndexLattice.Valid` decides that the covers are covers: nothing is above itself, and no cover is
the composite of others. `IndexLattice.IsLattice` decides that each two members have a join and a
meet.
`IndexLattice.TowerLaw` decides that the degrees multiply along the towers, and
`IndexLattice.TowerLaw.prod_eq` proves from it that two towers between the same members have the
same product of degrees. That a field in the picture has the degree that is written, or that all
fields are there, is not checked: the names are text.

A lower member is drawn below. The heights and the order in a row are chosen for few crossings and
are illustration. A cover that passes a row goes straight when its line is off the names there, and
else round them. A degree that has no free place at its line is left out of the drawing, and
`IndexLattice.omittedDegrees` lists the covers without one.

## Main definitions

* `IndexLattice`, `IndexLattice.of`, `IndexLattice.dual`.
* `IndexLattice.Valid`, `IndexLattice.IsLattice`, `IndexLattice.TowerLaw`, `IndexLattice.problems`.
* `IndexLattice.Tower`: a chain of covers, with the product of its degrees.
* `IndexLattice.draw`: the picture. `IndexLattice.omittedDegrees`: the degrees that it leaves out.

## Main results

* `IndexLattice.dual_dual`: the dual of the dual is the lattice.
* `IndexLattice.TowerLaw.prod_eq`: the product of the degrees does not depend on the tower.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-- A finite ordered set given by its covers, with a degree on each cover. -/
structure IndexLattice where
  /-- The names, formulas. -/
  names : List String
  /-- The covers `(a, b, d)`: `a` is below `b`, with the degree `d`, by the numbers of the names. -/
  covers : List (Nat × Nat × Nat)
  /-- Sets of members that a picture frames together: conjugate subgroups. -/
  classes : List (List Nat) := []
  /-- Members that a picture marks by the first accent color: normal subgroups. -/
  marked : List Nat := []
  /-- What is wrong with the data that the lattice comes from. A picture of it has this problem. -/
  fault : Option String := none
  deriving DecidableEq, Repr, Inhabited

namespace IndexLattice

/-- The lattice with the extensions `(upper, degree, lower)`. The members are numbered in the order
in which they are named. -/
def of (links : List (String × Nat × String)) : IndexLattice :=
  let names := (links.flatMap fun (b, _, a) => [b, a]).eraseDups
  { names, covers := links.map fun (b, d, a) => (names.idxOf a, names.idxOf b, d) }

/-- The number of members. -/
def size (L : IndexLattice) : Nat := L.names.length

/-- The lattice upside down, with the names `names`: the fields that correspond to subgroups, in the
same order. Without names the old ones are kept. -/
def dual (L : IndexLattice) (names : List String := L.names) : IndexLattice :=
  { L with names, covers := L.covers.map fun (a, b, d) => (b, a, d) }

/-- The dual of the dual is the lattice. -/
theorem dual_dual (L : IndexLattice) (names : List String) : (L.dual names).dual L.names = L := by
  simp [dual, Function.comp_def]

/-- The members below `a`, with `a`, that at most `fuel` covers reach. -/
def down (L : IndexLattice) : Nat → List Nat → List Nat
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := (L.covers.filterMap fun (a, b, _) =>
      if seen.contains b && !seen.contains a then some a else none).eraseDups
    if next.isEmpty then seen else down L fuel (seen ++ next)

/-- True if `a` is `b` or a chain of covers goes from `a` up to `b`. -/
def le (L : IndexLattice) (a b : Nat) : Bool := (L.down L.size [b]).contains a

/-- The covers are covers: the numbers are those of names, the names differ, each degree is
positive, no pair is twice in the list, nothing is above itself, and no cover is the composite of
others. -/
def Valid (L : IndexLattice) : Prop :=
  L.names.Nodup ∧ (L.covers.map fun c => (c.1, c.2.1)).Nodup ∧ ∀ c ∈ L.covers,
    c.1 < L.size ∧ c.2.1 < L.size ∧ 0 < c.2.2 ∧ L.le c.2.1 c.1 = false ∧
      ∀ c' ∈ L.covers, c'.1 = c.1 → c'.2.1 ≠ c.2.1 → L.le c'.2.1 c.2.1 = false

instance (L : IndexLattice) : Decidable L.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- True if `j` is the least one of the members above both `a` and `b`. -/
def isJoin (L : IndexLattice) (a b j : Nat) : Bool :=
  L.le a j && L.le b j && (List.range L.size).all fun c => !(L.le a c && L.le b c) || L.le j c

/-- Each two members have a join and a meet. -/
def IsLattice (L : IndexLattice) : Prop :=
  ∀ a, a < L.size → ∀ b, b < L.size →
    (List.range L.size).any (L.isJoin a b) = true ∧
      (List.range L.size).any (L.dual.isJoin a b) = true

instance (L : IndexLattice) : Decidable L.IsLattice :=
  inferInstanceAs (Decidable (∀ a, a < L.size → _))

/-! ### The tower law -/

/-- Numbers for the members that grow by the degree along each cover, starting at a member without
number with 1 and going along the covers, at most `fuel` times. -/
def spread (L : IndexLattice) : Nat → List (Option Rat) → List (Option Rat)
  | 0, xs => xs
  | fuel + 1, xs =>
    let get := fun (xs : List (Option Rat)) i => (xs.getD i none)
    let ys := L.covers.foldl (init := xs) fun xs (a, b, d) => match get xs a, get xs b with
      | some x, none => xs.set b (some (x * d))
      | none, some y => xs.set a (some (y / d))
      | _, _ => xs
    if ys = xs then match xs.findIdx? (·.isNone) with
      | none => xs
      | some i => spread L fuel (xs.set i (some 1))
    else spread L fuel ys

/-- The numbers of `spread` for all members: for the subgroups of a group, the orders up to a common
factor. -/
def sizes (L : IndexLattice) : List Rat :=
  (L.spread (2 * L.size + 1) (List.replicate L.size none)).map (·.getD 0)

/-- The degrees multiply along the towers: there are positive numbers for the members, in the ratio
of the degree along each cover. -/
def TowerLaw (L : IndexLattice) : Prop :=
  ∀ c ∈ L.covers, 0 < L.sizes.getD c.1 0 ∧ L.sizes.getD c.2.1 0 = L.sizes.getD c.1 0 * (c.2.2 : Rat)

instance (L : IndexLattice) : Decidable L.TowerLaw := inferInstanceAs (Decidable (∀ c ∈ _, _))

/-- A tower from `a` up to `b`: a chain of covers. -/
inductive Tower (L : IndexLattice) : Nat → Nat → Type where
  /-- The tower without a cover. -/
  | nil (a : Nat) : Tower L a a
  /-- The cover from `a` to `b`, and a tower above it. -/
  | cons {a b c d : Nat} (h : (a, b, d) ∈ L.covers) (t : Tower L b c) : Tower L a c

/-- The product of the degrees of a tower. -/
def Tower.prod {L : IndexLattice} : {a b : Nat} → L.Tower a b → Nat
  | _, _, .nil _ => 1
  | _, _, @Tower.cons _ _ _ _ d _ t => d * t.prod

/-- Along a tower the numbers of `sizes` grow by the product of the degrees. -/
theorem TowerLaw.sizes_eq {L : IndexLattice} (h : L.TowerLaw) {a b : Nat} (t : L.Tower a b) :
    L.sizes.getD b 0 = L.sizes.getD a 0 * (t.prod : Rat) := by
  induction t with
  | nil a => simp [Tower.prod, Rat.mul_one]
  | cons hc t ih => rw [ih, (h _ hc).2, Tower.prod, Rat.natCast_mul, Rat.mul_assoc]

/-- A positive factor can be cancelled. -/
theorem cancel {x a b : Rat} (hx : 0 < x) (h : x * a = x * b) : a = b := by
  have h0 : x ≠ 0 := fun e => by rw [e] at hx; exact absurd hx (by decide)
  have := congrArg (x⁻¹ * ·) h
  simpa [← Rat.mul_assoc, Rat.inv_mul_cancel x h0, Rat.one_mul] using this

/-- **The product of the degrees does not depend on the tower.** -/
theorem TowerLaw.prod_eq {L : IndexLattice} (h : L.TowerLaw) {a b : Nat} (s t : L.Tower a b) :
    s.prod = t.prod := by
  have key : 0 < L.sizes.getD a 0 → s.prod = t.prod := fun h₁ =>
    Rat.natCast_inj.1 (cancel h₁ ((h.sizes_eq s).symm.trans (h.sizes_eq t)))
  cases s with
  | nil =>
    cases t with
    | nil => rfl
    | cons hc t => exact key (h _ hc).1
  | cons hc s => exact key (h _ hc).1

/-- What is wrong with the lattice, in words; nothing for a lattice whose degrees multiply. -/
def problems (L : IndexLattice) : List String :=
  L.fault.toList ++
  (if L.Valid then [] else ["the covers are not the covers of an ordered set with these names"]) ++
    (if L.IsLattice then [] else ["two members have no join or no meet"]) ++
    (if L.TowerLaw then [] else ["the degrees do not multiply along two towers"])

/-! ### Rows -/

/-- The height of each member: the number of covers of a longest chain below it. -/
def heights (L : IndexLattice) : List Nat :=
  (List.range L.size).foldl (init := List.replicate L.size 0) fun hs _ =>
    L.covers.foldl (init := hs) fun hs (a, b, _) => hs.set b (max (hs.getD b 0) (hs.getD a 0 + 1))

/-- The members in rows, from the lowest one up, and the links between consecutive rows. A cover
that passes a row has a place in it: a number from `L.size` on. -/
structure Layers where
  /-- The rows. -/
  rows : List (List Nat)
  /-- The links `(a, b)`, with `a` one row below `b`. -/
  links : List (Nat × Nat)
  deriving Repr, Inhabited

/-- The rows by the heights of the members, with the places of the covers that pass a row. -/
def layers (L : IndexLattice) : Layers :=
  let hs := L.heights
  let rows := (List.range (hs.foldl max 0 + 1)).map fun h =>
    (List.range L.size).filter fun v => hs.getD v 0 = h
  let (ls, _) := L.covers.foldl (init := ((⟨rows, []⟩ : Layers), L.size)) fun (ls, n) (a, b, _) =>
    let h := hs.getD a 0
    let between := hs.getD b 0 - h - 1
    let vs := (List.range between).map (n + ·)
    let rows := vs.zipIdx.foldl (init := ls.rows) fun rows (v, i) =>
      rows.modify (h + 1 + i) (· ++ [v])
    (⟨rows, ls.links ++ (a :: vs).zip (vs ++ [b])⟩, n + between)
  ls

/-- Half of the width of the widest name in the row. -/
def halfWidth (L : IndexLattice) (row : List Nat) : Rat :=
  (row.map fun v => ((L.names[v]?).map fun s => (nameWidth s : Rat) / 16).getD 0).foldl max 0

/-- The least distance of the consecutive members `v` and `w` of a row whose widest name has half
the width `half`. The place of a cover that passes the row needs less room. -/
def distance (L : IndexLattice) (half : Rat) (v w : Nat) : Rat :=
  let count : Rat := (if v < L.size then 1 else 0) + if w < L.size then 1 else 0
  max ((1 + count) / 3) (half * count + 3 / 8)

/-- The numbers in increasing order that are nearest to `xs` in the sum of the squares: neighbors in
the wrong order are replaced by their mean, until there are none. -/
def monotone (xs : List Rat) : List Rat :=
  let blocks := xs.foldl (init := ([] : List (Rat × Nat))) fun done x =>
    -- the blocks in reverse, each with its sum and its length
    (done.length + 1).fold (init := (x, 1) :: done) fun _ _ bs => match bs with
      | (s, n) :: (t, m) :: rest => if s / n < t / m then (s + t, n + m) :: rest else bs
      | _ => bs
  blocks.reverse.flatMap fun (s, n) => List.replicate n (s / n)

/-- The abscissas of the row that are nearest to the `wishes` and keep the distances, as multiples
of 1/64. -/
def settle (L : IndexLattice) (row : List Nat) (wishes : List Rat) : List Rat :=
  let offsets := (row.zip (row.drop 1)).foldl (init := [(0 : Rat)]) fun os (v, w) =>
    os ++ [os.getLast?.getD 0 + L.distance (L.halfWidth row) v w]
  let xs := monotone (List.zipWith (· - ·) wishes offsets)
  List.zipWith (fun x o => ((x + o) * 64 + 1 / 2).floor / 64) xs offsets

/-- The mean of the abscissas `xs` of the members linked with `v`, or `old` when there is none. -/
def pull (links : List (Nat × Nat)) (xs : List (Nat × Rat)) (old : Rat) (v : Nat) : Rat :=
  let near := links.filterMap fun (a, b) =>
    if a = v then xs.lookup b else if b = v then xs.lookup a else none
  if near.isEmpty then old else near.sum / near.length

/-- The members of a row in blocks: the members of a class stay together. -/
def blocks (L : IndexLattice) (row : List Nat) : List (List Nat) :=
  (row.map fun v => match L.classes.find? (·.contains v) with
    | some c => row.filter c.contains
    | none => [v]).eraseDups

/-- The row in the order of the numbers `key`, where the members of a class stay together. -/
def reorder (L : IndexLattice) (key : Nat → Rat) (row : List Nat) : List Nat :=
  let keyed : List (Rat × List Nat) := (L.blocks row).map fun b =>
    ((b.map key).sum / b.length, orderBy (fun v w => key v ≤ key w) b)
  (orderBy (fun x y => x.1 ≤ y.1) keyed).flatMap (·.2)

/-- The abscissas of all members when the row number `k` is `row`, evenly spaced round 0: the rows
above it and below it, each ordered and placed by the row before it. -/
def spreadFrom (L : IndexLattice) (ls : Layers) (k : Nat) (row : List Nat) :
    List (List Nat) × List (Nat × Rat) :=
  let step := ((row.zip (row.drop 1)).map fun (v, w) =>
    L.distance (L.halfWidth row) v w).foldl max 0
  let middle := row.zipIdx.map fun (v, i) =>
    (v, step * ((i : Rat) - ((row.length : Rat) - 1) / 2))
  let go := fun (rows : List (List Nat)) =>
    let start := (([] : List (List Nat)), ([] : List (Nat × Rat)), middle)
    let (done, all, _) := rows.foldl (init := start)
      fun (done, all, near) r =>
        let key := pull ls.links near 0
        let r := L.reorder key r
        let xs := r.zip (L.settle r (r.map key))
        (done ++ [r], all ++ xs, xs)
    (done, all)
  let (above, xs) := go (ls.rows.drop (k + 1))
  let (below, ys) := go (ls.rows.take k).reverse
  (below.reverse ++ [row] ++ above, middle ++ xs ++ ys)

/-- The lists with the members of `xs` in every order. -/
def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun ys =>
      (List.range (ys.length + 1)).map fun i => ys.take i ++ x :: ys.drop i

/-- How far a drawing is from a clear one: the crossings of links, the covers that pass near a name,
and as the least part the lengths. -/
def cost (L : IndexLattice) (ls : Layers) (rows : List (List Nat)) (xs : List (Nat × Rat)) : Rat :=
  let x := fun v => (xs.lookup v).getD 0
  let height := fun (v : Nat) => rows.findIdx fun r => r.contains v
  let ends := ls.links.map fun (a, b) => (height a, x a, x b)
  let crossings := (ends.map fun (r, a, b) =>
    ends.countP fun (r', a', b') => r' = r && a < a' && b' < b).sum
  let length := (ends.map fun (_, a, b) => (a - b).abs).sum
  let hits := (L.covers.map fun (a, b, _) =>
    let (h, k) := (height a, height b)
    ((List.range k).drop (h + 1)).map (fun (r : Nat) =>
      let at_ := x a + (x b - x a) * ((r : Rat) - h) / ((k : Rat) - h)
      (rows.getD r []).countP fun v => v < L.size &&
        (x v - at_).abs < (nameWidth (L.names.getD v "") : Rat) / 16 + 1 / 8) |>.sum).sum
  crossings + 3 * hits + length / 1000

/-- The members with their abscissas, in rows from the lowest one up. The orders of the longest row
are tried, all of them for at most five blocks of members and else its rotations, and the drawing
with the least `cost` is kept. -/
def arrange (L : IndexLattice) : List (List Nat) × List (Nat × Rat) :=
  let ls := L.layers
  let most := (ls.rows.map (·.length)).foldl max 0
  let k := ls.rows.findIdx (·.length = most)
  let bs := L.blocks (ls.rows.getD k [])
  let tries := if bs.length ≤ 5 then orders bs
    else (List.range bs.length).map fun i => bs.drop i ++ bs.take i
  let all := tries.map fun bs =>
    let (rows, xs) := L.spreadFrom ls k bs.flatten
    -- the members of a class once more in the order of their neighbors
    let row := bs.flatMap fun b => orderBy (fun v w =>
      pull ls.links xs 0 v ≤ pull ls.links xs 0 w) b
    let (rows', xs') := L.spreadFrom ls k row
    if L.cost ls rows' xs' < L.cost ls rows xs then (rows', xs') else (rows, xs)
  let start := all.headD ([], [])
  (all.foldl (init := (start, L.cost ls start.1 start.2)) fun (best, c) t =>
    let d := L.cost ls t.1 t.2
    if d < c then (t, d) else (best, c)).1

/-- The numbers that `layers` gives to the places of each cover in the rows that it passes, from the
lowest one up. -/
def passing (L : IndexLattice) : List (List Nat) :=
  let hs := L.heights
  (L.covers.foldl (init := (([] : List (List Nat)), L.size)) fun (done, n) (a, b, _) =>
    let between := hs.getD b 0 - hs.getD a 0 - 1
    (done ++ [(List.range between).map (n + ·)], n + between)).1

/-- The places of the members, and after them those of the covers that pass a row, by the numbers of
`layers`. With `rows`, the lowest one first, each row is evenly spaced round the middle, and the
covers have no places. -/
def allPlaces (L : IndexLattice) (rows : Option (List (List Nat))) (rise : Rat) :
    List (Nat × QPoint) :=
  match rows with
  | some rows => rows.zipIdx.flatMap fun (r, h) =>
    let step := ((r.zip (r.drop 1)).map fun (v, w) => L.distance (L.halfWidth r) v w).foldl max 0
    r.zipIdx.map fun (v, i) => (v, (step * ((i : Rat) - ((r.length : Rat) - 1) / 2), rise * h))
  | none =>
    let (rows, xs) := L.arrange
    let all := rows.zipIdx.flatMap fun (r, h) => r.map fun v =>
      (v, (((xs.lookup v).getD 0, rise * h) : QPoint))
    all.filter (·.1 < L.size) ++ all.filter (L.size ≤ ·.1)

/-- The places of the members (`allPlaces`). -/
def places (L : IndexLattice) (rows : Option (List (List Nat))) (rise : Rat) :
    List (Nat × QPoint) :=
  (L.allPlaces rows rise).filter (·.1 < L.size)

/-- About the boxes of the names, with the numbers of the members. -/
def nameBoxes (L : IndexLattice) (ps : List (Nat × QPoint)) : List (Nat × TextBox Rat) :=
  (ps.filter (·.1 < L.size)).map fun (v, p) => (v, ⟨p, textHalf (L.names.getD v "") ⟩)

/-- The points of each cover from its lower end to its upper end. A cover whose straight line meets
the name of another member goes through its places in the rows that it passes, or it leaves or reaches a
name from above or below. -/
def routes (L : IndexLattice) (ps : List (Nat × QPoint)) : List (List QPoint) :=
  let boxes := L.nameBoxes ps
  (L.covers.zip L.passing).map fun ((a, b, _), vs) =>
    let (p, q) := ((ps.lookup a).getD (0, 0), (ps.lookup b).getD (0, 0))
    let (low, high) : QPoint × QPoint := ((p.1, p.2 + 1 / 2), (q.1, q.2 - 1 / 2))
    let ways : List (List QPoint) :=
      [[], vs.filterMap (ps.lookup ·), [high], [low], [low, high]].map fun w => p :: w ++ [q]
    let clear := fun (r : List QPoint) => !(r.zip (r.drop 1)).any fun (x, y) =>
      boxes.any fun (v, box) => v ≠ a && v ≠ b && box.onSegment x y (1 / 16)
    ((ways.find? clear).orElse fun _ => ways[1]?).getD [p, q]

/-- The borders of the frames round the classes, each as four segments. -/
def frameSides (L : IndexLattice) (ps : List (Nat × QPoint)) : List (QPoint × QPoint) :=
  let boxes := L.nameBoxes ps
  (L.classes.filter (1 < ·.length)).flatMap fun c =>
    match boxes.filter (c.contains ·.1) with
    | [] => []
    | b :: bs =>
      let all := (b :: bs).map (·.2)
      let least := fun (f : TextBox Rat → Rat) => (all.map f).foldl min (f b.2)
      let most := fun (f : TextBox Rat → Rat) => (all.map f).foldl max (f b.2)
      let (l, r) := (least fun b => b.center.1 - b.half.1 - 1 / 6,
        most fun b => b.center.1 + b.half.1 + 1 / 6)
      let (d, u) := (least fun b => b.center.2 - 3 / 8, most fun b => b.center.2 + 3 / 8)
      [((l, d), (r, d)), ((l, u), (r, u)), ((l, d), (l, u)), ((r, d), (r, u))]

/-- The boxes of the degrees, cover by cover, when the covers have the points `routes`. A degree is
beside the longest part of its line, at the first place that is off the other lines, the names, the
frames and the degrees before it. A degree without such a place has none. -/
def degreePlaces (L : IndexLattice) (ps : List (Nat × QPoint)) (routes : List (List QPoint)) :
    List (Option (TextBox Rat)) :=
  let boxes := (L.nameBoxes ps).map (·.2)
  let sides := L.frameSides ps
  let parts := routes.map fun r => (r.zip (r.drop 1))
  withReduced (boxes, sides, parts) fun (boxes, sides, parts) =>
  List.reverse <| L.covers.zipIdx |> growReduced (done := []) fun done ((a, b, d), k) =>
    let own := parts.getD k []
    let (p, q) := own.foldl (fun best x =>
      if vnormSq (vsub best.2 best.1) < vnormSq (vsub x.2 x.1) then x else best)
      (own.headD ((0, 0), (0, 0)))
    let others := (parts.zipIdx.filter (·.2 ≠ k)).flatMap (·.1) ++ sides
    let v := vsub q p
    -- the length of `v`, with an error of a few percent
    let length := max v.1.abs v.2.abs + 3 / 8 * min v.1.abs v.2.abs
    let side := vsmul (if length = 0 then 0 else 1 / 5 / length) (vperp v)
    let up := L.covers.countP fun c => c.1 = a
    let down := L.covers.countP fun c => c.2.1 = b
    -- nearer to the end with fewer covers, where the lines are farther apart
    let ts : List Rat :=
      if up < down then [9 / 20, 1 / 2, 2 / 5, 7 / 20, 3 / 10, 3 / 5, 7 / 10, 1 / 5]
      else if down < up then [11 / 20, 1 / 2, 3 / 5, 13 / 20, 7 / 10, 2 / 5, 3 / 10, 4 / 5]
      else [1 / 2, 9 / 20, 11 / 20, 2 / 5, 3 / 5, 3 / 10, 7 / 10]
    let choices : List (TextBox Rat) := (ts.map fun t => vadd (vlerp p q t) side) ++
      (ts.map fun t => vsub (vlerp p q t) side) |>.map (⟨·, textHalf (toString d) (4 / 5)⟩)
    let free := fun (gap : Rat) (c : TextBox Rat) =>
      !(others.any fun (x, y) => c.onSegment x y gap) && !(boxes.any (·.meets c gap)) &&
        !(done.any fun o => o.any (·.meets c gap))
    some ((choices.find? (free (1 / 12))).orElse fun _ => choices.find? (free (1 / 32)))

/-- The covers whose degree the drawing leaves out, because it has no free place there. -/
def omittedDegrees (L : IndexLattice) (rows : Option (List (List Nat)) := none)
    (rise : Rat := 3 / 2) : List (Nat × Nat × Nat) :=
  withReduced (L.names, L.covers, L.classes, L.marked) fun (names, covers, classes, marked) =>
  let L : IndexLattice := { names, covers, classes, marked }
  withReduced (L.allPlaces rows rise) fun ps =>
  withReduced (L.routes ps) fun routes =>
  (L.covers.zip (L.degreePlaces ps routes)).filterMap fun (c, box) =>
    if box.isNone then some c else none

/-- The lattice as an element of a picture. The member number `i` is the node `ni` of the scope
`name`, so two lattices in one picture need two names.

* `degrees` writes the degree at the line of each cover, off the other lines and off the names. A
  degree without a free place is left out (`IndexLattice.omittedDegrees`).
* `rows` gives the members of each row by their numbers, from the lowest row up, instead of the rows
  that `IndexLattice.arrange` finds.
* `rise` is the distance of two rows.

For a lattice with a fault (`IndexLattice.fault`) it is a problem of the picture. -/
def draw {K : Type} [Scalar K] (L : IndexLattice) (degrees : Bool := true)
    (rows : Option (List (List Nat)) := none) (rise : Rat := 3 / 2) (name : String := "lattice") :
    Elem K :=
  match L.fault with
  | some f => refusal s!"the picture of an order: {f}"
  | none =>
  withReduced (L.names, L.covers, L.classes, L.marked) fun (names, covers, classes, marked) =>
  let L : IndexLattice := { names, covers, classes, marked }
  withReduced (L.allPlaces rows rise) fun ps =>
  withReduced (L.routes ps) fun routes =>
  withReduced (if degrees then L.degreePlaces ps routes else []) fun boxes =>
  let at_ := fun (p : QPoint) => (.pt (Scalar.ofRat p.1, Scalar.ofRat p.2) : Coord K)
  let nodes : List (Elem K) := (ps.filter (·.1 < L.size)).map fun (v, p) =>
    let e : Elem K := node s!"n{v}" s!"${L.names.getD v ""}$"
    let e := e.pos (at_ p)
    if L.marked.contains v then e.textInk (.accent 0) else e
  let frames : List (Elem K) := L.classes.filterMap fun c =>
    if c.length < 2 then none
    else some ((fit "" (c.map fun v => s!"n{v}") 1).faint.dashed.rounded 3)
  let lines : List (Elem K) := (L.covers.zip routes).map fun ((a, b, _), r) =>
    let (x, y) : Coord K × Coord K := (.anchor s!"n{a}", .anchor s!"n{b}")
    match (r.drop 1).dropLast.map at_ with
    | [] => edge x y
    | c :: cs => polyline ([x.clipToward c] ++ c :: cs ++ [y.clipToward ((c :: cs).getLastD c)])
        |>.use "every edge" |>.rounded 8
  let numbers : List (Elem K) := (L.covers.zip boxes).filterMap fun ((_, _, d), box) =>
    box.map fun b => (node "" s!"${d}$" |>.pos (at_ b.center)).textSize 8
  .scope { name } (nodes ++ frames ++ lines ++ numbers)

end IndexLattice

end PILean.Algebra
