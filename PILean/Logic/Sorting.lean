/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Basic

/-!
# Sorting networks

A `SortingNetwork` has wires and comparators. The comparator `(i, j)` compares the values on two
wires and puts the lesser one on wire `i`. The wires are counted from 0, and wire 0 is the top one:

```
def four : SortingNetwork where
  wires := 4
  comparators := [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]

four.draw
four.draw (input := [3, 1, 4, 2])
```

`N.run xs` gives the values on the wires at the end. `N.Sorts` says that every list of truth values
is sorted, which is a finite check that the kernel decides. By the principle of zeros and ones
(`SortingNetwork.sorts_all`, proved here) such a network sorts the lists of every type with a total
and transitive order.

A comparator `(i, j)` with `i < j` puts the lesser value on the upper wire, and it is drawn as a
line with two dots. In a comparator with `j < i`, as bitonic networks have, the greater value goes up: it
is drawn as an arrow to the wire that gets the greater value.

The comparators are drawn in columns: comparators that work at one time are in one group, and those
of a group whose lines would overlap stand beside each other. The number of the groups is the depth.

| Part | Name |
|---|---|
| wire `i` | `wire0`, … |
| comparator `k` | `cmp0`, …, with the ends `cmp0-lo` and `cmp0-hi` |
| the input on wire `i`, and the output | `in0`, …, `out0`, … |
| the value on wire `i` after group `g` | `value0-1` |

The end `lo` is on the wire that gets the lesser value, and `hi` on that of the greater one.

## Main definitions

* `SortingNetwork`, `SortingNetwork.run`, `SortingNetwork.Sorts`, `SortingNetwork.depth`.
* `SortingNetwork.bubble`, `SortingNetwork.oddEven`, `SortingNetwork.batcher`: known networks.
* `SortingNetwork.layers`, `SortingNetwork.elems`, `SortingNetwork.draw`.

## Main results

* `SortingNetwork.run_perm`: the output is a rearrangement of the input.
* `SortingNetwork.sorts_all`: the principle of zeros and ones.
-/

namespace PILean.Logic

open PILean.Picture PILean.Topology
open PILean.Algebra (refusal)

/-- A network of comparators on parallel wires. -/
structure SortingNetwork where
  /-- The number of the wires. -/
  wires : Nat
  /-- The comparators in their order. `(i, j)` puts the lesser value on wire `i` and the greater one
  on wire `j`. -/
  comparators : List (Nat × Nat)
  deriving DecidableEq, Repr

namespace SortingNetwork

/-! ### Running a network -/

section Run

variable {α β : Type}

/-- The values after the comparator `c`, for the order `le`. -/
def compare (le : α → α → Bool) (xs : List α) (c : Nat × Nat) : List α :=
  match xs[c.1]?, xs[c.2]? with
  | some a, some b => if le a b then xs else (xs.set c.1 b).set c.2 a
  | _, _ => xs

/-- The values on the wires at the end, for the input `xs` and the order `le`. -/
def run (N : SortingNetwork) (le : α → α → Bool) (xs : List α) : List α :=
  N.comparators.foldl (compare le) xs

/-- The property that the list is sorted for the order `le`. -/
def Sorted (le : α → α → Bool) (xs : List α) : Prop := xs.Pairwise fun a b => le a b = true

instance (le : α → α → Bool) (xs : List α) : Decidable (Sorted le xs) :=
  inferInstanceAs (Decidable (List.Pairwise ..))

/-- The order of the truth values: `false` is less than `true`. -/
def boolLe (a b : Bool) : Bool := !a || b

/-- All lists of `n` truth values. -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun bs => [false :: bs, true :: bs]

/-- Each list of truth values is in the list of all of them. -/
theorem mem_boolLists (bs : List Bool) : bs ∈ boolLists bs.length := by
  induction bs with
  | nil => simp [boolLists]
  | cons b bs ih =>
    simp only [List.length_cons, boolLists, List.mem_flatMap]
    exact ⟨bs, ih, by cases b <;> simp⟩

/-- The property that the network sorts every list of truth values, one for each wire. -/
def Sorts (N : SortingNetwork) : Prop :=
  ∀ bs ∈ boolLists N.wires, Sorted boolLe (N.run boolLe bs)

instance (N : SortingNetwork) : Decidable N.Sorts :=
  inferInstanceAs (Decidable (∀ bs ∈ _, _))

private theorem compare_perm (le : α → α → Bool) (xs : List α) (c : Nat × Nat) :
    (compare le xs c).Perm xs := by
  unfold compare
  split
  · next a b ha hb =>
    split
    · exact .refl _
    · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
      exact List.set_set_perm hi hj
  · exact .refl _

/-- The output of a network is a rearrangement of its input. -/
theorem run_perm (N : SortingNetwork) (le : α → α → Bool) (xs : List α) :
    (N.run le xs).Perm xs := by
  unfold run
  induction N.comparators generalizing xs with
  | nil => exact .refl _
  | cons c cs ih => exact (ih _).trans (compare_perm le xs c)

private theorem compare_map {le : α → α → Bool} {f : α → Bool}
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (mono : ∀ a b, le a b = true → f a = true → f b = true) (xs : List α) (c : Nat × Nat) :
    compare boolLe (xs.map f) c = (compare le xs c).map f := by
  unfold compare
  simp only [List.getElem?_map]
  cases ha : xs[c.1]? with
  | none => simp
  | some a =>
    cases hb : xs[c.2]? with
    | none => simp
    | some b =>
      simp only [Option.map_some]
      by_cases h : le a b = true
      · have : boolLe (f a) (f b) = true := by
          have := mono a b h
          unfold boolLe
          cases h1 : f a <;> simp_all
        simp [h, this]
      · have h' := (total a b).resolve_left h
        have hm := mono b a h'
        simp only [h]
        by_cases hf : boolLe (f a) (f b) = true
        · -- the two truth values are equal, so the exchange changes nothing
          have he : f a = f b := by
            unfold boolLe at hf
            cases h1 : f a <;> cases h2 : f b <;> simp_all
          have h1 : (xs.map f).set c.1 (f b) = xs.map f := by
            rw [← he]
            apply List.ext_getElem?
            intro k
            rw [List.getElem?_set]
            split
            · next hk =>
              subst hk
              rw [List.getElem?_map, ha]
              split
              · rfl
              · next hlt =>
                simp only [List.length_map, Nat.not_lt] at hlt
                rw [List.getElem?_eq_none hlt] at ha
                cases ha
            · rfl
          have h2 : (xs.map f).set c.2 (f a) = xs.map f := by
            rw [he]
            apply List.ext_getElem?
            intro k
            rw [List.getElem?_set]
            split
            · next hk =>
              subst hk
              rw [List.getElem?_map, hb]
              split
              · rfl
              · next hlt =>
                simp only [List.length_map, Nat.not_lt] at hlt
                rw [List.getElem?_eq_none hlt] at hb
                cases hb
            · rfl
          simp [hf, List.map_set, h1, h2]
        · simp [hf, List.map_set]

private theorem run_map {le : α → α → Bool} {f : α → Bool} (N : SortingNetwork)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (mono : ∀ a b, le a b = true → f a = true → f b = true) (xs : List α) :
    N.run boolLe (xs.map f) = (N.run le xs).map f := by
  unfold run
  induction N.comparators generalizing xs with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons, compare_map total mono, ih]

/-- **The principle of zeros and ones.** A network that sorts each list of truth values sorts each
list, for every order that is total and transitive. -/
theorem sorts_all {N : SortingNetwork} (h : N.Sorts) (le : α → α → Bool)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) (xs : List α)
    (hn : xs.length = N.wires) : Sorted le (N.run le xs) := by
  rw [Sorted, List.pairwise_iff_getElem]
  intro i j hi hj hij
  refine Classical.byContradiction fun hle => ?_
  -- the values that are not below the value at `j`
  let f : α → Bool := fun x => !le x (N.run le xs)[j]
  have mono : ∀ a b, le a b = true → f a = true → f b = true := by
    intro a b hab ha
    simp only [f, Bool.not_eq_true'] at ha ⊢
    cases hb : le b (N.run le xs)[j] with
    | false => rfl
    | true => rw [trans a b _ hab hb] at ha; cases ha
  have hs := h (xs.map f) (by
    have := mem_boolLists (xs.map f)
    rwa [List.length_map, hn] at this)
  rw [run_map N total mono, Sorted, List.pairwise_iff_getElem] at hs
  have := hs i j (by simpa using hi) (by simpa using hj) hij
  have hjj : le (N.run le xs)[j] (N.run le xs)[j] = true := (total _ _).elim id id
  simp [f, boolLe, hle, hjj] at this

end Run

/-! ### Known networks -/

/-- The network of the bubble sort: each round takes the greatest value left to its place. -/
def bubble (n : Nat) : SortingNetwork where
  wires := n
  comparators := (List.range (n - 1)).flatMap fun r =>
    (List.range (n - 1 - r)).map fun i => (i, i + 1)

/-- The network that compares neighbors in `n` rounds, in turn those that start at an even wire and
those that start at an odd one. -/
def oddEven (n : Nat) : SortingNetwork where
  wires := n
  comparators := (List.range n).flatMap fun r =>
    ((List.range (n - 1)).filter (· % 2 = r % 2)).map fun i => (i, i + 1)

/-- The comparators of Batcher's merge of the wires `lo, lo + r, …` below `lo + n`, whose two halves
are sorted. -/
def mergeFrom : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _, _ => []
  | fuel + 1, lo, n, r =>
    if 2 * r < n then
      mergeFrom fuel lo n (2 * r) ++ mergeFrom fuel (lo + r) (n - r) (2 * r) ++
        ((List.range (n / r)).filter (· % 2 = 1)).filterMap fun i =>
          if (i + 1) * r < n then some (lo + i * r, lo + (i + 1) * r) else none
    else if r < n then [(lo, lo + r)] else []

/-- The comparators of Batcher's sort on the `2 ^ k` wires from `lo` on. -/
def batcherFrom : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, lo => batcherFrom k lo ++ batcherFrom k (lo + 2 ^ k) ++
    mergeFrom (k + 1) lo (2 ^ (k + 1)) 1

/-- Batcher's network of the odd-even merge sort on `2 ^ k` wires. -/
def batcher (k : Nat) : SortingNetwork := { wires := 2 ^ k, comparators := batcherFrom k 0 }

/-! ### Groups of comparators -/

/-- The number of the group of each comparator: one more than the greatest number of the groups
before it that use one of its wires. `free` has the first group in which each wire is free. -/
def groupsFrom : List Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | free, (i, j) :: cs =>
    let g := max (free.getD i 0) (free.getD j 0)
    withReduced g fun g => withReduced ((free.set i (g + 1)).set j (g + 1)) fun free =>
      g :: groupsFrom free cs

/-- The comparators with their numbers, in the groups that work at one time. -/
def layers (N : SortingNetwork) : List (List (Nat × Nat × Nat)) :=
  let gs := groupsFrom (List.replicate N.wires 0) N.comparators
  let all := N.comparators.zipIdx.zip gs
  (List.range (gs.foldl (fun m g => max m (g + 1)) 0)).map fun g =>
    (all.filter (·.2 = g)).map fun (((i, j), k), _) => (k, i, j)

/-- The number of the groups: the time that the network takes. -/
def depth (N : SortingNetwork) : Nat := N.layers.length

/-- The comparators of a group in columns: each in the first column in which its line meets no other
one. -/
def columns (group : List (Nat × Nat × Nat)) : List (List (Nat × Nat × Nat)) :=
  group.foldl (init := []) fun cols (k, i, j) =>
    let clear := fun (col : List (Nat × Nat × Nat)) =>
      col.all fun (_, a, b) => max i j < min a b || max a b < min i j
    match cols.findIdx? clear with
    | some c => cols.modify c (· ++ [(k, i, j)])
    | none => cols ++ [[(k, i, j)]]

/-! ### The drawing -/

/-- What is wrong with the network, for an input with `count` values: a comparator with a wire that
is not there or with one wire, or an input of another length. An empty input is none. -/
def problems (N : SortingNetwork) (count : Nat := 0) : List String :=
  (if N.wires = 0 then ["there is no wire"] else []) ++
  (N.comparators.filter fun (i, j) => N.wires ≤ i || N.wires ≤ j || i = j).map
    (fun (i, j) => s!"a comparator of the wires {i} and {j}, for {N.wires} wires") ++
  (if count = 0 ∨ count = N.wires then [] else [s!"{count} values for {N.wires} wires"])

/-- The distance of two wires. -/
def wireGap : Rat := points 17

/-- The distance of two columns of a group. -/
def colGap : Rat := points 9

/-- The abscissae of the columns: `(x, comparators)` for each column, and for each group the
abscissa of its end; and the end of the wires. `room` is the room after each group. -/
def placed (room : Rat) :
    Rat → List (List (List (Nat × Nat × Nat))) →
      List (Rat × List (Nat × Nat × Nat)) × List Rat × Rat
  | x, [] => ([], [], x)
  | x, g :: gs =>
    let cols := g.zipIdx.map fun (c, k) => (x + (k : Rat) * colGap, c)
    withReduced (x + ((g.length : Rat) - 1) * colGap) fun stop =>
    let (rest, ends, last) := placed room (stop + room) gs
    (cols ++ rest, stop :: ends, last)

/-- The values after each group. -/
def values (N : SortingNetwork) (xs : List Int) : List (List Int) :=
  (N.layers.foldl (init := (xs, ([] : List (List Int)))) fun (xs, out) g =>
    let ys := g.foldl (fun xs (_, c) => compare (fun a b => decide (a ≤ b)) xs c) xs
    (ys, out ++ [ys])).2

section Draw

variable {K : Type} [Scalar K]

/-- The room after each group: more when the values are written there. -/
def roomAfter (input : List Int) (steps : Bool) : Rat :=
  if steps && !input.isEmpty then
    greatest (points 17) (input.map fun x => roomOf (toString x) + points 11)
  else points 17

/-- The elements of the network. With `input` the values at the start and at the end are written at
the wires, and with `steps := true` the values after each group too. A comparator that puts the
greater value on the upper wire is an arrow to that wire. For a network with a problem
(`SortingNetwork.problems`) it is a problem of the picture. -/
def elems (N : SortingNetwork) (input : List Int := []) (steps : Bool := false) : List (Elem K) :=
  match N.problems input.length with
  | p :: _ => [refusal s!"the picture of a sorting network: {p}"]
  | [] =>
    let room := roomAfter input steps
    let (cols, ends, stop) := placed room (points 15) (N.layers.map columns)
    withReduced stop fun stop =>
    let y := fun (i : Nat) => -(i : Rat) * wireGap
    let wires : List (Elem K) := (List.range N.wires).map fun i =>
      line (0, y i) (stop, y i) |>.width (3 / 5) |>.named s!"wire{i}"
    let marks : List (Elem K) := cols.flatMap fun (x, col) => col.flatMap fun (k, i, j) =>
      if i < j then
        [line (x, y i) (x, y j) |>.width (9 / 10) |>.named s!"cmp{k}",
          spot (x, y i) |>.named s!"cmp{k}-lo", spot (x, y j) |>.named s!"cmp{k}-hi"]
      else
        [withReduced ((x, y i), (x, y j)) fun (p, q) =>
            arrow (pt p) (pt q) |>.width (9 / 10) |>.named s!"cmp{k}",
          spot (x, y i) |>.named s!"cmp{k}-lo",
          withReduced (x, y j) fun p => coord s!"cmp{k}-hi" (pt p)]
    let value := fun (name : String) (x : Rat) (i : Nat) (v : Int) (side : Anchor) =>
      withReduced (x, y i - axis) fun p =>
        node (K := K) name s!"${v}$" |>.innerSep 0 |>.pos (pt p) side
    let vs := N.values input
    let last := if vs.isEmpty then input else vs.getLastD []
    let inner : List (Elem K) := if !steps then [] else
      ((vs.dropLast.zip ends).zipIdx).flatMap fun ((v, x), g) => v.zipIdx.map fun (v, i) =>
        withReduced (x + room / 2, y i + points 3) fun p =>
          node s!"value{i}-{g}" s!"${v}$" |>.textSize 7 |>.innerSep 0 |>.pos (pt p) .base
    wires ++ marks ++
      input.zipIdx.map (fun (v, i) => value s!"in{i}" (-points 5) i v .baseEast) ++ inner ++
      (if input.isEmpty then [] else
        last.zipIdx.map fun (v, i) => value s!"out{i}" (stop + points 5) i v .baseWest)

/-- The corners of the box of the drawing. -/
def box (N : SortingNetwork) (input : List Int := []) (steps : Bool := false) : QPoint × QPoint :=
  let (_, _, stop) := placed (roomAfter input steps) (points 15) (N.layers.map columns)
  let side := if input.isEmpty then 0 else
    greatest 0 (input.map fun x => roomOf (toString x)) + points 5
  ((-side, -((N.wires : Rat) - 1) * wireGap - points 5), (stop + side, points 5))

/-- The network as an element of a picture, with 28 points to the unit. -/
def draw (N : SortingNetwork) (input : List Int := []) (steps : Bool := false)
    (name : String := "") : Elem K :=
  .scope { name } (N.elems input steps)

end Draw

instance : ToPanel SortingNetwork Rat where
  toPanel name N := { name, body := N.elems, lo := N.box.1, hi := N.box.2 }

/-- The picture of the network alone. -/
def picture (N : SortingNetwork) (input : List Int := []) (steps : Bool := false)
    (title : String := "") (description : String := "") : Picture Rat :=
  sheet (N.elems input steps) title description

end SortingNetwork

end PILean.Logic
