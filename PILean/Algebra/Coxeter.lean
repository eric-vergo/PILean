/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Dynkin

/-!
# Coxeter diagrams

A `Coxeter` is a square matrix of natural numbers: the entry in row `i` and column `j` is the number
`m` in the relation `(sᵢ sⱼ) ^ m = 1` of a Coxeter group, and 0 stands for `∞`, as in Mathlib's
`CoxeterMatrix`. `Coxeter.IsCoxeter` decides that it is a Coxeter matrix: symmetric, 1 on the
diagonal, and no other entry 1.

`Coxeter.draw` draws the diagram:

```
(Coxeter.H 4).draw
(Coxeter.triangle 3 7 2).draw (labels := .generators)
Dynkin.F.cartan.coxeter.draw
```

Two vertices with the entry 2 are not joined: the two generators commute. Each other pair is joined
by a line, with the entry beside it when it is not 3. What is drawn is `Coxeter.edges`, so the
diagram determines the matrix (`Coxeter.ofEdges_edges`).

The vertices have the places of the Dynkin diagram with the same lines (`Cartan.places`): the usual
places for a known shape, a longest path for another tree, and else a circle. A matrix that is not a
Coxeter matrix is a problem of the picture, which is then not written.

## Main definitions

* `Coxeter`, `Coxeter.entry`, `Coxeter.IsCoxeter`, `Coxeter.problems`.
* `Coxeter.edges`, `Coxeter.ofEdges`: the lines with their numbers, and the matrix that has them.
* `Coxeter.I`, `Coxeter.H`, `Coxeter.triangle`: dihedral groups, the types H, and triangle groups.
* `Cartan.coxeter`: the Coxeter matrix that the usual rule gives for a Cartan matrix.
* `CoxeterLabels`, `Coxeter.draw`: the picture.

## Main results

* `Coxeter.ofEdges_edges`: a Coxeter matrix is read back from its lines.
* `Cartan.isCoxeter_coxeter`: the matrix that a Cartan matrix gives is a Coxeter matrix.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-- A square matrix of natural numbers, by its rows; 0 stands for `∞`: `⟨[[1, 5], [5, 1]]⟩`. -/
structure Coxeter where
  /-- The rows. -/
  rows : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Coxeter

/-! ### Matrices -/

/-- The number of rows. -/
def size (M : Coxeter) : Nat := M.rows.length

/-- The entry in row `i` and column `j`, both from 0; 2 outside the matrix. -/
def entry (M : Coxeter) (i j : Nat) : Nat := (M.rows.getD i []).getD j 2

/-- The matrix of the size `n` with the entries `f i j`. -/
def ofFn (n : Nat) (f : Nat → Nat → Nat) : Coxeter :=
  ⟨(List.range n).map fun i => (List.range n).map (f i)⟩

/-- The size of the matrix of a function. -/
@[simp] theorem size_ofFn (n : Nat) (f : Nat → Nat → Nat) : (ofFn n f).size = n := by
  simp [size, ofFn]

/-- The entries of the matrix of a function. -/
theorem entry_ofFn {n : Nat} {f : Nat → Nat → Nat} {i j : Nat} (hi : i < n) (hj : j < n) :
    (ofFn n f).entry i j = f i j := by
  simp [entry, ofFn, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj]

/-- The rows of the matrix of a function have the right length. -/
theorem length_of_mem_ofFn {n : Nat} {f : Nat → Nat → Nat} {r : List Nat}
    (hr : r ∈ (ofFn n f).rows) : r.length = n := by
  simp only [ofFn, List.mem_map] at hr
  obtain ⟨_, -, rfl⟩ := hr
  simp

/-- The property of a Coxeter matrix: the rows have the length of the matrix, the diagonal entries
are 1, no other entry is 1, and the matrix is symmetric. -/
def IsCoxeter (M : Coxeter) : Prop :=
  (∀ r ∈ M.rows, r.length = M.size) ∧ ∀ i, i < M.size → ∀ j, j < M.size →
    (M.entry i j = 1 ↔ i = j) ∧ M.entry i j = M.entry j i

instance (M : Coxeter) : Decidable M.IsCoxeter := inferInstanceAs (Decidable (_ ∧ _))

/-- What keeps the matrix from being a Coxeter matrix, in words; nothing for a Coxeter matrix. Rows
and columns are counted from 1. -/
def problems (M : Coxeter) : List String :=
  let n := M.size
  if M.IsCoxeter then []
  else if M.rows.any (·.length ≠ n) then ["the matrix is not square"]
  else (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    let (a, b) := (M.entry i j, M.entry j i)
    if i = j then
      if a = 1 then none else some s!"the entry ({i + 1}, {i + 1}) is {a}, and it must be 1"
    else if a = 1 then some s!"the entry ({i + 1}, {j + 1}) is 1, and only the diagonal has 1"
    else if a ≠ b then
      some s!"the entry ({i + 1}, {j + 1}) is {a}, and the entry ({j + 1}, {i + 1}) is {b}"
    else none

/-- Two matrices with rows of the right length and equal entries are equal. -/
theorem ext_entry {M N : Coxeter} (hs : M.size = N.size) (hM : ∀ r ∈ M.rows, r.length = M.size)
    (hN : ∀ r ∈ N.rows, r.length = N.size)
    (h : ∀ i, i < M.size → ∀ j, j < M.size → M.entry i j = N.entry i j) : M = N := by
  obtain ⟨xs⟩ := M
  obtain ⟨ys⟩ := N
  simp only [size] at hs hM hN h
  congr 1
  refine List.ext_getElem hs fun i h₁ h₂ => ?_
  have l₁ := hM _ (List.getElem_mem h₁)
  have l₂ := hN _ (List.getElem_mem h₂)
  refine List.ext_getElem (by omega) fun j h₃ h₄ => ?_
  have := h i h₁ j (by omega)
  simpa [entry, List.getD_eq_getElem?_getD, h₁, h₂, h₃, h₄] using this

/-! ### Lines -/

/-- The lines of the diagram: each pair of vertices `i < j` with an entry other than 2, and this
entry. -/
def edges (M : Coxeter) : List ((Nat × Nat) × Nat) :=
  (Cartan.pairs M.size).filterMap fun p =>
    (if M.entry p.1 p.2 = 2 then none else some (M.entry p.1 p.2)).map (p, ·)

/-- The members of `edges`. -/
theorem mem_edges {M : Coxeter} {i j m : Nat} :
    ((i, j), m) ∈ M.edges ↔ i < j ∧ j < M.size ∧ M.entry i j ≠ 2 ∧ m = M.entry i j := by
  simp only [edges, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, a, ha, rfl, rfl⟩
    rw [Cartan.mem_pairs] at hp
    split at ha
    · cases ha
    · next h => cases ha; exact ⟨hp.1, hp.2, h, rfl⟩
  · rintro ⟨h₁, h₂, h₃, rfl⟩
    exact ⟨(i, j), Cartan.mem_pairs.2 ⟨h₁, h₂⟩, _, ite_eq_right h₃, rfl, rfl⟩

/-- The matrix with `n` rows that has the lines `es`. -/
def ofEdges (n : Nat) (es : List ((Nat × Nat) × Nat)) : Coxeter :=
  ofFn n fun i j => if i = j then 1 else (es.lookup (min i j, max i j)).getD 2

/-- **The diagram determines the matrix**: a Coxeter matrix is the matrix of its lines. -/
theorem ofEdges_edges {M : Coxeter} (h : M.IsCoxeter) : ofEdges M.size M.edges = M := by
  refine ext_entry (by simp [ofEdges])
    (fun r hr => by simpa [ofEdges] using length_of_mem_ofFn hr) h.1 fun i hi j hj => ?_
  simp only [ofEdges, size_ofFn] at hi hj
  have key : ∀ i j, i < j → j < M.size → (M.edges.lookup (i, j)).getD 2 = M.entry i j := by
    intro i j hij hj
    rw [edges, Cartan.lookup_filterMap, ite_eq_left (Cartan.mem_pairs.2 ⟨hij, hj⟩)]
    split <;> simp [*]
  rw [ofEdges, entry_ofFn hi hj]
  split
  · next e => exact ((h.2 i hi j hj).1.2 e).symm
  · next e =>
    rcases Nat.lt_or_gt_of_ne e with hij | hij
    · rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij), key i j hij hj]
    · rw [Nat.min_eq_right (Nat.le_of_lt hij), Nat.max_eq_left (Nat.le_of_lt hij), key j i hij hi]
      exact (h.2 j hj i hi).2

/-- The formula beside a line with the number `m`: nothing for 3, and `\infty` for 0. -/
def lineText (m : Nat) : Option String :=
  if m = 3 then none else some (if m = 0 then "\\infty" else toString m)

/-! ### Groups -/

/-- The dihedral group of order `2 m`, the symmetries of the regular `m`-gon; `I 0` is the infinite
dihedral group. -/
def I (m : Nat) : Coxeter := ⟨[[1, m], [m, 1]]⟩

/-- The type `Hₙ`: a path with the number 5 on its first line. `H 3` is the group of the
icosahedron, and `H 4` that of the 600-cell. Mathlib numbers the generators in the opposite
order: its `CoxeterMatrix.H₃` and `CoxeterMatrix.H₄` have the 5 on the last line. -/
def H (n : Nat) : Coxeter :=
  ofFn n fun i j => if i = j then 1 else if i + 1 = j || j + 1 = i then
    if min i j = 0 then 5 else 3 else 2

/-- The group of the reflections in the sides of a triangle with the angles `π / p`, `π / q` and
`π / r`; the angle is 0 for the number 0. -/
def triangle (p q r : Nat) : Coxeter := ⟨[[1, p, r], [p, 1, q], [r, q, 1]]⟩

end Coxeter

/-- The Coxeter matrix of a Cartan matrix by the usual rule for the Weyl group: 2, 3, 4 or 6 for two
simple roots whose entries have the product 0, 1, 2 or 3, and `∞` for a larger product. -/
def Cartan.coxeter (M : Cartan) : Coxeter :=
  .ofFn M.size fun i j => if i = j then 1 else
    match (M.entry i j * M.entry j i).natAbs with
    | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0

/-- The matrix that the rule gives is a Coxeter matrix. -/
theorem Cartan.isCoxeter_coxeter (M : Cartan) : M.coxeter.IsCoxeter := by
  refine ⟨fun r hr => by simpa [coxeter] using Coxeter.length_of_mem_ofFn hr,
    fun i hi j hj => ?_⟩
  simp only [coxeter, Coxeter.size_ofFn] at hi hj
  simp only [coxeter, Coxeter.entry_ofFn hi hj, Coxeter.entry_ofFn hj hi]
  constructor
  · split
    · next h => simp [h]
    · next h =>
      simp only [h, iff_false]
      split <;> omega
  · rw [Int.mul_comm (M.entry j i)]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]

/-! ### The drawing -/

/-- What is written at the vertices of a Coxeter diagram. -/
inductive CoxeterLabels where
  /-- Nothing. -/
  | none
  /-- The generators `sᵢ`, from 1. -/
  | generators
  /-- The numbers, from 1. -/
  | numbers
  /-- These formulas, vertex by vertex. -/
  | these (fs : List String)
  deriving DecidableEq, Repr, Inhabited

namespace Coxeter

/-- The Cartan matrix with one line for each line of the diagram: it gives the vertices their
places. -/
def skeleton (M : Coxeter) : Cartan :=
  .ofFn M.size fun i j => if i = j then 2 else if M.entry i j = 2 then 0 else -1

/-- The labels of the vertices. -/
def labelTexts (M : Coxeter) : CoxeterLabels → List String
  | .none => []
  | .generators => (List.range M.size).map fun i => s!"$s_\{{i + 1}}$"
  | .numbers => (List.range M.size).map fun i => s!"${i + 1}$"
  | .these fs => fs.map fun f => s!"${f}$"

/-- The center of the formula `s` beside the middle of the line from `p` to `q`. It is above the
line, or, for vertices round a circle with the center `c`, outside. -/
def numberPlace (c : Option QPoint) (s : String) (p q : QPoint) : QPoint :=
  let m := midpoint p q
  let u := vperp (Cartan.direction p q)
  let out := match c with
    | some c => vdot u (vsub m c)
    | none => if u.2 = 0 then -u.1 else u.2
  let u := if out < 0 then vneg u else u
  vadd m (vadd (TextBox.support u (textHalf s)) (vsmul (1 / 9) u))

/-- The Coxeter diagram of the matrix as an element of a picture, one unit between two neighbors.
For a matrix that is not a Coxeter matrix the picture has a problem, the first one of
`Coxeter.problems`.

* `labels` says what is written at the vertices.
* `filled` has the numbers (from 0) of the vertices that are filled, for example those of a
  parabolic subgroup.
* `name` names the diagram: with `name := "H"`, `H.v3` is the center of the vertex number 3, from
  0. -/
def draw {K : Type} [Scalar K] (M : Coxeter) (labels : CoxeterLabels := .none)
    (filled : List Nat := []) (name : String := "") : Elem K :=
  withReduced M.rows fun rows =>
  let M : Coxeter := ⟨rows⟩
  match M.problems with
  | [] => withReduced M.skeleton.places fun ps =>
    let at_ := fun (i : Nat) => ps.getD i (0, 0)
    let n := M.size
    -- a connected diagram that is not a tree has its vertices on a circle
    let center := if n ≤ M.edges.length then
        some (vsmul (1 / (n : Rat)) (ps.foldl vadd (0, 0)))
      else none
    let numbers : List (Elem K) := M.edges.filterMap fun ((i, j), m) =>
      (lineText m).map fun s => withReduced (numberPlace center s (at_ i) (at_ j)) fun p =>
        node "" s!"${s}$" |>.pos (pt p)
    .scope {} (M.skeleton.drawAt ps (M.labelTexts labels) filled [] none name :: numbers)
  | p :: _ => refusal s!"the Coxeter diagram of a matrix that is not a Coxeter matrix: {p}"

end Coxeter

end PILean.Algebra
