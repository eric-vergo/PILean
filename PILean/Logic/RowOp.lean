/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Table

/-!
# Row operations and elimination

A `RowOp` exchanges two rows, multiplies a row by a number, or adds a multiple of a row to another
one. An `Elimination` is a matrix of rational numbers with the operations that are applied to it one
after the other. Its drawing computes every matrix from the one before it, so no matrix of the
picture can be wrong:

```
Elimination.of [[1, 2, 5], [3, 4, 6]] [[.add 1 0 (-3)], [.scale 1 (-1 / 2)], [.add 0 1 (-2)]]
  |>.augmented 2
Elimination.gauss [[0, 2, 4], [1, 1, 3]] 2
```

`Elimination.gauss` finds the operations: those of the algorithm of Gauss and Jordan. Rows are
counted from 0 in the data and from 1 in the picture, where `R_2 - 3R_1` says that this row takes
the place of `R_2`.

`Table.withRowOps` draws operations at the right side of one matrix instead: an arrow from the row
that is added to the row that changes, with the factor beside it.

## Main definitions

* `RowOp`, `RowOp.apply`, `RowOp.inverse`, `RowOp.Valid`.
* `SolvesSystem`: a vector solves the system of an augmented matrix.
* `Solves`: a vector is orthogonal to each row. For an augmented matrix and the vector `x` followed
  by `-1`, it says that `x` solves the system.
* `IsReduced`: a matrix is in reduced row echelon form.
* `Elimination`, `Elimination.gauss`, `Elimination.matrices`, `Elimination.draw`.
* `Table.withRowOps`.

## Main results

* `solvesSystem_iff`: a vector solves a system when it solves each equation.
* `RowOp.solves_apply`: a row operation does not change the solutions.
* `Elimination.solves_last`: the first and the last matrix of an elimination have the same
  solutions. `Elimination.solvesSystem_last` says it for systems.
-/

namespace PILean.Logic

open PILean.Picture PILean.Topology
open PILean.Algebra (refusal)

/-- The rows of a matrix of rational numbers. -/
abbrev RatRows := List (List Rat)

/-- An operation on the rows of a matrix, which are counted from 0. -/
inductive RowOp where
  /-- The rows `i` and `j` are exchanged. -/
  | swap (i j : Nat)
  /-- Row `i` is multiplied by `c`. -/
  | scale (i : Nat) (c : Rat)
  /-- `c` times row `j` is added to row `i`. -/
  | add (i j : Nat) (c : Rat)
  deriving DecidableEq, Repr, Inhabited

namespace RowOp

/-- `c` times the row `r`. -/
def scaled (c : Rat) (r : List Rat) : List Rat := r.map (c * ·)

/-- The row `r` with `c` times the row `s` added. -/
def plus (r : List Rat) (c : Rat) (s : List Rat) : List Rat :=
  List.zipWith (fun x y => x + c * y) r s

/-- Row `k` of the matrix after the operation. -/
def rowAfter (M : RatRows) (k : Nat) (r : List Rat) : RowOp → List Rat
  | .swap i j => if k = i then M.getD j [] else if k = j then M.getD i [] else r
  | .scale i c => if k = i then scaled c r else r
  | .add i j c => if k = i then plus r c (M.getD j []) else r

/-- The matrix after the operation. -/
def apply (op : RowOp) (M : RatRows) : RatRows := M.mapIdx fun k r => op.rowAfter M k r

/-- The property that the operation can be applied to a matrix of `m` rows and can be undone: its
rows exist, the two rows are different, and the factor of `scale` is not zero. -/
def Valid (m : Nat) : RowOp → Prop
  | .swap i j => i < m ∧ j < m ∧ i ≠ j
  | .scale i c => i < m ∧ c ≠ 0
  | .add i j _ => i < m ∧ j < m ∧ i ≠ j

instance (m : Nat) (op : RowOp) : Decidable (op.Valid m) := by
  cases op <;> unfold Valid <;> infer_instance

/-- The operation that undoes `op`. -/
def inverse : RowOp → RowOp
  | .swap i j => .swap i j
  | .scale i c => .scale i c⁻¹
  | .add i j c => .add i j (-c)

/-- The factor `c` in front of a row: nothing for 1, and a sign for -1. -/
def factor (c : Rat) : String :=
  if c = 1 then "" else if c = -1 then "-" else Entry.ofRat c

/-- The formula of the operation, with the rows counted from 1. -/
def tex : RowOp → String
  | .swap i j => s!"R_\{{i + 1}} \\leftrightarrow R_\{{j + 1}}"
  | .scale i c => s!"{factor c}R_\{{i + 1}}"
  | .add i j c =>
    s!"R_\{{i + 1}} {if c < 0 then "-" else "+"} {factor (if c < 0 then -c else c)}R_\{{j + 1}}"

end RowOp

/-! ### Solutions -/

/-- The scalar product of a row and a vector. -/
def rowDot (r v : List Rat) : Rat := (List.zipWith (· * ·) r v).sum

/-- The property that the vector `v` is orthogonal to each row of `M`. When `M` is the augmented
matrix of a system and `v` is `x` followed by `-1`, it says that `x` solves the system. The lengths
are not compared, and entries without a partner do not count; `SolvesSystem` compares them. -/
def Solves (v : List Rat) (M : RatRows) : Prop := ∀ r ∈ M, rowDot r v = 0

instance (v : List Rat) (M : RatRows) : Decidable (Solves v M) :=
  inferInstanceAs (Decidable (∀ r ∈ M, _))

/-- The property that each row of `M` has `n` entries. -/
def HasWidth (n : Nat) (M : RatRows) : Prop := ∀ r ∈ M, r.length = n

instance (n : Nat) (M : RatRows) : Decidable (HasWidth n M) :=
  inferInstanceAs (Decidable (∀ r ∈ M, _))

/-- The property that the vector `x` solves the system with the augmented matrix `M`: each row has
one entry for each coordinate of `x` and the right side after them, and the equation of the row holds.
The equation `a₁x₁ + … + aₙxₙ = b` is written as `a₁x₁ + … + aₙxₙ - b = 0`. -/
def SolvesSystem (x : List Rat) (M : RatRows) : Prop :=
  HasWidth (x.length + 1) M ∧ Solves (x ++ [-1]) M

instance (x : List Rat) (M : RatRows) : Decidable (SolvesSystem x M) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The product of the row `(a, b)` and the vector `(x, -1)` is `a ⬝ x - b`. -/
theorem rowDot_append (a x : List Rat) (b : Rat) (h : a.length = x.length) :
    rowDot (a ++ [b]) (x ++ [-1]) = rowDot a x - b := by
  unfold rowDot
  rw [List.zipWith_append h, List.sum_append]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil]
  grind

/-- A vector solves a system exactly when each row is `(a, b)` with as many entries in `a` as the
vector has, and with `a ⬝ x = b`. -/
theorem solvesSystem_iff (x : List Rat) (M : RatRows) : SolvesSystem x M ↔
    ∀ r ∈ M, ∃ a b, r = a ++ [b] ∧ a.length = x.length ∧ rowDot a x = b := by
  constructor
  · rintro ⟨hw, hs⟩ r hr
    have hl := hw r hr
    have hne : r ≠ [] := by rintro rfl; simp at hl
    have he := (List.dropLast_concat_getLast hne).symm
    have hd : r.dropLast.length = x.length := by simp [hl]
    refine ⟨r.dropLast, r.getLast hne, he, hd, ?_⟩
    have := hs r hr
    rw [he, rowDot_append _ _ _ hd] at this
    grind
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;> obtain ⟨a, b, rfl, hl, hb⟩ := h r hr
    · simp [hl]
    · rw [rowDot_append _ _ _ hl, hb]
      grind

private theorem rowDot_scaled (c : Rat) (r v : List Rat) :
    rowDot (RowOp.scaled c r) v = c * rowDot r v := by
  induction r generalizing v with
  | nil => simp [rowDot, RowOp.scaled]
  | cons x r ih =>
    cases v with
    | nil => simp [rowDot, RowOp.scaled]
    | cons y v =>
      have := ih v
      simp only [rowDot, RowOp.scaled, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        at this ⊢
      rw [this]
      grind

private theorem rowDot_plus (r : List Rat) (c : Rat) (s v : List Rat) (h : r.length = s.length) :
    rowDot (RowOp.plus r c s) v = rowDot r v + c * rowDot s v := by
  induction r generalizing s v with
  | nil => cases s <;> simp_all [rowDot, RowOp.plus, Rat.add_zero]
  | cons x r ih =>
    cases s with
    | nil => simp at h
    | cons z s =>
      cases v with
      | nil => simp [rowDot, Rat.add_zero]
      | cons y v =>
        have := ih s v (by simpa using h)
        simp only [rowDot, RowOp.plus, List.zipWith_cons_cons, List.sum_cons] at this ⊢
        rw [this]
        grind

private theorem solves_iff (v : List Rat) (M : RatRows) :
    Solves v M ↔ ∀ (k : Nat) (r : List Rat), M[k]? = some r → rowDot r v = 0 := by
  constructor
  · intro h k r hr
    exact h r (List.mem_of_getElem? hr)
  · intro h r hr
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hr
    exact h k r hk

namespace RowOp

/-- An operation keeps the number of the rows. -/
@[simp] theorem length_apply (op : RowOp) (M : RatRows) : (op.apply M).length = M.length := by
  simp [apply]

/-- Row `k` after an operation. -/
theorem getElem?_apply (op : RowOp) (M : RatRows) (k : Nat) :
    (op.apply M)[k]? = M[k]?.map fun r => op.rowAfter M k r := by
  simp [apply, List.getElem?_mapIdx]

private theorem getD_eq {M : RatRows} {j : Nat} (h : j < M.length) :
    M[j]? = some (M.getD j []) := by
  simp [List.getD, h]

/-- An operation keeps the length of the rows. -/
theorem hasWidth_apply {op : RowOp} {M : RatRows} {n : Nat} (hop : op.Valid M.length)
    (h : HasWidth n M) : HasWidth n (op.apply M) := by
  intro r hr
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hr
  rw [getElem?_apply] at hk
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hw : ∀ j, j < M.length → (M.getD j []).length = n := fun j hj =>
    h _ (List.mem_of_getElem? (getD_eq hj))
  have hs' := h s (List.mem_of_getElem? hs)
  cases op with
  | swap i j =>
    obtain ⟨hi, hj, -⟩ := hop
    simp only [rowAfter]
    split
    · exact hw j hj
    · split
      · exact hw i hi
      · exact hs'
  | scale i c =>
    simp only [rowAfter]
    split <;> simp [scaled, hs']
  | add i j c =>
    obtain ⟨-, hj, -⟩ := hop
    simp only [rowAfter]
    split
    · simp only [plus, List.length_zipWith, hw j hj, hs', Nat.min_self]
    · exact hs'

/-- A row operation does not change the solutions: `v` is orthogonal to the rows after it exactly
when it is orthogonal to the rows before it. -/
theorem solves_apply {op : RowOp} {M : RatRows} {n : Nat} (v : List Rat) (hop : op.Valid M.length)
    (h : HasWidth n M) : Solves v (op.apply M) ↔ Solves v M := by
  have hw : ∀ j, j < M.length → (M.getD j []).length = n := fun j hj =>
    h _ (List.mem_of_getElem? (getD_eq hj))
  rw [solves_iff, solves_iff]
  constructor
  · intro H k r hr
    have at_ : ∀ {k r}, M[k]? = some r → rowDot (op.rowAfter M k r) v = 0 := fun {k r} hr =>
      H k _ (by rw [getElem?_apply, hr]; rfl)
    cases op with
    | swap i j =>
      obtain ⟨hi, hj, hij⟩ := hop
      by_cases h1 : k = i
      · subst h1
        have := at_ (getD_eq hj)
        have e := getD_eq hi
        rw [hr] at e
        simp only [rowAfter, Ne.symm hij, ite_false, ite_true, ← Option.some.inj e] at this
        exact this
      · by_cases h2 : k = j
        · subst h2
          have := at_ (getD_eq hi)
          have e := getD_eq hj
          rw [hr] at e
          simp only [rowAfter, ite_true, ← Option.some.inj e] at this
          exact this
        · simpa [rowAfter, h1, h2] using at_ hr
    | scale i c =>
      have := at_ hr
      simp only [rowAfter] at this
      split at this
      · rw [rowDot_scaled] at this
        exact (Rat.mul_eq_zero.1 this).resolve_left hop.2
      · exact this
    | add i j c =>
      obtain ⟨hi, hj, hij⟩ := hop
      have := at_ hr
      simp only [rowAfter] at this
      split at this
      · have hj0 := at_ (getD_eq hj)
        simp only [rowAfter, Ne.symm hij, ite_false] at hj0
        rw [rowDot_plus _ _ _ _ (by rw [hw j hj, h r (List.mem_of_getElem? hr)]), hj0] at this
        grind
      · exact this
  · intro H k r hr
    rw [getElem?_apply] at hr
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hr
    have hs0 := H k s hs
    cases op with
    | swap i j =>
      obtain ⟨hi, hj, -⟩ := hop
      simp only [rowAfter]
      split
      · exact H j _ (getD_eq hj)
      · split
        · exact H i _ (getD_eq hi)
        · exact hs0
    | scale i c =>
      simp only [rowAfter]
      split
      · rw [rowDot_scaled, hs0, Rat.mul_zero]
      · exact hs0
    | add i j c =>
      obtain ⟨-, hj, -⟩ := hop
      simp only [rowAfter]
      split
      · rw [rowDot_plus _ _ _ _ (by rw [hw j hj, h s (List.mem_of_getElem? hs)]), hs0,
          H j _ (getD_eq hj)]
        grind
      · exact hs0

end RowOp

/-! ### Reduced matrices -/

/-- The place of the first entry of a row that is not zero. -/
def leading? (r : List Rat) : Option Nat := r.findIdx? (· ≠ 0)

/-- The property that the first `n` columns of the matrix are in reduced row echelon form: the
leading entry of each row is 1 and is the only entry of its column that is not zero, it is on the
right of those above it, and the rows of zeros are the last ones. -/
def IsReduced (n : Nat) (M : RatRows) : Prop :=
  let leads := M.map fun r => leading? (r.take n)
  (∀ p ∈ leads.zip (leads.drop 1), match p with
    | (some a, some b) => a < b
    | (none, some _) => False
    | (_, none) => True) ∧
  ∀ q ∈ leads.zipIdx, ∀ j ∈ q.1, ∀ p ∈ M.zipIdx, p.1.getD j 0 = if p.2 = q.2 then 1 else 0

instance (n : Nat) (M : RatRows) : Decidable (IsReduced n M) := by
  unfold IsReduced
  have : ∀ p : Option Nat × Option Nat, Decidable (match p with
      | (some a, some b) => a < b
      | (none, some _) => False
      | (_, none) => True) := by
    rintro ⟨_ | a, _ | b⟩ <;> infer_instance
  infer_instance

/-! ### Eliminations -/

/-- A matrix with row operations that are applied one after the other. The operations of one step
are written over one arrow. -/
structure Elimination where
  /-- The first matrix. -/
  start : RatRows
  /-- The steps, each with its operations in order. -/
  steps : List (List RowOp)
  /-- The number of the columns on the left of the line of an augmented matrix, if there is one. -/
  bar : Option Nat := none
  /-- The delimiters. -/
  delim : Delim := .paren
  /-- True if the leading entry of each row is tinted in the last matrix. -/
  pivots : Bool := false
  /-- The greatest number of matrices in a row of the picture. -/
  perRow : Nat := 4
  deriving DecidableEq, Repr

namespace Elimination

/-- The elimination that applies `steps` to the matrix with the rows `start`. -/
def of (start : RatRows) (steps : List (List RowOp)) : Elimination := { start, steps }

/-- The matrix after the operations `ops`. -/
def applyAll (M : RatRows) (ops : List RowOp) : RatRows := ops.foldl (fun M op => op.apply M) M

/-- The matrices after each step, for the matrix `M` and the steps `steps`. -/
def matricesFrom (M : RatRows) : List (List RowOp) → List RatRows
  | [] => []
  | s :: ss => withReduced (applyAll M s) fun N => N :: matricesFrom N ss

/-- All matrices: the first one, and one after each step. -/
def matrices (E : Elimination) : List RatRows := E.start :: matricesFrom E.start E.steps

/-- The last matrix. -/
def last (E : Elimination) : RatRows := applyAll E.start E.steps.flatten

/-- The elimination with a line after `n` columns of each matrix. -/
def augmented (E : Elimination) (n : Nat) : Elimination := { E with bar := some n }

/-- The elimination with the leading entries of the last matrix tinted. -/
def markPivots (E : Elimination) : Elimination := { E with pivots := true }

/-- The steps of the algorithm of Gauss and Jordan from column `col` on, for a matrix `M` whose
first `row` rows are done: in each column, a row with an entry that is not zero goes up, its entry
becomes 1, and the other entries of the column become 0. -/
def gaussFrom : Nat → Nat → Nat → RatRows → List (List RowOp)
  | 0, _, _, _ => []
  | fuel + 1, col, row, M =>
    let entry := fun (i : Nat) => (M.getD i []).getD col 0
    match ((List.range M.length).drop row).find? fun i => entry i ≠ 0 with
    | none => gaussFrom fuel (col + 1) row M
    | some p =>
      let s₁ : List RowOp := if p = row then [] else [.swap row p]
      let c := entry p
      let s₂ : List RowOp := if c = 1 then [] else [.scale row c⁻¹]
      let s₃ : List RowOp := (List.range M.length).filterMap fun i =>
        let x := if i = p then entry row else entry i
        if i = row || x = 0 then none else some (.add i row (-x))
      withReduced (applyAll M (s₁ ++ s₂ ++ s₃)) fun N =>
        [s₁, s₂, s₃].filter (!·.isEmpty) ++ gaussFrom fuel (col + 1) (row + 1) N

/-- The elimination of Gauss and Jordan on the first `n` columns of the matrix `M`. When `M` has
more columns, it is drawn as an augmented matrix. -/
def gauss (M : RatRows) (n : Nat := (M.headD []).length) : Elimination :=
  { start := M, steps := gaussFrom n 0 0 M
    bar := if n < (M.headD []).length then some n else none, pivots := true }

/-- What is wrong with the elimination: rows of different lengths, or an operation that cannot be
undone, such as a multiplication by 0. -/
def problems (E : Elimination) : List String :=
  let m := E.start.length
  (matrixOf E.start).problems ++
    ((E.steps.flatten.filter fun op => !decide (op.Valid m)).map fun op =>
      s!"the row operation {op.tex} is not possible for {m} rows") ++
    ((E.bar.filter ((E.start.headD []).length < ·)).toList.map fun n =>
      s!"a line after {n} columns")

private theorem hasWidth_applyAll (ops : List RowOp) (M : RatRows) (n : Nat)
    (hw : HasWidth n M) (h : ∀ op ∈ ops, op.Valid M.length) : HasWidth n (applyAll M ops) := by
  induction ops generalizing M with
  | nil => exact hw
  | cons op ops ih =>
    exact ih (op.apply M) (RowOp.hasWidth_apply (h op (List.mem_cons_self ..)) hw) fun o ho => by
      rw [RowOp.length_apply]; exact h o (List.mem_cons_of_mem _ ho)

private theorem solves_applyAll (ops : List RowOp) (M : RatRows) (n : Nat) (v : List Rat)
    (hw : HasWidth n M) (h : ∀ op ∈ ops, op.Valid M.length) :
    Solves v (applyAll M ops) ↔ Solves v M := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih =>
    have h1 := h op (List.mem_cons_self ..)
    have := ih (op.apply M) (RowOp.hasWidth_apply h1 hw) fun o ho => by
      rw [RowOp.length_apply]; exact h o (List.mem_cons_of_mem _ ho)
    exact this.trans (RowOp.solves_apply v h1 hw)

/-- The last matrix of an elimination has the solutions of the first one, when each operation can be
undone. -/
theorem solves_last (E : Elimination) (n : Nat) (v : List Rat) (hw : HasWidth n E.start)
    (h : ∀ op ∈ E.steps.flatten, op.Valid E.start.length) :
    Solves v E.last ↔ Solves v E.start :=
  solves_applyAll _ _ n v hw h

/-- The first and the last system of an elimination have the same solutions among the vectors with a
coordinate for each column but the last one, when each operation can be undone. -/
theorem solvesSystem_last (E : Elimination) (x : List Rat) (hw : HasWidth (x.length + 1) E.start)
    (h : ∀ op ∈ E.steps.flatten, op.Valid E.start.length) :
    SolvesSystem x E.last ↔ SolvesSystem x E.start := by
  have := E.solves_last _ (x ++ [-1]) hw h
  exact ⟨fun hx => ⟨hw, this.1 hx.2⟩, fun hx => ⟨hasWidth_applyAll _ _ _ hw h, this.2 hx.2⟩⟩

/-! ### The drawing -/

/-- The matrix number `k` of the elimination as a table; `final` is true for the last one. -/
def tableOf (E : Elimination) (M : RatRows) (final : Bool) : Table :=
  let t := matrixOf M E.delim
  let t := match E.bar with
    | some n => t.augmented n
    | none => t
  if E.pivots && final then
    M.zipIdx.foldl (init := t) fun t (r, i) =>
      match leading? (r.take (E.bar.getD r.length)) with
      | some j => t.highlight (i, j)
      | none => t
  else t

/-- A place in the row of the matrices. -/
structure Cursor where
  /-- The abscissa where the next matrix starts. -/
  x : Rat := 0
  /-- The ordinate of the middle of the row. -/
  y : Rat := 0
  /-- The number of the matrices in the row so far. -/
  count : Nat := 0
  /-- The greatest abscissa of all rows. -/
  right : Rat := 0

/-- The places of the matrices: for each the vector that moves it, and the two ends of the arrow to
it with the operations. The boxes are those of the tables. -/
def layoutFrom (E : Elimination) (c : Cursor) :
    List (Table × List RowOp) → List (Table × List RowOp × QPoint × Option (QPoint × QPoint))
  | [] => []
  | (t, ops) :: rest =>
    let ((x0, y0), (x1, y1)) := t.box
    let room := greatest (points 22) (ops.map fun op => roomOf op.tex * (4 / 5) + points 10)
    let gap := points 6
    let newRow := 0 < c.count && c.count % E.perRow = 0
    let y := if newRow then c.y - (y1 - y0) - points 24 else c.y
    let start := if newRow then 0 else c.x
    let arrow := if c.count = 0 then none else some ((start + gap, y), (start + gap + room, y))
    let x := if c.count = 0 then start else start + 2 * gap + room
    withReduced ((x - x0, y - (y0 + y1) / 2), x + x1 - x0) fun (v, stop) =>
    (t, ops, v, arrow) ::
      layoutFrom E { x := stop, y, count := c.count + 1, right := max c.right stop } rest

/-- The matrices with the operations before each, and their places. -/
def layout (E : Elimination) : List (Table × List RowOp × QPoint × Option (QPoint × QPoint)) :=
  let Ms := E.matrices
  let tables := Ms.zipIdx.map fun (M, k) => E.tableOf M (k + 1 = Ms.length)
  layoutFrom E {} (tables.zip ([] :: E.steps))

/-- The corners of the box of the drawing. -/
def box (E : Elimination) : QPoint × QPoint :=
  let boxes := E.layout.map fun (t, _, v, _) =>
    let (p, q) := t.box
    ((p.1 + v.1, p.2 + v.2), (q.1 + v.1, q.2 + v.2))
  match boxes with
  | [] => ((0, 0), (0, 0))
  | b :: bs => bs.foldl (init := b) fun (p, q) (p', q') =>
    ((min p.1 p'.1, min p.2 p'.2), (max q.1 q'.1, max q.2 q'.2))

/-- The elements of the elimination: matrix `k` is the scope `m0`, `m1`, …, and the arrow to it is
`step1`, …, with its operations above it. -/
def elems {K : Type} [Scalar K] (E : Elimination) : List (Elem K) :=
  match E.problems with
  | p :: _ => [refusal s!"the picture of an elimination: {p}"]
  | [] => E.layout.zipIdx.flatMap fun ((t, ops, v, arrow), k) =>
    let steps : List (Elem K) := match arrow with
      | none => []
      | some (p, q) => withReduced (p, q) fun (p, q) =>
        (Picture.arrow (pt p) (pt q) |>.named s!"step{k}") ::
          ops.reverse.zipIdx.map fun (op, i) =>
            withReduced ((p.1 + q.1) / 2, p.2 + points (5 + 10 * i)) fun r =>
              node "" s!"${op.tex}$" |>.textSize 8 |>.innerSep 0 |>.pos (pt r) .base
    steps ++ [t.draw s!"m{k}" |>.shift (Scalar.ofRat v.1, Scalar.ofRat v.2)]

/-- The elimination as an element of a picture, with 28 points to the unit. -/
def draw {K : Type} [Scalar K] (E : Elimination) (name : String := "") : Elem K :=
  .scope { name } E.elems

instance : ToPanel Elimination Rat where
  toPanel name E := { name, body := E.elems, lo := E.box.1, hi := E.box.2 }

/-- The picture of the elimination alone. -/
def picture (E : Elimination) (title : String := "") (description : String := "") : Picture Rat :=
  sheet E.elems title description

end Elimination

/-! ### Operations at the side of a matrix -/

/-- The matrix with row operations at its right side: an arrow from the row that is added to the
row that changes, with the factor beside it, an arrow with two tips for an exchange, and the factor
alone for a multiplication. The operations stand beside each other, in order. The result is an
element, with the names of the parts of the matrix. -/
def Table.withRowOps {K : Type} [Scalar K] (t : Table) (ops : List RowOp) (name : String := "") :
    Elem K :=
  let bad := t.problems ++ ((ops.filter fun op => !decide (op.Valid t.nRows)).map fun op =>
    s!"the row operation {op.tex} is not possible for {t.nRows} rows")
  match bad with
  | p :: _ => refusal s!"the picture of a matrix: {p}"
  | [] =>
    let P := t.places
    let y := fun (i : Nat) => (P.row i).1
    let marks := (ops.zipIdx.foldl (init := (t.box.2.1 + points 5, ([] : List (Elem K))))
      fun (x, es) (op, k) =>
        let label := fun (s : String) (x y : Rat) (name : String) =>
          withReduced (x, y - axis) fun p =>
            node name s!"${s}$" |>.textSize 8 |>.innerSep 0 |>.pos (pt p) .baseWest
        let route := fun (i j : Nat) (tips : Tips) => withReduced
          [(x, y j), (x + points 13, y j), (x + points 13, y i), (x, y i)] fun ps =>
            polyline (K := K) (ps.map pt) |>.tips tips |>.width (4 / 5) |>.named s!"op{k}"
        match op with
        | .swap i j => (x + points 19, es ++ [route i j { tail := [{}], head := [{}] }])
        | .scale i c =>
          let s := s!"\\cdot {if c < 0 then s!"({Entry.ofRat c})" else Entry.ofRat c}"
          (x + roomOf s + points 8, es ++ [label s x (y i) s!"op{k}"])
        | .add i j c =>
          let s := Entry.ofRat c
          (x + points 21 + (Entry.num c).width,
            es ++ [route i j { head := [{}] },
              label s (x + points 16) ((y i + y j) / 2) s!"factor{k}"])).2
    .scope { name } (t.elems ++ marks)

end PILean.Logic
