/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Cartan matrices and their types

A `Cartan` is a square matrix of integers. `Cartan.IsCartan` decides that it is a generalized Cartan
matrix: 2 on the diagonal, no positive entry elsewhere, and zeros in symmetric places. The entry in
row `i` and column `j` is `⟨αᵢ, αⱼ^∨⟩ = 2 (αᵢ, αⱼ) / (αⱼ, αⱼ)`, as in Bourbaki and in Mathlib's
`CartanMatrix`; Kac writes the transpose (`Cartan.transpose`).

A `DynkinType` is a name of a type: finite (`Dynkin.E 8`), affine (`(Dynkin.E 8).affine`) or twisted
affine (`(Dynkin.E 6).twisted`). `DynkinType.cartan` is its matrix, with the simple roots in
Bourbaki's order, and with the affine root first. `Cartan.type?` goes the other way: it finds the
type of a connected matrix, and the order of its roots.

## The bonds

Two simple roots with entries that are not zero are joined by a *bond*. `BondSign` is what a Dynkin
diagram draws for it: a number of lines with or without an arrow, or a pair of numbers.
`BondSign.entries` reads the two entries back. So the diagram determines the matrix
(`Cartan.ofBonds_bonds`).

## Main definitions

* `Cartan`, `Cartan.entry`, `Cartan.IsCartan`, `Cartan.transpose`, `Cartan.components`.
* `Cartan.problems`: what keeps a matrix from being a Cartan matrix, in words.
* `BondSign`, `Cartan.bondAt`, `Cartan.bonds`, `Cartan.ofBonds`.
* `DynkinType`, `Dynkin.A`, …, `Dynkin.G`, `DynkinType.affine`, `DynkinType.twisted`,
  `DynkinType.cartan`, `DynkinType.valid`.
* `Cartan.marks?`: the coefficients of the null root of an affine matrix.
* `Cartan.type?`: the type of a connected matrix.

## Main results

* `BondSign.entries_sign`, `Cartan.ofBonds_bonds`: a Cartan matrix is read back from its bonds.
* `Cartan.marks?_sound`: the marks are positive and are orthogonal to all simple roots.
* `Cartan.type?_sound`: the matrix is that of the type, in the order that `type?` gives.
-/

namespace PILean.Algebra

/-! ### Matrices -/

/-- A square matrix of integers, by its rows: `⟨[[2, -1], [-1, 2]]⟩`. -/
structure Cartan where
  /-- The rows. -/
  rows : List (List Int)
  deriving DecidableEq, Repr, Inhabited

namespace Cartan

/-- The number of rows. -/
def size (M : Cartan) : Nat := M.rows.length

/-- The entry in row `i` and column `j`, both from 0; zero outside the matrix. -/
def entry (M : Cartan) (i j : Nat) : Int := (M.rows.getD i []).getD j 0

/-- The matrix of the size `n` with the entries `f i j`. -/
def ofFn (n : Nat) (f : Nat → Nat → Int) : Cartan :=
  ⟨(List.range n).map fun i => (List.range n).map (f i)⟩

/-- The size of the matrix of a function. -/
@[simp] theorem size_ofFn (n : Nat) (f : Nat → Nat → Int) : (ofFn n f).size = n := by
  simp [size, ofFn]

/-- The entries of the matrix of a function. -/
theorem entry_ofFn {n : Nat} {f : Nat → Nat → Int} {i j : Nat} (hi : i < n) (hj : j < n) :
    (ofFn n f).entry i j = f i j := by
  simp [entry, ofFn, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj]

/-- The transposed matrix: the other convention for the entries, and the matrix of the dual root
system. -/
def transpose (M : Cartan) : Cartan := ofFn M.size fun i j => M.entry j i

/-- The property of a generalized Cartan matrix: the rows have the length of the matrix, the
diagonal entries are 2, the other entries are not positive, and an entry is zero exactly when the
entry in the transposed place is. -/
def IsCartan (M : Cartan) : Prop :=
  (∀ r ∈ M.rows, r.length = M.size) ∧ ∀ i, i < M.size → ∀ j, j < M.size →
    if i = j then M.entry i j = 2
    else M.entry i j ≤ 0 ∧ (M.entry i j = 0 ↔ M.entry j i = 0)

instance (M : Cartan) : Decidable M.IsCartan := inferInstanceAs (Decidable (_ ∧ _))

/-- What keeps the matrix from being a Cartan matrix, in words; nothing for a Cartan matrix. Rows
and columns are counted from 1. -/
def problems (M : Cartan) : List String :=
  let n := M.size
  if M.IsCartan then []
  else if M.rows.any (·.length ≠ n) then ["the matrix is not square"]
  else (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    let (a, b) := (M.entry i j, M.entry j i)
    if i = j then
      if a = 2 then none else some s!"the entry ({i + 1}, {i + 1}) is {a}, and it must be 2"
    else if 0 < a then some s!"the entry ({i + 1}, {j + 1}) is {a}, and it must not be positive"
    else if a = 0 ∧ b ≠ 0 then
      some s!"the entry ({i + 1}, {j + 1}) is 0, and the entry ({j + 1}, {i + 1}) is not"
    else none

/-- Two matrices with rows of the right length and equal entries are equal. -/
theorem ext_entry {M N : Cartan} (hs : M.size = N.size) (hM : ∀ r ∈ M.rows, r.length = M.size)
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

/-- The vertices joined with the vertex `i`. -/
def neighbors (M : Cartan) (i : Nat) : List Nat :=
  (List.range M.size).filter fun j => j ≠ i && M.entry i j ≠ 0

/-- The vertices that a path of at most `fuel` bonds joins with a vertex of `seen`. -/
def reach (M : Cartan) : Nat → List Nat → List Nat
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := (List.range M.size).filter fun j =>
      !seen.contains j && seen.any fun i => M.entry i j ≠ 0
    if next.isEmpty then seen else reach M fuel (seen ++ next)

/-- The vertices of each connected part, in increasing order. -/
def components (M : Cartan) : List (List Nat) :=
  ((List.range M.size).map fun i =>
    let c := M.reach M.size [i]
    (List.range M.size).filter c.contains).eraseDups

/-- The matrix of the vertices `vs`, in this order. -/
def part (M : Cartan) (vs : List Nat) : Cartan :=
  ⟨vs.map fun i => vs.map (M.entry i)⟩

end Cartan

/-! ### Bonds -/

/-- What a Dynkin diagram draws between two vertices `i` and `j`. -/
inductive BondSign where
  /-- One line: both entries are -1. -/
  | line
  /-- `n` lines with an arrow to `j`, the shorter root: the entries `(-n, -1)`, for `n` from 2
  to 4. -/
  | toSecond (n : Nat)
  /-- `n` lines with an arrow to `i`, the shorter root: the entries `(-1, -n)`. -/
  | toFirst (n : Nat)
  /-- Two lines with an arrow at each end: both entries are -2. -/
  | both
  /-- One thick line with the two entries, without their signs. -/
  | pair (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace BondSign

/-- The sign of the bond with the entries `a = M i j` and `b = M j i`. -/
def ofEntries (a b : Int) : BondSign :=
  if a = -1 ∧ b = -1 then .line
  else if a = -2 ∧ b = -2 then .both
  else if b = -1 ∧ -4 ≤ a then .toSecond a.natAbs
  else if a = -1 ∧ -4 ≤ b then .toFirst b.natAbs
  else .pair a.natAbs b.natAbs

/-- The entries `(M i j, M j i)` that a sign stands for. -/
def entries : BondSign → Int × Int
  | .line => (-1, -1)
  | .toSecond n => (-(n : Int), -1)
  | .toFirst n => (-1, -(n : Int))
  | .both => (-2, -2)
  | .pair a b => (-(a : Int), -(b : Int))

/-- The entries are read back from the sign. -/
theorem entries_sign {a b : Int} (ha : a < 0) (hb : b < 0) : (ofEntries a b).entries = (a, b) := by
  unfold ofEntries
  repeat' split
  all_goals simp only [entries, Prod.mk.injEq]
  all_goals omega

/-- The number of lines. -/
def lines : BondSign → Nat
  | .line | .pair .. => 1
  | .toSecond n | .toFirst n => n
  | .both => 2

end BondSign

namespace Cartan

/-- The pairs `(i, j)` with `i < j < n`. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (i, ·)

/-- The members of `pairs`. -/
theorem mem_pairs {n i j : Nat} : (i, j) ∈ pairs n ↔ i < j ∧ j < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨i, by omega, j, ⟨h.2, h.1⟩, rfl, rfl⟩

/-- The sign of the bond between two vertices, or `none` when they are not joined. -/
def bondAt (M : Cartan) (p : Nat × Nat) : Option BondSign :=
  if M.entry p.1 p.2 = 0 then none
  else some (BondSign.ofEntries (M.entry p.1 p.2) (M.entry p.2 p.1))

/-- The bonds of the matrix: for each pair of vertices `i < j` with entries that are not zero, the
pair and the sign of the bond. -/
def bonds (M : Cartan) : List ((Nat × Nat) × BondSign) :=
  (pairs M.size).filterMap fun p => (M.bondAt p).map (p, ·)

/-- The matrix with `n` rows that has the bonds `bs`. -/
def ofBonds (n : Nat) (bs : List ((Nat × Nat) × BondSign)) : Cartan :=
  ofFn n fun i j =>
    if i = j then 2
    else if i < j then ((bs.lookup (i, j)).map (·.entries.1)).getD 0
    else ((bs.lookup (j, i)).map (·.entries.2)).getD 0

/-- What a list of pairs that a partial function makes gives for a key. -/
theorem lookup_filterMap {α β : Type} [BEq α] [LawfulBEq α] (f : α → Option β) (ps : List α)
    (p : α) :
    (ps.filterMap fun q => (f q).map (q, ·)).lookup p = if p ∈ ps then f p else none := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    by_cases h : p = q
    · subst h
      cases hf : f p with
      | none => simp [hf, ih]
      | some b => simp [hf]
    · cases hf : f q with
      | none => simp [hf, ih, h]
      | some b =>
        have : (p == q) = false := by simpa using h
        simp [hf, ih, h, List.lookup_cons, this]

/-- **The diagram determines the matrix**: a Cartan matrix is the matrix of its bonds. -/
theorem ofBonds_bonds {M : Cartan} (h : M.IsCartan) : ofBonds M.size M.bonds = M := by
  refine ext_entry (by simp [ofBonds]) ?_ h.1 ?_
  · intro r hr
    simp only [ofBonds, ofFn, List.mem_map] at hr
    obtain ⟨_, -, rfl⟩ := hr
    simp [ofBonds]
  intro i hi j hj
  simp only [ofBonds, size_ofFn] at hi hj
  have key : ∀ i j, i < j → j < M.size →
      (M.bonds.lookup (i, j)).map (·.entries) =
        if M.entry i j = 0 then none else some (M.entry i j, M.entry j i) := by
    intro i j hij hj
    rw [bonds, lookup_filterMap, ite_eq_left (mem_pairs.2 ⟨hij, hj⟩), bondAt]
    have h₁ := h.2 i (by omega) j hj
    have h₂ := h.2 j hj i (by omega)
    rw [ite_eq_right (by omega)] at h₁ h₂
    by_cases h0 : M.entry i j = 0
    · simp [h0]
    · have h0' : M.entry j i ≠ 0 := fun e => h0 (h₁.2.2 e)
      simp only [h0, ite_false, Option.map_some]
      rw [BondSign.entries_sign (by omega) (by omega)]
  have fst : ∀ o : Option BondSign, o.map (·.entries.1) = (o.map (·.entries)).map (·.1) := by
    intro o; cases o <;> rfl
  have snd : ∀ o : Option BondSign, o.map (·.entries.2) = (o.map (·.entries)).map (·.2) := by
    intro o; cases o <;> rfl
  rw [ofBonds, entry_ofFn hi hj]
  by_cases hij : i = j
  · have := h.2 i hi j hj
    rw [ite_eq_left hij] at this ⊢
    exact this.symm
  · rw [ite_eq_right hij]
    by_cases hlt : i < j
    · rw [ite_eq_left hlt, fst, key i j hlt hj]
      split
      · next e => simp [e]
      · simp
    · rw [ite_eq_right hlt, snd, key j i (by omega) hi]
      split
      · next e =>
        have h₁ := h.2 i hi j hj
        rw [ite_eq_right hij] at h₁
        simp [h₁.2.2 e]
      · simp

/-! ### The null root -/

/-- The numbers `⟨β, αⱼ^∨⟩` for `β = Σ vᵢ αᵢ`. -/
def pairings (M : Cartan) (v : List Nat) : List Int :=
  (List.range M.size).map fun j =>
    ((List.range M.size).map fun i => (v.getD i 0 : Int) * M.entry i j).sum

/-- From the sum `β = Σ vᵢ αᵢ`, simple roots with `⟨β, αⱼ^∨⟩ < 0` are added one at a time, until
there is none or `fuel` is used up. -/
def climb (M : Cartan) : Nat → List Nat → List Nat
  | 0, v => v
  | fuel + 1, v =>
    match (M.pairings v).findIdx? (· < 0) with
    | some j => climb M fuel (v.modify j (· + 1))
    | none => v

/-- The marks of an affine matrix: the coefficients of the null root `δ = Σ aᵢ αᵢ`. They are found
by climbing from the sum of the simple roots, and they are given only when they are orthogonal to
all simple roots. A connected matrix has marks exactly when it is affine; that is a known theorem,
and it is not proved here. -/
def marks? (M : Cartan) : Option (List Nat) :=
  let v := M.climb (8 * M.size * (M.size + 1)) (List.replicate M.size 1)
  if M.size ≠ 0 ∧ v.length = M.size ∧ (∀ a ∈ v, 0 < a) ∧ ∀ c ∈ M.pairings v, c = 0 then some v
  else none

/-- The marks are positive, one for each vertex, and orthogonal to all simple roots. -/
theorem marks?_sound {M : Cartan} {v : List Nat} (h : M.marks? = some v) :
    v.length = M.size ∧ (∀ a ∈ v, 0 < a) ∧ ∀ c ∈ M.pairings v, c = 0 := by
  unfold marks? at h
  simp only at h
  split at h
  · next c => cases h; exact c.2
  · cases h

end Cartan

/-! ### Types -/

/-- The family of a type. -/
inductive DynkinFamily where
  /-- The special linear algebras. -/
  | A
  /-- The odd orthogonal algebras. -/
  | B
  /-- The symplectic algebras. -/
  | C
  /-- The even orthogonal algebras. -/
  | D
  /-- The exceptional types E₆, E₇ and E₈, and the longer diagrams of the same shape. -/
  | E
  /-- The exceptional type F₄. -/
  | F
  /-- The exceptional type G₂. -/
  | G
  deriving DecidableEq, Repr, Inhabited

/-- The name of a type: the family, the rank `n`, and the order of the twist: 0 for a finite type, 1
for an affine type, 2 or 3 for a twisted affine type. -/
structure DynkinType where
  /-- The family. -/
  family : DynkinFamily
  /-- The rank that the name has. -/
  rank : Nat
  /-- 0 for a finite type, 1 for an affine type, 2 or 3 for a twisted affine type. -/
  twist : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Dynkin

/-- The type Aₙ. -/
def A (n : Nat) : DynkinType := ⟨.A, n, 0⟩
/-- The type Bₙ: the last simple root is short. B₁ is A₁. -/
def B (n : Nat) : DynkinType := ⟨.B, n, 0⟩
/-- The type Cₙ: the last simple root is long. C₁ is A₁. -/
def C (n : Nat) : DynkinType := ⟨.C, n, 0⟩
/-- The type Dₙ, for `n ≥ 2`. D₂ is A₁ × A₁, and D₃ is A₃. -/
def D (n : Nat) : DynkinType := ⟨.D, n, 0⟩
/-- The type Eₙ, for `n ≥ 3`. It is exceptional for `n` from 6 to 8, and A₂ × A₁, A₄ and D₅ before;
`E 9` is affine and `E 10` is hyperbolic. -/
def E (n : Nat) : DynkinType := ⟨.E, n, 0⟩
/-- The type F₄. -/
def F : DynkinType := ⟨.F, 4, 0⟩
/-- The type G₂: the first simple root is long, as in Mathlib. -/
def G : DynkinType := ⟨.G, 2, 0⟩

end Dynkin

namespace DynkinType

/-- The affine type of a finite type: the vertex 0 is added. -/
def affine (t : DynkinType) : DynkinType := { t with twist := 1 }

/-- The twisted affine type `Xₙ⁽ʳ⁾`, with Kac's names: `(Dynkin.A 4).twisted` is A₄⁽²⁾ and
`(Dynkin.D 4).twisted 3` is D₄⁽³⁾. -/
def twisted (t : DynkinType) (r : Nat := 2) : DynkinType := { t with twist := r }

/-- True if there is a type with this name: Aₙ, Bₙ and Cₙ for `n ≥ 1`, Dₙ for `n ≥ 2`, Eₙ for `n ≥
3`, F₄, G₂, the affine types of Aₙ for `n ≥ 1`, of Bₙ and Cₙ for `n ≥ 2`, of Dₙ for `n ≥ 4`, of Eₙ
for `n = 6, 7, 8`, of F₄ and of G₂, and Kac's twisted types A₂ₗ⁽²⁾, A₂ₗ₋₁⁽²⁾ for `l ≥ 3`, Dₗ₊₁⁽²⁾
for `l ≥ 2`, E₆⁽²⁾ and D₄⁽³⁾. The matrix `cartan` has a meaning for these names only, and
`DynkinType.draw` refuses the others. -/
def valid (t : DynkinType) : Bool :=
  let n := t.rank
  match t.twist, t.family with
  | 0, .A => 1 ≤ n | 0, .B | 0, .C => 1 ≤ n | 0, .D => 2 ≤ n | 0, .E => 3 ≤ n
  | 0, .F => n == 4 | 0, .G => n == 2
  | 1, .A => 1 ≤ n | 1, .B => 2 ≤ n | 1, .C => 2 ≤ n | 1, .D => 4 ≤ n
  | 1, .E => 6 ≤ n && n ≤ 8 | 1, .F => n == 4 | 1, .G => n == 2
  | 2, .A => (2 ≤ n && n % 2 == 0) || (5 ≤ n && n % 2 == 1)
  | 2, .D => 3 ≤ n | 2, .E => n == 6
  | 3, .D => n == 4
  | _, _ => false

/-- The number of vertices. -/
def size (t : DynkinType) : Nat :=
  match t.twist, t.family with
  | 0, _ => t.rank
  | 1, _ => t.rank + 1
  | 2, .A => (t.rank + 1) / 2 + 1
  | 2, .D => t.rank
  | 2, .E => 5
  | 3, .D => 3
  | _, _ => 0

/-- The number that the first vertex has on the page: 1 for a finite type, and 0 for an affine type,
whose vertex 0 is the affine root. -/
def first (t : DynkinType) : Nat := if t.twist = 0 then 1 else 0

/-- The type as a formula: `E_8`, `\tilde{E}_8`, `E_6^{(2)}`. -/
def tex (t : DynkinType) : String :=
  let x := match t.family with
    | .A => "A" | .B => "B" | .C => "C" | .D => "D" | .E => "E" | .F => "F" | .G => "G"
  if t.twist = 0 then s!"{x}_\{{t.rank}}"
  else if t.twist = 1 then s!"\\tilde\{{x}}_\{{t.rank}}"
  else s!"{x}_\{{t.rank}}^\{({t.twist})}"

/-- The line of vertices `i, …, i + k`, joined one after the other. -/
def chain (i k : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range k).map fun m => (i + m, i + m + 1, 1, 1)

/-- The bonds of a finite type, with the vertices numbered from `s`: `(i, j, a, b)` for the entries
`-a` in the place `(i, j)` and `-b` in the place `(j, i)`. -/
def finiteLinks (f : DynkinFamily) (n s : Nat) : List (Nat × Nat × Nat × Nat) :=
  match f with
  | .A => chain s (n - 1)
  | .B => chain s (n - 2) ++ [(s + n - 2, s + n - 1, 2, 1)]
  | .C => chain s (n - 2) ++ [(s + n - 2, s + n - 1, 1, 2)]
  | .D => if n < 3 then [] else chain s (n - 2) ++ [(s + n - 3, s + n - 1, 1, 1)]
  | .E => (s, s + 2, 1, 1) :: (s + 1, s + 3, 1, 1) :: chain (s + 2) (n - 3)
  | .F => [(s, s + 1, 1, 1), (s + 1, s + 2, 2, 1), (s + 2, s + 3, 1, 1)]
  | .G => [(s, s + 1, 3, 1)]

/-- The bonds of a type, as `finiteLinks` writes them, with the vertices numbered from 0. -/
def links (t : DynkinType) : List (Nat × Nat × Nat × Nat) :=
  let n := t.rank
  match t.twist, t.family with
  | 0, f => finiteLinks f n 0
  | 1, f => (match f with
      | .A => if n = 1 then [(0, 1, 2, 2)] else [(0, 1, 1, 1), (0, n, 1, 1)]
      -- the affine root of B₂ is joined with the short root
      | .B => if n = 2 then [(0, 2, 2, 1)] else [(0, 2, 1, 1)]
      | .D => [(0, 2, 1, 1)]
      | .C => [(0, 1, 2, 1)]
      | .E => [(0, if n = 6 then 2 else if n = 7 then 1 else n, 1, 1)]
      | .F | .G => [(0, 1, 1, 1)]) ++ finiteLinks f n 1
  | 2, .A =>
    let l := (n + 1) / 2
    if n = 2 then [(0, 1, 1, 4)]
    else if n % 2 = 0 then (0, 1, 1, 2) :: finiteLinks .C l 1
    else (0, 2, 1, 1) :: finiteLinks .C l 1
  | 2, .D => (0, 1, 1, 2) :: finiteLinks .B (n - 1) 1
  | 2, .E => [(0, 1, 1, 1), (1, 2, 1, 1), (2, 3, 1, 2), (3, 4, 1, 1)]
  | 3, .D => [(0, 1, 1, 1), (1, 2, 1, 3)]
  | _, _ => []

/-- The Cartan matrix of the type. The simple roots are in Bourbaki's order, except for
G₂, whose first root is the long one, as in Mathlib. For an affine type the
row and the column 0 are those of the affine root. -/
def cartan (t : DynkinType) : Cartan :=
  let ls := t.links
  .ofFn t.size fun i j =>
    if i = j then 2
    else match ls.find? fun (a, b, _, _) => (a == i && b == j) || (a == j && b == i) with
      | some (a, _, x, y) => if a = i then -(x : Int) else -(y : Int)
      | none => 0

/-- The types with `n` vertices that can be the type of a matrix, each matrix having one name:
finite types first. B₂ stands for C₂, C̃₂ for B̃₂, Ẽ₈ for E₉, and the names of small rank that are
names of other types are left out. -/
def withSize (n : Nat) : List DynkinType :=
  let fam := fun (r : Nat) (k : Nat) => [DynkinFamily.A, .B, .C, .D, .E, .F, .G].filterMap fun f =>
    let t : DynkinType := ⟨f, r, k⟩
    let other := match f with
      | .B => r = 1 || (r = 2 && k = 1)
      | .C => r = 1 || (r = 2 && k = 0)
      | .D => r < 4
      | .E => r < 6 || r = 9
      | _ => false
    if t.valid && !other then some t else none
  let twisted := [⟨.A, 2 * n - 2, 2⟩, ⟨.A, 2 * n - 3, 2⟩, ⟨.D, n, 2⟩, ⟨.E, 6, 2⟩, ⟨.D, 4, 3⟩]
  (fam n 0 ++ (if n = 0 then [] else fam (n - 1) 1) ++ twisted).filter fun t =>
    t.valid && t.size == n

end DynkinType

/-! ### The type of a matrix -/

namespace Cartan

/-- True if the matrix is `T`, when its vertices are taken in the order `σ`. -/
def Matches (M T : Cartan) (σ : List Nat) : Prop :=
  σ.length = T.size ∧ T.size = M.size ∧ σ.Nodup ∧ (∀ i ∈ σ, i < M.size) ∧
    ∀ i, i < T.size → ∀ j, j < T.size → M.entry (σ.getD i 0) (σ.getD j 0) = T.entry i j

instance (M T : Cartan) (σ : List Nat) : Decidable (M.Matches T σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The first way to go on with the order `σ` by `fuel` vertices, so that the entries of `M` in this
order are those of `T`. -/
def extend (M T : Cartan) : Nat → List Nat → Option (List Nat)
  | 0, σ => some σ
  | fuel + 1, σ =>
    let i := σ.length
    (List.range M.size).findSome? fun k =>
      if !σ.contains k && (σ.zipIdx.all fun (v, j) =>
          M.entry k v = T.entry i j && M.entry v k = T.entry j i) then
        extend M T fuel (σ ++ [k])
      else none

/-- The type of a connected Cartan matrix, and the order of its vertices in which the matrix is that
of the type: `σ[i]` is the vertex of the matrix that is vertex `i` of the type. It is `none` for a
matrix that is not finite, affine or an Eₙ. -/
def type? (M : Cartan) : Option (DynkinType × List Nat) :=
  (DynkinType.withSize M.size).findSome? fun t =>
    match M.extend t.cartan M.size [] with
    | some σ => if M.Matches t.cartan σ then some (t, σ) else none
    | none => none

/-- The matrix is the matrix of the type that `type?` finds, in the order that it gives. -/
theorem type?_sound {M : Cartan} {t : DynkinType} {σ : List Nat} (h : M.type? = some (t, σ)) :
    M.Matches t.cartan σ := by
  unfold type? at h
  obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
  split at hu
  · split at hu
    · next c => cases hu; exact c
    · cases hu
  · cases hu

end Cartan

end PILean.Algebra
