/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.IndexLattice
import PILean.Diagram.Group

/-!
# The subgroups of a finite group

`FinMagma.subgroupLattice` computes the lattice of the subgroups of a finite group from its
multiplication table, with their indices, their conjugacy classes, and names by generators:

```
(dihedralGroup 4).subgroupLattice.draw (degrees := false)
```

A set of elements is a natural number whose binary digit `i` says if the element number `i` is in
it. `FinMagma.IsSubgroup` decides that a set is a subgroup, and `FinMagma.subgroups` lists sets that
are closed under products. For a given table, the kernel can check that every member of the list is
a subgroup, and for a small table also that no subgroup is missing
(`FinMagma.subgroups_quaternion`).

## Main definitions

* `cyclicGroup`, `dihedralGroup`, `quaternionGroup`, `symmetricGroup`, `alternatingGroup`: tables.
* `FinMagma.withTable`: the products are computed one time and then looked up.
* `FinMagma.IsSubgroup`, `FinMagma.generated`, `FinMagma.subgroups`, `FinMagma.conjugates`.
* `FinMagma.subgroupLattice`, and `FinMagma.subgroupClassLattice` up to conjugation.

## Main results

* `FinMagma.withTable_eq`: looking up the products changes no value.
* `FinMagma.subgroups_quaternion`: the list has all the subgroups of the quaternion group.
-/

namespace PILean.Algebra

open PILean.Diagram

/-! ### Groups -/

/-- The table of the operation `f` on the numbers below `n`, with names. The value `f a b` is taken
modulo `n`. -/
def tableOf (n : Nat) (f : Nat → Nat → Nat) (names : List String) : FinMagma where
  n := n
  mul a b := ⟨f a b % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  names := names.toArray

/-- A power of a generator as a formula; the power 0 is `1`. -/
def powerTex (x : String) (k : Nat) : String :=
  if k = 0 then "1" else if k = 1 then x else s!"{x}^\{{k}}"

/-- The cyclic group of the order `n`, with a generator `x`. -/
def cyclicGroup (n : Nat) (x : String := "x") : FinMagma :=
  tableOf n (· + ·) ((List.range n).map (powerTex x))

/-- The dihedral group of the order `2 n`: the rotations `r^k` with the numbers below `n`, and then
the reflections `r^k s`, with `s r = r⁻¹ s`. -/
def dihedralGroup (n : Nat) : FinMagma :=
  tableOf (2 * n)
    (fun a b =>
      let (i, j) := (a % n, b % n)
      if a < n then (i + j) % n + (if b < n then 0 else n)
      else (i + n - j) % n + (if b < n then n else 0))
    ((List.range n).map (powerTex "r") ++
      (List.range n).map fun k => (if k = 0 then "" else powerTex "r" k) ++ "s")

/-- The quaternion group of the order 8: `1, i, j, k` have the numbers 0 to 3, and `-1, -i, -j, -k`
the numbers 4 to 7. -/
def quaternionGroup : FinMagma :=
  tableOf 8
    (fun a b =>
      let (x, y) := (a % 4, b % 4)
      let sign := a / 4 + b / 4
      let (z, minus) : Nat × Nat :=
        if x = 0 then (y, 0) else if y = 0 then (x, 0) else if x = y then (0, 1)
        else (6 - x - y, if (y + 3 - x) % 3 = 1 then 0 else 1)
      z + 4 * ((sign + minus) % 2))
    ["1", "i", "j", "k", "-1", "-i", "-j", "-k"]

/-- The lists that have `x` at one of the places of `xs`. -/
def insertions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

/-- The permutations of the numbers below `n`, as lists of their values, in the lexicographic order:
the identity is the first one. -/
def permutations (n : Nat) : List (List Nat) :=
  orderBy (fun p q => decide (p ≤ q))
    ((List.range n).foldl (fun ps x => ps.flatMap (insertions x)) [[]])

/-- The permutation as a product of cycles of the numbers from 1: `(1\,2)(3\,4)`, and `1` for the
identity. -/
def cyclesTex (p : List Nat) : String :=
  let cycles := (List.range p.length).filterMap fun i =>
    let c := ((List.range p.length).foldl (init := [i]) fun c _ =>
      let j := p.getD (c.headD 0) 0
      if c.contains j then c else j :: c).reverse
    if c.length < 2 || c.any (· < i) then none
    else some ("(" ++ "\\,".intercalate (c.map fun j => toString (j + 1)) ++ ")")
  if cycles.isEmpty then "1" else String.join cycles

/-- The number of pairs in the wrong order. -/
def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (· < x) + inversions xs

/-- The table of a list of permutations that is closed under products. The product `p q` is `q`
first and then `p`. -/
def permutationGroup (ps : List (List Nat)) : FinMagma :=
  let table := (ps.map fun p => (ps.map fun q =>
    ps.idxOf (q.map fun i => p.getD i 0)).toArray).toArray
  tableOf ps.length (fun a b => (table.getD a #[]).getD b 0) (ps.map cyclesTex)

/-- The symmetric group of the numbers from 1 to `n`. -/
def symmetricGroup (n : Nat) : FinMagma := permutationGroup (permutations n)

/-- The alternating group of the numbers from 1 to `n`. -/
def alternatingGroup (n : Nat) : FinMagma :=
  permutationGroup ((permutations n).filter fun p => inversions p % 2 = 0)

end PILean.Algebra

namespace PILean.Diagram.FinMagma

open PILean.Algebra PILean.Topology

/-! ### The table of the operation -/

/-- The products as a list of rows. -/
def rows (M : FinMagma) : List (List Nat) :=
  (List.range M.n).map fun a => (List.range M.n).map fun b => M.prod a b

/-- `f M`, where the kernel first computes the products of `M`, so that `f` looks them up
(`withTable_eq`). -/
def withTable {β : Type} (M : FinMagma) (f : FinMagma → β) : β :=
  withReduced (M.n, M.rows, M.names.toList) fun (n, rows, names) =>
    f { tableOf n (fun a b => (rows.getD a []).getD b 0) names with tex := M.tex }

/-- Looking up the products changes no value. -/
theorem withTable_eq {β : Type} (M : FinMagma) (f : FinMagma → β) : M.withTable f = f M := by
  obtain ⟨n, mul, names, tex⟩ := M
  simp only [withTable, withReduced_eq, tableOf]
  congr 2
  funext a b
  apply Fin.ext
  simp [rows, prod, Nat.mod_eq_of_lt]

/-! ### Subgroups -/

/-- The elements of the set `s`: the places of its binary digits 1. -/
def members (M : FinMagma) (s : Nat) : List Nat := (List.range M.n).filter s.testBit

/-- The set of a list of elements. -/
def setOf (xs : List Nat) : Nat := xs.foldl (fun s x => s ||| 1 <<< x) 0

/-- The set `s` is a subgroup of the group `M`: it is a set of elements with the identity, and it is
closed under products. In a finite group it then has the inverses. -/
def IsSubgroup (M : FinMagma) (s : Nat) : Prop :=
  s < 2 ^ M.n ∧ M.identity?.any (fun e => s.testBit e.val) = true ∧
    ∀ a ∈ M.members s, ∀ b ∈ M.members s, s.testBit (M.prod a b) = true

instance (M : FinMagma) (s : Nat) : Decidable (M.IsSubgroup s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The set `s` with the products of its new members `new` by the generators `gens`, and so on until
nothing is new. -/
def grow (M : FinMagma) (gens : List Nat) : Nat → List Nat → Nat → Nat
  | 0, _, s => s
  | fuel + 1, new, s =>
    let (s, next) := new.foldl (init := (s, ([] : List Nat))) fun st a =>
      gens.foldl (init := st) fun (s, next) g =>
        let c := M.prod a g
        if s.testBit c then (s, next) else (s ||| 1 <<< c, c :: next)
    if next.isEmpty then s else grow M gens fuel next s

/-- The subgroup that the elements `gens` generate. -/
def generated (M : FinMagma) (gens : List Nat) : Nat :=
  let e := (M.identity?.map (·.val)).getD 0
  M.grow gens M.n [e] (1 <<< e)

/-- The sets that are generated by a member of `known` and one more element, added to `known`, until
nothing is new. -/
def joins (M : FinMagma) : Nat → List (Nat × List Nat) → List Nat → List Nat
  | 0, _, known => known
  | fuel + 1, new, known =>
    let (known, next) := new.foldl (init := (known, ([] : List (Nat × List Nat))))
      fun st (s, gens) => (List.range M.n).foldl (init := st) fun (known, next) x =>
        if s.testBit x then (known, next)
        else
          let gens := gens ++ [x]
          let t := M.generated gens
          if known.contains t then (known, next) else (t :: known, (t, gens) :: next)
    if next.isEmpty then known else joins M fuel next known

/-- The subgroups of the group, by their orders. Each one is reached from the trivial subgroup by
adding one generator after the other. -/
def subgroups (M : FinMagma) : List Nat :=
  let one := M.generated []
  let all := M.joins (M.n + 1) [(one, [])] [one]
  let sized := all.map fun s => ((M.members s).length, s)
  (orderBy (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)) sized).map (·.2)

/-- The conjugates `g s g⁻¹` of the subgroup `s`. -/
def conjugates (M : FinMagma) (s : Nat) : List Nat :=
  let e := (M.identity?.map (·.val)).getD 0
  ((List.range M.n).map fun g =>
    let inverse := ((List.range M.n).find? fun h => M.prod g h = e).getD 0
    setOf ((M.members s).map fun x => M.prod (M.prod g x) inverse)).eraseDups

/-- The lists of `k` numbers below `n`, each in increasing order. -/
def choices (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (choices n k).flatMap fun xs =>
      ((List.range n).filter fun x => xs.all (· < x)).map fun x => xs ++ [x]

/-- The first of the shortest lists of generators of the subgroup `s`, of up to four elements. -/
def generators (M : FinMagma) (s : Nat) : List Nat :=
  let xs := M.members s
  ((List.range 5).findSome? fun k => (choices xs.length k).findSome? fun is =>
    let gens := is.map (xs.getD · 0)
    if M.generated gens = s then some gens else none).getD xs

/-- The name of the subgroup `s` by its generators: `\langle r^2, s \rangle`; the trivial subgroup
is
`1`. The name of a generator is a formula (`FinMagma.tex`). -/
def subgroupTex (M : FinMagma) (s : Nat) : String :=
  match M.generators s with
  | [] => "1"
  | gens => s!"\\langle {", ".intercalate (gens.map (M.tex <| M.name ·))}\\rangle"

/-- The lattice of the subgroups, in the order of `subgroups`. Two subgroups are joined when one is
in the other and no subgroup is between, with the index. The classes are the conjugacy classes, and
the normal subgroups are marked. `whole` is the name of the group; `names` gives other names in
place of the generators, in the order of `subgroups`. -/
def subgroupLattice (M : FinMagma) (whole : String := "G") (names : List String := []) :
    IndexLattice :=
  M.withTable fun M =>
  withReduced M.subgroups fun hs =>
  let sizes := hs.map fun s => (M.members s).length
  let below := fun (s t : Nat) => s != t && s &&& t == s
  let pairs := (List.range hs.length).flatMap fun i => (List.range hs.length).filterMap fun j =>
    let (s, t) := (hs.getD i 0, hs.getD j 0)
    if below s t && !hs.any (fun u => below s u && below u t) then
      some (i, j, sizes.getD j 0 / max 1 (sizes.getD i 0))
    else none
  let classes := (hs.map fun s => (M.conjugates s).map hs.idxOf).foldl (init := [])
    fun (done : List (List Nat)) c =>
      if done.any fun d => d.any c.contains then done else done ++ [c]
  { names := if names.isEmpty then hs.zipIdx.map fun (s, i) =>
        if i + 1 = hs.length then whole else M.subgroupTex s
      else names
    covers := pairs
    classes := classes.filter (1 < ·.length)
    marked := (classes.filter (·.length = 1)).flatten }

/-- The conjugacy classes of the subgroups, in the order of `subgroups`. -/
def subgroupClasses (M : FinMagma) : List (List Nat) :=
  M.subgroups.foldl (init := []) fun done s =>
    if done.any (·.contains s) then done else done ++ [M.conjugates s]

/-- The ordered set of the conjugacy classes of subgroups, in the order of `subgroupClasses`: a
class is below another one when a member of it is in a member of the other one. A class has the name
of its first member, and the number of its members after it in parentheses when there are several.
`names` gives other names. This ordered set need not be a lattice. -/
def subgroupClassLattice (M : FinMagma) (whole : String := "G") (names : List String := []) :
    IndexLattice :=
  M.withTable fun M =>
  withReduced M.subgroupClasses fun cs =>
  let order := fun (c : List Nat) => (M.members (c.headD 0)).length
  -- a conjugate of the first member is enough: conjugation moves both
  let below := fun (c d : List Nat) => c != d && c.any fun s => s &&& d.headD 0 == s
  { names := if names.isEmpty then cs.zipIdx.map fun (c, i) =>
        if i + 1 = cs.length then whole
        else M.subgroupTex (c.headD 0) ++
          if c.length < 2 then "" else s!"\\,({c.length})"
      else names
    covers := (List.range cs.length).flatMap fun i => (List.range cs.length).filterMap fun j =>
      let (c, d) := (cs.getD i [], cs.getD j [])
      if below c d && !cs.any (fun e => below c e && below e d) then
        some (i, j, order d / max 1 (order c))
      else none
    marked := (List.range cs.length).filter fun i => (cs.getD i []).length = 1 }

/-- The list `subgroups` has exactly the subgroups of the quaternion group. -/
theorem subgroups_quaternion :
    ∀ s, s < 2 ^ 8 → (quaternionGroup.IsSubgroup s ↔ s ∈ quaternionGroup.subgroups) := by
  decide +kernel

end PILean.Diagram.FinMagma
