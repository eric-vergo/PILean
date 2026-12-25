/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.Index
import PILeanMathlib.FiniteOrder
import PILeanMathlib.SubgroupSearch

/-!
# The lattice of the subgroups of a finite group

`FinMagma.of G` is the multiplication table of a group `G` of Mathlib whose elements are numbered
(`FinEnum`) and named (`PicName`), and `subgroupLattice` of the core draws its subgroups:

```
/-- The subgroups of the dihedral group of order 8. -/
def subgroups : IndexLattice := (FinMagma.of (DihedralGroup 4)).subgroupLattice "D_4"

/-- Their picture. -/
def subgroupsPicture : Picture Rat where
  elems := [subgroups.draw]
```

The theorems say that the data of this picture is Mathlib's lattice `Subgroup G`: every subgroup is
there once, a line is a cover `⋖` and its number is the index, a name lists generators, a subgroup
is in color exactly when it is normal, and a frame holds a class of conjugate subgroups.

The theorems do not speak about the numbers that are printed. An index that has no free place beside
its line is left out of the drawing. `IndexLattice.omittedDegrees` lists the covers without one, for
the same `rise` and `rows` as `draw`, and `subgroups.omittedDegrees = []` says that every index is
there. In a large lattice, a larger `rise` makes room: with the default one, the dihedral group of
order 12 loses four indices, and with `rise := 2` it has them all.

## Which groups are practical

The search adds one generator after the other (`FinMagma.subgroups`), so its work grows with the
number of subgroups and not with the number of sets of elements. A group of order up to 24, such as
the symmetric group of four letters with its 30 subgroups, is found and placed in seconds. What
limits a picture before that is the room: a lattice of more than about 20 subgroups is hard to
read. The kernel evaluates the search (`decide +kernel`) quickly for groups of order up to about 12;
for the symmetric group of four letters it takes about fifteen times as long as for the dihedral
group of order 12. The theorems do not need this: they hold for each finite group.

## Main definitions

* `FinMagma.of G`: the table of a numbered group, with the names of its elements.
* `FinMagma.nthSubgroup G`: the subgroup that member `i` of the picture stands for.

## Main results

* `FinMagma.of_name`, `FinMagma.of_entries`: the names and the products that the table shows.
* `FinMagma.presents_subgroupLattice`: the members are all subgroups, the lines the covers, and the
  numbers the indices.
* `FinMagma.mem_marked_subgroupLattice`: a member is in color exactly when it is normal.
* `FinMagma.mem_classes_subgroupLattice`: two members are in one frame exactly when they are
  conjugate and not normal.
* `FinMagma.names_subgroupLattice`: a name `⟨g, h⟩` lists elements that generate the subgroup.
* `FinMagma.mem_nthSubgroup`, `FinMagma.card_nthSubgroup`: which elements are in the subgroup of a
  member, and how many, by a computation.
* `FinMagma.nthSubgroup_last`: the last member, which has the name of the group, is the group.
-/

namespace PILean.Algebra

variable {α : Type}

theorem insertBy_pairwise {le : α → α → Bool} (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true) (x : α) {xs : List α}
    (h : xs.Pairwise (le · · = true)) : (insertBy le x xs).Pairwise (le · · = true) := by
  induction xs with
  | nil => simp [insertBy]
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [insertBy]
    split_ifs with hxy
    · refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [hxy, htrans _ _ _ hxy (h1 z hz)]
    · refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih h2⟩
      rcases List.mem_cons.1 ((insertBy_perm le x ys).mem_iff.1 hz) with rfl | hz
      exacts [(htotal _ _).resolve_left hxy, h1 z hz]

/-- `orderBy` sorts by a total and transitive relation. -/
theorem orderBy_pairwise {le : α → α → Bool} (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true) (xs : List α) :
    (orderBy le xs).Pairwise (le · · = true) := by
  induction xs with
  | nil => simp [orderBy]
  | cons x xs ih => exact insertBy_pairwise htotal htrans x ih

end PILean.Algebra

namespace PILean.Diagram.FinMagma

open PILean.Algebra PILean.Picture

/-! ### The core's lattice, for a numbering -/

section Numbered

variable {G : Type*} [Group G] {n : ℕ} {e : Fin n ≃ G} {names : Array String}
  {tex : String → String}

/-- A set has as many members as the subgroup has elements. -/
theorem Codes.length_members {s : ℕ} {H : Subgroup G} (h : Codes e s H) :
    ((ofMul e names tex).members s).length = Nat.card H := by
  classical
  have : Fintype G := .ofEquiv _ e
  have h1 : Nat.card H = (Finset.univ.filter fun i : Fin n => s.testBit i = true).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (e.symm.subtypeEquiv fun x => ?_)
    rw [Finset.mem_filter, h.testBit, e.apply_symm_apply]
    simp
  rw [h1, members, ← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

/-- The test for a proper subgroup. -/
theorem Codes.lt_iff {s t : ℕ} {H K : Subgroup G} (hs : Codes e s H) (ht : Codes e t K) :
    (s != t && s &&& t == s) = true ↔ H < K := by
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, lt_iff_le_and_ne, and_comm]
  refine and_congr ?_ (not_congr ⟨?_, ?_⟩)
  · rw [hs.le_iff ht]
    constructor
    · intro h i hi
      rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
    · intro h
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and]
      cases hi : s.testBit i with
      | false => rfl
      | true => rw [h i hi]; rfl
  · rintro rfl
    exact hs.right_unique ht
  · rintro rfl
    exact hs.left_unique ht

/-- The conjugate of the subgroup `H` by `g`. -/
abbrev conjugate (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g)

theorem conjugate_mul (g h : G) (H : Subgroup G) :
    conjugate g (conjugate h H) = conjugate (g * h) H := by
  rw [conjugate, conjugate, Subgroup.map_map, conjugate, map_mul]
  rfl

theorem conjugate_one (H : Subgroup G) : conjugate 1 H = H := by
  ext x
  simp [conjugate]

/-- The set of a conjugate subgroup is the one that `conjugates` computes. -/
theorem codes_conjugate {s : ℕ} {H : Subgroup G} (h : Codes e s H) (g : Fin n) :
    Codes e (setOf (((ofMul e names tex).members s).map fun x =>
      (ofMul e names tex).prod ((ofMul e names tex).prod g x) (e.symm (e g)⁻¹ : Fin n)))
      (conjugate (e g) H) := by
  have key : ∀ i : ℕ, (setOf (((ofMul e names tex).members s).map fun x =>
      (ofMul e names tex).prod ((ofMul e names tex).prod g x) (e.symm (e g)⁻¹ : Fin n))).testBit i =
        true ↔
      ∃ x : Fin n, e x ∈ H ∧ i = (e.symm (e g * e x * (e g)⁻¹) : Fin n) := by
    intro i
    rw [testBit_setOf, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxn, hx⟩ := (mem_members _ _ _).1 hx
      refine ⟨⟨x, hxn⟩, (h.testBit ⟨x, hxn⟩).1 hx, ?_⟩
      have h1 := ofMul_prod e names (tex := tex) g ⟨x, hxn⟩
      dsimp only at h1
      rw [h1, ofMul_prod]
      simp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, (mem_members _ _ _).2 ⟨x.2, (h.testBit x).2 hx⟩, ?_⟩
      rw [ofMul_prod, ofMul_prod]
      simp
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi => ?_, fun i => ?_⟩
  · by_contra hc
    obtain ⟨x, -, rfl⟩ := (key i).1 (by simpa using hc)
    exact absurd (Fin.isLt _) (not_lt.2 hi)
  · rw [key]
    constructor
    · rintro ⟨x, hx, hi⟩
      rw [Fin.ext hi, e.apply_symm_apply]
      exact ⟨e x, hx, by simp⟩
    · rintro ⟨y, hy, hi⟩
      refine ⟨e.symm y, by simpa using hy, ?_⟩
      rw [e.apply_symm_apply]
      exact congrArg Fin.val (e.eq_symm_apply.2 (by simpa using hi.symm))

/-- The inverse that `conjugates` looks up. -/
theorem find_inverse (g : Fin n) :
    ((List.range n).find? fun h => (ofMul e names tex).prod g h = (e.symm 1 : Fin n)).getD 0 =
      (e.symm (e g)⁻¹ : Fin n) := by
  have hp : ∀ h : Fin n,
      (ofMul e names tex).prod g h = (e.symm 1 : Fin n) ↔ h = e.symm (e g)⁻¹ := by
    intro h
    rw [ofMul_prod, Fin.val_inj, e.symm.injective.eq_iff, mul_eq_one_iff_inv_eq, e.eq_symm_apply,
      eq_comm]
  cases hf : (List.range n).find? fun h => (ofMul e names tex).prod g h = (e.symm 1 : Fin n) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ((hp _).2 rfl) (by simpa using hf _ (List.mem_range.2 (Fin.isLt (e.symm (e g)⁻¹))))
  | some h =>
    have h1 := List.find?_some hf
    have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    exact congrArg Fin.val ((hp ⟨h, h2⟩).1 (by simpa using h1))

/-- `conjugates` lists the sets of the conjugate subgroups. -/
theorem mem_conjugates {s : ℕ} {H : Subgroup G} (h : Codes e s H) (t : ℕ) :
    t ∈ (ofMul e names tex).conjugates s ↔ ∃ g : G, Codes e t (conjugate g H) := by
  simp only [conjugates, ofMul_identity?, Option.map_some, Option.getD_some, List.mem_eraseDups,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨e ⟨g, hg⟩, ?_⟩
    have := codes_conjugate (names := names) (tex := tex) h ⟨g, hg⟩
    rwa [← find_inverse (names := names) ⟨g, hg⟩] at this
  · rintro ⟨g, hg⟩
    refine ⟨e.symm g, Fin.isLt _, ?_⟩
    have := codes_conjugate (names := names) (tex := tex) h (e.symm g)
    rw [← find_inverse (names := names) (e.symm g), e.apply_symm_apply] at this
    exact this.left_unique hg

/-! ### The classes -/

/-- The classes that `subgroupLattice` finds: the first of the lists of conjugates that has no
member in common with those before it, and so on. -/
def classList (f : ℕ → List ℕ) (hs : List ℕ) : List (List ℕ) :=
  (hs.map f).foldl (init := []) fun done c =>
    if done.any fun d => d.any c.contains then done else done ++ [c]

/-- Each class is a list of conjugates, and each list of conjugates meets a class. -/
theorem classList_spec (f : ℕ → List ℕ) (hs : List ℕ) (hf : ∀ s ∈ hs, f s ≠ []) :
    (∀ d ∈ classList f hs, ∃ s ∈ hs, d = f s) ∧
      ∀ s ∈ hs, ∃ d ∈ classList f hs, ∃ i ∈ d, i ∈ f s := by
  have key : ∀ (cs done : List (List ℕ)), (∀ c ∈ cs, c ≠ []) →
      (∀ d ∈ cs.foldl (init := done) (fun done c =>
        if done.any fun d => d.any c.contains then done else done ++ [c]), d ∈ done ∨ d ∈ cs) ∧
      (∀ d ∈ done, d ∈ cs.foldl (init := done) (fun done c =>
        if done.any fun d => d.any c.contains then done else done ++ [c])) ∧
      ∀ c ∈ cs, ∃ d ∈ cs.foldl (init := done) (fun done c =>
        if done.any fun d => d.any c.contains then done else done ++ [c]), ∃ i ∈ d, i ∈ c := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro done hc
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil c (hc c List.mem_cons_self)
      rw [List.foldl_cons]
      split_ifs with h
      · obtain ⟨h1, h2, h3⟩ := ih done fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
        refine ⟨fun d hd => (h1 d hd).imp_right (List.mem_cons_of_mem _), h2, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · obtain ⟨d, hd, hdc⟩ := List.any_eq_true.1 h
          obtain ⟨j, hj, hjc⟩ := List.any_eq_true.1 hdc
          exact ⟨d, h2 d hd, j, hj, List.contains_iff_mem.1 hjc⟩
        · exact h3 c' hc'
      · obtain ⟨h1, h2, h3⟩ := ih (done ++ [c]) fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
        refine ⟨fun d hd => ?_, fun d hd => h2 d (List.mem_append_left _ hd), fun c' hc' => ?_⟩
        · rcases h1 d hd with h | h
          · rcases List.mem_append.1 h with h | h
            exacts [.inl h, .inr (by simp [List.mem_singleton.1 h])]
          · exact .inr (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · exact ⟨c', h2 c' (by simp), i, hi, hi⟩
          · exact h3 c' hc'
  obtain ⟨h1, -, h3⟩ := key (hs.map f) [] (by simpa using hf)
  refine ⟨fun d hd => ?_, fun s hs' => h3 _ (List.mem_map_of_mem hs')⟩
  obtain ⟨s, hs', rfl⟩ := List.mem_map.1 ((h1 d hd).resolve_left (by simp))
  exact ⟨s, hs', rfl⟩

variable (e names)

/-- The core's lattice, written out. -/
theorem subgroupLattice_eq (whole : String) (ns : List String) :
    (ofMul e names tex).subgroupLattice whole ns =
      let hs := (ofMul e names tex).subgroups
      let below := fun (s t : ℕ) => s != t && s &&& t == s
      let classes := classList (fun s => ((ofMul e names tex).conjugates s).map hs.idxOf) hs
      { names := if ns.isEmpty then hs.zipIdx.map fun (s, i) =>
            if i + 1 = hs.length then whole else (ofMul e names tex).subgroupTex s
          else ns
        covers := (List.range hs.length).flatMap fun i => (List.range hs.length).filterMap fun j =>
          if below (hs.getD i 0) (hs.getD j 0) &&
              !hs.any (fun u => below (hs.getD i 0) u && below u (hs.getD j 0)) then
            some (i, j, (hs.map fun s => ((ofMul e names tex).members s).length).getD j 0 /
              max 1 ((hs.map fun s => ((ofMul e names tex).members s).length).getD i 0))
          else none
        classes := classes.filter (1 < ·.length)
        marked := (classes.filter (·.length = 1)).flatten } := by
  rw [subgroupLattice, withTable_eq]
  simp only [Topology.withReduced_eq]
  rfl

/-- The number of a subgroup in the list. -/
theorem idxOf_subgroups (i : Fin (ofMul e names tex).subgroups.length) :
    (ofMul e names tex).subgroups.idxOf (ofMul e names tex).subgroups[i] = i :=
  (nodup_subgroups e names).idxOf_getElem i i.2

/-- The numbers of the conjugates of subgroup `i`. -/
theorem mem_conjugateIndices (i j : Fin (ofMul e names tex).subgroups.length) :
    (j : ℕ) ∈ ((ofMul e names tex).conjugates (ofMul e names tex).subgroups[i]).map
        (ofMul e names tex).subgroups.idxOf ↔
      ∃ g : G, conjugate g (subgroupEquiv e names i) = subgroupEquiv e names j := by
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, hj⟩
    obtain ⟨g, hg⟩ := (mem_conjugates (codes_subgroupEquiv e names i) t).1 ht
    have htm := (mem_subgroups_iff e names (tex := tex) t).2 ⟨_, hg⟩
    have : (ofMul e names tex).subgroups[j] = t := by
      simp only [Fin.getElem_fin, ← hj, List.getElem_idxOf]
    exact ⟨g, hg.right_unique (this ▸ codes_subgroupEquiv e names j)⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (mem_conjugates (codes_subgroupEquiv e names i) _).2
      ⟨g, hg ▸ codes_subgroupEquiv e names j⟩, idxOf_subgroups e names j⟩

/-- **The picture shows `Subgroup G`**: its members are the subgroups, each once, its lines are the
covers `⋖`, and the number of a line is the index (`Subgroup.relIndex`). -/
theorem presents_subgroupLattice_ofMul (whole : String) (ns : List String)
    (hns : ns = [] ∨ ns.length = (ofMul e names tex).subgroups.length) :
    ((ofMul e names tex).subgroupLattice whole ns).Presents (subgroupEquiv e names (tex := tex))
      Subgroup.relIndex := by
  have : Finite G := .of_equiv _ e
  have hc := codes_subgroupEquiv e names (tex := tex)
  have hmem : ∀ c, c ∈ ((ofMul e names tex).subgroupLattice whole ns).covers ↔
      ∃ i j : Fin (ofMul e names tex).subgroups.length,
        subgroupEquiv e names i ⋖ subgroupEquiv e names j ∧
        c = ((i : ℕ), (j : ℕ), (subgroupEquiv e names i).relIndex (subgroupEquiv e names j)) := by
    intro c
    have hcov : ∀ i j : Fin (ofMul e names tex).subgroups.length,
        ((ofMul e names tex).subgroups[i] != (ofMul e names tex).subgroups[j] &&
            (ofMul e names tex).subgroups[i] &&& (ofMul e names tex).subgroups[j] ==
              (ofMul e names tex).subgroups[i] &&
          !(ofMul e names tex).subgroups.any (fun u =>
            ((ofMul e names tex).subgroups[i] != u &&
              (ofMul e names tex).subgroups[i] &&& u == (ofMul e names tex).subgroups[i]) &&
            (u != (ofMul e names tex).subgroups[j] &&
              u &&& (ofMul e names tex).subgroups[j] == u))) = true ↔
          subgroupEquiv e names i ⋖ subgroupEquiv e names j := by
      intro i j
      rw [Bool.and_eq_true, (hc i).lt_iff (hc j), Bool.not_eq_true', List.any_eq_false]
      refine and_congr_right fun _ => ⟨fun h K h1 h2 => ?_, fun h u hu h' => ?_⟩
      · obtain ⟨k, rfl⟩ := (subgroupEquiv e names (tex := tex)).surjective K
        exact h _ (List.getElem_mem k.2) (by
          rw [Bool.and_eq_true]
          exact ⟨((hc i).lt_iff (hc k)).2 h1, ((hc k).lt_iff (hc j)).2 h2⟩)
      · obtain ⟨K, hK⟩ := (mem_subgroups_iff e names u).1 hu
        rw [Bool.and_eq_true, (hc i).lt_iff hK, hK.lt_iff (hc j)] at h'
        exact h h'.1 h'.2
    have hdeg : ∀ i j : Fin (ofMul e names tex).subgroups.length,
        subgroupEquiv e names i ⋖ subgroupEquiv e names j →
        ((ofMul e names tex).members (ofMul e names tex).subgroups[j]).length /
            max 1 ((ofMul e names tex).members (ofMul e names tex).subgroups[i]).length =
          (subgroupEquiv e names i).relIndex (subgroupEquiv e names j) := by
      intro i j h
      have h1 := Subgroup.relIndex_mul_card (subgroupEquiv e names i) (subgroupEquiv e names j)
      rw [inf_eq_left.2 h.le] at h1
      have h0 : 0 < Nat.card (subgroupEquiv e names i) := Nat.card_pos
      rw [(hc i).length_members, (hc j).length_members, max_eq_right h0, ← h1]
      exact Nat.mul_div_cancel _ h0
    rw [subgroupLattice_eq]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, j, hj, h⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some, List.getElem?_map, Option.map_some] at h
      split_ifs at h with h'
      have h'' := (hcov ⟨i, hi⟩ ⟨j, hj⟩).1 h'
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, h'', by rw [← hdeg _ _ h'']; exact (Option.some.inj h).symm⟩
    · rintro ⟨i, j, h, rfl⟩
      refine ⟨i, i.2, j, j.2, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem j.2, Option.getD_some, List.getElem?_map, Option.map_some]
      rw [← hdeg i j h]
      exact ite_eq_left ((hcov i j).2 h)
  refine ⟨?_, fun c h => ?_, fun i j d => ?_⟩
  · rw [IndexLattice.size, subgroupLattice_eq]
    rcases hns with rfl | hns
    · simp
    · have : ns.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hns]
        exact Fin.pos ((subgroupEquiv e names).symm ⊥)
      simp [this, hns]
  · obtain ⟨i, j, -, rfl⟩ := (hmem c).1 h
    exact ⟨i.2, j.2⟩
  · rw [hmem]
    constructor
    · rintro ⟨i', j', h, he⟩
      simp only [Prod.mk.injEq, Fin.val_inj] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨i, j, h, rfl⟩

theorem mem_conjugateList (i : Fin (ofMul e names tex).subgroups.length) (j : ℕ) :
    j ∈ ((ofMul e names tex).conjugates (ofMul e names tex).subgroups[i]).map
        (ofMul e names tex).subgroups.idxOf ↔
      ∃ hj : j < (ofMul e names tex).subgroups.length, ∃ g : G,
        conjugate g (subgroupEquiv e names i) = subgroupEquiv e names ⟨j, hj⟩ := by
  refine ⟨fun h => ?_, fun ⟨hj, h⟩ => (mem_conjugateIndices e names i ⟨j, hj⟩).2 h⟩
  have hj : j < (ofMul e names tex).subgroups.length := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨g, hg⟩ := (mem_conjugates (codes_subgroupEquiv e names i) t).1 ht
    exact List.idxOf_lt_length_iff.2 ((mem_subgroups_iff e names t).2 ⟨_, hg⟩)
  exact ⟨hj, (mem_conjugateIndices e names i ⟨j, hj⟩).1 h⟩

theorem nodup_eraseDups (xs : List ℕ) : xs.eraseDups.Nodup := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      subst h
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nodup_conjugateList (i : Fin (ofMul e names tex).subgroups.length) :
    (((ofMul e names tex).conjugates (ofMul e names tex).subgroups[i]).map
      (ofMul e names tex).subgroups.idxOf).Nodup := by
  refine List.Nodup.map_on (fun s hs t ht h => ?_) (nodup_eraseDups _)
  obtain ⟨g, hg⟩ := (mem_conjugates (codes_subgroupEquiv e names i) s).1 hs
  exact (List.idxOf_inj ((mem_subgroups_iff e names s).2 ⟨_, hg⟩)).1 h

/-- The classes that the core finds are the classes of conjugate subgroups. -/
theorem classList_subgroups :
    let cs := classList
      (fun s => ((ofMul e names tex).conjugates s).map (ofMul e names tex).subgroups.idxOf)
      (ofMul e names tex).subgroups
    (∀ d ∈ cs, d.Nodup ∧ ∃ k : Fin (ofMul e names tex).subgroups.length, ∀ j, j ∈ d ↔
      ∃ hj : j < (ofMul e names tex).subgroups.length, ∃ g : G,
        conjugate g (subgroupEquiv e names k) = subgroupEquiv e names ⟨j, hj⟩) ∧
    ∀ i : Fin (ofMul e names tex).subgroups.length, ∃ d ∈ cs, d.Nodup ∧ ∀ j, j ∈ d ↔
      ∃ hj : j < (ofMul e names tex).subgroups.length, ∃ g : G,
        conjugate g (subgroupEquiv e names i) = subgroupEquiv e names ⟨j, hj⟩ := by
  intro cs
  have hne : ∀ s ∈ (ofMul e names tex).subgroups,
      ((ofMul e names tex).conjugates s).map (ofMul e names tex).subgroups.idxOf ≠ [] := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact List.ne_nil_of_mem ((mem_conjugateList e names ⟨i, hi⟩ i).2 ⟨hi, 1, conjugate_one _⟩)
  obtain ⟨h1, h2⟩ := classList_spec
    (fun s => ((ofMul e names tex).conjugates s).map (ofMul e names tex).subgroups.idxOf)
    (ofMul e names tex).subgroups hne
  have h1' : ∀ d ∈ cs, d.Nodup ∧ ∃ k : Fin (ofMul e names tex).subgroups.length, ∀ j, j ∈ d ↔
      ∃ hj : j < (ofMul e names tex).subgroups.length, ∃ g : G,
        conjugate g (subgroupEquiv e names k) = subgroupEquiv e names ⟨j, hj⟩ := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := h1 d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    exact ⟨nodup_conjugateList e names ⟨k, hk⟩, ⟨k, hk⟩, mem_conjugateList e names ⟨k, hk⟩⟩
  refine ⟨h1', fun i => ?_⟩
  obtain ⟨d, hd, j, hj, hji⟩ := h2 _ (List.getElem_mem i.2)
  obtain ⟨hdn, k, hk⟩ := h1' d hd
  refine ⟨d, hd, hdn, fun l => (hk l).trans ?_⟩
  obtain ⟨hjl, g, hg⟩ := (hk j).1 hj
  obtain ⟨_, g', hg'⟩ := (mem_conjugateList e names i j).1 hji
  have hki : conjugate (g⁻¹ * g') (subgroupEquiv e names i) = subgroupEquiv e names k := by
    rw [← conjugate_mul, hg', ← hg, conjugate_mul, inv_mul_cancel, conjugate_one]
  have hik : conjugate (g⁻¹ * g')⁻¹ (subgroupEquiv e names k) = subgroupEquiv e names i := by
    rw [← hki, conjugate_mul, inv_mul_cancel, conjugate_one]
  refine exists_congr fun hl => ⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, ha⟩ => ?_⟩
  · exact ⟨a * (g⁻¹ * g'), by rw [← conjugate_mul, hki, ha]⟩
  · exact ⟨a * (g⁻¹ * g')⁻¹, by rw [← conjugate_mul, hik, ha]⟩

/-- The class of a subgroup has one member exactly when the subgroup is normal. -/
theorem length_class (i : Fin (ofMul e names tex).subgroups.length) {d : List ℕ} (hd : d.Nodup)
    (h : ∀ j, j ∈ d ↔ ∃ hj : j < (ofMul e names tex).subgroups.length, ∃ g : G,
      conjugate g (subgroupEquiv e names i) = subgroupEquiv e names ⟨j, hj⟩) :
    d.length = 1 ↔ (subgroupEquiv e names i).Normal := by
  have hi : (i : ℕ) ∈ d := (h i).2 ⟨i.2, 1, conjugate_one _⟩
  rw [Subgroup.normal_iff_map_conj_eq]
  constructor
  · intro h1 g
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨j, hj⟩ := (subgroupEquiv e names).surjective (conjugate g (subgroupEquiv e names i))
    have hj' := (h j).2 ⟨j.2, g, hj.symm⟩
    rw [List.mem_singleton] at hi hj'
    rw [show i = j from Fin.ext (hi.trans hj'.symm)] at hj ⊢
    exact hj.symm
  · intro h1
    have : ∀ j ∈ d, j = i := by
      intro j hj
      obtain ⟨hj, g, hg⟩ := (h j).1 hj
      exact congrArg Fin.val ((subgroupEquiv e names).injective (hg.symm.trans (h1 g)))
    exact List.length_eq_one_iff.2 ⟨i, (List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hd
      (by simp)).2 fun j => ⟨fun hj => by simp [this j hj], fun hj => by
        rwa [List.mem_singleton.1 hj]⟩))⟩

/-- **A subgroup is in color exactly when it is normal.** -/
theorem mem_marked_subgroupLattice_ofMul (whole : String) (ns : List String)
    (i : Fin (ofMul e names tex).subgroups.length) :
    (i : ℕ) ∈ ((ofMul e names tex).subgroupLattice whole ns).marked ↔
      (subgroupEquiv e names i).Normal := by
  obtain ⟨h1, h2⟩ := classList_subgroups e names
  rw [subgroupLattice_eq]
  simp only [List.mem_flatten, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨hd, hl⟩, hi⟩
    obtain ⟨hdn, k, hk⟩ := h1 d hd
    obtain ⟨_, g, hg⟩ := (hk i).1 hi
    have hn := (length_class e names k hdn hk).1 hl
    rw [← hg, conjugate, Subgroup.normal_iff_map_conj_eq.1 hn g]
    exact hn
  · intro hn
    obtain ⟨d, hd, hdn, hdi⟩ := h2 i
    exact ⟨d, ⟨hd, (length_class e names i hdn hdi).2 hn⟩, (hdi i).2 ⟨i.2, 1, conjugate_one _⟩⟩

/-- **A frame holds a class of conjugate subgroups**: two members are in one frame exactly when they
are conjugate and not normal. -/
theorem mem_classes_subgroupLattice_ofMul (whole : String) (ns : List String)
    (i j : Fin (ofMul e names tex).subgroups.length) :
    (∃ d ∈ ((ofMul e names tex).subgroupLattice whole ns).classes, (i : ℕ) ∈ d ∧ (j : ℕ) ∈ d) ↔
      ¬ (subgroupEquiv e names i).Normal ∧
        ∃ g : G, conjugate g (subgroupEquiv e names i) = subgroupEquiv e names j := by
  obtain ⟨h1, h2⟩ := classList_subgroups e names
  rw [subgroupLattice_eq]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨hd, hl⟩, hi, hj⟩
    obtain ⟨hdn, k, hk⟩ := h1 d hd
    obtain ⟨_, g, hg⟩ := (hk i).1 hi
    obtain ⟨_, g', hg'⟩ := (hk j).1 hj
    have hik : conjugate g⁻¹ (subgroupEquiv e names i) = subgroupEquiv e names k := by
      rw [← hg, conjugate_mul, inv_mul_cancel, conjugate_one]
    refine ⟨fun hn => ?_, g' * g⁻¹, by rw [← conjugate_mul, hik, hg']⟩
    have := (length_class e names k hdn hk).2 (by
      rw [← hik, conjugate, Subgroup.normal_iff_map_conj_eq.1 hn]
      exact hn)
    omega
  · rintro ⟨hn, g, hg⟩
    obtain ⟨d, hd, hdn, hdi⟩ := h2 i
    have hi := (hdi i).2 ⟨i.2, 1, conjugate_one _⟩
    refine ⟨d, ⟨hd, ?_⟩, hi, (hdi j).2 ⟨j.2, g, hg⟩⟩
    have h3 := (length_class e names i hdn hdi).not.2 hn
    have := List.length_pos_of_mem hi
    omega

/-- The numbers that name a subgroup are those of elements that generate it. -/
theorem closure_generators (i : Fin (ofMul e names tex).subgroups.length) :
    (∀ g ∈ (ofMul e names tex).generators (ofMul e names tex).subgroups[i], g < n) ∧
      Subgroup.closure
        (elements e ((ofMul e names tex).generators (ofMul e names tex).subgroups[i])) =
        subgroupEquiv e names i := by
  have hc := codes_subgroupEquiv e names i
  set s := (ofMul e names tex).subgroups[i]
  have hm : ∀ g ∈ (ofMul e names tex).members s, g < n := fun g hg => ((mem_members _ _ _).1 hg).1
  unfold generators
  dsimp only
  cases hf : (List.range 5).findSome? fun k =>
      (choices ((ofMul e names tex).members s).length k).findSome? fun is =>
        if (ofMul e names tex).generated (is.map (((ofMul e names tex).members s).getD · 0)) = s
        then
          some (is.map (((ofMul e names tex).members s).getD · 0)) else none with
  | none =>
    refine ⟨hm, ?_⟩
    have : elements e ((ofMul e names tex).members s) = (subgroupEquiv e names i : Set G) := by
      ext x
      have := hc.testBit (e.symm x)
      rw [e.apply_symm_apply] at this
      rw [elements, Set.mem_ofPred_eq, SetLike.mem_coe, ← this, mem_members]
      simp
    rw [Option.getD_none, this, Subgroup.closure_eq]
  | some gens =>
    obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨is, -, his⟩ := List.exists_of_findSome?_eq_some hk
    split_ifs at his with hg
    obtain rfl := Option.some.inj his
    have hlt : ∀ g ∈ is.map (((ofMul e names tex).members s).getD · 0), g < n := by
      intro g hg
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
      rw [List.getD_eq_getElem?_getD]
      cases h : ((ofMul e names tex).members s)[j]? with
      | none => exact (e.symm 1).pos
      | some x => exact hm x (List.mem_of_getElem? h)
    refine ⟨hlt, ?_⟩
    have := codes_generated e names (tex := tex) hlt
    rw [hg] at this
    exact this.right_unique hc

/-- The last member of the lattice, which has the name of the group, is the group. -/
theorem subgroupEquiv_last (i : Fin (ofMul e names tex).subgroups.length)
    (hi : (i : ℕ) + 1 = (ofMul e names tex).subgroups.length) : subgroupEquiv e names i = ⊤ := by
  have : Finite G := .of_equiv _ e
  have hs : (ofMul e names tex).subgroups.Pairwise fun s t =>
      ((ofMul e names tex).members s).length ≤ ((ofMul e names tex).members t).length := by
    unfold subgroups
    dsimp only
    rw [List.pairwise_map]
    have hp := orderBy_perm (fun (x y : ℕ × ℕ) => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2))
      (((ofMul e names tex).joins ((ofMul e names tex).n + 1)
          [((ofMul e names tex).generated [], [])] [(ofMul e names tex).generated []]).map
        fun s => (((ofMul e names tex).members s).length, s))
    refine List.Pairwise.imp_of_mem (R := fun (x y : ℕ × ℕ) =>
      (x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)) = true) (fun {x y} hx hy h => ?_)
      (orderBy_pairwise (fun x y => ?_) (fun x y z h h' => ?_) _)
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hx)
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hy)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
      dsimp only
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h h' ⊢
      omega
  obtain ⟨k, hk⟩ := (subgroupEquiv e names).surjective ⊤
  refine Subgroup.eq_top_of_le_card _ ?_
  rw [← Subgroup.card_top (G := G), ← hk, ← (codes_subgroupEquiv e names k).length_members,
    ← (codes_subgroupEquiv e names i).length_members]
  obtain hlt | rfl := (show k ≤ i by rw [Fin.le_def]; omega).lt_or_eq
  · exact List.pairwise_iff_getElem.1 hs k i k.2 i.2 hlt
  · exact le_rfl

/-- The name of member `i`: the last one has the name of the group, and each other one lists
elements that generate it (`closure_generators`). -/
theorem names_subgroupLattice_ofMul (whole : String)
    (i : Fin (ofMul e names tex).subgroups.length) :
    ((ofMul e names tex).subgroupLattice whole).names[(i : ℕ)]? =
      some (if (i : ℕ) + 1 = (ofMul e names tex).subgroups.length then whole
        else (ofMul e names tex).subgroupTex (ofMul e names tex).subgroups[i]) := by
  simp [subgroupLattice_eq]

end Numbered

/-! ### A numbered group -/

variable (G : Type*) [FinEnum G] [PicName G] [Group G]

/-- The multiplication table of a numbered group: element `a` is `nth G a`, with its name
(`picName`), and `formulaName` gives the formula of a name. Each product is computed when it is
looked up; `subgroupLattice` first computes them all. -/
def of : FinMagma :=
  let f := Vector.ofFn (nth G)
  ⟨FinEnum.card G, fun a b => (nth G).symm (f[a] * f[b]), enumNames G, formulaName⟩

/-- `of G` is `ofMul` for the numbering `nth G`. -/
theorem of_eq : of G = ofMul (nth G) (enumNames G) formulaName := by
  simp [of, ofMul]

/-- A table and a Cayley graph write element `a` with its name. -/
@[simp] theorem of_name (a : Fin (FinEnum.card G)) : (of G).name a = picName (nth G a) :=
  getD_enumNames G a _

/-- **The table shows the products**: the entry in cell `(a, b)` is the name of the product. -/
theorem of_entries (h : FinEnum.card G ≤ maxElements) (a b : Fin (FinEnum.card G)) (s : String) :
    (((a : ℕ), (b : ℕ)), s) ∈ (of G).tableFigure.entries ↔ s = picName (nth G a * nth G b) := by
  rw [entries_table ((of G).tableFigure_faithful h)]
  have key (ha : (a : ℕ) < (of G).n) (hb : (b : ℕ) < (of G).n) :
      (of G).name ((of G).mul ⟨a, ha⟩ ⟨b, hb⟩) = picName (nth G a * nth G b) := by
    rw [show (of G).mul ⟨a, ha⟩ ⟨b, hb⟩ = (nth G).symm (nth G a * nth G b) by simp [of]]
    exact (of_name G _).trans (by rw [Equiv.apply_symm_apply])
  exact ⟨fun ⟨_, _, hs⟩ => hs.trans (key _ _), fun hs => ⟨a.2, b.2, hs.trans (key _ _).symm⟩⟩

/-- The subgroups of `G`, numbered as in the picture. -/
noncomputable def nthSubgroup : Fin (of G).subgroups.length ≃ Subgroup G :=
  (finCongr (by rw [of_eq])).trans
    (subgroupEquiv (nth G) (enumNames G) (tex := formulaName))

/-- What holds of the table and the numbering of `subgroupEquiv` holds of `of` and `nthSubgroup`. -/
theorem of_rec {motive : (M : FinMagma) → (Fin M.subgroups.length ≃ Subgroup G) → Prop}
    (h : motive _ (subgroupEquiv (nth G) (enumNames G) (tex := formulaName))) :
    motive (of G) (nthSubgroup G) := by
  unfold nthSubgroup
  generalize_proofs hp
  revert hp h
  generalize subgroupEquiv (nth G) _ (tex := _) = E
  revert E
  rw [← of_eq]
  exact fun E h hp => h

variable {G}

/-- **The picture shows `Subgroup G`**: its members are the subgroups, each once, its lines are the
covers `⋖`, and the number of a line is the index. `names` are other names in place of the
generators. -/
theorem presents_subgroupLattice (whole : String) (names : List String)
    (h : names = [] ∨ names.length = (of G).subgroups.length) :
    ((of G).subgroupLattice whole names).Presents (nthSubgroup G) Subgroup.relIndex :=
  of_rec G (motive := fun M E => names = [] ∨ names.length = M.subgroups.length →
    (M.subgroupLattice whole names).Presents E Subgroup.relIndex)
    (presents_subgroupLattice_ofMul _ _ whole names) h

/-- **A subgroup is in color exactly when it is normal.** -/
theorem mem_marked_subgroupLattice (whole : String) (names : List String)
    (i : Fin (of G).subgroups.length) :
    (i : ℕ) ∈ ((of G).subgroupLattice whole names).marked ↔ (nthSubgroup G i).Normal :=
  of_rec G (motive := fun M E => ∀ i : Fin M.subgroups.length,
    (i : ℕ) ∈ (M.subgroupLattice whole names).marked ↔ (E i).Normal)
    (mem_marked_subgroupLattice_ofMul _ _ whole names) i

/-- **A frame holds a class of conjugate subgroups**: two members are in one frame exactly when they
are conjugate and not normal. -/
theorem mem_classes_subgroupLattice (whole : String) (names : List String)
    (i j : Fin (of G).subgroups.length) :
    (∃ d ∈ ((of G).subgroupLattice whole names).classes, (i : ℕ) ∈ d ∧ (j : ℕ) ∈ d) ↔
      ¬ (nthSubgroup G i).Normal ∧
        ∃ g : G, (nthSubgroup G i).map (MulAut.conj g) = nthSubgroup G j :=
  of_rec G (motive := fun M E => ∀ i j : Fin M.subgroups.length,
    (∃ d ∈ (M.subgroupLattice whole names).classes, (i : ℕ) ∈ d ∧ (j : ℕ) ∈ d) ↔
      ¬ (E i).Normal ∧ ∃ g : G, (E i).map (MulAut.conj g) = E j)
    (mem_classes_subgroupLattice_ofMul _ _ whole names) i j

/-- Element `a` of the group is in subgroup `i` exactly when digit `a` of the entry `i` of the
core's list is 1. This decides membership by computation. -/
theorem mem_nthSubgroup (i : Fin (of G).subgroups.length) (a : Fin (FinEnum.card G)) :
    nth G a ∈ nthSubgroup G i ↔ (of G).subgroups[i].testBit a = true :=
  of_rec G (motive := fun M E => ∀ i : Fin M.subgroups.length,
    nth G a ∈ E i ↔ M.subgroups[i].testBit a = true)
    (fun i => ((codes_subgroupEquiv _ _ i).testBit a).symm) i

/-- The order of subgroup `i`. -/
theorem card_nthSubgroup (i : Fin (of G).subgroups.length) :
    Nat.card (nthSubgroup G i) = ((of G).members (of G).subgroups[i]).length :=
  of_rec G (motive := fun M E => ∀ i : Fin M.subgroups.length,
    Nat.card (E i) = (M.members M.subgroups[i]).length)
    (fun i => (codes_subgroupEquiv _ _ i).length_members.symm) i

/-- The last member of the picture, which has the name `whole`, is the group. -/
theorem nthSubgroup_last (i : Fin (of G).subgroups.length)
    (hi : (i : ℕ) + 1 = (of G).subgroups.length) : nthSubgroup G i = ⊤ :=
  of_rec G (motive := fun M E => ∀ i : Fin M.subgroups.length,
    (i : ℕ) + 1 = M.subgroups.length → E i = ⊤) (subgroupEquiv_last _ _) i hi

/-- The name of a subgroup by a list of generators: `⟨r², s⟩`, and `1` for no generators. -/
def generatorsTex : List G → String
  | [] => "1"
  | gens => s!"\\langle {", ".intercalate (gens.map fun g =>
      formulaName (picName g))}\\rangle"

theorem names_closure (names : Array String)
    (hname : ∀ g : Fin (FinEnum.card G),
      (ofMul (nth G) names formulaName).name g = picName (nth G g)) (whole : String)
    (i : Fin (ofMul (nth G) names formulaName).subgroups.length)
    (hi : (i : ℕ) + 1 ≠ (ofMul (nth G) names formulaName).subgroups.length) :
    ∃ gens : List G,
      ((ofMul (nth G) names formulaName).subgroupLattice whole).names[(i : ℕ)]? =
          some (generatorsTex gens) ∧
        Subgroup.closure {g | g ∈ gens} = subgroupEquiv (nth G) names (tex := formulaName) i := by
  obtain ⟨h1, h2⟩ := closure_generators (nth G) names (tex := formulaName) i
  rw [names_subgroupLattice_ofMul, ite_eq_right hi, subgroupTex]
  generalize (ofMul (nth G) names formulaName).generators
    (ofMul (nth G) names formulaName).subgroups[i] = gens at h1 h2
  refine ⟨gens.attach.map fun g => nth G ⟨g.1, h1 g.1 g.2⟩, ?_, ?_⟩
  · have hlist : gens.map (formulaName <| (ofMul (nth G) names formulaName).name ·) =
        (gens.attach.map fun g => nth G ⟨g.1, h1 g.1 g.2⟩).map
          fun g => formulaName (picName g) := by
      rw [List.map_map]
      conv_lhs => rw [← List.attach_map_subtype_val gens, List.map_map]
      exact List.map_congr_left fun g _ => congrArg formulaName (hname ⟨g.1, h1 g.1 g.2⟩)
    generalize (gens.attach.map fun g => nth G ⟨g.1, h1 g.1 g.2⟩) = xs at hlist
    clear h1 h2
    cases gens with
    | nil => rw [List.map_eq_nil_iff.1 hlist.symm, generatorsTex]
    | cons g gens =>
      cases xs with
      | nil => simp at hlist
      | cons x xs => simp only [generatorsTex, hlist]
  · rw [← h2]
    congr 1
    ext x
    simp only [elements, Set.mem_ofPred_eq, List.mem_map, List.mem_attach, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      simpa using g.2
    · exact fun h => ⟨⟨_, h⟩, by simp⟩

/-- **A name lists generators**: each member but the last one is written `⟨g, h, …⟩` with elements
that generate the subgroup. -/
theorem names_subgroupLattice (whole : String) (i : Fin (of G).subgroups.length)
    (hi : (i : ℕ) + 1 ≠ (of G).subgroups.length) :
    ∃ gens : List G,
      ((of G).subgroupLattice whole).names[(i : ℕ)]? = some (generatorsTex gens) ∧
        Subgroup.closure {g | g ∈ gens} = nthSubgroup G i := by
  refine of_rec G (motive := fun M E => ∀ i : Fin M.subgroups.length,
    (i : ℕ) + 1 ≠ M.subgroups.length → ∃ gens : List G,
      (M.subgroupLattice whole).names[(i : ℕ)]? = some (generatorsTex gens) ∧
        Subgroup.closure {g | g ∈ gens} = E i) (names_closure _ (fun g => ?_) whole) i hi
  have := getD_enumNames G g ""
  simp only [name, Array.getD_eq_getD_getElem?] at this ⊢
  rw [Array.getElem?_eq_getElem (by rw [size_enumNames]; exact g.2)] at this ⊢
  simp only [Option.getD_some] at this
  simp [this]

end PILean.Diagram.FinMagma
