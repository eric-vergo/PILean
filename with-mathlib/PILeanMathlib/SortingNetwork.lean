/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Multiset.Sort
import PILean.Logic.Sorting

/-!
# Sorting networks compute Mathlib's sort

A `SortingNetwork` of PILean is drawn with an input, and the picture has the values at the end of
the wires:

```
open PILean PILean.Logic

def input : Fin 8 → ℤ := ![3, 1, 4, 1, 5, 9, 2, 6]

#check (SortingNetwork.batcher 3).picture (List.ofFn input)
```

The kernel decides whether the network sorts all lists of truth values (`SortingNetwork.Sorts`).
Then, by the principle of zeros and ones, it sorts every tuple `f` over every linear order in
`Type`: its output is `f ∘ Tuple.sort f` with the permutation `Tuple.sort f` of Mathlib. The values
that the picture has at the end of the wires are this output, although the picture has the
comparators in groups that work at one time, and not one after the other.

## Main definitions

* `SortingNetwork.output`: the values at the end of the wires, for the order of a type.

## Main results

* `SortingNetwork.output_ofFn`: a network that sorts truth values computes `f ∘ Tuple.sort f`.
* `SortingNetwork.output_eq_sort`: the same with `Multiset.sort`.
* `SortingNetwork.getLast?_values`: the last values of the picture are the output of the network.
-/

namespace PILean.Logic.SortingNetwork

variable {α : Type} [LinearOrder α] {N : SortingNetwork}

/-- The values at the end of the wires for the input `xs`, with the order of `α`. -/
def output (N : SortingNetwork) (xs : List α) : List α := N.run (fun a b => decide (a ≤ b)) xs

private theorem pairwise_output (h : N.Sorts) (xs : List α) (hn : xs.length = N.wires) :
    (N.output xs).Pairwise (· ≤ ·) := by
  have := sorts_all h (fun a b : α => decide (a ≤ b)) (fun a b => by simpa using le_total a b)
    (fun a b c => by simpa using le_trans) xs hn
  simpa [Sorted, output] using this

/-- A network that sorts the lists of truth values computes the sorted list of Mathlib. -/
theorem output_eq_sort (h : N.Sorts) (xs : List α) (hn : xs.length = N.wires) :
    N.output xs = (xs : Multiset α).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_output h xs hn)
    (Multiset.pairwise_sort _ _) ?_
  rw [Multiset.coe_sort]
  exact (run_perm N _ xs).trans (List.mergeSort_perm _ _).symm

/-- **A network that sorts the lists of truth values sorts each tuple as `Tuple.sort` does.** -/
theorem output_ofFn (h : N.Sorts) (f : Fin N.wires → α) :
    N.output (List.ofFn f) = List.ofFn (f ∘ Tuple.sort f) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_output h _ (by simp)) ?_ ?_
  · exact (List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort f)).pairwise
  · exact (run_perm N _ _).trans ((Tuple.sort f).ofFn_comp_perm f).symm

/-! ### The values in the picture -/

section Groups

/-- Two comparators without a common wire can be exchanged. -/
private theorem compare_comm {β : Type} (le : β → β → Bool) (xs : List β) {c d : ℕ × ℕ}
    (h1 : c.1 ≠ d.1) (h2 : c.1 ≠ d.2) (h3 : c.2 ≠ d.1) (h4 : c.2 ≠ d.2) :
    compare le (compare le xs c) d = compare le (compare le xs d) c := by
  obtain ⟨i, j⟩ := c
  obtain ⟨k, l⟩ := d
  simp only at h1 h2 h3 h4
  have key : ∀ (xs : List β) (i j k : ℕ), k ≠ i → k ≠ j → (compare le xs (i, j))[k]? = xs[k]? := by
    intro xs i j k hi hj
    simp only [compare]
    split
    · split_ifs
      · rfl
      · simp [List.getElem?_set_ne hi.symm, List.getElem?_set_ne hj.symm]
    · rfl
  conv_lhs => rw [compare]
  conv_rhs => rw [compare]
  simp only [key _ _ _ _ h1.symm h3.symm, key _ _ _ _ h2.symm h4.symm, key _ _ _ _ h1 h2,
    key _ _ _ _ h3 h4]
  simp only [compare]
  generalize xs[i]? = a
  generalize xs[j]? = b
  generalize xs[k]? = c
  generalize xs[l]? = d
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d
  all_goals simp only
  split_ifs
  all_goals try rfl
  rw [List.set_comm _ _ h3, List.set_comm _ _ h1, List.set_comm _ _ h4, List.set_comm _ _ h2]

/-- Two comparators with a common wire. -/
private def Meets (c d : ℕ × ℕ) : Prop := c.1 = d.1 ∨ c.1 = d.2 ∨ c.2 = d.1 ∨ c.2 = d.2

/-- A comparator goes past all comparators that have no wire of it. -/
private theorem foldl_compare_comm {β : Type} (le : β → β → Bool) (c : ℕ × ℕ)
    (L : List (ℕ × ℕ)) (h : ∀ d ∈ L, ¬ Meets c d) (xs : List β) :
    L.foldl (compare le) (compare le xs c) = compare le (L.foldl (compare le) xs) c := by
  induction L generalizing xs with
  | nil => rfl
  | cons d L ih =>
    have hd := h d (List.mem_cons_self ..)
    simp only [Meets, not_or] at hd
    rw [List.foldl_cons, List.foldl_cons, compare_comm le xs hd.1 hd.2.1 hd.2.2.1 hd.2.2.2,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The comparators of `P` in the order of their numbers, group after group. -/
private def byGroup (n : ℕ) (P : List ((ℕ × ℕ) × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun g => (P.filter (·.2 = g)).map (·.1)

private theorem byGroup_succ (n : ℕ) (P : List ((ℕ × ℕ) × ℕ)) :
    byGroup (n + 1) P = byGroup n P ++ (P.filter (·.2 = n)).map (·.1) := by
  simp [byGroup, List.range_succ]

private theorem mem_byGroup {n : ℕ} {P : List ((ℕ × ℕ) × ℕ)} {c : ℕ × ℕ} (h : c ∈ byGroup n P) :
    ∃ g < n, (c, g) ∈ P := by
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨d, k⟩, hd, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hP, hk⟩ := List.mem_filter.1 hd
  obtain rfl : k = g := of_decide_eq_true hk
  exact ⟨k, List.mem_range.1 hg, hP⟩

/-- When the first comparator `c` has a number that is less than those of all comparators with a
wire of it, it can work first. -/
private theorem foldl_byGroup_cons {β : Type} (le : β → β → Bool) (c : ℕ × ℕ) (g : ℕ)
    (P : List ((ℕ × ℕ) × ℕ)) (h : ∀ d ∈ P, Meets c d.1 → g < d.2) (n : ℕ) (hn : g < n)
    (xs : List β) : (byGroup n ((c, g) :: P)).foldl (compare le) xs =
      (byGroup n P).foldl (compare le) (compare le xs c) := by
  have low : ∀ n ≤ g, byGroup n ((c, g) :: P) = byGroup n P := fun n hn => by
    refine List.flatMap_congr fun k hk => ?_
    have : g ≠ k := by have := List.mem_range.1 hk; omega
    simp [this]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [byGroup_succ, byGroup_succ, List.foldl_append, List.foldl_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · rw [ih hn]
      simp [hn.ne]
    · rw [low g le_rfl, foldl_compare_comm le c _ fun d hd hm => ?_]
      · simp
      · obtain ⟨k, hk, hd⟩ := mem_byGroup hd
        exact absurd (h _ hd hm) (by simp; omega)

/-- The order of the groups can take the place of the order of the comparators, when those with a
common wire have increasing numbers. -/
private theorem foldl_byGroup {β : Type} (le : β → β → Bool) (P : List ((ℕ × ℕ) × ℕ))
    (h : P.Pairwise fun c d => Meets c.1 d.1 → c.2 < d.2) (n : ℕ) (hn : ∀ c ∈ P, c.2 < n)
    (xs : List β) : (byGroup n P).foldl (compare le) xs = (P.map (·.1)).foldl (compare le) xs := by
  induction P generalizing xs with
  | nil =>
    have : byGroup n [] = [] := by simp [byGroup]
    rw [this]
    rfl
  | cons c P ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [foldl_byGroup_cons le c.1 c.2 P h1 n (hn c (List.mem_cons_self ..)),
      ih h2 fun d hd => hn d (List.mem_cons_of_mem _ hd)]
    rfl

private theorem length_groupsFrom (free : List ℕ) (cs : List (ℕ × ℕ)) :
    (groupsFrom free cs).length = cs.length := by
  induction cs generalizing free with
  | nil => rfl
  | cons c cs ih => simp [groupsFrom, PILean.Topology.withReduced_eq, ih]

/-- The comparators with a common wire have increasing numbers, and the number of a comparator is
not less than the ones of `free` at its wires. -/
private theorem pairwise_groupsFrom (free : List ℕ) (cs : List (ℕ × ℕ))
    (h : ∀ c ∈ cs, c.1 < free.length ∧ c.2 < free.length) :
    (cs.zip (groupsFrom free cs)).Pairwise (fun c d => Meets c.1 d.1 → c.2 < d.2) ∧
      ∀ c ∈ cs.zip (groupsFrom free cs), free.getD c.1.1 0 ≤ c.2 ∧ free.getD c.1.2 0 ≤ c.2 := by
  induction cs generalizing free with
  | nil => simp [groupsFrom]
  | cons c cs ih =>
    obtain ⟨i, j⟩ := c
    obtain ⟨hi, hj⟩ := h (i, j) (List.mem_cons_self ..)
    simp only at hi hj
    simp only [groupsFrom, PILean.Topology.withReduced_eq, List.zip_cons_cons]
    set g := max (free.getD i 0) (free.getD j 0) with hg
    set free' := (free.set i (g + 1)).set j (g + 1) with hf
    obtain ⟨h1, h2⟩ := ih free' fun c hc => by
      simpa only [hf, List.length_set] using h c (List.mem_cons_of_mem _ hc)
    have e : ∀ k, free'.getD k 0 = if k = i ∨ k = j then g + 1 else free.getD k 0 := by
      intro k
      simp only [hf, List.getD_eq_getElem?_getD]
      by_cases hkj : k = j
      · subst hkj
        rw [List.getElem?_set_self (by simpa using hj)]
        simp
      · rw [List.getElem?_set_ne (Ne.symm hkj)]
        by_cases hki : k = i
        · subst hki
          rw [List.getElem?_set_self hi]
          simp
        · rw [List.getElem?_set_ne (Ne.symm hki)]
          simp [hki, hkj]
    have mono : ∀ k, free.getD k 0 ≤ free'.getD k 0 := by
      intro k
      rw [e]
      split_ifs with hk
      · rcases hk with rfl | rfl <;> omega
      · exact le_rfl
    refine ⟨List.pairwise_cons.2 ⟨fun d hd hm => ?_, h1⟩, ?_⟩
    · obtain ⟨h3, h4⟩ := h2 d hd
      rw [e] at h3 h4
      simp only [Meets] at hm
      split_ifs at h3 h4 <;> omega
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨le_max_left _ _, le_max_right _ _⟩
      · exact ⟨(mono _).trans (h2 d hd).1, (mono _).trans (h2 d hd).2⟩

/-- The numbers of the groups with their comparators, as the picture has them. -/
private theorem flatMap_layers (N : SortingNetwork) :
    N.layers.flatMap (·.map (·.2)) = byGroup N.depth
      (N.comparators.zip (groupsFrom (List.replicate N.wires 0) N.comparators)) := by
  have hz : N.comparators.zip (groupsFrom (List.replicate N.wires 0) N.comparators) =
      (N.comparators.zipIdx.zip (groupsFrom (List.replicate N.wires 0) N.comparators)).map
        fun x => (x.1.1, x.2) := by
    generalize groupsFrom (List.replicate N.wires 0) N.comparators = gs
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  have hd : N.depth = (groupsFrom (List.replicate N.wires 0) N.comparators).foldl
      (fun m g => max m (g + 1)) 0 := by simp [depth, layers]
  rw [hz, byGroup, hd, layers, List.flatMap_map]
  refine List.flatMap_congr fun g _ => ?_
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

private theorem lt_foldl_max (gs : List ℕ) (m : ℕ) :
    m ≤ gs.foldl (fun m g => max m (g + 1)) m ∧
      ∀ g ∈ gs, g < gs.foldl (fun m g => max m (g + 1)) m := by
  induction gs generalizing m with
  | nil => simp
  | cons a gs ih =>
    obtain ⟨h1, h2⟩ := ih (max m (a + 1))
    refine ⟨(le_max_left _ _).trans h1, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact lt_of_lt_of_le (Nat.lt_succ_self g) ((le_max_right _ _).trans h1)
    · exact h2 g hg

end Groups

/-- **The values at the end of the wires in the picture are the output of the network**, for a
network with a comparator whose data fit. -/
theorem getLast?_values (h : N.problems = []) (hc : N.comparators ≠ []) (xs : List ℤ) :
    (N.values xs).getLast? = some (N.output xs) := by
  let gs := groupsFrom (List.replicate N.wires 0) N.comparators
  have hlen : gs.length = N.comparators.length := length_groupsFrom _ _
  have hd : N.depth = gs.foldl (fun m g => max m (g + 1)) 0 := by simp [depth, layers, gs]
  have hvalid : ∀ c ∈ N.comparators, c.1 < (List.replicate N.wires 0).length ∧
      c.2 < (List.replicate N.wires 0).length := by
    simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    intro c hc
    have : (c.1 < N.wires ∧ c.2 < N.wires) ∧ ¬c.1 = c.2 := by simpa using h.1.2 c hc
    simpa using this.1
  have hrun : (N.layers.flatMap (·.map (·.2))).foldl (compare fun a b : ℤ => decide (a ≤ b)) xs =
      N.output xs := by
    rw [flatMap_layers, foldl_byGroup _ _ (pairwise_groupsFrom _ _ hvalid).1, List.map_fst_zip,
      output, run]
    · exact hlen.ge
    · intro c hc
      rw [hd]
      exact (lt_foldl_max gs 0).2 _ (List.of_mem_zip hc).2
  -- the pair of the last values and the values so far
  have key : ∀ (Ls : List (List (ℕ × ℕ × ℕ))) (xs : List ℤ) (out : List (List ℤ)),
      (Ls ≠ [] ∨ out.getLast? = some xs) →
      (Ls.foldl (init := (xs, out)) fun (xs, out) g =>
        let ys := g.foldl (fun xs (_, c) => compare (fun a b => decide (a ≤ b)) xs c) xs
        (ys, out ++ [ys])).2.getLast? =
      some ((Ls.flatMap (·.map (·.2))).foldl (compare fun a b : ℤ => decide (a ≤ b)) xs) := by
    intro Ls
    induction Ls with
    | nil => intro xs out h; simpa using h
    | cons L Ls ih =>
      intro xs out _
      rw [List.foldl_cons, ih _ _ (.inr (by simp)), List.flatMap_cons, List.foldl_append,
        List.foldl_map]
  rw [values, key _ _ _ (.inl ?_), hrun]
  intro hL
  have h0 : N.depth = 0 := by rw [depth, hL]; rfl
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hc
  have : 0 < gs.length := by rw [hlen, hcs]; simp
  have := (lt_foldl_max gs 0).2 _ (List.getElem_mem this)
  omega

end PILean.Logic.SortingNetwork
