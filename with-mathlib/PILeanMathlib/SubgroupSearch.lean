/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.OrderOfElement
import PILean.Algebra.Subgroup
import PILeanMathlib.Group

/-!
# The search for the subgroups of a finite group finds all of them

`PILean.Diagram.FinMagma.subgroups` of the core lists the subgroups of a multiplication table: it
starts at the trivial subgroup and adds one generator after the other. This module proves the search
right for the table of a finite group `G` of Mathlib, numbered by `e : Fin n ≃ G`: the list has each
`Subgroup G` exactly once.

A set of elements is a natural number whose binary digit `i` says if the element `e i` is in it.

## Main definitions

* `FinMagma.Codes e s H`: the number `s` is the set of the elements of the subgroup `H`.
* `FinMagma.subgroupEquiv e names`: the subgroups of `G`, numbered as in the list.

## Main results

* `FinMagma.codes_generated`: `generated gens` is `Subgroup.closure` of the elements `gens`.
* `FinMagma.mem_subgroups_iff`: a number is in the list exactly when it is the set of a subgroup.
* `FinMagma.nodup_subgroups`: no number is twice in the list.
* `FinMagma.codes_subgroupEquiv`: entry `i` of the list is the set of subgroup `i`.
-/

namespace PILean.Algebra

variable {α : Type}

/-- Inserting an element permutes the list with the element in front. -/
theorem insertBy_perm (le : α → α → Bool) (x : α) (xs : List α) :
    (insertBy le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insertBy]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

/-- The sorted list has the members of the list. -/
theorem orderBy_perm (le : α → α → Bool) (xs : List α) : (orderBy le xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insertBy_perm le x _).trans (ih.cons x)

end PILean.Algebra

namespace PILean.Diagram.FinMagma

/-! ### Sets as numbers -/

/-- The digits of a number to which the digit `c` is added. -/
theorem testBit_or_shiftLeft (s c i : ℕ) :
    (s ||| 1 <<< c).testBit i = true ↔ s.testBit i = true ∨ i = c := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq,
    eq_comm (a := c)]

/-- The digits of the set of a list. -/
theorem testBit_setOf (xs : List ℕ) (i : ℕ) : (setOf xs).testBit i = true ↔ i ∈ xs := by
  have h : ∀ (xs : List ℕ) (s : ℕ), (xs.foldl (fun s x => s ||| 1 <<< x) s).testBit i = true ↔
      s.testBit i = true ∨ i ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro s
      rw [List.foldl_cons, ih, testBit_or_shiftLeft, List.mem_cons, or_assoc]
  simpa [setOf] using h xs 0

/-- The members of a set of elements. -/
theorem mem_members (M : FinMagma) (s i : ℕ) :
    i ∈ M.members s ↔ i < M.n ∧ s.testBit i = true := by
  simp [members]

/-- A set has at most as many members as there are elements. -/
theorem length_members_le (M : FinMagma) (s : ℕ) : (M.members s).length ≤ M.n := by
  simpa [members] using List.length_filter_le s.testBit (List.range M.n)

/-- A larger set has more members. -/
theorem length_members_lt (M : FinMagma) {s t : ℕ}
    (h : ∀ i, s.testBit i = true → t.testBit i = true)
    {x : ℕ} (hx : x < M.n) (hs : ¬ s.testBit x = true) (ht : t.testBit x = true) :
    (M.members s).length < (M.members t).length := by
  rw [members, members, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact FinPoset.countP_lt_of_imp (fun i _ => h i)
    ⟨x, List.mem_range.2 hx, ht, by simpa using hs⟩

/-! ### The subgroup that elements generate -/

section Grow

variable (M : FinMagma)

/-- One round of `grow`: the products of the elements `new` by the generators, added to the set `s`,
with the list of those that were not in it. -/
def round (gens new : List ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  new.foldl (init := st) fun st a => gens.foldl (init := st) fun (s, next) g =>
    let c := M.prod a g
    if s.testBit c then (s, next) else (s ||| 1 <<< c, c :: next)

theorem grow_succ (gens new : List ℕ) (fuel s : ℕ) : M.grow gens (fuel + 1) new s =
    if (M.round gens new (s, [])).2.isEmpty then (M.round gens new (s, [])).1
    else M.grow gens fuel (M.round gens new (s, [])).2 (M.round gens new (s, [])).1 := rfl

/-- What a round has added: the set is `s₀` with the products of `done`, and the list has the
members that are not in `s₀`. -/
structure RoundInv (s₀ : ℕ) (done : ℕ → Prop) (st : ℕ × List ℕ) : Prop where
  /-- The members of the set. -/
  mem : ∀ x, st.1.testBit x = true ↔ s₀.testBit x = true ∨ done x
  /-- The members of the list. -/
  mem_next : ∀ x, x ∈ st.2 ↔ st.1.testBit x = true ∧ ¬ s₀.testBit x = true

variable {M}

theorem RoundInv.congr {s₀ : ℕ} {p q : ℕ → Prop} {st : ℕ × List ℕ} (h : RoundInv s₀ p st)
    (hpq : ∀ x, p x ↔ q x) : RoundInv s₀ q st :=
  ⟨fun x => by rw [h.mem, hpq], h.mem_next⟩

theorem RoundInv.step {s₀ : ℕ} {done : ℕ → Prop} {st : ℕ × List ℕ} (h : RoundInv s₀ done st)
    (c : ℕ) : RoundInv s₀ (fun x => done x ∨ x = c)
      (if st.1.testBit c then st else (st.1 ||| 1 <<< c, c :: st.2)) := by
  split_ifs with hc
  · refine ⟨fun x => ?_, h.mem_next⟩
    rw [h.mem]
    refine ⟨fun hx => hx.imp_right .inl, ?_⟩
    rintro (hx | hx | rfl)
    exacts [.inl hx, .inr hx, (h.mem x).1 hc]
  · refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [testBit_or_shiftLeft, h.mem, or_assoc]
    · rw [List.mem_cons, testBit_or_shiftLeft, h.mem_next]
      have hc' : ¬ s₀.testBit c = true := fun h' => hc ((h.mem c).2 (.inl h'))
      constructor
      · rintro (rfl | h')
        · exact ⟨.inr rfl, hc'⟩
        · exact ⟨.inl h'.1, h'.2⟩
      · rintro ⟨h' | rfl, h''⟩
        · exact .inr ⟨h', h''⟩
        · exact .inl rfl

/-- A round adds exactly the products of the elements `new` by the generators. -/
theorem round_inv (gens new : List ℕ) (s : ℕ) :
    RoundInv s (fun x => ∃ a ∈ new, ∃ g ∈ gens, x = M.prod a g) (M.round gens new (s, [])) := by
  have inner : ∀ (a : ℕ) (gens : List ℕ) (done : ℕ → Prop) (st : ℕ × List ℕ), RoundInv s done st →
      RoundInv s (fun x => done x ∨ ∃ g ∈ gens, x = M.prod a g)
        (gens.foldl (init := st) fun (s, next) g =>
          let c := M.prod a g
          if s.testBit c then (s, next) else (s ||| 1 <<< c, c :: next)) := by
    intro a gens
    induction gens with
    | nil => exact fun done st h => h.congr (by simp)
    | cons g gens ih =>
      intro done st h
      rw [List.foldl_cons]
      exact (ih _ _ (h.step (M.prod a g))).congr fun x => by simp [or_assoc]
  have outer : ∀ (new : List ℕ) (done : ℕ → Prop) (st : ℕ × List ℕ), RoundInv s done st →
      RoundInv s (fun x => done x ∨ ∃ a ∈ new, ∃ g ∈ gens, x = M.prod a g)
        (M.round gens new st) := by
    intro new
    induction new with
    | nil => exact fun done st h => h.congr (by simp)
    | cons a new ih =>
      intro done st h
      exact (ih _ _ (inner a gens _ _ h)).congr fun x => by simp [or_assoc]
  exact (outer new (fun _ => False) (s, []) ⟨by simp, by simp⟩).congr (by simp)

/-- `grow` keeps the members of the set. -/
theorem testBit_grow (gens : List ℕ) (fuel : ℕ) : ∀ (new : List ℕ) (s i : ℕ),
    s.testBit i = true → (M.grow gens fuel new s).testBit i = true := by
  induction fuel with
  | zero => exact fun _ _ _ h => h
  | succ fuel ih =>
    intro new s i h
    have hr := ((round_inv (M := M) gens new s).mem i).2 (.inl h)
    rw [grow_succ]
    split_ifs
    exacts [hr, ih _ _ _ hr]

/-- `grow` adds only elements that have each property which the products by the generators keep. -/
theorem grow_induction (gens : List ℕ) (Q : ℕ → Prop)
    (hQ : ∀ a, Q a → ∀ g ∈ gens, Q (M.prod a g)) (fuel : ℕ) : ∀ (new : List ℕ) (s : ℕ),
    (∀ a ∈ new, Q a) → (∀ i, s.testBit i = true → Q i) →
      ∀ i, (M.grow gens fuel new s).testBit i = true → Q i := by
  induction fuel with
  | zero => exact fun _ _ _ hs => hs
  | succ fuel ih =>
    intro new s hn hs i
    have hr := round_inv (M := M) gens new s
    have h1 : ∀ i, (M.round gens new (s, [])).1.testBit i = true → Q i := by
      intro i hi
      rcases (hr.mem i).1 hi with h | ⟨a, ha, g, hg, rfl⟩
      exacts [hs i h, hQ a (hn a ha) g hg]
    rw [grow_succ]
    split_ifs
    · exact h1 i
    · exact ih _ _ (fun a ha => h1 a ((hr.mem_next a).1 ha).1) h1 i

/-- With enough rounds, `grow` ends with a set that is closed under products by the generators. -/
theorem grow_closed (hM : ∀ a g, M.prod a g < M.n) (gens : List ℕ) (fuel : ℕ) :
    ∀ (new : List ℕ) (s : ℕ), M.n < fuel + (M.members s).length → (∀ a ∈ new, s.testBit a = true) →
      (∀ a, s.testBit a = true → a ∉ new → ∀ g ∈ gens, s.testBit (M.prod a g) = true) →
      ∀ a, (M.grow gens fuel new s).testBit a = true →
        ∀ g ∈ gens, (M.grow gens fuel new s).testBit (M.prod a g) = true := by
  induction fuel with
  | zero =>
    intro new s h
    have := M.length_members_le s
    omega
  | succ fuel ih =>
    intro new s hf hn hs
    have hr := round_inv (M := M) gens new s
    have h2 : ∀ a, (M.round gens new (s, [])).1.testBit a = true →
        a ∉ (M.round gens new (s, [])).2 → ∀ g ∈ gens,
          (M.round gens new (s, [])).1.testBit (M.prod a g) = true := by
      intro a ha ha' g hg
      have ha₀ : s.testBit a = true := by
        by_contra h
        exact ha' ((hr.mem_next a).2 ⟨ha, h⟩)
      by_cases han : a ∈ new
      · exact (hr.mem _).2 (.inr ⟨a, han, g, hg, rfl⟩)
      · exact (hr.mem _).2 (.inl (hs a ha₀ han g hg))
    rw [grow_succ]
    split_ifs with he
    · rw [List.isEmpty_iff] at he
      exact fun a ha => h2 a ha (by simp [he])
    · refine ih _ _ ?_ (fun a ha => ((hr.mem_next a).1 ha).1) h2
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa using he)
      obtain ⟨hx1, hx2⟩ := (hr.mem_next x).1 hx
      have hxn : x < M.n := by
        rcases (hr.mem x).1 hx1 with h | ⟨a, -, g, -, rfl⟩
        exacts [absurd h hx2, hM a g]
      have := M.length_members_lt (fun i hi => (hr.mem i).2 (.inl hi)) hxn hx2 hx1
      omega

end Grow

/-! ### The table of a group -/

section Group

variable {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) (names : Array String)
  {tex : String → String}

/-- The number `s` is the set of the elements of the subgroup `H`: digit `i` is 1 exactly when `e i`
is in `H`, and there are no digits from `n` on. -/
structure Codes (s : ℕ) (H : Subgroup G) : Prop where
  /-- The digits are those of elements. -/
  lt : s < 2 ^ n
  /-- Digit `i` says if `e i` is in the subgroup. -/
  testBit : ∀ i : Fin n, s.testBit i = true ↔ e i ∈ H

variable {e}

theorem Codes.lt_of_testBit {s : ℕ} {H : Subgroup G} (h : Codes e s H) {i : ℕ}
    (hi : s.testBit i = true) : i < n := by
  by_contra hn
  rw [Nat.testBit_lt_two_pow (h.lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hi
  exact absurd hi (by simp)

/-- A subgroup has one set. -/
theorem Codes.left_unique {s t : ℕ} {H : Subgroup G} (hs : Codes e s H) (ht : Codes e t H) :
    s = t := by
  refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
  · have hi := hs.lt_of_testBit h
    exact (ht.testBit ⟨i, hi⟩).2 ((hs.testBit ⟨i, hi⟩).1 h)
  · have hi := ht.lt_of_testBit h
    exact (hs.testBit ⟨i, hi⟩).2 ((ht.testBit ⟨i, hi⟩).1 h)

/-- A set is that of at most one subgroup. -/
theorem Codes.right_unique {s : ℕ} {H K : Subgroup G} (hH : Codes e s H) (hK : Codes e s K) :
    H = K := by
  ext x
  have h1 := hH.testBit (e.symm x)
  have h2 := hK.testBit (e.symm x)
  rw [e.apply_symm_apply] at h1 h2
  rw [← h1, h2]

/-- Inclusion of subgroups is inclusion of their sets. -/
theorem Codes.le_iff {s t : ℕ} {H K : Subgroup G} (hs : Codes e s H) (ht : Codes e t K) :
    H ≤ K ↔ ∀ i, s.testBit i = true → t.testBit i = true := by
  refine ⟨fun h i hi => ?_, fun h x hx => ?_⟩
  · have hn := hs.lt_of_testBit hi
    exact (ht.testBit ⟨i, hn⟩).2 (h ((hs.testBit ⟨i, hn⟩).1 hi))
  · have h1 := h _ ((hs.testBit (e.symm x)).2 (by simpa using hx))
    simpa using (ht.testBit (e.symm x)).1 h1

variable (e)

/-- The identity of the table of a group is the identity of the group. -/
theorem ofMul_identity? : (ofMul e names tex).identity? = some (e.symm 1) := by
  have hid : ∀ x : Fin n, (ofMul e names tex).isIdentity x = true ↔ e x = 1 := by
    intro x
    simp only [isIdentity, ofMul, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, beq_iff_eq]
    refine ⟨fun h => ?_, fun h a => by simp [h]⟩
    have := (h (e.symm 1)).2
    rw [Equiv.symm_apply_eq] at this
    simpa using this
  cases hf : (ofMul e names tex).identity? with
  | none =>
    rw [identity?, List.find?_eq_none] at hf
    exact absurd ((hid (e.symm 1)).2 (by simp)) (by simpa using hf (e.symm 1))
  | some x =>
    rw [← (hid x).1 (List.find?_some hf), Equiv.symm_apply_apply]

theorem ofMul_prod (a b : Fin n) : (ofMul e names tex).prod a b = (e.symm (e a * e b) : ℕ) := by
  simp [prod]

theorem ofMul_prod_lt (a b : ℕ) : (ofMul e names tex).prod a b < n := by
  unfold prod
  split
  · exact Fin.isLt _
  · exact (e.symm 1).pos

/-- The elements with the numbers `gens`. -/
def elements (gens : List ℕ) : Set G := {x | (e.symm x : ℕ) ∈ gens}

/-- **`generated` is Mathlib's `Subgroup.closure`.** -/
theorem codes_generated {gens : List ℕ} (hg : ∀ g ∈ gens, g < n) :
    Codes e ((ofMul e names tex).generated gens) (Subgroup.closure (elements e gens)) := by
  have : Finite G := .of_equiv _ e
  let M := ofMul e names tex
  let o : ℕ := (e.symm 1 : Fin n)
  have hgen : M.generated gens = M.grow gens n [o] (1 <<< o) := by
    simp only [M, generated, ofMul_identity?, Option.map_some, Option.getD_some, o]
  have hone : ∀ i, (1 <<< o).testBit i = true ↔ i = o := fun i => by
    simpa using testBit_or_shiftLeft 0 o i
  -- each member is in the subgroup
  have h1 : ∀ i, (M.generated gens).testBit i = true →
      ∃ h : i < n, e ⟨i, h⟩ ∈ Subgroup.closure (elements e gens) := by
    rw [hgen]
    refine grow_induction gens _ ?_ n _ _ ?_ ?_
    · rintro a ⟨ha, hac⟩ g hgg
      have hp := ofMul_prod e names (tex := tex) ⟨a, ha⟩ ⟨g, hg g hgg⟩
      refine ⟨ofMul_prod_lt e names a g, ?_⟩
      have : e ⟨M.prod a g, ofMul_prod_lt e names a g⟩ = e ⟨a, ha⟩ * e ⟨g, hg g hgg⟩ := by
        rw [← Equiv.eq_symm_apply]
        exact Fin.ext hp
      rw [this]
      exact mul_mem hac (Subgroup.subset_closure (by simpa [elements] using hgg))
    · simp [o, one_mem]
    · intro i hi
      rw [hone] at hi
      subst hi
      simp [o, one_mem]
  -- the set is closed under products by the generators
  have h2 : ∀ a, (M.generated gens).testBit a = true → ∀ g ∈ gens,
      (M.generated gens).testBit (M.prod a g) = true := by
    rw [hgen]
    refine grow_closed (ofMul_prod_lt e names) gens n _ _ ?_ (by simp) ?_
    · have : 0 < (M.members (1 <<< o)).length :=
        List.length_pos_of_mem ((M.mem_members _ o).2 ⟨Fin.isLt _, (hone o).2 rfl⟩)
      exact Nat.lt_add_of_pos_right this
    · exact fun a ha ha' => absurd (by simpa using (hone a).1 ha) ha'
  have h3 : (M.generated gens).testBit o = true := by
    rw [hgen]
    exact testBit_grow gens n _ _ _ ((hone o).2 rfl)
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi => ?_, fun i => ⟨fun h => (h1 i h).2, fun h => ?_⟩⟩
  · by_contra h
    exact absurd (h1 i (by simpa using h)).1 (by omega)
  · have key : ∀ x ∈ Subgroup.closure (elements e gens),
        (M.generated gens).testBit (e.symm x) = true := by
      intro x hx
      rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hx
      induction hx using Submonoid.closure_induction_right with
      | one => exact h3
      | mul_right x _ y hy ih =>
        have := h2 _ ih _ hy
        rw [show M.prod (e.symm x) (e.symm y) = _ from ofMul_prod e names _ _] at this
        simpa using this
    simpa using key _ h

/-! ### All subgroups are found -/

/-- One round of `joins`: for each new set, the sets that it generates with one more element. -/
def joinRound (M : FinMagma) (new : List (ℕ × List ℕ)) (st : List ℕ × List (ℕ × List ℕ)) :
    List ℕ × List (ℕ × List ℕ) :=
  new.foldl (init := st) fun st (s, gens) =>
    (List.range M.n).foldl (init := st) fun (known, next) x =>
      if s.testBit x then (known, next)
      else
        let gens := gens ++ [x]
        let t := M.generated gens
        if known.contains t then (known, next) else (t :: known, (t, gens) :: next)

theorem joins_succ (M : FinMagma) (fuel : ℕ) (new : List (ℕ × List ℕ)) (known : List ℕ) :
    M.joins (fuel + 1) new known =
      if (joinRound M new (known, [])).2.isEmpty then (joinRound M new (known, [])).1
      else M.joins fuel (joinRound M new (known, [])).2 (joinRound M new (known, [])).1 := rfl

/-- What a round of `joins` has done to the list `known`: `done t` says that the set `t` was
made. -/
structure JoinInv (M : FinMagma) (known : List ℕ) (P : ℕ → List ℕ → Prop) (done : ℕ → Prop)
    (st : List ℕ × List (ℕ × List ℕ)) : Prop where
  /-- The members of the list. -/
  mem : ∀ t, t ∈ st.1 ↔ t ∈ known ∨ done t
  /-- The new members of the list are those of `next`. -/
  mem_next : ∀ t, t ∈ st.1 → t ∈ known ∨ ∃ gens, (t, gens) ∈ st.2
  /-- What holds of the sets that were made holds of `next`. -/
  next : ∀ p ∈ st.2, p.1 ∈ st.1 ∧ P p.1 p.2
  /-- No set is twice in the list. -/
  nodup : st.1.Nodup

theorem JoinInv.congr {M : FinMagma} {known : List ℕ} {P : ℕ → List ℕ → Prop} {p q : ℕ → Prop}
    {st : List ℕ × List (ℕ × List ℕ)} (h : JoinInv M known P p st) (hpq : ∀ x, p x ↔ q x) :
    JoinInv M known P q st :=
  ⟨fun x => by rw [h.mem, hpq], h.mem_next, h.next, h.nodup⟩

theorem joinRound_inv (M : FinMagma) {known : List ℕ} (hk : known.Nodup) (P : ℕ → List ℕ → Prop)
    (new : List (ℕ × List ℕ))
    (hP : ∀ p ∈ new, ∀ x < M.n, ¬ p.1.testBit x = true →
      P (M.generated (p.2 ++ [x])) (p.2 ++ [x])) :
    JoinInv M known P (fun t => ∃ p ∈ new, ∃ x < M.n, ¬ p.1.testBit x = true ∧
      t = M.generated (p.2 ++ [x])) (joinRound M new (known, [])) := by
  have inner : ∀ (s : ℕ) (gens : List ℕ) (xs : List ℕ) (done : ℕ → Prop)
      (st : List ℕ × List (ℕ × List ℕ)),
      (∀ x ∈ xs, ¬ s.testBit x = true → P (M.generated (gens ++ [x])) (gens ++ [x])) →
      JoinInv M known P done st →
      JoinInv M known P (fun t => done t ∨ ∃ x ∈ xs, ¬ s.testBit x = true ∧
          t = M.generated (gens ++ [x]))
        (xs.foldl (init := st) fun (known, next) x =>
          if s.testBit x then (known, next)
          else
            let gens := gens ++ [x]
            let t := M.generated gens
            if known.contains t then (known, next) else (t :: known, (t, gens) :: next)) := by
    intro s gens xs
    induction xs with
    | nil => exact fun done st _ h => h.congr (by simp)
    | cons x xs ih =>
      intro done st hP h
      rw [List.foldl_cons]
      refine (ih (fun t => done t ∨ (¬ s.testBit x = true ∧ t = M.generated (gens ++ [x]))) _
        (fun y hy => hP y (List.mem_cons_of_mem _ hy)) ?_).congr fun t => by
          simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      by_cases hx : s.testBit x = true
      · simp only [hx, ite_true]
        exact h.congr (by simp)
      · have hPx := hP x (List.mem_cons_self) hx
        simp only [hx, Bool.false_eq_true, ite_false, not_false_eq_true, true_and]
        split_ifs with hc
        · rw [List.contains_iff_mem] at hc
          refine ⟨fun t => ?_, h.mem_next, h.next, h.nodup⟩
          rw [h.mem]
          refine ⟨fun ht => ht.imp_right .inl, ?_⟩
          rintro (ht | ht | rfl)
          exacts [.inl ht, .inr ht, (h.mem _).1 hc]
        · rw [List.contains_iff_mem] at hc
          refine ⟨fun t => ?_, fun t ht => ?_, fun p hp => ?_, List.nodup_cons.2 ⟨hc, h.nodup⟩⟩
          · rw [List.mem_cons, h.mem]
            tauto
          · rcases List.mem_cons.1 ht with rfl | ht
            · exact .inr ⟨_, List.mem_cons_self⟩
            · exact (h.mem_next t ht).imp_right fun ⟨g, hg⟩ => ⟨g, List.mem_cons_of_mem _ hg⟩
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨List.mem_cons_self, hPx⟩
            · exact ⟨List.mem_cons_of_mem _ (h.next p hp).1, (h.next p hp).2⟩
  have outer : ∀ (new : List (ℕ × List ℕ)) (done : ℕ → Prop) (st : List ℕ × List (ℕ × List ℕ)),
      (∀ p ∈ new, ∀ x < M.n, ¬ p.1.testBit x = true →
        P (M.generated (p.2 ++ [x])) (p.2 ++ [x])) → JoinInv M known P done st →
      JoinInv M known P (fun t => done t ∨ ∃ p ∈ new, ∃ x < M.n, ¬ p.1.testBit x = true ∧
        t = M.generated (p.2 ++ [x])) (joinRound M new st) := by
    intro new
    induction new with
    | nil => exact fun done st _ h => h.congr (by simp)
    | cons p new ih =>
      intro done st hP h
      exact (ih _ _ (fun q hq => hP q (List.mem_cons_of_mem _ hq))
        (inner p.1 p.2 (List.range M.n) _ _
          (fun x hx => hP p List.mem_cons_self x (List.mem_range.1 hx)) h)).congr fun t => by
            simp [or_assoc]
  exact (outer new (fun _ => False) (known, []) hP ⟨by simp, by simp, by simp, hk⟩).congr (by simp)

/-- Every member of the list is the set of a subgroup, and the list has with a subgroup also the one
that it generates with one more element. -/
structure Closed (known : List ℕ) : Prop where
  /-- Each member is a subgroup. -/
  codes : ∀ s ∈ known, ∃ H : Subgroup G, Codes e s H
  /-- A subgroup with one more element. -/
  join : ∀ s ∈ known, ∀ H : Subgroup G, Codes e s H → ∀ x ∉ H,
    ∃ t ∈ known, Codes e t (H ⊔ Subgroup.zpowers x)
  /-- No set is twice in the list. -/
  nodup : known.Nodup

/-- With enough rounds, the list of `joins` is closed. -/
theorem closed_joins (fuel : ℕ) : ∀ (new : List (ℕ × List ℕ)) (known : List ℕ),
    known.Nodup → (∀ s ∈ known, ∃ H : Subgroup G, Codes e s H) →
    (∀ p ∈ new, p.1 ∈ known ∧ (∀ g ∈ p.2, g < n) ∧ p.1 = (ofMul e names tex).generated p.2 ∧
      n < fuel + ((ofMul e names tex).members p.1).length) →
    (∀ s ∈ known, (∃ gens, (s, gens) ∈ new) ∨ ∀ H : Subgroup G, Codes e s H → ∀ x ∉ H,
      ∃ t ∈ known, Codes e t (H ⊔ Subgroup.zpowers x)) →
    Closed e ((ofMul e names tex).joins fuel new known) ∧
      ∀ s ∈ known, s ∈ (ofMul e names tex).joins fuel new known := by
  induction fuel with
  | zero =>
    intro new known hd hk hn hs
    refine ⟨⟨hk, fun s hsk => ?_, hd⟩, fun s h => h⟩
    refine (hs s hsk).resolve_left ?_
    rintro ⟨gens, hg⟩
    have := (hn _ hg).2.2.2
    have := (ofMul e names tex).length_members_le s
    simp only [ofMul] at *
    omega
  | succ fuel ih =>
    intro new known hd hk hn hs
    have hgen : ∀ p ∈ new, ∀ x < n, ¬ p.1.testBit x = true →
        ∃ H : Subgroup G, Codes e p.1 H ∧ ∃ hx : x < n, e ⟨x, hx⟩ ∉ H ∧
          Codes e ((ofMul e names tex).generated (p.2 ++ [x]))
            (H ⊔ Subgroup.zpowers (e ⟨x, hx⟩)) := by
      intro p hp x hx hpx
      obtain ⟨-, hg, he, -⟩ := hn p hp
      have hH := codes_generated e names (tex := tex) hg
      rw [← he] at hH
      refine ⟨_, hH, hx, fun h => hpx ((hH.testBit ⟨x, hx⟩).2 h), ?_⟩
      have hx' := codes_generated e names (tex := tex) (gens := p.2 ++ [x]) (by
        intro g hgg
        rcases List.mem_append.1 hgg with h | h
        exacts [hg g h, by rw [List.mem_singleton.1 h]; exact hx])
      have hset : elements e (p.2 ++ [x]) = elements e p.2 ∪ {e ⟨x, hx⟩} := by
        ext y
        simp only [elements, List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_singleton_iff, ← Equiv.symm_apply_eq, Fin.ext_iff]
      rwa [hset, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure] at hx'
    have hr := joinRound_inv (ofMul e names tex) hd
      (fun t gens => (∀ g ∈ gens, g < n) ∧ t = (ofMul e names tex).generated gens ∧
        n < fuel + ((ofMul e names tex).members t).length) new (by
      intro p hp x hx hpx
      obtain ⟨-, hg, he, hf⟩ := hn p hp
      obtain ⟨H, hH, hx', hxH, hK⟩ := hgen p hp x hx hpx
      refine ⟨fun g hgg => ?_, rfl, ?_⟩
      · rcases List.mem_append.1 hgg with h | h
        exacts [hg g h, by rw [List.mem_singleton.1 h]; exact hx]
      · have := (ofMul e names tex).length_members_lt ((hH.le_iff hK).1 le_sup_left) hx hpx
          ((hK.testBit ⟨x, hx⟩).2 (le_sup_right (a := H) (Subgroup.mem_zpowers _)))
        omega)
    have h1 : ∀ s ∈ (joinRound (ofMul e names tex) new (known, [])).1,
        ∃ H : Subgroup G, Codes e s H := by
      intro s hs'
      rcases (hr.mem s).1 hs' with h | ⟨p, hp, x, hx, hpx, rfl⟩
      · exact hk s h
      · obtain ⟨H, _, _, _, hK⟩ := hgen p hp x hx hpx
        exact ⟨_, hK⟩
    have h2 : ∀ s ∈ (joinRound (ofMul e names tex) new (known, [])).1,
        (∃ gens, (s, gens) ∈ (joinRound (ofMul e names tex) new (known, [])).2) ∨
          ∀ H : Subgroup G, Codes e s H → ∀ x ∉ H,
            ∃ t ∈ (joinRound (ofMul e names tex) new (known, [])).1,
              Codes e t (H ⊔ Subgroup.zpowers x) := by
      intro s hs'
      refine (hr.mem_next s hs').symm.imp_right fun hsk H hH x hxH => ?_
      rcases hs s hsk with ⟨gens, hg⟩ | h
      · have hpx : ¬ s.testBit (e.symm x) = true := fun h => hxH (by
          simpa using (hH.testBit (e.symm x)).1 h)
        obtain ⟨H', hH', hx', -, hK⟩ := hgen _ hg (e.symm x) (Fin.isLt _) hpx
        obtain rfl := hH.right_unique hH'
        exact ⟨_, (hr.mem _).2 (.inr ⟨_, hg, _, Fin.isLt _, hpx, rfl⟩), by simpa using hK⟩
      · obtain ⟨t, ht, htc⟩ := h H hH x hxH
        exact ⟨t, (hr.mem t).2 (.inl ht), htc⟩
    rw [joins_succ]
    split_ifs with he
    · rw [List.isEmpty_iff] at he
      refine ⟨⟨h1, fun s hs' => (h2 s hs').resolve_left (by simp [he]), hr.nodup⟩,
        fun s h => (hr.mem s).2 (.inl h)⟩
    · obtain ⟨hc, hc'⟩ := ih _ _ hr.nodup h1 (fun p hp => hr.next p hp) h2
      exact ⟨hc, fun s h => hc' s ((hr.mem s).2 (.inl h))⟩

/-- A closed list with the trivial subgroup has every subgroup. -/
theorem Closed.exists_codes {known : List ℕ} (h : Closed e known)
    (h1 : ∃ s ∈ known, Codes e s (⊥ : Subgroup G)) (H : Subgroup G) :
    ∃ s ∈ known, Codes e s H := by
  have : Finite G := .of_equiv _ e
  have : Finite (Subgroup G) := .of_injective _ SetLike.coe_injective
  obtain ⟨K, ⟨⟨hKH, s, hs, hsK⟩, hmax⟩⟩ :=
    (Set.toFinite {K : Subgroup G | K ≤ H ∧ ∃ s ∈ known, Codes e s K}).exists_maximal
      ⟨⊥, bot_le, h1⟩
  obtain rfl | hlt := hKH.eq_or_lt
  · exact ⟨s, hs, hsK⟩
  obtain ⟨x, hxH, hxK⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨t, ht, htK⟩ := h.join s hs K hsK x hxK
  have := hmax ⟨sup_le hKH (Subgroup.zpowers_le.2 hxH), t, ht, htK⟩ le_sup_left
  exact absurd (this (le_sup_right (a := K) (Subgroup.mem_zpowers x))) hxK

/-- The list of the subgroups has the members that `joins` finds. -/
theorem subgroups_perm (M : FinMagma) :
    M.subgroups.Perm (M.joins (M.n + 1) [(M.generated [], [])] [M.generated []]) := by
  unfold subgroups
  refine ((Algebra.orderBy_perm _ _).map _).trans ?_
  simp [Function.comp_def]

theorem closed_subgroups : Closed e (ofMul e names tex).subgroups ∧
    ∃ s ∈ (ofMul e names tex).subgroups, Codes e s (⊥ : Subgroup G) := by
  have hbot : Codes e ((ofMul e names tex).generated []) (⊥ : Subgroup G) := by
    have := codes_generated e names (tex := tex) (gens := []) (by simp)
    simpa [elements] using this
  have h0 : 0 < ((ofMul e names tex).members ((ofMul e names tex).generated [])).length :=
    List.length_pos_of_mem (((ofMul e names tex).mem_members _ (e.symm 1)).2
      ⟨Fin.isLt _, (hbot.testBit _).2 (by simp)⟩)
  obtain ⟨h, h'⟩ := closed_joins e names (tex := tex) (n + 1)
    [((ofMul e names tex).generated [], [])] [(ofMul e names tex).generated []] (by simp)
    (by simpa using ⟨_, hbot⟩)
    (by simpa using (by omega : n < n + 1 + _)) (by simp)
  have hp := subgroups_perm (ofMul e names tex)
  exact ⟨⟨fun s hs => h.codes s (hp.mem_iff.1 hs), fun s hs H hH x hx =>
      (h.join s (hp.mem_iff.1 hs) H hH x hx).imp fun t ht => ⟨hp.mem_iff.2 ht.1, ht.2⟩,
      hp.nodup_iff.2 h.nodup⟩,
    _, hp.mem_iff.2 (h' _ (by simp)), hbot⟩

/-- **The core's list has exactly the subgroups of the group.** -/
theorem mem_subgroups_iff (s : ℕ) :
    s ∈ (ofMul e names tex).subgroups ↔ ∃ H : Subgroup G, Codes e s H := by
  obtain ⟨h, h1⟩ := closed_subgroups e names
  refine ⟨h.codes s, fun ⟨H, hH⟩ => ?_⟩
  obtain ⟨t, ht, htH⟩ := h.exists_codes e h1 H
  rwa [hH.left_unique htH]

/-- No subgroup is twice in the list. -/
theorem nodup_subgroups : (ofMul e names tex).subgroups.Nodup := (closed_subgroups e names).1.nodup

/-- The subgroups of the group, numbered as in the core's list. -/
noncomputable def subgroupEquiv : Fin (ofMul e names tex).subgroups.length ≃ Subgroup G :=
  Equiv.ofBijective
    (fun i => ((mem_subgroups_iff e names _).1 (List.getElem_mem i.2)).choose) <| by
    have h := fun i : Fin (ofMul e names tex).subgroups.length =>
      ((mem_subgroups_iff e names _).1 (List.getElem_mem i.2)).choose_spec
    refine ⟨fun i j hij => ?_, fun H => ?_⟩
    · have := (h i).left_unique (by rw [show Exists.choose _ = Exists.choose _ from hij]; exact h j)
      exact Fin.ext ((nodup_subgroups e names).getElem_inj_iff.1 this)
    · obtain ⟨t, ht, htH⟩ := (closed_subgroups e names).1.exists_codes e
        (closed_subgroups e names).2 H
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨⟨i, hi⟩, (h ⟨i, hi⟩).right_unique htH⟩

/-- Entry `i` of the list is the set of subgroup `i`. -/
theorem codes_subgroupEquiv (i : Fin (ofMul e names tex).subgroups.length) :
    Codes e (ofMul e names tex).subgroups[i] (subgroupEquiv e names i) :=
  ((mem_subgroups_iff e names _).1 (List.getElem_mem i.2)).choose_spec

end Group

end PILean.Diagram.FinMagma
