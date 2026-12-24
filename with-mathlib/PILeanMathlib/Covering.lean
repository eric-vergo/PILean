/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.Quiver.Schreier
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import PILean.Topology.Covering
import PILeanMathlib.Enumeration

/-!
# Coverings of a wedge of circles, from permutations and from actions

A covering of a wedge of `k` circles with `n` sheets is a permutation of the sheets for each circle,
which says where the lifts of the circle end. The fundamental group of the wedge is the free group
on the circles, so the same data is an action of `FreeGroup (Fin k)` on the sheets. This module
draws both:

* `RoseCover.ofPerms σ` for `σ : Fin k → Equiv.Perm (Fin n)`;
* `RoseCover.ofAction k V` for an action of `FreeGroup (Fin k)` on a finite type `V`, whose elements
  `FinEnum V` numbers, and `RoseCover.ofNumbering k e` for a numbering `e : Fin n ≃ V` of your own;
* `RoseCover.ofGroup g` for elements `g` of a finite group: the sheets are the elements of the
  group, and circle `i` acts as the multiplication by `g i` on the left.

The group acts on the left, so in a word such as `of 0 * of 1` the last letter acts first: the lift
of circle 1 is followed first, and then that of circle 0. Many books of topology follow a word from
the left to the right.

`draw` draws the sheets as points without names. For names, give it `sheetNames`: for a covering of
a finite group `G` the names of the elements are `(enumNames G).toList`, in the order of the sheets
(`getD_enumNames`):

```
(RoseCover.ofGroup g).draw (sheetNames := (enumNames G).toList)
```

The theorems speak of permutations, of Mathlib's Schreier graph of the action, and of subgroups of
the free group. That the drawn graph is a covering space is not stated with Mathlib's
`IsCoveringMap`, because Mathlib has no wedge of circles.

## Main results

* `RoseCover.ofPerms_mem_lifts`: a lift of circle `g` from sheet `x` to sheet `y` is drawn exactly
  when `σ g x = y`. `RoseCover.ofPerms_isCovering`: the data is a covering.
* `RoseCover.ofNumbering_schreier`, `RoseCover.ofAction_schreier`: the lifts are the arrows of
  Mathlib's `Quiver.SchreierGraph`.
* `RoseCover.index_of_connected`: when the drawn graph is connected, the subgroup of the free group
  that fixes the sheet 0 has as its index the number of sheets.
* `RoseCover.subgroup_groupPerms`: for a finite group, the words that fix a sheet are the kernel of
  the map from the free group to the group, for every sheet.
-/

namespace PILean.Topology.RoseCover

open MulAction PILean.Diagram

variable {k n : ℕ}

/-! ### Permutations of the sheets -/

/-- The covering of the wedge of `k` circles with the monodromy `σ`. -/
def ofPerms (σ : Fin k → Equiv.Perm (Fin n)) : RoseCover :=
  ⟨n, (List.finRange k).map fun g => (List.finRange n).map fun x => (σ g x : ℕ), []⟩

/-- The lift of circle `g` from sheet `x` ends in sheet `σ g x`. -/
theorem ofPerms_next (σ : Fin k → Equiv.Perm (Fin n)) (g : Fin k) (x : Fin n) :
    (ofPerms σ).next g x = σ g x := by
  simp [ofPerms, next, List.getD_eq_getElem?_getD]

/-- A lift is drawn exactly when the monodromy takes its start to its end. -/
theorem ofPerms_mem_lifts (σ : Fin k → Equiv.Perm (Fin n)) (g : Fin k) (x y : Fin n) :
    ((g : ℕ), (x : ℕ), (y : ℕ)) ∈ (ofPerms σ).lifts ↔ σ g x = y := by
  rw [mem_lifts, ofPerms_next, Fin.val_inj]
  simp [ofPerms]

/-- The data is a covering: each circle permutes the sheets. -/
theorem ofPerms_isCovering [NeZero n] (σ : Fin k → Equiv.Perm (Fin n)) :
    (ofPerms σ).IsCovering := by
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne n), ?_⟩
  simp only [ofPerms, List.mem_map, List.mem_finRange, true_and, List.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, List.length_map, List.length_finRange]
  intro g x hx
  have hnd : ((List.finRange n).map fun y => (σ g y : ℕ)).Nodup :=
    (List.nodup_finRange n).map fun a b h => (σ g).injective (Fin.ext h)
  refine List.count_eq_one_of_mem hnd ?_
  exact List.mem_map.2 ⟨(σ g).symm ⟨x, hx⟩, List.mem_finRange _, by simp⟩

/-! ### Actions of the free group -/

/-- The covering of an action of the free group on a type that `e` numbers. -/
def ofNumbering (k : ℕ) {V : Type*} [MulAction (FreeGroup (Fin k)) V] (e : Fin n ≃ V) :
    RoseCover :=
  ofPerms fun g : Fin k =>
    (e.trans (MulAction.toPerm (FreeGroup.of g : FreeGroup (Fin k)))).trans e.symm

/-- A lift is drawn exactly when the generator takes its start to its end. -/
theorem ofNumbering_mem_lifts {V : Type*} [MulAction (FreeGroup (Fin k)) V] (e : Fin n ≃ V)
    (g : Fin k) (x y : Fin n) :
    ((g : ℕ), (x : ℕ), (y : ℕ)) ∈ (ofNumbering k e).lifts ↔ FreeGroup.of g • e x = e y := by
  rw [ofNumbering, ofPerms_mem_lifts]
  simp [Equiv.symm_apply_eq]

/-- The lifts drawn are the arrows of Mathlib's Schreier graph of the action. -/
theorem ofNumbering_schreier {V : Type*} [MulAction (FreeGroup (Fin k)) V] (e : Fin n ≃ V)
    (x y : Fin n) (g : Fin k) :
    ((g : ℕ), (x : ℕ), (y : ℕ)) ∈ (ofNumbering k e).lifts ↔
      ∃ a : (Quiver.SchreierGraph.ofVertex (_ι := FreeGroup.of) (e x)) ⟶
        (Quiver.SchreierGraph.ofVertex (_ι := FreeGroup.of) (e y)), a.1 = g := by
  rw [ofNumbering_mem_lifts]
  constructor
  · intro h
    exact ⟨⟨g, congrArg Quiver.SchreierGraph.ofVertex h⟩, rfl⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact congrArg Quiver.SchreierGraph.toVertex hs

/-- The covering of an action of the free group on a finite type. Sheet `i` is the element number
`i` (`PILean.Diagram.nth`), and the argument `sheetNames := (enumNames V).toList` of `draw` names
the sheets. -/
def ofAction (k : ℕ) (V : Type*) [MulAction (FreeGroup (Fin k)) V] [FinEnum V] : RoseCover :=
  ofNumbering k (nth V)

/-- The lifts drawn are the arrows of Mathlib's Schreier graph of the action. -/
theorem ofAction_schreier {V : Type*} [MulAction (FreeGroup (Fin k)) V] [FinEnum V]
    (x y : Fin (FinEnum.card V)) (g : Fin k) :
    ((g : ℕ), (x : ℕ), (y : ℕ)) ∈ (ofAction k V).lifts ↔
      ∃ a : (Quiver.SchreierGraph.ofVertex (_ι := FreeGroup.of) (nth V x)) ⟶
        (Quiver.SchreierGraph.ofVertex (_ι := FreeGroup.of) (nth V y)), a.1 = g :=
  ofNumbering_schreier _ x y g

/-! ### The subgroup of a covering -/

/-- The action of the free group that permutations of the sheets give. -/
def monodromy (σ : Fin k → Equiv.Perm (Fin n)) : FreeGroup (Fin k) →* Equiv.Perm (Fin n) :=
  FreeGroup.lift σ

/-- The subgroup of the free group that the covering with its base sheet stands for. -/
def subgroup (σ : Fin k → Equiv.Perm (Fin n)) (x : Fin n) : Subgroup (FreeGroup (Fin k)) :=
  (stabilizer (Equiv.Perm (Fin n)) x).comap (monodromy σ)

theorem mem_subgroup (σ : Fin k → Equiv.Perm (Fin n)) (x : Fin n) (w : FreeGroup (Fin k)) :
    w ∈ subgroup σ x ↔ monodromy σ w x = x := Iff.rfl

/-- A connected covering has as many sheets as the index of its subgroup. -/
theorem index_subgroup (σ : Fin k → Equiv.Perm (Fin n)) (x : Fin n)
    (h : ∀ y, ∃ w, monodromy σ w x = y) : (subgroup σ x).index = n := by
  let : MulAction (FreeGroup (Fin k)) (Fin n) := MulAction.compHom _ (monodromy σ)
  have hs : subgroup σ x = stabilizer (FreeGroup (Fin k)) x := rfl
  have ho : orbit (FreeGroup (Fin k)) x = Set.univ :=
    Set.eq_univ_of_forall fun y => (h y).imp fun _ hw => hw
  rw [hs, index_stabilizer, ho]
  simp

/-- What the pairs of `along` are: images of `x₀` and `y₀` under one word, no first one twice. -/
def Good (σ : Fin k → Equiv.Perm (Fin n)) (x₀ y₀ : Fin n) (ps : List (ℕ × ℕ)) : Prop :=
  (ps.map (·.1)).Nodup ∧ ∀ p ∈ ps, ∃ w, p = ((monodromy σ w x₀ : ℕ), (monodromy σ w y₀ : ℕ))

theorem Good.foldl {σ : Fin k → Equiv.Perm (Fin n)} {x₀ y₀ : Fin n} (qs : List (ℕ × ℕ))
    (hq : ∀ p ∈ qs, ∃ w, p = ((monodromy σ w x₀ : ℕ), (monodromy σ w y₀ : ℕ))) :
    ∀ ps, Good σ x₀ y₀ ps → Good σ x₀ y₀ (qs.foldl (init := ps)
      fun acc p => if (acc.map (·.1)).contains p.1 then acc else acc ++ [p]) := by
  induction qs with
  | nil => exact fun ps h => h
  | cons q qs ih =>
    intro ps h
    refine ih (fun p hp => hq p (List.mem_cons_of_mem _ hp)) _ ?_
    dsimp only
    split
    · exact h
    · next hc =>
      rw [List.contains_iff_mem] at hc
      refine ⟨?_, fun p hp => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨h.1, by simp, ?_⟩
        rintro a ha b hb rfl
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        exact hc (hb ▸ ha)
      · rcases List.mem_append.1 hp with hp | hp
        · exact h.2 p hp
        · exact hq p (by simp at hp; simp [hp])

theorem Good.spread {σ : Fin k → Equiv.Perm (Fin n)} {x₀ y₀ : Fin n} {ps : List (ℕ × ℕ)}
    (h : Good σ x₀ y₀ ps) : Good σ x₀ y₀ ((ofPerms σ).spread ps) := by
  refine Good.foldl _ (fun p hp => ?_) ps h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨q, hq, g, hg, rfl⟩ := hp
  obtain ⟨w, rfl⟩ := h.2 q hq
  have hg' : g < k := by simpa [ofPerms] using hg
  refine ⟨FreeGroup.of ⟨g, hg'⟩ * w, ?_⟩
  have := fun x => ofPerms_next σ ⟨g, hg'⟩ x
  simp only at this
  simp [this, monodromy]

theorem good_along (σ : Fin k → Equiv.Perm (Fin n)) (h : 0 < n) (y : Fin n) :
    Good σ ⟨0, h⟩ y ((ofPerms σ).along y) := by
  unfold along
  generalize List.range _ = l
  have : Good σ ⟨0, h⟩ y [(0, (y : ℕ))] := ⟨by simp, by simpa using ⟨1, by simp⟩⟩
  revert this
  generalize [(0, (y : ℕ))] = ps
  induction l generalizing ps with
  | nil => exact fun h => h
  | cons a l ih => exact fun h => ih _ h.spread

/-- `RoseCover.connected` is sound: words of the free group reach every sheet. -/
theorem transitive_of_connected (σ : Fin k → Equiv.Perm (Fin n)) (h : 0 < n)
    (hc : (ofPerms σ).connected = true) (y : Fin n) : ∃ w, monodromy σ w ⟨0, h⟩ = y := by
  have hg := good_along σ h ⟨0, h⟩
  have hl : ((ofPerms σ).along 0).length = n := by simpa [connected, ofPerms] using hc
  have hsub : ((ofPerms σ).along 0).map (·.1) ⊆ List.range n := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨w, rfl⟩ := hg.2 p hp
    simp
  have hp := (hg.1.subperm hsub).perm_of_length_le (by simp [hl])
  obtain ⟨p, hp', he⟩ := List.mem_map.1 (hp.mem_iff.2 (List.mem_range.2 y.2))
  obtain ⟨w, rfl⟩ := hg.2 p hp'
  exact ⟨w, Fin.ext he⟩

/-- **The graph that is drawn, when it is connected, belongs to a subgroup of the free group whose
index is the number of sheets.** -/
theorem index_of_connected (σ : Fin k → Equiv.Perm (Fin n)) (h : 0 < n)
    (hc : (ofPerms σ).connected = true) : (subgroup σ ⟨0, h⟩).index = n :=
  index_subgroup σ _ (transitive_of_connected σ h hc)

/-! ### Elements of a finite group -/

section Group

variable {G : Type*} [Group G] [FinEnum G]

/-- The permutations of the numbers of the elements of a finite group that the multiplications by
`g i` on the left give. -/
def groupPerms (g : Fin k → G) (i : Fin k) : Equiv.Perm (Fin (FinEnum.card G)) :=
  ((nth G).trans (Equiv.mulLeft (g i))).trans (nth G).symm

/-- The covering whose sheets are the elements of a finite group, where circle `i` takes a sheet
`x` to `g i * x`. The argument `sheetNames := (enumNames G).toList` of `draw` names the sheets. -/
def ofGroup (g : Fin k → G) : RoseCover := ofPerms (groupPerms g)

/-- A lift of circle `i` is drawn from `x` to `y` exactly when `g i * x = y` in the group. -/
theorem ofGroup_mem_lifts (g : Fin k → G) (i : Fin k) (x y : Fin (FinEnum.card G)) :
    ((i : ℕ), (x : ℕ), (y : ℕ)) ∈ (ofGroup g).lifts ↔ g i * nth G x = nth G y := by
  rw [ofGroup, ofPerms_mem_lifts]
  simp [groupPerms, Equiv.symm_apply_eq]

/-- `RoseCover.ofGroup` is the case of `RoseCover.ofAction` where a word of the free group acts on
the group as the multiplication by its value. -/
theorem ofAction_lift (g : Fin k → G) :
    letI := MulAction.compHom G (FreeGroup.lift g)
    ofAction k G = ofGroup g := by
  let := MulAction.compHom G (FreeGroup.lift g)
  refine congrArg ofPerms (funext fun i => Equiv.ext fun x => congrArg (nth G).symm ?_)
  change FreeGroup.lift g (FreeGroup.of i) • nth G x = g i * nth G x
  simp

/-- A word moves the sheets as its value in the group does, by the multiplication on the left. -/
theorem nth_monodromy_groupPerms (g : Fin k → G) (w : FreeGroup (Fin k))
    (x : Fin (FinEnum.card G)) :
    nth G (monodromy (groupPerms g) w x) = FreeGroup.lift g w * nth G x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => simp [monodromy, groupPerms]
  | inv_of i _ =>
    have h : ((groupPerms g i)⁻¹ : Equiv.Perm _) x = (nth G).symm ((g i)⁻¹ * nth G x) := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp [groupPerms]
    simp [monodromy, h]
  | mul u v hu hv => simp [hu, hv, mul_assoc]

/-- The covering of a finite group is regular in the sense of groups: the subgroup of the free
group is the same for all sheets, and it is a kernel, so it is normal. -/
theorem subgroup_groupPerms (g : Fin k → G) (x : Fin (FinEnum.card G)) :
    subgroup (groupPerms g) x = (FreeGroup.lift g).ker := by
  ext w
  rw [mem_subgroup, MonoidHom.mem_ker, ← (nth G).injective.eq_iff, nth_monodromy_groupPerms]
  simp

end Group

end PILean.Topology.RoseCover
