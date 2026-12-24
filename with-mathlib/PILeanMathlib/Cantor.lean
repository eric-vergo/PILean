/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Topology.Instances.CantorSet
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.PathTrace

/-!
# The stages of the Cantor set

Mathlib defines the ternary Cantor set as the intersection of the sets `preCantorSet n`, each of
which is the union of two copies of the last one, a third as large. `drawCantor` draws the first of
these sets, one row each.

## Main results

* `mem_drawCantor_iff`: the drawn points of the row `n` are the points of `preCantorSet n`.
* `cantorSet_eq_iInter`: the Cantor set is the intersection of the unions of the intervals.
-/

namespace PILeanMathlib

open PILean PILean.Picture PathTrace RealScalar

/-- **The intervals of a stage** have the union `preCantorSet n`. -/
theorem mem_preCantorSet_iff (n : ℕ) (x : ℝ) :
    x ∈ preCantorSet n ↔ ∃ p ∈ cantorIntervals n, x ∈ Set.Icc (p.1 : ℝ) p.2 := by
  induction n generalizing x with
  | zero => simp [cantorIntervals]
  | succ n ih =>
    rw [preCantorSet_succ]
    simp only [cantorIntervals, List.mem_append, List.mem_map, Set.mem_union, Set.mem_image,
      Set.mem_Icc, ih]
    constructor
    · rintro (⟨y, ⟨q, hq, h1, h2⟩, rfl⟩ | ⟨y, ⟨q, hq, h1, h2⟩, rfl⟩)
      · exact ⟨_, .inl ⟨q, hq, rfl⟩, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨_, .inr ⟨q, hq, rfl⟩, by push_cast; linarith, by push_cast; linarith⟩
    · rintro ⟨p, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, h1, h2⟩
      · push_cast at h1 h2
        exact .inl ⟨3 * x, ⟨q, hq, by linarith, by linarith⟩, by ring⟩
      · push_cast at h1 h2
        exact .inr ⟨3 * x - 2, ⟨q, hq, by linarith, by linarith⟩, by ring⟩

/-- The Cantor set is the intersection of the unions of the intervals of all stages. -/
theorem cantorSet_eq_iInter :
    cantorSet = ⋂ n, {x | ∃ p ∈ cantorIntervals n, x ∈ Set.Icc (p.1 : ℝ) p.2} := by
  ext x
  simp [cantorSet, mem_preCantorSet_iff]

/-- The two ends of each interval of a stage are in order. -/
theorem le_of_mem_cantorIntervals {n : ℕ} {p : ℚ × ℚ} (h : p ∈ cantorIntervals n) : p.1 ≤ p.2 := by
  induction n generalizing p with
  | zero =>
    obtain rfl : p = (0, 1) := by simpa [cantorIntervals] using h
    simp
  | succ n ih =>
    simp only [cantorIntervals, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
    · have := ih hq
      simp only
      linarith

variable {K : Type} [Scalar K] [RealScalar K]

/-- The points of the lines of one stage, and of the lines after them. -/
theorem mem_segs_cantorLines_append (n : ℕ) (h : ℚ) (z : ℂ) (l' : List (Seg (Coord K)))
    (hl' : ∀ c s c' s' : ℂ, z ∈ segs l' c s ↔ z ∈ segs l' c' s') (cur start : ℂ) :
    z ∈ segs (cantorLines n h ++ l') cur start ↔
      (z.re ∈ preCantorSet n ∧ z.im = h) ∨ z ∈ segs l' cur start := by
  have key : ∀ (l : List (ℚ × ℚ)), (∀ p ∈ l, p.1 ≤ p.2) → ∀ cur start : ℂ,
      z ∈ segs ((l.flatMap fun p => [Seg.move (.pt ((Scalar.ofRat p.1, Scalar.ofRat h) : K × K)),
        .line (.pt (Scalar.ofRat p.2, Scalar.ofRat h))]) ++ l') cur start ↔
      ((∃ p ∈ l, z.re ∈ Set.Icc (p.1 : ℝ) p.2) ∧ z.im = h) ∨ z ∈ segs l' cur start := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hl cur start
      have hp : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hl p (by simp)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, segs, Set.mem_union,
        ih (fun q hq => hl q (by simp [hq])), List.mem_cons, exists_eq_or_imp]
      rw [or_and_right, or_assoc, hl' _ _ cur start]
      refine or_congr_left ?_
      rw [segment_eq_image']
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
          point_re, point_im, val_ofRat, Set.mem_Icc]
        refine ⟨⟨?_, ?_⟩, by ring⟩ <;> nlinarith
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases hp.eq_or_lt with e | e
        · refine ⟨0, by simp, Complex.ext ?_ ?_⟩ <;> simp <;> linarith
        · have hd : (p.2 : ℝ) - p.1 ≠ 0 := by linarith
          obtain ⟨t, ht⟩ : ∃ t, t = (z.re - p.1) / ((p.2 : ℝ) - p.1) := ⟨_, rfl⟩
          have e' : t * ((p.2 : ℝ) - p.1) = z.re - p.1 := by rw [ht, div_mul_cancel₀ _ hd]
          refine ⟨t, ⟨by rw [ht]; exact div_nonneg (by linarith) (by linarith),
            by rw [ht]; exact (div_le_one (by linarith)).2 (by linarith)⟩, Complex.ext ?_ ?_⟩
          · simp [e']
          · simp [h3]
  rw [mem_preCantorSet_iff]
  exact key _ (fun p hp => le_of_mem_cantorIntervals hp) cur start

/-- **The points of the drawing**: a point is on a line exactly when it is at the height of one of
the stages and its abscissa is in the set `preCantorSet` of this stage. -/
theorem mem_drawCantor_iff (stages : ℕ) (gap : ℚ) (z : ℂ) :
    z ∈ elem (drawCantor stages gap : Elem K) ↔
      ∃ n < stages, z.re ∈ preCantorSet n ∧ z.im = -(n * gap) := by
  have key : ∀ (l : List ℕ) (cur start : ℂ),
      z ∈ segs (l.flatMap fun n => (cantorLines n (-(n * gap)) : List (Seg (Coord K)))) cur start ↔
        ∃ n ∈ l, z.re ∈ preCantorSet n ∧ z.im = -(n * gap) := by
    intro l
    induction l with
    | nil => simp [segs]
    | cons n l ih =>
      intro cur start
      rw [List.flatMap_cons, mem_segs_cantorLines_append _ _ _ _ (by simp [ih]), ih]
      simp
  rw [drawCantor, elem_draw, path, key]
  simp

end PILeanMathlib
