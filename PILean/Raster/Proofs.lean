/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Raster.Canvas

/-!
# Theorems about the rasterizer

* `coverageOf_le`: the coverage of a pixel is at most a whole pixel (255 in 1/255 pixels) under
  either rule. Thus the byte that it is stored in never wraps.
* `coverage_inside`: every span of a fill lies inside the clip rectangle and the image. The canvas
  only paints the pixels of the spans that it is given (`Canvas.fillSpans` visits no other). Thus a
  fill never writes outside the clip. `coverage` filters its spans to the clip before it returns
  them, so this holds by construction. The tests show that the filter removes nothing.
* `encode16_decode8`: the sRGB tables round-trip every 8-bit value.
* `mask_zero`: `Canvas.fillSpans` multiplies a paint by the factor
  `mulDiv a (mulDiv op m 255) 65535`. Here `a` is a span's coverage, `op` is the opacity and `m` is
  the clip mask's value. This factor is 0 when `m = 0`. The statement is about that expression, not
  about `fillSpans` as a whole.

Each statement with hypotheses has an example that shows that they can be met. What is tested and
not proved:
the coverage values themselves (against known areas), strokes, paints and compositing.
-/

namespace PILean.Raster

/-- A pixel's coverage is at most a whole pixel. -/
theorem coverageOf_le (rule : FillRule) (v : Int) : coverageOf rule v ≤ 255 := by
  unfold coverageOf
  have h : ∀ m, m ≤ 131072 → (m * 255 + 131072 / 2) / 131072 ≤ 255 := by
    intro m hm; omega
  cases rule with
  | nonZero => exact h _ (Nat.min_le_right _ _)
  | evenOdd =>
    apply h
    dsimp only
    split <;> omega

example : coverageOf .evenOdd 393216 = 255 := by decide

/-- Every span of a fill lies inside the clip rectangle and the image. -/
theorem coverage_inside {polys : Array (Array Point)} {rule : FillRule} {w h : Nat}
    {clip : IRect} {spans : Array Span} (hs : coverage polys rule w h clip = some spans) :
    ∀ s ∈ spans, Span.inside (clip.inter ⟨0, 0, w, h⟩) s = true := by
  unfold coverage at hs
  cases hr : coverageRaw polys rule w h clip with
  | none => rw [hr] at hs; cases hs
  | some raw =>
    rw [hr] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    intro s hm
    rw [← hs] at hm
    exact (Array.mem_filter.mp hm).2

example : ∃ spans,
    coverage #[#[⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩]] .nonZero 2 2 ⟨0, 0, 2, 2⟩ = some spans := by
  unfold coverage coverageRaw
  exact ⟨_, rfl⟩

/-- The sRGB tables round-trip every 8-bit value. -/
theorem encode16_decode8 : ∀ n < 256, encode16 (decode8 n.toUInt8) = n.toUInt8 := by
  decide +kernel

/-- The factor `Canvas.fillSpans` computes for a pixel, `mulDiv a (mulDiv op m 255) 65535`, is 0
where the clip mask `m` is 0. -/
theorem mask_zero (a op : Nat) : mulDiv a (mulDiv op 0 255) 65535 = 0 := by
  simp [mulDiv]

end PILean.Raster
