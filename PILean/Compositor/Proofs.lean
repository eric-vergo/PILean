/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Compositor.Draw

/-!
# Theorems about the compositor

The theorems are about the code that runs: the definitions of `PILean.Compositor.Pixel`,
`PILean.Compositor.Span` and `PILean.Compositor.Draw`, not about a model of them.

## Blending

* `blendChannel_opaque`, `blendChannel_clear`: one channel of source over destination keeps the
  source when the source is opaque, and keeps the destination when the source is transparent.
* `over_opaque`: an opaque source over any destination is the source.
* `over_transparent`: the transparent pixel over any destination is the destination.
* `scale_zero`, `covered_eq`: a color under a coverage of 0 is transparent, so the shortcut of
  `covered` gives the same pixel as `Pixel.scale`.
* `overPixel_eq`: the write of `overPixel`, with its two shortcuts, is the write of
  `Pixel.over src d`, where `d` is the pixel that was there.

## Clipping

A byte `j` of a surface `w` pixels wide belongs to the pixel `(j / 4 % w, j / 4 / w)`
(`IRect.ContainsByte`).

* `overSpan_outside`, `fillSpan_outside`: the two loops write only inside their run of bytes.
* `draw_outside`: a primitive drawn under a clip leaves every byte of every pixel outside the clip
  as it was. This holds for every primitive and every clip, also when the clip or the primitive
  reaches past the surface.
* `run_outside`: a whole display list drawn with a base clip leaves every pixel outside that clip
  as it was, whatever its pushes and pops. (A band drawn on its own task writes only its band.)

## Pushing and popping clips

* `Clips.pop_push`: a pop restores the clips that the matching push replaced.
* `Clips.top_push`: the clip after a push is the pushed rectangle intersected with the clip before.
* `Balanced`: a display list whose pushes and pops match, as nested groups.
* `clips_balanced`: a balanced display list leaves the clips as it found them.
* `group_outside`: a group `pushClip r :: body ++ [popClip]` with a balanced body leaves every
  pixel outside `r` as it was, and restores the clips.
-/

namespace PILean.Compositor

open PILean.Raster (IRect)

/-! ### Blending -/

/-- An opaque source keeps its channel: `ia = 0`. -/
theorem blendChannel_opaque (s d : UInt8) : blendChannel s d 0 = s := by
  sorry

/-- A transparent source keeps the destination's channel: `s = 0`, `ia = 255`. -/
theorem blendChannel_clear (d : UInt8) : blendChannel 0 d 255 = d := by
  sorry

/-- An opaque source over any destination is the source. -/
theorem over_opaque (s d : Pixel) (h : s.alpha = 255) : Pixel.over s d = s := by
  sorry

/-- The transparent pixel over any destination is the destination. -/
theorem over_transparent (d : Pixel) : Pixel.over 0 d = d := by
  sorry

/-- A color under a coverage of 0 is transparent. -/
theorem scale_zero (p : Pixel) : p.scale 0 = 0 := by
  sorry

/-- `covered` is `Pixel.scale`. -/
theorem covered_eq (c : Pixel) (k : UInt8) : covered c k = c.scale k := by
  sorry

/-- The write of `overPixel` is the write of `Pixel.over s d`, `d` the pixel that was there:
its shortcuts change nothing. -/
theorem overPixel_eq (buf : ByteArray) (o : Nat) (s : Pixel) (h : o + 4 ≤ buf.size) :
    overPixel buf o s h = set4 buf o (Pixel.over s (get4 buf o h)) h := by
  sorry

/-! ### Clipping -/

/-- The property that byte `j` of a surface `w` pixels wide belongs to a pixel of `r`. -/
def _root_.PILean.Raster.IRect.ContainsByte (r : IRect) (w j : Nat) : Prop :=
  r.Contains (j / 4 % w) (j / 4 / w)

/-- `overSpan` writes only inside `[o, stop)`. -/
theorem overSpan_outside (src : Nat → Pixel) (buf : ByteArray) (o stop x j : Nat)
    (hj : j < o ∨ stop ≤ j) : (overSpan src buf o stop x)[j]! = buf[j]! := by
  sorry

/-- `fillSpan` writes only inside `[o, o + len)`. -/
theorem fillSpan_outside (row buf : ByteArray) (o len j : Nat) (hj : j < o ∨ o + len ≤ j) :
    (fillSpan row buf o len)[j]! = buf[j]! := by
  sorry

/-- A primitive keeps the surface's size. -/
theorem draw_width (clip : IRect) (s : Surface) (p : Prim) : (draw clip s p).width = s.width := by
  sorry

/-- A primitive drawn under `clip` leaves every byte of a pixel outside `clip` as it was. -/
theorem draw_outside (clip : IRect) (s : Surface) (p : Prim) (j : Nat)
    (hj : ¬ clip.ContainsByte s.width j) : (draw clip s p).data[j]! = s.data[j]! := by
  sorry

/-- A display list drawn with the base clip `clip` leaves every byte of a pixel outside `clip` as
it was. -/
theorem run_outside (ops : Array Prim) (s : Surface) (clip : IRect) (j : Nat)
    (hj : ¬ clip.ContainsByte s.width j) : (run ops s clip).data[j]! = s.data[j]! := by
  sorry

/-! ### Pushing and popping clips -/

/-- A pop restores the clips that the matching push replaced. -/
theorem Clips.pop_push (c : Clips) (r : IRect) : (c.push r).pop = c := by
  sorry

/-- The clip after a push is the pushed rectangle intersected with the clip before. -/
theorem Clips.top_push (c : Clips) (r : IRect) : (c.push r).top = r.inter c.top := by
  sorry

/-- A display list whose clip pushes and pops match: drawing primitives, and groups
`pushClip r :: body ++ popClip :: rest` with `body` and `rest` balanced. -/
inductive Balanced : List Prim → Prop where
  /-- The empty list. -/
  | nil : Balanced []
  /-- A quad first. -/
  | quad (tex : Texture) (src dst : IRect) (c : Pixel) {l : List Prim} :
      Balanced l → Balanced (.quad tex src dst c :: l)
  /-- A rectangle first. -/
  | rect (r : IRect) (c : Pixel) {l : List Prim} : Balanced l → Balanced (.rect r c :: l)
  /-- A rounded box first. -/
  | sdf (box : IRect) (radius : Float) (edge : Edge) (c : Pixel) {l : List Prim} :
      Balanced l → Balanced (.sdf box radius edge c :: l)
  /-- A group first. -/
  | group (r : IRect) {body rest : List Prim} :
      Balanced body → Balanced rest → Balanced (.pushClip r :: body ++ .popClip :: rest)

/-- A balanced display list leaves the clips as it found them. -/
theorem clips_balanced {l : List Prim} (hl : Balanced l) (s : Surface) (c : Clips) :
    (l.foldl step (s, c)).2 = c := by
  sorry

/-- A group with a balanced body leaves every byte of a pixel outside its rectangle as it was, and
restores the clips. -/
theorem group_outside (r : IRect) {body : List Prim} (hb : Balanced body) (s : Surface)
    (c : Clips) (j : Nat) (hj : ¬ r.ContainsByte s.width j) :
    let st := (Prim.pushClip r :: body ++ [Prim.popClip]).foldl step (s, c)
    st.1.data[j]! = s.data[j]! ∧ st.2 = c := by
  sorry

end PILean.Compositor
