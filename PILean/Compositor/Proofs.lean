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

/-- The blue channel of `Pixel.pack b g r a` is `b`. -/
theorem pack_blue (b g r a : UInt8) : (Pixel.pack b g r a).blue = b := by
  apply UInt8.eq_of_toBitVec_eq
  simp [Pixel.pack, Pixel.blue]

/-- The green channel of `Pixel.pack b g r a` is `g`. -/
theorem pack_green (b g r a : UInt8) : (Pixel.pack b g r a).green = g := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [Pixel.pack, Pixel.green]
  simp
  ext i hi
  simp [show 8 + i < 32 by omega, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega,
    show i < 32 by omega, show 8 + i < 24 by omega, BitVec.getLsbD_eq_getElem hi]

/-- The red channel of `Pixel.pack b g r a` is `r`. -/
theorem pack_red (b g r a : UInt8) : (Pixel.pack b g r a).red = r := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [Pixel.pack, Pixel.red]
  simp
  ext i hi
  simp [show 16 + i < 32 by omega, show ¬ 16 + i < 8 by omega, show ¬ 16 + i < 16 by omega,
    show 16 + i < 24 by omega, show 16 + i - 16 = i by omega,
    BitVec.getLsbD_of_ge b.toBitVec (16 + i) (by omega),
    BitVec.getLsbD_of_ge g.toBitVec (16 + i - 8) (by omega), BitVec.getLsbD_eq_getElem hi]

/-- The alpha channel of `Pixel.pack b g r a` is `a`. -/
theorem pack_alpha (b g r a : UInt8) : (Pixel.pack b g r a).alpha = a := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [Pixel.pack, Pixel.alpha]
  simp
  ext i hi
  simp [show 24 + i < 32 by omega, show ¬ 24 + i < 8 by omega, show ¬ 24 + i < 16 by omega,
    show ¬ 24 + i < 24 by omega, show 24 + i - 24 = i by omega,
    BitVec.getLsbD_of_ge b.toBitVec (24 + i) (by omega),
    BitVec.getLsbD_of_ge g.toBitVec (24 + i - 8) (by omega),
    BitVec.getLsbD_of_ge r.toBitVec (24 + i - 16) (by omega), BitVec.getLsbD_eq_getElem hi]

/-- Packing the four channels of a pixel gives the pixel back. -/
theorem pack_channels (p : Pixel) : Pixel.pack p.blue p.green p.red p.alpha = p := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [Pixel.pack, Pixel.blue, Pixel.green, Pixel.red, Pixel.alpha, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8,
    UInt32.toBitVec_shiftRight, BitVec.getElem_or, UInt32.toBitVec_ofNat, BitVec.ofNat_eq_ofNat,
    BitVec.reduceMod, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.reduceMod, Nat.reducePow, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  rw [← BitVec.getLsbD_eq_getElem hi]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  by_cases h16 : i < 16
  · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h24 : i < 24
  · simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega,
      show 16 + (i - 16) = i by omega]
  · simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
      show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

/-- With the inverse alpha `0` (an opaque source), the blended channel is the source's `s`. -/
theorem blendChannel_opaque (s d : UInt8) : blendChannel s d 0 = s := by
  simp [blendChannel, div255]

/-- With the source channel `0` and the inverse alpha `255`, the blended channel is the
destination's `d`. -/
theorem blendChannel_clear (d : UInt8) : blendChannel 0 d 255 = d := by
  revert d; decide

/-- A source of alpha 255 over any destination gives the source. -/
theorem over_opaque (s d : Pixel) (h : s.alpha = 255) : Pixel.over s d = s := by
  have h0 : (255 : UInt32) - s.alpha.toUInt32 = 0 := by rw [h]; decide
  simp only [Pixel.over, h0, blendChannel_opaque, pack_channels]

/-- The pixel `0` over any destination gives the destination. -/
theorem over_transparent (d : Pixel) : Pixel.over 0 d = d := by
  have h0 : (255 : UInt32) - (Pixel.alpha 0).toUInt32 = 255 := by decide
  have hb : Pixel.blue 0 = 0 := by decide
  have hg : Pixel.green 0 = 0 := by decide
  have hr : Pixel.red 0 = 0 := by decide
  have ha : Pixel.alpha 0 = 0 := by decide
  simp only [Pixel.over, h0]
  rw [hb, hg, hr, ha]
  simp only [blendChannel_clear, pack_channels]

/-- A channel times the coverage 0 is 0. -/
theorem mulChannel_zero (a : UInt8) : mulChannel a 0 = 0 := by
  simp [mulChannel, div255]

/-- A color scaled by the coverage 0 is the pixel `0`. -/
theorem scale_zero (p : Pixel) : p.scale 0 = 0 := by
  simp only [Pixel.scale, mulChannel_zero]; decide

/-- `covered` gives the same pixel as `Pixel.scale`. -/
theorem covered_eq (c : Pixel) (k : UInt8) : covered c k = c.scale k := by
  unfold covered; split
  · rename_i h; rw [eq_of_beq h, scale_zero]
  · rfl

/-! ### Writes into the buffer -/

/-- A write with a proof of bounds gives the same array as the checked write `set!`. -/
theorem set_eq_set! (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    b.set i v h = b.set! i v := by
  obtain ⟨bs⟩ := b
  simp [ByteArray.set, ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds,
    show i < bs.size from h]

/-- Writing back the byte that is there changes nothing. -/
theorem set_self (b : ByteArray) (i : Nat) (h : i < b.size) : b.set i b[i] h = b := by
  obtain ⟨bs⟩ := b
  simp only [ByteArray.set, ByteArray.mk.injEq]
  exact Array.set_getElem_self h

/-- `set4` keeps every byte outside the four bytes of its pixel. -/
theorem set4_outside (buf : ByteArray) (o : Nat) (v : Pixel) (h : o + 4 ≤ buf.size) (j : Nat)
    (hj : j < o ∨ o + 4 ≤ j) : (set4 buf o v h)[j]! = buf[j]! := by
  simp only [set4, set_eq_set!]
  rw [ByteArray.getElem!_set!_ne _ _ _ _ (by omega), ByteArray.getElem!_set!_ne _ _ _ _ (by omega),
    ByteArray.getElem!_set!_ne _ _ _ _ (by omega), ByteArray.getElem!_set!_ne _ _ _ _ (by omega)]

/-- Writing back the pixel that is there changes nothing. -/
theorem set4_get4 (buf : ByteArray) (o : Nat) (h : o + 4 ≤ buf.size) :
    set4 buf o (get4 buf o h) h = buf := by
  simp only [set4, get4, pack_blue, pack_green, pack_red, pack_alpha, set_self]

/-- `overPixel` keeps every byte outside the four bytes of its pixel. -/
theorem overPixel_outside (buf : ByteArray) (o : Nat) (s : Pixel) (h : o + 4 ≤ buf.size)
    (j : Nat) (hj : j < o ∨ o + 4 ≤ j) : (overPixel buf o s h)[j]! = buf[j]! := by
  unfold overPixel
  split
  · rfl
  · split <;> exact set4_outside _ _ _ _ _ hj

/-- The loop of `overSpan` keeps every byte outside `[o, stop)`. -/
theorem overSpanGo_outside (src : Nat → Pixel) (stop : Nat) (buf : ByteArray)
    (hs : stop ≤ buf.size) (o x j : Nat) (hj : j < o ∨ stop ≤ j) :
    (overSpanGo src stop buf hs o x)[j]! = buf[j]! := by
  rw [overSpanGo]
  split
  · rename_i h
    rw [overSpanGo_outside _ _ _ _ _ _ _ (by omega)]
    exact overPixel_outside _ _ _ _ _ (by omega)
  · rfl
termination_by stop - o

/-- `overSpan` keeps every byte outside `[o, stop)`. -/
theorem overSpan_outside (src : Nat → Pixel) (buf : ByteArray) (o stop x j : Nat)
    (hj : j < o ∨ stop ≤ j) : (overSpan src buf o stop x)[j]! = buf[j]! := by
  unfold overSpan; split
  · exact overSpanGo_outside _ _ _ _ _ _ _ hj
  · rfl

/-- A byte of a `ByteArray` is the element of its array. -/
theorem getElem!_eq_data (b : ByteArray) (j : Nat) : b[j]! = b.data[j]! := by
  by_cases h : j < b.size
  · rw [getElem!_pos b j h, getElem!_pos b.data j h]; rfl
  · rw [getElem!_neg b j h, getElem!_neg b.data j h]

/-- `ByteArray.copySlice` from the start of `src` keeps every byte outside `[o, o + len)`, when
the slice fits. -/
theorem copySlice_outside (src dest : ByteArray) (o len j : Nat) (h1 : len ≤ src.size)
    (h2 : o + len ≤ dest.size) (hj : j < o ∨ o + len ≤ j) :
    (src.copySlice 0 dest o len)[j]! = dest[j]! := by
  rw [getElem!_eq_data, getElem!_eq_data]
  obtain ⟨s⟩ := src; obtain ⟨d⟩ := dest
  show (d.extract 0 o ++ s.extract 0 (0 + len) ++ d.extract (o + min len (s.size - 0)) d.size)[j]!
    = d[j]!
  change len ≤ s.size at h1; change o + len ≤ d.size at h2
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rcases hj with hj | hj
  · rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega),
      Array.getElem?_extract]
    split
    · simp
    · omega
  · rw [Array.getElem?_append_right (by simp; omega)]
    simp only [Array.getElem?_extract, Array.size_append, Array.size_extract]
    split
    · congr 2; omega
    · rw [Array.getElem?_eq_none (show d.size ≤ j by omega)]

/-- `fillSpan` keeps every byte outside `[o, o + len)`. -/
theorem fillSpan_outside (row buf : ByteArray) (o len j : Nat) (hj : j < o ∨ o + len ≤ j) :
    (fillSpan row buf o len)[j]! = buf[j]! := by
  unfold fillSpan; split
  · rename_i h; exact copySlice_outside _ _ _ _ _ h.1 h.2 hj
  · rfl

/-- `overPixel` writes `Pixel.over s d`, with `d` the pixel that was there. So its shortcuts change
nothing. -/
theorem overPixel_eq (buf : ByteArray) (o : Nat) (s : Pixel) (h : o + 4 ≤ buf.size) :
    overPixel buf o s h = set4 buf o (Pixel.over s (get4 buf o h)) h := by
  unfold overPixel
  split
  · rename_i hs; rw [eq_of_beq hs, over_transparent, set4_get4]
  · split
    · rename_i ha; rw [over_opaque _ _ (eq_of_beq ha)]
    · rfl

/-! ### Clipping -/

/-- The property that byte `j` of a surface `w` pixels wide belongs to a pixel of `r`. -/
def _root_.PILean.Raster.IRect.ContainsByte (r : IRect) (w j : Nat) : Prop :=
  r.Contains (j / 4 % w) (j / 4 / w)

/-- The property that a span function writes only inside its run. -/
def Local (f : Nat → Nat → ByteArray → ByteArray) : Prop :=
  ∀ o stop b j, (j < o ∨ stop ≤ j) → (f o stop b)[j]! = b[j]!

/-- The span of a rectangle keeps every byte outside its run (`Local`). -/
theorem rectSpan_local (c : Pixel) (row : ByteArray) : Local (rectSpan c row) := by
  intro o stop b j hj
  unfold rectSpan; split
  · exact fillSpan_outside _ _ _ _ _ (by omega)
  · exact overSpan_outside _ _ _ _ _ _ hj

/-- A run cut in three by `splitSpan` keeps every byte outside the run, when each part does. -/
theorem splitSpan_local (left mid right : Nat → Nat → ByteArray → ByteArray) (hl : Local left)
    (hm : Local mid) (hr : Local right) (a b : Nat) :
    Local fun o stop buf => splitSpan left mid right o stop a b buf := by
  intro o stop buf j hj
  simp only [splitSpan]
  rw [hr _ _ _ _ (by omega), hm _ _ _ _ (by omega), hl _ _ _ _ (by omega)]

/-- `forRows` keeps a byte that every row it runs keeps. -/
theorem forRows_outside (row : Nat → ByteArray → ByteArray) (y y1 : Nat) (buf : ByteArray)
    (j : Nat) (hrow : ∀ y', y ≤ y' → y' < y1 → ∀ b, (row y' b)[j]! = b[j]!) :
    (forRows row y y1 buf)[j]! = buf[j]! := by
  rw [forRows]
  split
  · rename_i h
    rw [forRows_outside _ _ _ _ _ (fun y' h1 h2 b => hrow y' (by omega) h2 b)]
    exact hrow y (Nat.le_refl _) h _
  · rfl
termination_by y1 - y

/-- Take a byte `j` of row `y` between the columns `x0` and `x1 ≤ w`. Its pixel `j / 4` is in row
`y`, at a column in `[x0, x1)`. -/
theorem pixel_of_byte {w y x0 x1 j : Nat} (hx : x1 ≤ w) (h0 : 4 * (y * w + x0) ≤ j)
    (h1 : j < 4 * (y * w + x1)) : j / 4 / w = y ∧ x0 ≤ j / 4 % w ∧ j / 4 % w < x1 := by
  have hp0 : y * w + x0 ≤ j / 4 := by omega
  have hp1 : j / 4 < y * w + x1 := by omega
  have hw : 0 < w := by omega
  have hdiv : j / 4 / w = y := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have hmod : y * w + j / 4 % w = j / 4 := by
    have := Nat.div_add_mod (j / 4) w
    rw [hdiv, Nat.mul_comm] at this
    exact this
  exact ⟨hdiv, by omega, by omega⟩

/-- `drawRect` keeps every byte that is not of a pixel of its rectangle. The span functions must
keep the bytes outside their runs. The rectangle must end inside the row, or be empty. -/
theorem drawRect_outside (w : Nat) (k : IRect)
    (span : Nat → Nat → Nat → ByteArray → ByteArray) (hs : ∀ y, Local (span y))
    (hk : k.x1 ≤ w ∨ k.x1 ≤ k.x0) (buf : ByteArray) (j : Nat)
    (hj : ¬ k.ContainsByte w j) : (drawRect w k span buf)[j]! = buf[j]! := by
  unfold drawRect
  apply forRows_outside
  intro y hy0 hy1 b
  apply hs
  apply Classical.byContradiction
  intro hin
  have hx : k.x1 ≤ w := by
    rcases hk with hk | hk
    · exact hk
    · exfalso; have : y * w + k.x1 ≤ y * w + k.x0 := by omega
      omega
  have := pixel_of_byte hx (by omega : 4 * (y * w + k.x0) ≤ j) (by omega)
  exact hj ⟨this.2.1, this.2.2, this.1 ▸ hy0, this.1 ▸ hy1⟩

/-- A pixel of an intersection is a pixel of both rectangles. -/
theorem contains_inter {a b : IRect} {x y : Nat} (h : (a.inter b).Contains x y) :
    a.Contains x y ∧ b.Contains x y := by
  simp only [PILean.Raster.IRect.Contains, PILean.Raster.IRect.inter] at *
  omega

/-- The span of a quad keeps every byte outside its run (`Local`). -/
theorem quadSpan_local (tex : Texture) (src dst : IRect) (c : Pixel) (x0 y : Nat) :
    Local (quadSpan tex src dst c x0 y) := by
  intro o stop b j hj
  unfold quadSpan
  dsimp only
  split <;> exact overSpan_outside _ _ _ _ _ _ hj

/-- `midSpan` keeps every byte outside its run (`Local`). -/
theorem midSpan_local (c : Pixel) (row : ByteArray) (k : UInt8) : Local (midSpan c row k) := by
  intro p q b j hj
  unfold midSpan
  split
  · exact rectSpan_local _ _ _ _ _ _ hj
  · split
    · rfl
    · exact overSpan_outside _ _ _ _ _ _ hj

/-- The span of a rounded box keeps every byte outside its run (`Local`). -/
theorem sdfSpan_local (g : BoxGeom) (edge : Edge) (c : Pixel) (row : ByteArray) (x0 y : Nat) :
    Local (sdfSpan g edge c row x0 y) := by
  intro o stop b j hj
  unfold sdfSpan
  exact splitSpan_local _ _ _ (fun _ _ _ _ hj => overSpan_outside _ _ _ _ _ _ hj)
    (midSpan_local _ _ _) (fun _ _ _ _ hj => overSpan_outside _ _ _ _ _ _ hj) _ _ _ _ _ _ hj

/-- Drawing a primitive keeps the size of the surface's bytes. -/
theorem draw_width (clip : IRect) (s : Surface) (p : Prim) : (draw clip s p).width = s.width := by
  obtain ⟨w, h, data⟩ := s
  cases p <;> simp only [draw] <;> split <;> rfl

/-- A primitive drawn under `clip` leaves every byte of a pixel outside `clip` as it was. -/
theorem draw_outside (clip : IRect) (s : Surface) (p : Prim) (j : Nat)
    (hj : ¬ clip.ContainsByte s.width j) : (draw clip s p).data[j]! = s.data[j]! := by
  obtain ⟨w, h, data⟩ := s
  have hk (e : IRect) : ¬ ((e.inter clip).inter ⟨0, 0, w, h⟩).ContainsByte w j := fun hc =>
    hj (contains_inter (contains_inter hc).1).2
  have hb (e : IRect) : let k := (e.inter clip).inter ⟨0, 0, w, h⟩; k.x1 ≤ w ∨ k.x1 ≤ k.x0 := by
    simp only [PILean.Raster.IRect.inter]; omega
  cases p with
  | quad tex src dst c =>
    exact drawRect_outside _ _ _ (fun y => quadSpan_local _ _ _ _ _ y) (hb _) _ _ (hk _)
  | rect r c =>
    simp only [draw]
    split
    · rfl
    · exact drawRect_outside _ _ _ (fun _ => rectSpan_local _ _) (hb _) _ _ (hk _)
  | sdf box radius edge c =>
    exact drawRect_outside _ _ _ (fun y => sdfSpan_local _ _ _ _ _ y) (hb _) _ _ (hk _)
  | pushClip r => rfl
  | popClip => rfl

/-! ### Pushing and popping clips -/

/-- A pop restores the clips that the matching push replaced. -/
theorem Clips.pop_push (c : Clips) (r : IRect) : (c.push r).pop = c := rfl

/-- The clip after a push is the pushed rectangle intersected with the clip before. -/
theorem Clips.top_push (c : Clips) (r : IRect) : (c.push r).top = r.inter c.top := rfl

/-- The property that every pixel of `a` is a pixel of `b`. -/
def Inside (a b : IRect) : Prop := ∀ x y, a.Contains x y → b.Contains x y

/-- The property that the base and every pushed clip of `c` lie inside `R`. -/
def Clips.Within (c : Clips) (R : IRect) : Prop := Inside c.base R ∧ ∀ e ∈ c.stack, Inside e R

/-- The current clip of clips inside `R` is inside `R`. -/
theorem Clips.Within.top {c : Clips} {R : IRect} (h : c.Within R) : Inside c.top R := by
  obtain ⟨base, stack⟩ := c
  cases stack with
  | nil => exact h.1
  | cons e st => exact h.2 e (List.mem_cons_self ..)

/-- An intersection lies inside its second rectangle. -/
theorem sub_inter_right (r t : IRect) : Inside (r.inter t) t := fun _ _ hc => (contains_inter hc).2

/-- A push or a pop keeps the clips inside `R`. -/
theorem Clips.Within.clipStep {c : Clips} {R : IRect} (h : c.Within R) (p : Prim) :
    (p.clipStep c).Within R := by
  cases p with
  | pushClip r =>
    refine ⟨h.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with he | he
    · subst he; exact fun x y hc => h.top x y (sub_inter_right r c.top x y hc)
    · exact h.2 e he
  | popClip => exact ⟨h.1, fun e he => h.2 e (List.mem_of_mem_tail he)⟩
  | _ => exact h

/-- A display list drawn from clips inside `R` leaves every byte of a pixel outside `R` as it was,
and keeps the surface's size. -/
theorem foldl_within (l : List Prim) (s : Surface) (c : Clips) (R : IRect) (hc : c.Within R)
    (j : Nat) (hj : ¬ R.ContainsByte s.width j) :
    (l.foldl step (s, c)).1.data[j]! = s.data[j]! ∧ (l.foldl step (s, c)).1.width = s.width := by
  induction l generalizing s c with
  | nil => exact ⟨rfl, rfl⟩
  | cons p l ih =>
    simp only [List.foldl_cons]
    have hw : (draw c.top s p).width = s.width := draw_width _ _ _
    have hd : (draw c.top s p).data[j]! = s.data[j]! :=
      draw_outside _ _ _ _ fun hin => hj (hc.top _ _ hin)
    obtain ⟨h1, h2⟩ := ih (draw c.top s p) (p.clipStep c) (hc.clipStep p) (hw ▸ hj)
    exact ⟨h1.trans hd, h2.trans hw⟩

/-- A display list drawn with the base clip `clip` leaves every byte of a pixel outside `clip` as
it was. -/
theorem run_outside (ops : Array Prim) (s : Surface) (clip : IRect) (j : Nat)
    (hj : ¬ clip.ContainsByte s.width j) : (run ops s clip).data[j]! = s.data[j]! := by
  unfold run
  rw [← Array.foldl_toList]
  exact (foldl_within _ _ _ clip ⟨fun _ _ h => h, fun _ h => absurd h List.not_mem_nil⟩ j hj).1

/-- A display list whose clip pushes and pops match. It is made of drawing primitives and of
groups `pushClip r :: body ++ popClip :: rest`, with `body` and `rest` balanced. -/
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

/-- A balanced list draws only inside the clip it starts with, and restores the clips. -/
theorem balanced_outside {l : List Prim} (hl : Balanced l) (R : IRect) (j : Nat) :
    ∀ (s : Surface) (c : Clips), Inside c.top R → ¬ R.ContainsByte s.width j →
      (l.foldl step (s, c)).1.data[j]! = s.data[j]! ∧
      (l.foldl step (s, c)).1.width = s.width ∧ (l.foldl step (s, c)).2 = c := by
  induction hl with
  | nil => intro s c _ _; exact ⟨rfl, rfl, rfl⟩
  | quad tex src dst col _ ih | rect r col _ ih | sdf box radius edge col _ ih =>
    intro s c hc hj
    simp only [List.foldl_cons]
    have hw := draw_width c.top s
    have hd := fun p => draw_outside c.top s p j fun hin => hj (hc _ _ hin)
    first
    | (obtain ⟨h1, h2, h3⟩ := ih _ c hc ((hw (.quad tex src dst col)).symm ▸ hj)
       exact ⟨h1.trans (hd _), h2.trans (hw _), h3⟩)
    | (obtain ⟨h1, h2, h3⟩ := ih _ c hc ((hw (.rect r col)).symm ▸ hj)
       exact ⟨h1.trans (hd _), h2.trans (hw _), h3⟩)
    | (obtain ⟨h1, h2, h3⟩ := ih _ c hc ((hw (.sdf box radius edge col)).symm ▸ hj)
       exact ⟨h1.trans (hd _), h2.trans (hw _), h3⟩)
  | group r _ _ ihb ihr =>
    intro s c hc hj
    simp only [List.foldl_cons, List.foldl_append]
    have hpush : step (s, c) (.pushClip r) = (s, c.push r) := rfl
    rw [hpush]
    have hc' : Inside (c.push r).top R := fun x y h => hc x y (sub_inter_right r c.top x y h)
    obtain ⟨b1, b2, b3⟩ := ihb s (c.push r) hc' hj
    generalize hB : List.foldl step (s, c.push r) _ = B at b1 b2 b3
    obtain ⟨sB, cB⟩ := B
    simp only at b1 b2 b3
    subst b3
    have hpop : step (sB, c.push r) .popClip = (sB, c) := rfl
    rw [hpop]
    obtain ⟨r1, r2, r3⟩ := ihr sB c hc (b2 ▸ hj)
    exact ⟨r1.trans b1, r2.trans b2, r3⟩

/-- A balanced display list leaves the clips as it found them. -/
theorem clips_balanced {l : List Prim} (hl : Balanced l) (s : Surface) (c : Clips) :
    (l.foldl step (s, c)).2 = c := by
  induction hl generalizing s c with
  | nil => rfl
  | quad _ _ _ _ _ ih | rect _ _ _ ih | sdf _ _ _ _ _ ih => exact ih _ c
  | group r _ _ ihb ihr =>
    simp only [List.foldl_cons, List.foldl_append]
    have hpush : step (s, c) (.pushClip r) = (s, c.push r) := rfl
    rw [hpush]
    have b3 := ihb s (c.push r)
    generalize List.foldl step (s, c.push r) _ = B at b3
    obtain ⟨sB, cB⟩ := B
    simp only at b3
    subst b3
    exact ihr sB c

/-- A group with a balanced body leaves every byte of a pixel outside its rectangle as it was, and
restores the clips. -/
theorem group_outside (r : IRect) {body : List Prim} (hb : Balanced body) (s : Surface)
    (c : Clips) (j : Nat) (hj : ¬ r.ContainsByte s.width j) :
    let st := (Prim.pushClip r :: body ++ [Prim.popClip]).foldl step (s, c)
    st.1.data[j]! = s.data[j]! ∧ st.2 = c := by
  simp only [List.foldl_cons, List.foldl_append]
  have hpush : step (s, c) (.pushClip r) = (s, c.push r) := rfl
  rw [hpush]
  obtain ⟨b1, -, b3⟩ := balanced_outside hb r j s (c.push r)
    (fun x y h => (contains_inter h).1) hj
  generalize List.foldl step (s, c.push r) _ = B at b1 b3
  obtain ⟨sB, cB⟩ := B
  simp only at b1 b3
  subst b3
  exact ⟨b1, rfl⟩

end PILean.Compositor
