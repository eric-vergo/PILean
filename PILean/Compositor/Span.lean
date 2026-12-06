/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Compositor.Pixel

/-!
# The loops of the compositor

The pixel buffer is a `ByteArray` of four bytes a pixel (BGRA), row after row. Every write of the
compositor goes through one of two loops over a run of bytes `[o, stop)`:

* `overSpan src buf o stop x` composites `src x'` over each pixel of the run, where `x'` is the
  pixel's column (`x` for the first pixel). It checks once that the run is inside the buffer. In
  the loop, the reads (`ByteArray.get`) and writes (`ByteArray.set`) carry proofs that they are
  in bounds, so they are not checked again. A transparent source pixel is skipped without a read
  or a write, and an opaque one is written without a read.
* `fillSpan row buf o len` copies the first `len` bytes of `row` to offset `o` (one `memcpy`
  through `ByteArray.copySlice`). An opaque rectangle uses it with a row of its color.

`forRows` runs one of them for each row of a rectangle.

Lean's `ByteArray` has no 32-bit load or store, so a pixel is four 8-bit reads and four 8-bit
writes. The loop writes in place when the buffer has one reference. A second reference makes the
first write copy the whole buffer.

## Main definitions

* `get4`, `set4`: the pixel at a byte offset.
* `overPixel`, `overSpan`, `fillSpan`, `splitSpan`, `forRows`.

The theorems that these loops never write outside their run are in `PILean.Compositor.Proofs`.
-/

namespace PILean.Compositor

/-- `ByteArray.set` keeps the size. -/
theorem size_set (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v h).size = b.size := by
  obtain ⟨bs⟩ := b
  exact Array.size_set ..

/-- The pixel whose first byte is at `o`. -/
@[inline] def get4 (buf : ByteArray) (o : Nat) (h : o + 4 ≤ buf.size) : Pixel :=
  Pixel.pack buf[o] buf[o + 1] buf[o + 2] buf[o + 3]

/-- The buffer with the pixel whose first byte is at `o` replaced by `v`. -/
@[inline] def set4 (buf : ByteArray) (o : Nat) (v : Pixel) (h : o + 4 ≤ buf.size) : ByteArray :=
  let b1 := buf.set o v.blue
  let b2 := b1.set (o + 1) v.green (by simp only [b1, size_set]; omega)
  let b3 := b2.set (o + 2) v.red (by simp only [b2, b1, size_set]; omega)
  b3.set (o + 3) v.alpha (by simp only [b3, b2, b1, size_set]; omega)

/-- `set4` keeps the size. -/
theorem size_set4 (buf : ByteArray) (o : Nat) (v : Pixel) (h : o + 4 ≤ buf.size) :
    (set4 buf o v h).size = buf.size := by
  simp [set4, size_set]

/-- The pixel `src` over the pixel `d`, with the two shortcuts of `overSpan`: a transparent
source keeps `d`, and an opaque source replaces it. `over_transparent` and `over_opaque` prove
that both give `Pixel.over src d`. -/
@[inline] def overPixel (buf : ByteArray) (o : Nat) (s : Pixel) (h : o + 4 ≤ buf.size) :
    ByteArray :=
  if s == 0 then buf
  else if s.alpha == 255 then set4 buf o s h
  else set4 buf o (Pixel.over s (get4 buf o h)) h

/-- `overPixel` keeps the size. -/
theorem size_overPixel (buf : ByteArray) (o : Nat) (s : Pixel) (h : o + 4 ≤ buf.size) :
    (overPixel buf o s h).size = buf.size := by
  unfold overPixel; split
  · rfl
  · split <;> exact size_set4 ..

/-- The loop of `overSpan`, given that the run ends inside the buffer. -/
@[specialize] def overSpanGo (src : Nat → Pixel) (stop : Nat) (buf : ByteArray)
    (hs : stop ≤ buf.size) (o x : Nat) : ByteArray :=
  if h : o + 4 ≤ stop then
    let buf' := overPixel buf o (src x) (by omega)
    overSpanGo src stop buf' (by simp only [buf', size_overPixel]; exact hs) (o + 4) (x + 1)
  else buf
termination_by stop - o

/-- The pixels of the bytes `[o, stop)` with `src x'` composited over each, source over
destination: `x'` counts from `x` up. A partial pixel at the end is left alone. Nothing is
written when the run does not end inside the buffer. -/
@[inline] def overSpan (src : Nat → Pixel) (buf : ByteArray) (o stop x : Nat) : ByteArray :=
  if hs : stop ≤ buf.size then overSpanGo src stop buf hs o x else buf

/-- The buffer with the bytes `[o, o + len)` copied from the start of `row`. Nothing is written
unless `row` has `len` bytes and the run ends inside the buffer. -/
@[inline] def fillSpan (row : ByteArray) (buf : ByteArray) (o len : Nat) : ByteArray :=
  if len ≤ row.size ∧ o + len ≤ buf.size then row.copySlice 0 buf o len else buf

/-- Cuts the run `[o, stop)` in three at the byte offsets `a` and `b`, each clamped into the run.
`left` draws `[o, a)`, `mid` draws `[a, b)` and `right` draws `[b, stop)`. -/
@[inline] def splitSpan (left mid right : Nat → Nat → ByteArray → ByteArray) (o stop a b : Nat)
    (buf : ByteArray) : ByteArray :=
  let oa := min stop (max o a)
  let ob := min stop (max oa b)
  right ob stop (mid oa ob (left o oa buf))

/-- `row y` applied for `y` from `y` up to `y1`, in order. -/
@[specialize] def forRows (row : Nat → ByteArray → ByteArray) (y y1 : Nat) (buf : ByteArray) :
    ByteArray :=
  if y < y1 then forRows row (y + 1) y1 (row y buf) else buf
termination_by y1 - y

/-- `n` copies of the pixel `p`, as bytes. -/
def rowOf (p : Pixel) (n : Nat) : ByteArray := Id.run do
  let mut row := ByteArray.emptyWithCapacity (n * 4)
  for _ in [0:n] do
    row := row.push p.blue |>.push p.green |>.push p.red |>.push p.alpha
  return row

end PILean.Compositor
