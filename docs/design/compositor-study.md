# Compositor study: a pure-Lean compositor for a code editor

This note records a research study. It asks two questions:

1. How fast can a compositor written only in Lean draw the frames of a code editor?
2. What can be proved about such a compositor?

The study is not product work. No picture of PILean's gallery uses the compositor, and no
editor uses it.

## What was built

The compositor is in `PILean/Compositor/`: about 570 lines of code and 530 lines of proofs.

* **Pixels** (`Pixel.lean`). A pixel has four 8-bit channels in the order blue, green, red,
  alpha (BGRA, the order of a macOS `IOSurface`). The colors are premultiplied by alpha. The
  compositor blends the stored 8-bit values directly, so it blends in gamma space, as most
  user-interface renderers do. Source over destination is `s + d · (255 − a) / 255` for each channel,
  rounded to the nearest integer without a division (`div255`).
* **Loops** (`Span.lean`). Every write goes through one of two loops over a run of bytes:
  * `overSpan` composites a source pixel over each pixel of the run. It checks once that the run
    is inside the buffer. In the loop, each read and write carries a proof that it is in bounds,
    so Lean does not check the bounds again. A transparent source pixel is skipped with no read
    and no write. An opaque one is written with no read.
  * `fillSpan` copies a prepared row of one color into the buffer with one `memcpy`
    (`ByteArray.copySlice`). Opaque rectangles use it.
* **Primitives** (`Draw.lean`). These are the primitives that the drawing interface of a code editor needs:
  * `rect`: a rectangle of one color.
  * `quad`: a texture (a glyph mask or a BGRA image) from a source rectangle to a destination
    rectangle, nearest texel, times a color.
  * `sdf`: a rounded box, filled, stroked or as a soft shadow, from its signed distance. In each
    row, the pixels with one coverage are drawn as a rectangle. Only the pixels near a corner or
    a side compute a distance.
  * `pushClip` and `popClip`: a stack of clip rectangles.

  Each primitive writes only in one rectangle: its extent, intersected with the current clip and
  the surface. `run` draws a display list. It can start from a clip smaller than the surface, so
  that one task draws one band of rows.

Coordinates are whole device pixels, because the caller snaps them before it draws.

### What pure Lean does not allow

* **No 32-bit stores.** Lean's `ByteArray` has only 8-bit reads and writes. A pixel is therefore
  four reads and four writes. `copySlice` (a `memcpy`) is the only bulk operation. The
  compositor uses it for opaque rows. This is the reason for the large difference between
  opaque fills (0.10 ns a pixel) and blending (about 2 to 5 ns a pixel).
* **No SIMD.** The compiled C code handles one channel at a time.
* **Copies hidden by reference counts.** If a second reference to the buffer exists, the first
  write copies all 20 MB. The scope study found this trap. The benchmark marks the buffer linear
  (`ByteArray.markLinear`). A run with `LEAN_ABORT_ON_NONLINEAR=1` completes, so no frame copied
  the buffer.
* **A compiler trap with float literals.** The literal `0.5` in a loop was converted with
  `Float.ofScientific` at every pixel. That made rounded boxes about four times slower. A named
  constant (`oneHalf`) fixed it. A reviewer cannot see this kind of cost in the Lean source. It
  is visible only in the generated C.

## Measurements

The benchmark is `lake exe pilean-compositor-bench`. Each case runs once to warm up and then five
times. The table gives the median. The machine is an Apple M2 Ultra (16 performance cores and 8
efficiency cores) with Lean 4.36.0. Other work was running (load average 5.5 to 7), so the
figures can be a little slow. The ns figure is the time divided by the pixels of the area that
the case covers.

The display lists have the shape of an editor frame (`PILeanTest/CompositorScenes.lean`). The
glyphs come from a synthetic atlas of 96 masks of 14 × 36 pixels, about a third of each mask
inked.

| Case (2880 × 1800 surface) | Median | Range | ns / pixel |
|---|---|---|---|
| Clear (one opaque rectangle over the surface) | 0.52 ms | 0.50–0.53 | 0.10 |
| **Full frame**, one task (11,448 primitives) | **37.3 ms** | 37.2–37.3 | 7.2 |
| – its 11,433 glyph quads alone | 28.1 ms | 28.1–28.1 | 5.4 |
| – its 7 rounded boxes alone (2 shadows, 2 fills, 2 strokes, 1 scroll bar) | 7.7 ms | 7.7–7.8 | 1.5 |
| – its 4 rectangles alone | 1.5 ms | 1.4–1.5 | 0.3 |
| **Text row** (120 glyph quads, 60,480 px) | **0.30 ms** | 0.30–0.30 | 5.0 |
| **Typing frame** (one line, 2880 × 36: background, highlight, 124 glyphs, cursor) | **0.72 ms** | 0.72–0.72 | 6.9 |
| Full frame in 4 bands on 4 tasks, with the copy into one surface | 16.2 ms | 15.2–16.8 | 3.1 |
| Full frame in 8 bands on 8 tasks, with the copy | 10.1 ms | 9.9–10.5 | 1.9 |
| Full frame in 16 bands on 16 tasks, with the copy | 8.5 ms | 8.3–8.5 | 1.6 |

### Comparison with the scope study

The scope study (`raylib-port-scope.md`, option C) measured a simpler spike. It wrote one byte at
a time with `ByteArray.set!`, used one fixed mask, and had no clipping.

| Work | Spike | This compositor |
|---|---|---|
| Clear the surface | 21.1–21.6 ms | 0.52 ms (a `memcpy` per row) |
| A screen of glyphs | 18.5–19.5 ms for 10,250 glyphs (about 1.9 µs a glyph) | 28.1 ms for 11,433 glyphs (about 2.5 µs a glyph) |
| One text row | 0.35–0.41 ms (205 glyphs) | 0.30 ms (120 glyphs) |
| Full repaint | about 40 ms (clear plus glyphs) | 37.3 ms (with rounded boxes, shadows and clips) |

The clear is about 40 times faster. A glyph costs about a third more than in the spike, because
each pixel goes through the general loop: the texel address in an atlas, the clip, and the
source-over formula with its proofs of bounds. Rounded boxes and shadows, which the spike did not
draw, cost 7.7 ms. In total, a full frame on one core takes about as long as the spike's estimate.
The scope study expected a tuned compositor to be "several times faster". Without 32-bit stores
or SIMD in pure Lean, it is not.

### Against the 120 Hz budget

At 120 Hz a frame has 8.3 ms. That time is for all the work of the frame, not only for drawing.

| Case | Time | Share of 8.3 ms |
|---|---|---|
| Typing frame (one line) | 0.72 ms | 9 % |
| Text row | 0.30 ms | 4 % |
| Full frame, one task | 37.3 ms | 450 % (about 27 frames a second) |
| Full frame, 16 tasks | 8.5 ms | 102 % |

The CPU path also has to give the frame to the display. Copying 20 MB into an `IOSurface` took
about 1.35 ms in the scope study (a `copySlice` of the same size). This table does not include
that copy.

## What was proved

The theorems are in `PILean/Compositor/Proofs.lean`. They are about the code that runs, not about
a model of it. They use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). The library builds with no `sorry`, and `lake test` checks the axioms.

* **Blending.**
  * `blendChannel_opaque` and `blendChannel_clear`: for one channel, an opaque source keeps the
    source, and a transparent source keeps the destination.
  * `over_opaque`: an opaque pixel over any pixel gives the opaque pixel.
  * `over_transparent`: the transparent pixel over any pixel gives that pixel.
  * `scale_zero` and `covered_eq`: a color under a coverage of 0 is transparent.
  * `overPixel_eq`: the loop's write, with its two shortcuts, is the write of `Pixel.over`. Thus
    the shortcuts do not change any pixel.
* **Clipping.**
  * `overSpan_outside` and `fillSpan_outside`: each loop writes only inside its run.
  * `draw_outside`: a primitive drawn under a clip does not change any byte of a pixel outside
    the clip. This holds for every primitive and every clip, also when they extend past the
    surface.
  * `run_outside`: a whole display list drawn from a base clip does not change any pixel outside
    that clip, whatever pushes and pops it contains. Thus a task that draws one band writes only
    that band.
* **Clip balance.**
  * `Clips.pop_push`: a pop restores the clips that the matching push replaced.
  * `Clips.top_push`: after a push, the clip is the pushed rectangle intersected with the clip
    before.
  * `clips_balanced`: a display list whose pushes and pops match (`Balanced`) leaves the clips
    as it found them.
  * `group_outside`: a group `pushClip r … popClip` with a balanced body does not change any pixel
    outside `r`, and it restores the clips.

### What is tested and not proved

These statements are conjectures. Tests support them, but no proof exists.

* **The fast paths give the same pixels as the formulas.** Three fast paths have no proof:
  * a rounded box draws the constant interval of a row as one rectangle;
  * an opaque rectangle copies a row instead of blending;
  * a rectangle whose color has alpha 0 is skipped.

  The claim is for premultiplied colors only (each color channel at most alpha). For a color
  that is not premultiplied it is false: a rectangle with alpha 0 and a color channel above 0
  is skipped, but `Pixel.over` adds that channel to the destination.

  `lake test` draws six display lists twice. One drawing uses the compositor. The other uses a
  reference that applies the formulas pixel by pixel, with no fast path. The lists contain every
  primitive, nested and empty clips, extra pops, scaled textures, shapes past the surface, and
  radii of 0, 3.3, 12.5 and 40. The two drawings are equal, byte for byte. A proof would need
  facts about floating-point rounding of the distance function. It would be more natural to state
  the claim for exact numbers.
* **`div255` rounds correctly.** The test checks every product of two bytes.
* **Blending stays inside 255.** The test checks one channel of `over` against the formula on a
  grid of premultiplied pixels. A proof that `s ≤ a` gives no overflow is not written.
* **The pictures.** `lake test` compares three PNG goldens (`PILeanTest/compositor/`), written with
  PILean's own PNG writer.

## What a comparison with the Metal path needs

There is no Metal path to measure yet (packages R1 to R3 of the port). A fair comparison needs
these steps:

1. Draw the same display lists (`editorFrame`, `textRow`, `typingFrame`) through the Metal
   layer. Use the same glyph atlas, uploaded once.
2. Measure the CPU time to encode a frame. Measure the GPU time from the command buffer's
   `GPUStartTime` and `GPUEndTime`.
3. Measure the time from the start of the frame to its presentation, for both paths, on the same
   `CAMetalLayer`. For the CPU path, include the copy of the buffer into an `IOSurface` and that
   surface's use as the layer's contents.
4. Measure power with `powermetrics` while the frame repeats at 120 Hz. The CPU path touches
   20 MB a frame, on up to 16 cores.
5. Compare the pixels. Both paths blend in gamma space at 8 bits, so they should agree, except
   for the GPU's rounding and sampling. A difference measure, such as the largest channel
   difference, would show this.

## Verdict

**A pure-Lean compositor cannot meet 120 Hz for full-frame repaints at Retina size. It can meet
120 Hz for frames that repaint only a small area.**

The reasons:

* **Full frames.** On one core, a full frame takes 37 ms, which is 27 frames a second. That is
  4.5 times the budget. Drawing in 16 bands on all 16 performance cores takes 8.5 ms. That is
  already the whole budget, before the 20 MB copy to the display, frame pacing and the work of
  the editor. It also keeps every performance core busy at 120 Hz, which costs a lot of power. A
  GPU does this work in a small fraction of the budget. The limits are in pure Lean itself: no
  32-bit stores and no SIMD. Better Lean code will not remove them.
* **Partial frames.** A typing frame takes 0.72 ms, and a text row takes 0.30 ms. These are 4 to
  9 % of the budget on one core. A cursor blink, a typed character or a hover change fits with
  room to spare.
* **Scrolling.** Scrolling at 120 Hz could work only with a shift of the existing pixels (one
  `memcpy`, about 1.35 ms) and a redraw of the strips that change. Any chrome drawn over the
  tiles (cards, shadows, scroll bars) would also need a redraw each frame. This is fragile, and
  it was not built.
* **Proofs.** This is where the pure-Lean compositor is strongest. The clip guarantees are about
  the code that runs. They hold for every display list, including the parallel bands. Blending
  of opaque and transparent sources is exact. A Metal path cannot carry such theorems about its
  shaders.

The scope study's recommendation stands: option D (Lean builds the display lists, Metal draws
them). This compositor is useful as a reference renderer. It can check the Metal path's pixels
in tests, with the clip and blending theorems behind it.

### What to explore next

* State the rounded-box fast path for exact rational geometry and prove it. Then test the
  floating-point version against the proved one.
* Prove that blending a premultiplied source (`s ≤ a`) never exceeds 255.
* Use the compositor as the pixel oracle of the Metal path's golden tests.
* Measure the scroll-shift design (shift plus strips) to settle the scrolling question.
