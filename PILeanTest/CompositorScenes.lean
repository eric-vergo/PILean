/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean

/-!
# Display lists for the compositor

Display lists shaped like the frames of a code editor, for the compositor's benchmark
(`PILeanTest.CompositorBench`) and tests (`PILeanTest.Compositor`). The glyphs come from a
synthetic atlas of 96 masks of 14 × 36 pixels, about a third of each mask inked, with
anti-aliased values at the edges of the strokes.

* `editorFrame w h`: a full repaint: background, gutter, current-line highlight, a selection,
  text on every row, two cards (shadow, fill, border and text under a clip) and a scroll bar.
* `textRow w y n`: one row of `n` glyph quads under a clip.
* `typingFrame w y`: the repaint of one line after a key press: the line's background and
  highlight, its line number, 120 glyphs and the cursor, under a clip of the line.
-/

namespace PILeanTest.CompositorScenes

open PILean.Compositor
open PILean.Raster (IRect)

/-- Glyph width in pixels. -/
def glyphW : Nat := 14

/-- Glyph height (one line) in pixels. -/
def glyphH : Nat := 36

/-- The glyphs of the atlas. -/
def glyphCount : Nat := 96

/-- The coverage of texel `(i, j)` of glyph `g`: vertical and diagonal strokes with soft edges,
different for each glyph. -/
def glyphCoverage (g i j : Nat) : UInt8 :=
  if j < 8 || j ≥ 30 then 0 else
  let v := (i * 7 + j * 3 + g * 5) % 9
  let stroke := i == 2 + g % 4 || i == 3 + g % 4 || (i + j + g) % 11 == 0
  if stroke then 255 else if v == 0 then 200 else if v == 1 then 64 else 0

/-- The atlas: the glyphs side by side, `glyphCount * glyphW` texels wide. -/
def atlas : Texture :=
  let w := glyphCount * glyphW
  let data := ByteArray.mk <| Array.ofFn (n := w * glyphH) fun k =>
    let x := k.val % w
    let y := k.val / w
    glyphCoverage (x / glyphW) (x % glyphW) y
  { width := w, height := glyphH, format := .mask, data }

/-- The source rectangle of glyph `g` in the atlas. -/
def glyphSrc (g : Nat) : IRect :=
  let g := g % glyphCount
  ⟨g * glyphW, 0, (g + 1) * glyphW, glyphH⟩

/-- An opaque color. -/
def solid (r g b : UInt8) : Pixel := Pixel.ofStraight r g b 255

/-- A glyph quad at `(x, y)`. -/
def glyph (g x y : Nat) (c : Pixel) : Prim :=
  .quad atlas (glyphSrc g) ⟨x, y, x + glyphW, y + glyphH⟩ c

/-- `n` glyphs from `(x, y)`, the glyph of each chosen from `seed`. -/
def glyphs (n x y seed : Nat) (c : Pixel) : Array Prim :=
  (Array.range n).map fun i => glyph (seed * 31 + i * 7) (x + i * glyphW) y c

/-- A card: a shadow, a rounded fill, a border, and text clipped to the card. -/
def card (r : IRect) (lines : Nat) : Array Prim :=
  #[.sdf r 8 (.shadow 16) (Pixel.ofStraight 0 0 0 96),
    .sdf r 8 .fill (solid 37 37 38),
    .sdf r 8 (.stroke 1) (Pixel.ofStraight 255 255 255 40),
    .pushClip ⟨r.x0 + 8, r.y0 + 8, r.x1 - 8, r.y1 - 8⟩] ++
  ((Array.range lines).flatMap fun l =>
    glyphs ((r.x1 - r.x0) / glyphW) (r.x0 + 8) (r.y0 + 8 + l * glyphH) (l + 7)
      (solid 204 204 204)) ++
  #[.popClip]

/-- A full repaint of a `w × h` editor. The cards and the scroll bar are sized from the
surface (at 2880 × 1800, cards of 900 × 300 and 1200 × 420 pixels). -/
def editorFrame (w h : Nat) : Array Prim :=
  let rows := h / glyphH
  let cols := (w - 120) / glyphW
  let card1 : IRect := ⟨w / 2, h / 4, w / 2 + w * 5 / 16, h / 4 + h / 6⟩
  let card2 : IRect := ⟨w / 4, h / 2, w / 4 + w * 5 / 12, h / 2 + h * 7 / 30⟩
  #[.rect ⟨0, 0, w, h⟩ (solid 30 30 30),
    .rect ⟨0, 0, 120, h⟩ (solid 37 37 38),
    .rect ⟨120, 10 * glyphH, w, 11 * glyphH⟩ (Pixel.ofStraight 255 255 255 15),
    .rect ⟨120, 12 * glyphH, w / 2, 15 * glyphH⟩ (Pixel.ofStraight 38 79 120 160)] ++
  ((Array.range rows).flatMap fun r =>
    glyphs 4 20 (r * glyphH) r (solid 133 133 133) ++
    glyphs cols 120 (r * glyphH) r (solid 212 212 212)) ++
  card card1 ((card1.y1 - card1.y0 - 16) / glyphH) ++
  card card2 ((card2.y1 - card2.y0 - 16) / glyphH) ++
  #[.sdf ⟨w - 28, h / 9, w - 8, h / 3⟩ 10 .fill (Pixel.ofStraight 121 121 121 102)]

/-- One row of `n` glyphs at `y`, under a clip of its line. -/
def textRow (w y n : Nat) : Array Prim :=
  #[.pushClip ⟨0, y, w, y + glyphH⟩] ++ glyphs n 120 y 3 (solid 212 212 212) ++ #[.popClip]

/-- The repaint of one line at `y` after a key press. -/
def typingFrame (w y : Nat) : Array Prim :=
  #[.pushClip ⟨0, y, w, y + glyphH⟩,
    .rect ⟨0, y, w, y + glyphH⟩ (solid 30 30 30),
    .rect ⟨0, y, 120, y + glyphH⟩ (solid 37 37 38),
    .rect ⟨120, y, w, y + glyphH⟩ (Pixel.ofStraight 255 255 255 15)] ++
  glyphs 4 20 y 5 (solid 198 198 198) ++
  glyphs 120 120 y 9 (solid 212 212 212) ++
  #[.rect ⟨120 + 120 * glyphW, y + 2, 120 + 120 * glyphW + 4, y + glyphH - 2⟩
      (solid 174 175 173),
    .popClip]

end PILeanTest.CompositorScenes
