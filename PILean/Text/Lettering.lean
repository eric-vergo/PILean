/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Text.LetteringGlyphs
import PILean.Text.LetteringLower
import PILean.Text.LetteringSymbols
import PILean.Text.LetteringGreek
import PILean.Text.LetteringScripts
import PILean.Text.LetteringLatin
import PILean.Text.LetteringMath
import PILean.Text.LetteringArrows
import PILean.Text.LetteringTypo

/-!
# Single-stroke lettering

A small built-in typeface drawn from center lines, for tick labels, legends, axis labels and titles
of plots. It has ASCII, the Latin-1 letters, the Greek alphabet, superscripts and subscripts, and
the mathematical signs, arrows and typographic signs that plot labels use. A glyph is a few strokes:
straight segments and elliptical arcs, with the arcs as cubic Béziers of at most 90°. The renderer
strokes them with round caps and round joins. The letter shapes are the authors' own design: a calm
geometric sans in the spirit of technical lettering. It has an even stroke, generous counters, round
letters close to circles, and no ornament. No existing font's data was used. The scripts, accented
letters and composed signs are generated from the regular designs (`LetteringCompose`), so they keep
the stroke width and shapes.

The em is 1000 units with `y` up and the baseline at `y = 0`. Metrics (ink, in units): cap height
`700`, x-height `510`, ascender `740`, descender `-200`, stroke width `78`. Round letters overshoot
the cap height, the x-height and the baseline by about `10`. The digits are tabular (advance `560`).

## Main definitions

* `Lettering.Glyph`, `Lettering.glyph`: a glyph's center lines and advance. A character outside the
  typeface is a rectangle of advance `600`.
* `Lettering.charset`: the characters that the typeface draws. `Lettering.missing`: the characters
  of a string that it lacks.
* `Lettering.measure`: the width of a string at a size.
* `Lettering.svgText`: the text of an SVG document's `<text>` elements. With `Lettering.missing`, it
  gives what a PNG drawn from the document shows as boxes (`pilean-build` refuses such a
  figure).
* `Lettering.shape`: the center lines of a string at a size, `y` down, and the stroke width.
* `Lettering.ascent`, `descent`, `capHeight`, `xHeight`: the metrics as fractions of the size.

## Implementation notes

A size that is not finite, not positive or above `maxSize` gives no shape and no width. Thus a
caller's arithmetic that went wrong draws nothing instead of a huge path.
-/

namespace PILean.Lettering

/-- One glyph: its strokes (center lines in em units of 1000, `y` up, baseline at `y = 0`) and
its advance. -/
structure Glyph where
  /-- The center lines. -/
  strokes : Outline
  /-- The advance in em units. -/
  advance : Float
  deriving Inhabited

/-- The stroke width in em units at weight 1. -/
def strokeUnits : Float := 78

/-- The ascent as a fraction of the size: the ascender height. -/
def ascent : Float := 0.74

/-- The descent as a fraction of the size, positive: the descender depth. -/
def descent : Float := 0.2

/-- The cap height as a fraction of the size. -/
def capHeight : Float := 0.7

/-- The x-height as a fraction of the size. -/
def xHeight : Float := 0.51

/-- The advance of the box drawn for a character the typeface lacks. -/
def missingAdvance : Float := 600

/-- The largest size, in pixels, at which text is shaped. -/
def maxSize : Float := 1e5

/-- A design as a glyph: the strokes and the advance. The strokes are shifted so that the ink has
the design's bearings on both sides (or is centered in the fixed advance). -/
def Spec.toGlyph (g : Spec) : Glyph :=
  let raw := g.rawPath
  match raw.bounds with
  | none => { strokes := {}, advance := g.fixed.getD 0 }
  | some b =>
    let half := strokeUnits / 2
    let (dx, adv) := match g.fixed with
      | some a => ((a - (b.x0 + b.x1)) / 2, a)
      | none => (g.lsb + half - b.x0, (b.x1 - b.x0) + strokeUnits + g.lsb + g.rsb)
    { strokes := raw.transform (Affine.translate dx 0), advance := adv }

/-- The design of a character, if the typeface has it. -/
def spec? (c : Char) : Option Spec :=
  [capitals, lowercase, digits, punctuation, mathSigns, greek, superscripts, subscripts, composed,
    latin, operators, doubleStruck, arrows, typographic].findSome? (· c)

/-- The glyph box drawn for a character the typeface lacks: a rectangle of advance `600`. -/
def missingGlyph : Glyph :=
  { strokes := ((Outline.rect 60 39 480 622)), advance := missingAdvance }

/-- The glyph of a character: its design, or the missing-glyph box. -/
def glyph (c : Char) : Glyph :=
  match spec? c with
  | some g => g.toGlyph
  | none => missingGlyph

/-- The characters that the typeface draws:

* printable ASCII
* the Latin-1 letters `À`–`ÿ` (with `Œ œ ı`) and signs
  (`¡ ¢ £ ¤ ¥ ¦ § ¨ © ª « ¬ ® ¯ ° ± ² ³ ´ µ ¶ · ¸ ¹ º » ¼ ½ ¾ ¿ × ÷`)
* the minus sign, the dashes, quotes, daggers, bullets, primes, the ellipsis and the per-mille sign
* the spaces: no-break, en, em, thin, narrow no-break
* the superscript and subscript digits, signs and letters (`⁰…⁹ ⁺⁻⁼⁽⁾ ⁿⁱ ᵃ…ᶻ`,
  `₀…₉ ₊₋₌₍₎ ₐₑₒₓₕₖₗₘₙₚₛₜᵢⱼ ᵣᵤᵥ` and some Greek ones)
* `™ € ⁄`
* the Greek alphabet in both cases, with the final sigma and the variants `ϑ ϕ ϵ ϱ ϖ`
* the relations `≤ ≥ ≈ ≠ ≡ ≅ ∼ ≃ ≪ ≫ ∝ ∞ √`
* the operators and signs of analysis, sets and logic
  (`∑ ∏ ∫ ∂ ∇ ∈ ∉ ∋ ⊂ ⊃ ⊆ ⊇ ∪ ∩ ∧ ∨ ¬ ∀ ∃ ∅ ∘ ⋅ ∙ ∓ ⊕ ⊗ ⊥ ∥ ∠ △ □ ◦ ∗ ℓ ℕ ℤ ℚ ℝ ℂ`)
* the brackets `⌊ ⌋ ⌈ ⌉ ⟨ ⟩`
* the arrows `← → ↑ ↓ ↔ ↕ ⇐ ⇒ ⇔ ↦ ↗ ↘`. -/
def charset : List Char :=
  (List.range 95).map (fun i => Char.ofNat (0x20 + i)) ++
  "−–—’‘“”…·×÷±°µ≤≥≈≠∞√\
    ⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱᵃᵇᶜᵈᵉᶠᵍʰʲᵏˡᵐᵒᵖʳˢᵗᵘᵛʷˣʸᶻᵅᵝᵞᵟᵋᶿᵠᵡ\
    ₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜᵢⱼᵣᵤᵥᵦᵧᵨᵩᵪ\
    ÀÁÂÃÄÅÆÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖØÙÚÛÜÝÞßàáâãäåæçèéêëìíîïðñòóôõöøùúûüýþÿŒœı\
    ΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡΣΤΥΦΧΨΩαβγδεζηθικλμνξοπρσςτυφχψωϑϕϵϱϖ∆\
    ⌊⌋⌈⌉⟨⟩∑∏∫∂∇∈∉∋⊂⊃⊆⊇∪∩∧∨¬∀∃∅≡≅∼≃≪≫∝∘⋅∙′″∓⊕⊗⊥∥∠△□◦∗ℓℕℤℚℝℂ‰\
    ←→↑↓↔↕⇐⇒⇔↦↗↘\
    «»‹›„‚¡¿§¶†‡•‣€£¥¢©®™¤¦¨¯´¸ªº¼½¾‐‑‒―‖⁄\
    \u00A0\u2002\u2003\u2009\u202F".toList

/-- The distinct characters of `s` that the typeface lacks (drawn as the missing-glyph box), in
the order of their first occurrence. -/
def missing (s : String) : List Char :=
  s.foldl (fun acc c => if (spec? c).isNone && !acc.contains c then acc ++ [c] else acc) []

/-- True if a size is usable: finite, positive and at most `maxSize`. -/
def validSize (size : Float) : Bool := size > 0 && size ≤ maxSize

/-- The width of `s` at `size` pixels: the sum of the advances scaled by `size / 1000`, plus
`tracking` pixels between neighboring characters. It is zero for an unusable size. -/
def measure (s : String) (size : Float) (tracking : Float := 0) : Float :=
  if !validSize size then 0
  else
    let units := s.foldl (fun acc c => acc + (glyph c).advance) 0
    let gaps := (s.length - 1 : Nat).toFloat
    units * size / 1000 + (if tracking.isFinite then tracking * gaps else 0)

/-- The center lines of `s` at `size` pixels, and the stroke width in pixels (`weight` times
`78 / 1000` of the size). The lines are in screen coordinates, `y` down, with the baseline origin at
`(0, 0)`. `tracking` is extra space in pixels between neighboring characters. It is the empty path
for an empty string or an unusable size. -/
def shape (s : String) (size : Float) (weight : Float := 1) (tracking : Float := 0) :
    Outline × Float :=
  if !validSize size then ({}, 0)
  else
    let k := size / 1000
    let track := if tracking.isFinite then tracking else 0
    let (path, _) := s.foldl (init := (({} : Outline), (0 : Float))) fun (acc, pen) c =>
      let g := glyph c
      let m : Affine := ⟨k, 0, 0, -k, pen, 0⟩
      (acc.append (g.strokes.transform m), pen + g.advance * k + track)
    let w := if weight.isFinite && weight > 0 then weight else 1
    (path, strokeUnits * k * w)

/-! ### The text of an SVG document -/

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- The character of an XML entity name (`amp`, `lt`, `gt`, `quot`, `apos`, `#39`, `#x27`, ...). -/
def entityChar? (name : String) : Option Char :=
  match name with
  | "amp" => some '&'
  | "lt" => some '<'
  | "gt" => some '>'
  | "quot" => some '"'
  | "apos" => some '\''
  | _ =>
    match name.toList with
    | '#' :: 'x' :: ds =>
      (ds.foldlM (fun n d => (hexVal d).map (n * 16 + ·)) 0).map Char.ofNat
    | '#' :: ds => (String.ofList ds).toNat?.map Char.ofNat
    | _ => none

/-- The text with its entities and character references replaced by the characters that they stand
for. `fuel` bounds the number of steps. -/
def unescapeChars : Nat → List Char → List Char
  | 0, cs => cs
  | _, [] => []
  | fuel + 1, '&' :: rest =>
    let name := rest.takeWhile (· != ';')
    match (if name.length < rest.length && name.length ≤ 10 then entityChar? (String.ofList name)
      else none) with
    | some c => c :: unescapeChars fuel (rest.drop (name.length + 1))
    | none => '&' :: unescapeChars fuel rest
  | fuel + 1, c :: rest => c :: unescapeChars fuel rest

/-- The contents of the `<text>` elements of an SVG document, unescaped and separated by spaces.
Tags inside a text element are dropped. -/
def svgText (svg : String) : String :=
  let parts := (svg.splitOn "<text").drop 1
  let texts := parts.filterMap fun part =>
    match part.splitOn ">" with
    | head :: body :: more =>
      if head.endsWith "/" then none
      else
        let inner := (String.intercalate ">" (body :: more)).splitOn "</text>" |>.headD ""
        let plain := (inner.splitOn "<").zipIdx.map fun (piece, i) =>
          if i == 0 then piece else String.ofList ((piece.toList.dropWhile (· != '>')).drop 1)
        some (String.ofList (unescapeChars (inner.length + 1) (String.join plain).toList))
    | _ => none
  " ".intercalate texts

end PILean.Lettering
