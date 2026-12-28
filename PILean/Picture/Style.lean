/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Color
import PILean.Picture.Scalar

/-!
# Styles of a picture

The choices of drawing that an element of a picture records: inks as roles of a theme, paints
(flat, pattern, shading), dashes, caps and joins, arrow tips, decorations, node shapes, layers,
shadows, and the change of style `StyleDelta` that elements inherit from their scopes.

Everything here is data. The outlines of tips, decorations and patterns and the colors of a theme
are the work of the renderer.

Lengths are rationals in points. Angles are turns.

## Main definitions

* `Role`, `Ink`: colors as roles of the theme, fixed colors and mixtures.
* `Pattern`, `Shading`, `Paint`: fills.
* `Dash`, `LineCap`, `LineJoin`: lines.
* `TipKind`, `Tip`, `Tips`: arrow tips.
* `Marking`, `DecorationKind`, `Decoration`: decorations.
* `NodeShape`, `BoxPt`, `Layer`, `Shadow`, `TextAlign`.
* `StyleDelta`, `StyleDelta.over`, `StyleDelta.expand`: changes of style and their inheritance.
-/

namespace PILean

deriving instance DecidableEq for Rgba

namespace Picture

open Vec

/-! ### Inks -/

/-- A role of the theme: a color that the theme gives when the picture is drawn, so that one
picture serves a light and a dark theme. -/
inductive Role where
  /-- The ink of lines and text. -/
  | ink
  /-- The faint ink of construction lines. -/
  | faint
  /-- The page. -/
  | page
  /-- Accent `k` of the theme. -/
  | accent (k : Nat)
  /-- Series color `k` of the theme. -/
  | series (k : Nat)
  /-- A role that the theme names. -/
  | named (n : String)
  deriving DecidableEq, Repr, Inhabited

/-- The highlight of a theme: its second accent. An emphasis paints an object in it. -/
def Role.highlight : Role := .accent 1

/-- A color: a role of the theme, a fixed color, or a mixture. Roles stay roles in the marks. -/
inductive Ink where
  /-- A role of the theme. -/
  | role (r : Role)
  /-- A fixed color, the same in every theme. -/
  | rgba (c : Rgba)
  /-- The mixture of two inks, `t` of the way from `a` to `b`, linear in sRGB. -/
  | mix (a b : Ink) (t : Rat)
  deriving DecidableEq, Repr, Inhabited

namespace Ink

/-- The ink of lines and text. -/
def ink : Ink := .role .ink

/-- The faint ink of construction lines. -/
def faint : Ink := .role .faint

/-- The color of the page. -/
def page : Ink := .role .page

/-- Accent `k` of the theme. -/
def accent (k : Nat) : Ink := .role (.accent k)

/-- Series color `k` of the theme. -/
def series (k : Nat) : Ink := .role (.series k)

end Ink

/-! ### Paints -/

/-- A pattern of lines or figures that fills a region. Lengths are in points. -/
inductive Pattern where
  /-- Parallel lines at the turn `angle`, `sep` apart, of the width `width`. -/
  | lines (angle : Turn := 1 / 8) (sep : Rat := 5) (width : Rat := 2 / 5)
  /-- Two sets of parallel lines, at `angle` and across it (a grid for the turn zero, a
  cross-hatch for an eighth of a turn). -/
  | grid (angle : Turn := 0) (sep : Rat := 5) (width : Rat := 2 / 5)
  /-- Dots of the radius `radius` on a square grid, `sep` apart. -/
  | dots (sep : Rat := 5) (radius : Rat := 1 / 2)
  /-- Stars with `points` points on a square grid. -/
  | stars (sep : Rat := 8) (radius : Rat := 2) (points : Nat := 5)
  /-- Bricks of the width `w` and the height `h`. -/
  | bricks (w : Rat := 8) (h : Rat := 4) (width : Rat := 2 / 5)
  /-- A checkerboard with squares of the side `size`. -/
  | checkerboard (size : Rat := 4)
  /-- A small picture of the picture (`Picture.pics`), repeated with its period. -/
  | tile (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- A shading: colors that change over a region. A shading is an illustration. -/
inductive Shading where
  /-- Colors at fractions of the way across the region, along the turn `angle`. -/
  | axis (stops : List (Rat × Ink)) (angle : Turn := 0)
  /-- Colors at fractions of the radius, from the point `center` of the region's box (fractions
  of its half width and half height). -/
  | radial (stops : List (Rat × Ink)) (center : Rat × Rat := (0, 0))
  /-- The shading of a ball in the ink. -/
  | ball (i : Ink)
  deriving DecidableEq, Repr, Inhabited

/-- How a region is filled. -/
inductive Paint where
  /-- Nothing. -/
  | none
  /-- An ink, at the theme's tint opacity (`solid := false`) or opaque. -/
  | flat (i : Ink) (solid : Bool := false)
  /-- A pattern in an ink. -/
  | pattern (p : Pattern) (i : Ink := .ink)
  /-- A shading. -/
  | shade (s : Shading)
  deriving DecidableEq, Repr, Inhabited

/-- Parallel lines at the turn `angle`, `sep` points apart. -/
def Paint.hatch (i : Ink := .ink) (angle : Turn := 1 / 8) (sep : Rat := 5) : Paint :=
  .pattern (.lines angle sep) i

/-- Two sets of parallel lines at `angle` and across it. -/
def Paint.crosshatch (i : Ink := .ink) (angle : Turn := 1 / 8) (sep : Rat := 5) : Paint :=
  .pattern (.grid angle sep) i

/-- Which points a closed path holds. -/
inductive FillRule where
  /-- The points with a winding number other than zero. -/
  | nonzero
  /-- The points with an odd winding number. -/
  | evenOdd
  deriving DecidableEq, Repr, Inhabited

/-! ### Lines -/

/-- How close the dashes of a named dash pattern are. -/
inductive Density where
  /-- Closer than the theme's pattern. -/
  | dense
  /-- The theme's pattern. -/
  | normal
  /-- Wider than the theme's pattern. -/
  | loose
  deriving DecidableEq, Repr, Inhabited

/-- A dash pattern. -/
inductive Dash where
  /-- A solid line. -/
  | solid
  /-- The theme's dashes. -/
  | dashed (d : Density := .normal)
  /-- The theme's dots. -/
  | dotted (d : Density := .normal)
  /-- A dash and a dot in turn. -/
  | dashDot (d : Density := .normal)
  /-- A dash and two dots in turn. -/
  | dashDotDot (d : Density := .normal)
  /-- Lengths on and off in points, with a phase. -/
  | pattern (lengths : List Rat) (phase : Rat := 0)
  deriving DecidableEq, Repr, Inhabited

/-- The end of a line. -/
inductive LineCap where
  /-- Cut at the end point. -/
  | butt
  /-- A half disk. -/
  | round
  /-- A half square. -/
  | square
  deriving DecidableEq, Repr, Inhabited

/-- The corner of a line. -/
inductive LineJoin where
  /-- A sharp corner, cut when it is longer than the miter limit. -/
  | miter
  /-- A round corner. -/
  | round
  /-- A cut corner. -/
  | bevel
  deriving DecidableEq, Repr, Inhabited

/-! ### Arrow tips -/

/-- The outline of an arrow tip: the tips of the `arrows.meta` library of TikZ, by their kinds. -/
inductive TipKind where
  /-- Two straight barbs. -/
  | straightBarb
  /-- Two barbs that are arcs. -/
  | arcBarb
  /-- A bar across the line with a short stem. -/
  | teeBarb
  /-- A bar across the line. -/
  | bar
  /-- A square bracket. -/
  | bracket
  /-- A parenthesis. -/
  | parenthesis
  /-- Two hooks; one hook with `Tip.half`. -/
  | hooks
  /-- The arrow of Computer Modern's `\rightarrow`. -/
  | cmRightarrow
  /-- The classical arrow of TikZ. -/
  | classical
  /-- The open tip of the arrows of mathematics, in the theme's arrow style. -/
  | to
  /-- The tip of a double arrow (`\Rightarrow`). -/
  | implies
  /-- A filled triangle with a concave back. -/
  | stealth
  /-- A filled triangle with curved sides. -/
  | latex
  /-- A triangle. -/
  | triangle
  /-- A kite. -/
  | kite
  /-- A square. -/
  | square
  /-- A circle. -/
  | circle
  /-- A diamond. -/
  | diamond
  /-- An ellipse. -/
  | ellipse
  /-- A rectangle. -/
  | rectangle
  /-- A square on its corner. -/
  | turnedSquare
  /-- A cut end drawn as a tip. -/
  | buttCap
  /-- A round end. -/
  | roundCap
  /-- A triangular end. -/
  | triangleCap
  /-- A round end that is hollow at the back. -/
  | fastRound
  /-- A triangular end that is hollow at the back. -/
  | fastTriangle
  /-- `n` rays from the end point. -/
  | rays (n : Nat := 4)
  deriving DecidableEq, Repr, Inhabited

/-- Which half of a tip is drawn. -/
inductive TipHalf where
  /-- Both halves. -/
  | both
  /-- The half on the left of the direction of the path. -/
  | left
  /-- The half on the right. -/
  | right
  deriving DecidableEq, Repr, Inhabited

/-- How a tip follows a curved path. -/
inductive TipFit where
  /-- The tip is set on the tangent at the end, and the path is not changed. -/
  | quick
  /-- The tip is turned so that its back is on the path. -/
  | flex
  /-- As `flex`, with the turn about the point of the tip. -/
  | flexPrime
  /-- The outline of the tip is bent along the path. The renderer draws it as `flex`. -/
  | bend
  deriving DecidableEq, Repr, Inhabited

/-- An arrow tip. A length that is `none` is the theme's for the line width. -/
structure Tip where
  /-- The outline. -/
  kind : TipKind := .to
  /-- The length along the path. -/
  length : Option Rat := none
  /-- The width across the path. -/
  width : Option Rat := none
  /-- The depth of the hollow at the back. -/
  inset : Option Rat := none
  /-- The size as a multiple of the size that the lengths give. -/
  scale : Rat := 1
  /-- True if the outline is not filled. -/
  hollow : Bool := false
  /-- The fill of the outline, when it is not the ink of the line. -/
  fill : Option Ink := none
  /-- The ink of the outline, when it is not the ink of the line. -/
  ink : Option Ink := none
  /-- The line width of the outline. -/
  lineWidth : Option Rat := none
  /-- True if the corners of the outline are round. -/
  round : Bool := false
  /-- The slant of the outline, as the tangent of its angle. -/
  slant : Rat := 0
  /-- The angle of the arcs of an arc barb or of hooks. -/
  arc : Option Turn := none
  /-- True if the tip points backward. -/
  reversed : Bool := false
  /-- The half that is drawn (a harpoon). -/
  half : TipHalf := .both
  /-- True if the tip is mirrored along the path. -/
  swapped : Bool := false
  /-- The room between this tip and the next one. -/
  sep : Rat := 0
  /-- How the tip follows a curved path. -/
  fit : TipFit := .flex
  deriving DecidableEq, Repr, Inhabited

/-- The tips of a path: those at its start (`tail`) and at its end (`head`), each list from the
end of the path inward. -/
structure Tips where
  /-- The tips at the start. -/
  tail : List Tip := []
  /-- The tips at the end. -/
  head : List Tip := []
  deriving DecidableEq, Repr, Inhabited

/-! ### Node shapes -/

/-- The outline of a node. -/
inductive NodeShape where
  /-- No outline: the text alone. -/
  | plain
  /-- A rectangle. -/
  | rect
  /-- A rectangle with corners of the radius `r` points. -/
  | rounded (r : Rat := 3)
  /-- A circle. -/
  | circle
  /-- An ellipse. -/
  | ellipse
  /-- A diamond whose width is `aspect` times its height at the least. -/
  | diamond (aspect : Rat := 1)
  /-- A marker of a point, of the theme's radius: the node has no text box. -/
  | dot
  /-- A point without a size (TikZ's shape `coordinate`). -/
  | point
  /-- A shape that the picture defines (`Picture.shapes`). -/
  | named (n : String)
  deriving DecidableEq, Repr, Inhabited

/-- A point of a node's box: fractions of its half width and half height from its center, plus an
offset in points. -/
structure BoxPt where
  /-- The fraction of the half width. -/
  fx : Rat
  /-- The fraction of the half height. -/
  fy : Rat
  /-- The offset to the right. -/
  dx : Rat := 0
  /-- The offset upward. -/
  dy : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-! ### Decorations -/

/-- A mark that a decoration puts at a position of a path. -/
inductive Marking where
  /-- An arrow tip in the direction of the path. -/
  | tip (t : Tip := {})
  /-- A text, as LaTeX. -/
  | text (s : String)
  /-- A node shape of the size `size`. -/
  | shape (s : NodeShape) (size : Rat := 4)
  /-- A cross of the size `size`. -/
  | cross (size : Rat := 4)
  /-- A stroke across the path of the length `length`. -/
  | tick (length : Rat := 4)
  /-- A small picture of the picture (`Picture.pics`). -/
  | pic (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a decoration. -/
inductive DecorationKind where
  /-- A zigzag. -/
  | zigzag
  /-- A zigzag with a straight line between its teeth. -/
  | straightZigzag
  /-- A saw. -/
  | saw
  /-- A wavy line. -/
  | snake
  /-- A coil. -/
  | coil
  /-- Half circles on one side. -/
  | bumps
  /-- A line bent away from the path. -/
  | bent
  /-- A brace. -/
  | brace
  /-- Strokes across the path at equal steps. -/
  | ticks
  /-- Slanted strokes on one side of the path, the mark of a wall. -/
  | border
  /-- Arcs of equal size along the path. -/
  | waves
  /-- Arcs that grow along the path. -/
  | expandingWaves
  /-- Crosses at equal steps. -/
  | crosses
  /-- Triangles at equal steps. -/
  | triangles
  /-- A node shape at equal steps. -/
  | shapes (s : NodeShape)
  /-- Marks at fractions of the length of the path. -/
  | markings (ms : List (Rat × Marking))
  /-- A text set along the path, as LaTeX. -/
  | text (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A decoration: an outline that the renderer draws in place of the path, or along it. Lengths
are in points. -/
structure Decoration where
  /-- The kind. -/
  kind : DecorationKind
  /-- The height of the decoration from the path. -/
  amplitude : Rat := 5 / 2
  /-- The length of one period. -/
  segment : Rat := 10
  /-- A shape parameter of the kind: the place of the point of a brace, the aspect of a coil. -/
  aspect : Rat := 1 / 2
  /-- The angle of the strokes of a border, or of the arcs of waves. -/
  angle : Turn := 1 / 8
  /-- The length at the start of the path that is not decorated. -/
  pre : Rat := 0
  /-- The length at the end of the path that is not decorated. -/
  post : Rat := 0
  /-- True if the decoration is on the right of the path. -/
  mirror : Bool := false
  /-- The distance of the decoration from the path, to the left. -/
  raise : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-! ### Layers, shadows, text -/

/-- A layer: elements of a lower rank are drawn first, and elements of one rank in the order of
the picture. -/
structure Layer where
  /-- The rank. -/
  rank : Int
  deriving DecidableEq, Repr, Inhabited

/-- The layer behind the main layer. -/
def Layer.background : Layer := ⟨-1⟩

/-- The layer of an element that names none. -/
def Layer.main : Layer := ⟨0⟩

/-- The layer in front of the main layer. -/
def Layer.foreground : Layer := ⟨1⟩

/-- A shadow: a copy of the element moved by `(dx, dy)` points, drawn under it. It is not
blurred. -/
structure Shadow where
  /-- The move to the right. -/
  dx : Rat := 2
  /-- The move upward. -/
  dy : Rat := -2
  /-- The opacity of the copy. -/
  opacity : Rat := 1 / 2
  /-- The ink of the copy; `none` keeps the inks of the element (a copy shadow). -/
  ink : Option Ink := some .ink
  deriving DecidableEq, Repr, Inhabited

/-- How the lines of a text are set in its width. -/
inductive TextAlign where
  /-- Flush left. -/
  | left
  /-- Centered. -/
  | center
  /-- Flush right. -/
  | right
  /-- Justified. -/
  | justify
  deriving DecidableEq, Repr, Inhabited

/-- The declaration of LaTeX that sets the lines of a paragraph in this way, at the start of its
text; nothing for justified lines, which are those of a paragraph without a declaration. -/
def TextAlign.command : TextAlign → String
  | .left => "\\raggedright "
  | .center => "\\centering "
  | .right => "\\raggedleft "
  | .justify => ""

/-- The text without the declaration of `TextAlign.command` at its start, for an engine that sets a
text in one line, and for a message. -/
def TextAlign.strip (s : String) : String :=
  match [TextAlign.left, .center, .right].find? fun a => a.command.isPrefixOf s with
  | some a => (s.drop a.command.length).toString
  | none => s

/-! ### Changes of style -/

/-- A change of style. Each field is `none` to leave the inherited value. An element takes the
theme's values, then the changes of its scopes from the outside in, then its own. In one change,
the named styles of `use` apply first, in order, then the fields. Lengths are in points. -/
structure StyleDelta where
  /-- Named styles of the picture (`Picture.styles`) or of the theme. -/
  use : List String := []
  /-- The ink of the line. -/
  stroke : Option Ink := none
  /-- False if the line is not drawn at all (a region that is only filled). -/
  stroked : Option Bool := none
  /-- The opacity of the line alone. -/
  strokeOpacity : Option Rat := none
  /-- The fill. -/
  fill : Option Paint := none
  /-- The fill rule, when it is not the rule of the path. -/
  fillRule : Option FillRule := none
  /-- The line width. -/
  width : Option Rat := none
  /-- The ends of the line. -/
  cap : Option LineCap := none
  /-- The corners of the line. -/
  join : Option LineJoin := none
  /-- The miter limit: the greatest length of a sharp corner, in line widths. -/
  miterLimit : Option Rat := none
  /-- The dash pattern. -/
  dash : Option Dash := none
  /-- The opacity of the line and the fill, from 0 to 1. -/
  opacity : Option Rat := none
  /-- The opacity of the fill alone. -/
  fillOpacity : Option Rat := none
  /-- The opacity of the text. -/
  textOpacity : Option Rat := none
  /-- The gap of a double line. -/
  double : Option Rat := none
  /-- The ink of the gap of a double line; the page when `none`. -/
  doubleInk : Option Ink := none
  /-- The width of a line of the page's color under the line, so that it crosses over the lines
  below it. -/
  halo : Option Rat := none
  /-- The radius of rounded corners. -/
  rounded : Option Rat := none
  /-- The arrow tips. -/
  tips : Option Tips := none
  /-- The lengths cut from the start and from the end of a path. -/
  shorten : Option (Rat × Rat) := none
  /-- The part of a path that is drawn, as two fractions of its length. -/
  trim : Option (Rat × Rat) := none
  /-- The decoration. -/
  decoration : Option Decoration := none
  /-- The layer. -/
  layer : Option Layer := none
  /-- The shadow. -/
  shadow : Option Shadow := none
  /-- The outline of a node. -/
  shape : Option NodeShape := none
  /-- The room between a node's text and its outline. -/
  innerSep : Option Rat := none
  /-- The room between a node's outline and what is attached to it. -/
  outerSep : Option Rat := none
  /-- The least width and height of a node. -/
  minSize : Option (Rat × Rat) := none
  /-- The size of text. -/
  textSize : Option Rat := none
  /-- The ink of text. -/
  textInk : Option Ink := none
  /-- The width at which text is broken into lines. -/
  textWidth : Option Rat := none
  /-- How the lines of a text are set in the width `textWidth`; `none` is justified. -/
  textAlign : Option TextAlign := none
  /-- True if the change was made for elements of every kind, by a function that does not know what
  the element can show, such as the paint of an object of a scene. A field of it that the element
  cannot show is then not a mistake of the author (`StyleDelta.idle`). -/
  general : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace StyleDelta

/-- The text `s` as a text engine sets it in the style: with a width of its lines, the declaration
of their alignment is before it (`TextAlign.command`). -/
def aligned (d : StyleDelta) (s : String) : String :=
  match d.textWidth, d.textAlign with
  | some _, some a => if s.isEmpty then s else a.command ++ s
  | _, _ => s

/-- The change `d` after the change `base`: each field of `d` that is set, else that of `base`.
The named styles of `base` come first. -/
def over (d base : StyleDelta) : StyleDelta where
  use := base.use ++ d.use
  stroke := d.stroke.or base.stroke
  stroked := d.stroked.or base.stroked
  strokeOpacity := d.strokeOpacity.or base.strokeOpacity
  fill := d.fill.or base.fill
  fillRule := d.fillRule.or base.fillRule
  width := d.width.or base.width
  cap := d.cap.or base.cap
  join := d.join.or base.join
  miterLimit := d.miterLimit.or base.miterLimit
  dash := d.dash.or base.dash
  opacity := d.opacity.or base.opacity
  fillOpacity := d.fillOpacity.or base.fillOpacity
  textOpacity := d.textOpacity.or base.textOpacity
  double := d.double.or base.double
  doubleInk := d.doubleInk.or base.doubleInk
  halo := d.halo.or base.halo
  rounded := d.rounded.or base.rounded
  tips := d.tips.or base.tips
  shorten := d.shorten.or base.shorten
  trim := d.trim.or base.trim
  decoration := d.decoration.or base.decoration
  layer := d.layer.or base.layer
  shadow := d.shadow.or base.shadow
  shape := d.shape.or base.shape
  innerSep := d.innerSep.or base.innerSep
  outerSep := d.outerSep.or base.outerSep
  minSize := d.minSize.or base.minSize
  textSize := d.textSize.or base.textSize
  textInk := d.textInk.or base.textInk
  textWidth := d.textWidth.or base.textWidth
  textAlign := d.textAlign.or base.textAlign
  general := d.general || base.general

/-- The change with the named styles that `styles` defines put in place, to the depth `fuel`. A
name that `styles` does not define stays in `use`, for the theme. -/
def expand (styles : List (String × StyleDelta)) : Nat → StyleDelta → StyleDelta
  | 0, d => d
  | fuel + 1, d =>
    let own := { d with use := [] }
    let step (acc : StyleDelta) (n : String) : StyleDelta :=
      match styles.lookup n with
      | some s => (expand styles fuel s).over acc
      | none => { acc with use := acc.use ++ [n] }
    own.over (d.use.foldl step {})

/-- The names of the styles of `styles` that refer to themselves, through other styles or not. -/
def cyclic (styles : List (String × StyleDelta)) : List String :=
  (styles.filter fun (_, d) =>
    ((d.expand styles (styles.length + 1)).use.any fun u => (styles.lookup u).isSome)).map (·.1)

end StyleDelta

end Picture

end PILean
