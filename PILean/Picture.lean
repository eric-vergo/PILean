/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Scalar
import PILean.Picture.Geometry
import PILean.Picture.Lawful
import PILean.Picture.Name
import PILean.Picture.Style
import PILean.Picture.Basic
import PILean.Picture.Build
import PILean.Picture.Page
import PILean.Picture.Meet
import PILean.Picture.Length
import PILean.Picture.Resolve
import PILean.Picture.Marks
import PILean.Picture.Faithful
import PILean.Picture.Boolean
import PILean.Picture.Curve
import PILean.Picture.Intersect
import PILean.Picture.Region
import PILean.Picture.Theme
import PILean.Picture.Place
import PILean.Picture.Tips
import PILean.Picture.Decorate
import PILean.Picture.Pattern
import PILean.Picture.Render
import PILean.Picture.Floating
import PILean.Picture.Visibility

/-!
# The picture core

The general picture type of PILean: the authored picture `Picture K` over a field of numbers `K`,
its resolution, its exact marks and its drawing. This module gives all of it with one import.

## Main definitions

* `Picture`, `Picture.Elem`, `Picture.Coord`, `Picture.Path`: the authored picture.
* `Picture.plan`, `Picture.resolve`, `Picture.marks`, `Picture.problems`, `Picture.inexact`:
  resolution.
* `PILean.Picture.Faithful`: what is proved of every picture.
* `PILean.Picture.Geometry`, `Meet`, `Length`, `Boolean`: exact geometry in the field.
* `Picture.placed`, `Picture.drawing`, `Picture.toSvg`, `Picture.toPdf`, `Picture.toPng`: the
  drawing (`PILean.Picture.Place`, `Render`), with `Theme`, `Tips`, `Decorate`, `Pattern`,
  `Intersect`, `Region` and `Curve`, all in floating point.
-/
