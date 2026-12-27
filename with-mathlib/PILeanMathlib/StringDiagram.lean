/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import PILean.Algebra.StringDiagram

/-!
# The legend of a string diagram in a monoidal category

A `StringDiagram` of PILean is drawn as rows of pieces between wires with names. A `Legend` says
what the names stand for in a monoidal category `C`: an object of `C` for each wire, and a morphism
of `C` for each piece in a list of pieces. The command `string_diagram` of
`PILeanMathlib.StringDiagramRead` defines the diagram of a morphism and its legend.

## Main definitions

* `wiresOf`: the wires of a bracketed product of wires, which is an object of Mathlib's
  `FreeMonoidalCategory Wire`.
* `LegendEntry`, `Legend`: the meaning of the names in a diagram.
-/

open CategoryTheory MonoidalCategory

namespace PILean.Algebra.StringDiagram

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Bracketed products of wires -/

/-- The wires of a bracketed product, from the left to the right. The unit has none. -/
def wiresOf : FreeMonoidalCategory Wire → List Wire
  | .of w => [w]
  | .unit => []
  | .tensor a b => wiresOf a ++ wiresOf b

/-! ### Legends -/

/-- What a piece of a diagram stands for: a morphism between products of the objects of its
wires. -/
structure LegendEntry (ob : Wire → C) where
  /-- The kind of the piece, with the name of a box. -/
  kind : PieceKind
  /-- The wires above the piece, as a bracketed product. -/
  dom : FreeMonoidalCategory Wire
  /-- The wires below the piece, as a bracketed product. -/
  cod : FreeMonoidalCategory Wire
  /-- The morphism. -/
  hom : FreeMonoidalCategory.projectObj ob dom ⟶ FreeMonoidalCategory.projectObj ob cod

namespace LegendEntry

variable {ob : Wire → C}

/-- The piece that the entry explains. -/
def piece (e : LegendEntry ob) : StringPiece := ⟨e.kind, wiresOf e.dom, wiresOf e.cod⟩

end LegendEntry

/-- The meaning of the names in a string diagram, in a monoidal category: an object for each wire,
and a morphism for each piece in a list of pieces. -/
structure Legend (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object of a wire. -/
  ob : Wire → C
  /-- The morphisms of the pieces. -/
  entries : List (LegendEntry ob)
  /-- No piece has two entries. -/
  nodup : (entries.map LegendEntry.piece).Nodup

end PILean.Algebra.StringDiagram
