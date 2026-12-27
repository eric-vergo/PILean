/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.CommDiagram

/-!
# Commutative squares, triangles and short exact sequences

The diagrams of three shapes, from the names of their objects and of their arrows. A `CommDiagram`
of PILean is plain data: labels, arrows between object numbers, and pairs of paths with one
composite.

* `CommDiagram.square objects arrows`: a square, with four names of objects and four of arrows.
* `CommDiagram.triangle objects arrows`: a triangle, with three names of objects and three of
  arrows.
* `CommDiagram.shortExact objects f g`: the row `0 → X₁ ↣ X₂ ↠ X₃ → 0`, with the names of `X₁`, `X₂`
  and `X₃` and those of its two maps.

The arguments are texts, and no morphism is one of them. So nothing checks that the morphisms with
these names commute or that the row is exact.
-/

namespace PILean.Diagram

namespace CommDiagram

/-! ### A commutative square -/

/-- The square `W → X`, `W → Y`, `X → Z`, `Y → Z` with object labels `obs` (top left, top right,
bottom left, bottom right) and arrow labels `ls` (top, left, right, bottom). Its field `paths` holds
the two paths from the top left to the bottom right. -/
def square (obs : Array String) (ls : Array String) : CommDiagram where
  objects := obs
  pos := #[(0, 0), (1, 0), (0, -1), (1, -1)]
  arrows := [{ src := 0, tgt := 1, label := ls.getD 0 "" },
    { src := 0, tgt := 2, label := ls.getD 1 "", swap := true },
    { src := 1, tgt := 3, label := ls.getD 2 "" },
    { src := 2, tgt := 3, label := ls.getD 3 "", swap := true }]
  paths := [(0, [0, 2], [1, 3])]

/-! ### A commutative triangle -/

/-- The triangle `X → Y → Z` with the diagonal `X → Z`, object labels `obs` and arrow labels `ls`
(`X → Y`, `Y → Z`, `X → Z`). Its field `paths` holds the two paths from `X` to `Z`. -/
def triangle (obs : Array String) (ls : Array String) : CommDiagram where
  objects := obs
  pos := #[(0, 0), (1, 0), (1, -1)]
  arrows := [{ src := 0, tgt := 1, label := ls.getD 0 "" },
    { src := 1, tgt := 2, label := ls.getD 1 "" },
    { src := 0, tgt := 2, label := ls.getD 2 "", swap := true }]
  paths := [(0, [0, 1], [2])]

/-! ### A short exact sequence -/

/-- The drawing `0 → X₁ ↣ X₂ ↠ X₃ → 0` of a short complex, left to right, with the object labels
`obs` (`X₁`, `X₂`, `X₃`) and the labels `lf`, `lg` of its two maps. -/
def shortExact (obs : Array String) (lf lg : String) : CommDiagram where
  objects := #["0", obs.getD 0 "", obs.getD 1 "", obs.getD 2 "", "0"]
  pos := #[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]
  arrows := [{ src := 0, tgt := 1 }, { src := 1, tgt := 2, label := lf, style := .mono },
    { src := 2, tgt := 3, label := lg, style := .epi }, { src := 3, tgt := 4 }]

end CommDiagram

end PILean.Diagram
