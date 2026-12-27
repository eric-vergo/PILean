/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Verso
import VersoManual
import VersoBlueprint
import PILeanVerso
import PictureExample

/-!
# The chapter of theorems in code blocks

The figures of `PictureExample.Blocks`, whose theorems are stated here, in Lean code blocks of
the document: one block with a definition, two theorems and the commands around them, one block
with a single theorem, and a block that links it. Each figure's page shows its theorem's own
lines.
-/

open Verso.Genre
open Verso.Genre.Manual
open Informal
open PILeanVerso

set_option verso.code.warnLineLength 100

#doc (Manual) "Theorems in code blocks" =>

The theorems of the two diagrams below are stated in this chapter's code blocks.

```Verso.Genre.Manual.InlineLean.lean
namespace Example

open PILean PILean.Diagram

/-- The number of cells of the shape `(2, 2, 1)`. -/
def blockCells : Nat := 2 + 2 + 1

/-- The figure `blockYoung` written out, with the definitions it is built from, and the value of
`blockCells`. -/
theorem blockYoung_spec :
    blockYoung = ({ blockShape.figure with
      width := 140, title := "The partition (2, 2, 1)" } : Diagram) ∧
    blockShape = ({ rows := [2, 2, 1] } : YoungShape) ∧
    blockCells = 5 := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

/-- The shape has three rows. -/
theorem blockYoung_rows : blockShape.rows.length = 3 := by
  decide +kernel

figure_links blockYoung blockYoung_spec

end Example
```

```Verso.Genre.Manual.InlineLean.lean
/-- The figure `blockHook` written out, with the definitions it is built from, and the number of its
rows. -/
theorem Example.blockHook_spec :
    Example.blockHook = ({ Example.hookShape.figure with
      width := 140, title := "The hook (3, 1)" } : PILean.Diagram.Diagram) ∧
    Example.hookShape = ({ rows := [3, 1] } : PILean.Diagram.YoungShape) ∧
    Example.hookShape.rows.length = 2 := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel
```

```Verso.Genre.Manual.InlineLean.lean
figure_links Example.blockHook Example.blockHook_spec
```

# Two diagrams

:::figure Example.blockYoung (label := "block-young") (links := Example.blockYoung_spec)
The partition $`(2, 2, 1)`: its theorem shares a code block with another theorem.
:::

:::figure Example.blockHook (label := "block-hook") (links := Example.blockHook_spec)
The hook $`(3, 1)`: its theorem is the only declaration of its code block.
:::
