/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Figures whose theorems are stated in a document

Two Young diagrams whose theorems are not here but in Lean code blocks of the chapter
`ExampleBlueprint.Blocks`, a document module: `blockYoung`, whose theorem shares its block
with another theorem and the commands around them, and `blockHook`, whose theorem is the only
declaration of its block. Their pages show each theorem's own lines of the block.
-/

namespace Example

open PILean PILean.Diagram

/-- The shape `(2, 2, 1)`. -/
def blockShape : YoungShape := { rows := [2, 2, 1] }

/-- The Young diagram of `(2, 2, 1)`. -/
@[figure]
def blockYoung : Diagram :=
  { blockShape.figure with width := 140, title := "The partition (2, 2, 1)" }

/-- The shape `(3, 1)`, a hook. -/
def hookShape : YoungShape := { rows := [3, 1] }

/-- The Young diagram of the hook `(3, 1)`. -/
@[figure]
def blockHook : Diagram :=
  { hookShape.figure with width := 140, title := "The hook (3, 1)" }

end Example
