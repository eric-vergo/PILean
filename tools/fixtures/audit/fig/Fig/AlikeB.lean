/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A second declaration whose name is written `Fig.Z.«x y»`, with a true equation

Its last component is the text `«x y»`, guillemets included. Lean writes a component that holds
`»` as it is, so this name and the name of the figure of `Fig.AlikeA` are written alike.
-/

open Lean Elab Command PILean PILean.Trust PILean.Diagram

/-- Declares the figure and its theorem under names that source text cannot write. -/
elab "declare_alike" : command => do
  let id := mkIdent (.str (.str (.str .anonymous "Fig") "Z") "«x y»")
  let t := mkIdent `Fig.Z.true_spec
  elabCommand (← `(/-- A figure. -/
    @[figure] def $id : Diagram := { marks := [], title := "three" }))
  completeFigures
  elabCommand (← `(/-- Its equation. -/
    theorem $t : $id = { marks := [], title := "three" } := rfl))
  elabCommand (← `(figure_links $id $t))

declare_alike
