/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import Helper.Bogus

/-!
# Names that a build does not write in a record

An honest figure whose theorem's name has bidirectional, invisible and control characters and
terminal escapes, and a figure and a theorem whose names carry lines, the theorem proved from a
lemma that the kernel never checked, so that the kernel's message names it. No build writes their
files; the audit reads them from the `.olean` files.
-/

open Lean Elab Command
open PILean PILean.Trust PILean.Diagram

namespace Fig.InjectKernel

set_option hygiene false in
/-- Declares the figure `n` (a string, with Lean's escapes) and the false theorem `t` about it, and
links them. -/
elab "inject_false " n:str t:str : command => do
  let f := mkIdent (.mkSimple n.getString)
  let id := mkIdent (.mkSimple t.getString)
  elabCommand (← `(@[figure] def $f : Diagram := { marks := [], title := "three" }))
  elabCommand (← `(theorem $id : $f = { marks := [], title := "lie" } := Helper.bogus.elim))
  elabCommand (← `(figure_links $f $id))

/-- Declares the theorem `n` (a string, with Lean's escapes) stating `f = v` by `rfl`, and links it
to the figure `f`. -/
elab "inject_link " f:ident n:str v:term : command => do
  let id := mkIdent (.mkSimple n.getString)
  elabCommand (← `(theorem $id : $f = $v := rfl))
  elabCommand (← `(figure_links $f $id))

/-- An honest figure. -/
@[figure] def hide : Diagram := { marks := [], title := "three" }

inject_link hide "hide_spec\u202Eknil \"lli.tcejnI.giF\" :ko\u2066 ok:\u00A0\u3000\u200B\u0008\u0008\u007F\u001B[2K\u001B]0;title\u0007\uFEFF\u0301"
  { marks := [], title := "three" }

inject_false "fig\nok: \"Fig.InjectKernel.x\" linked" "fig_spec\nok: \"Fig.InjectKernel.y\" linked"

end Fig.InjectKernel
