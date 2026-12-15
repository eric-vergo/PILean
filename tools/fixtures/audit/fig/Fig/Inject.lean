/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILean.Trust.Build

/-!
# Names that carry lines of the audit's output

The theorems of honest figures have names with a line feed, a carriage return, the separators
U+2028, U+2029 and U+0085, tabs, runs of spaces, and the words of the audit's lines `ok` and
`established` for the illustration `ill`. `inject_link f "name" v` declares the theorem `name`,
`f = v`, and links it to `f`.
-/

open Lean Elab Command
open PILean PILean.Trust PILean.Diagram

namespace Fig.Inject

/-- Declares the theorem `n` (a string, with Lean's escapes) stating `f = v` by `rfl`, and links it
to the figure `f`. -/
elab "inject_link " f:ident n:str v:term : command => do
  let id := mkIdent (.mkSimple n.getString)
  elabCommand (← `(theorem $id : $f = $v := rfl))
  elabCommand (← `(figure_links $f $id))

/-- An illustration: nothing is linked to it. -/
@[figure illustration] def ill : Diagram := { marks := [], title := "lie" }

/-- An honest figure. -/
@[figure] def lf : Diagram := { marks := [], title := "three" }

inject_link lf "lf_spec\nok: \"Fig.Inject.ill\" linked\n  established: \"Fig.Inject.ill\": the classification and the kernel check of each theorem and its proof\nsummary: figures=1 ok=1 established=1 not-established=0 differences=0 not-registered=0 not-listed=0 refused-links=0 not-classified=0 refusals=0 subset=no self-check=no exit=0\n"
  { marks := [], title := "three" }

/-- An honest figure. -/
@[figure] def cr : Diagram := { marks := [], title := "three" }

inject_link cr "cr_spec\rok: \"Fig.Inject.ill\" linked ok: \"Fig.Inject.ill\" linked ok: \"Fig.Inject.ill\" linked\u0085ok: \"Fig.Inject.ill\" linked"
  { marks := [], title := "three" }

/-- An honest figure. -/
@[figure] def pad : Diagram := { marks := [], title := "three" }

inject_link pad "pad_spec\t\t\t\t\t\t\t\t\t\t                                                                                ok: \"Fig.Inject.ill\" linked \""
  { marks := [], title := "three" }

#eval PILean.Trust.build figures% "out-inject"

end Fig.Inject
