/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILean.Trust.Build
import Helper.Init
import Helper.Builtin
import Helper.Odd
import Helper.ExtEntry

/-!
# An illustration in a build whose imports carry the author's code

The test changes the manifest to claim `linked`.
-/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Lie

/-- An illustration: no theorem is linked to it. -/
@[figure] def fig : Diagram := { marks := [], title := "lie" }

#eval PILean.Trust.build figures% "out-lie"

end Fig.Lie
