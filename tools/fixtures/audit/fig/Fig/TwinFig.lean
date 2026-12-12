/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A figure that two modules link a theorem to, each under the same recorded name

`Fig.TwinDecoy` links a public theorem `Fig.Twin.fig_spec`, and `Fig.TwinEarner` links a private
theorem that its declaration also names `Fig.Twin.fig_spec`.
-/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Twin

/-- A figure whose title is "three". -/
@[figure] def fig : Diagram := { marks := [], title := "three" }

end Fig.Twin
