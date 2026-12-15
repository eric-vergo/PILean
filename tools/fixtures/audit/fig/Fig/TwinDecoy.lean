/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Fig.TwinFig

/-!
# A public theorem `Fig.Twin.fig_spec`: true, checked by the kernel, and not an equation of the
figure

Its class is `partial`.
-/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Twin

/-- A true statement about the figure that does not write out its value. -/
theorem fig_spec : fig.title.length = 5 := by decide

figure_links_weak fig fig_spec

end Fig.Twin
