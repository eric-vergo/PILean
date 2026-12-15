/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Helper.OldLayout

/-! # A link in the layout of an earlier PILean -/

run_cmd Lean.modifyEnv (oldLinksExt.addEntry · (`Helper.fig, `Helper.fig_spec))
