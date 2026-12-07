/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Helper.Ext

/-! # An entry of the author's extension, so that a module that imports this one has one -/

run_cmd Lean.modifyEnv (authorExt.addEntry · 1)
