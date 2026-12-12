/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# An environment extension under the name that PILean's links had before its layouts had numbers

Its entries are pairs of names, the layout of that time. A module with such an entry stands in for
a project that was built with an earlier PILean.
-/

open Lean

/-- The stand-in for the links of an earlier PILean. -/
initialize oldLinksExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    name := `PILean.Trust.figureTheoremExt
    addEntryFn := fun s e => s.push e
    addImportedFn := fun es => es.foldl (· ++ ·) #[] }
