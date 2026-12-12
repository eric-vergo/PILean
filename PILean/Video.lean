/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Video.QtRle
import PILean.Video.QtRleRead
import PILean.Video.Mov
import PILean.Video.MovRead

/-!
# Video

Exact-frame video written and read in Lean: QuickTime files (`PILean.Video.Mov`,
`PILean.Video.MovRead`) with the Animation codec (`PILean.Video.QtRle`,
`PILean.Video.QtRleRead`) or with PNG samples.
-/
