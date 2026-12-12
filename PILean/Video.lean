/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Video.Bytes
import PILean.Video.QtRle
import PILean.Video.QtRleRead
import PILean.Video.Mov
import PILean.Video.MovRead
import PILean.Video.H264.Bits
import PILean.Video.H264.Tables
import PILean.Video.H264.Color
import PILean.Video.H264.Encode
import PILean.Video.Mp4
import PILean.Video.H264.Read
import PILean.Video.Mp4Read
import PILean.Video.Animation

/-!
# Video

Exact-frame video written and read in Lean: QuickTime files (`PILean.Video.Mov`,
`PILean.Video.MovRead`) with the Animation codec (`PILean.Video.QtRle`,
`PILean.Video.QtRleRead`), with PNG samples or with no compression. `Animation.toMov`
(`PILean.Video.Animation`) writes an animation.
-/
