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

Video written and read in Lean. The exact archive: QuickTime files (`PILean.Video.Mov`,
`PILean.Video.MovRead`) with the Animation codec (`PILean.Video.QtRle`,
`PILean.Video.QtRleRead`), with PNG samples or with no compression. The player copy: MP4 files
(`PILean.Video.Mp4`, `PILean.Video.Mp4Read`) of H.264 (`PILean.Video.H264.Encode`,
`PILean.Video.H264.Read`), lossless in Y′CbCr of ITU-R BT.709 (`PILean.Video.H264.Color`); the
conversion from RGB is the only loss.
`Animation.toMov` and `Animation.toMp4` (`PILean.Video.Animation`) write an animation.
-/
