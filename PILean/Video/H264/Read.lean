/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILean.Anim.Frames
import PILean.Video.H264.Tables

/-! # The H.264 decoder (interface) -/

namespace PILean.Video.H264

/-- The counts of macroblock types and modes that the decoder met. -/
structure Stats where
  /-- `I_PCM` macroblocks. -/
  pcm : Nat := 0
  /-- `Intra_16x16` macroblocks by mode. -/
  intra16 : Array Nat := Array.replicate 4 0
  /-- `Intra_4x4` blocks by mode. -/
  intra4 : Array Nat := Array.replicate 9 0
  /-- `P_L0_16x16` macroblocks. -/
  inter : Nat := 0
  /-- `P_Skip` macroblocks. -/
  skip : Nat := 0
deriving BEq, Repr, Inhabited

/-- The entry of a code table that the first bits of `bits` (32 bits, the first in the high
bit) begin with: its index and its length. -/
def readCodeOf (_lens _codes : Array Nat) (_bits : Nat) : Option (Nat × Nat) := none

end PILean.Video.H264
