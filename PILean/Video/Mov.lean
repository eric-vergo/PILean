/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Video.QtRle
import PILean.Png

/-! # stub -/

namespace PILean

namespace Video

open Anim

/-- stub -/
inductive Codec where
  /-- stub -/
  | animation
  /-- stub -/
  | png
deriving BEq, Repr, Inhabited, DecidableEq

/-- stub -/
structure Options where
  /-- stub -/
  keyInterval : Nat := 60
  /-- stub -/
  pngLevel : Nat := 6
  /-- stub -/
  wideOffsets : Bool := false
deriving Repr, Inhabited

/-- stub -/
def timeScale (_delays : Array (Nat × Nat)) : Nat := 0

/-- stub -/
structure Writer where
  /-- stub -/
  width : Nat

/-- stub -/
def Writer.new (_width _height : Nat) (_codec : Codec := .animation) (_alpha : Bool := false)
    (_opts : Options := {}) : Except AnimError Writer := throw (.unsupported "not written")

/-- stub -/
def Writer.push (_w : Writer) (_im : Image) (_delay : Nat × Nat) : Except AnimError Writer :=
  throw (.unsupported "not written")

/-- stub -/
def Writer.finish (_w : Writer) : Except AnimError ByteArray := throw (.unsupported "not written")

end Video

/-- stub -/
def FrameSeq.toMov (_s : FrameSeq) (_codec : Video.Codec := .animation) (_alpha : Bool := false)
    (_opts : Video.Options := {}) : Except Anim.AnimError ByteArray :=
  throw (.unsupported "not written")

end PILean
