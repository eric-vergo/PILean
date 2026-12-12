/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Frames

/-! # stub -/

namespace PILean.Video.QtRle

open PILean.Anim in
/-- stub -/
def decodeFrame (_canvas : ByteArray) (_w _h _depth : Nat) (_sample : ByteArray) :
    Except AnimError ByteArray := throw (.unsupported "not written")

end PILean.Video.QtRle
