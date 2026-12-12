/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Video.QtRleRead
import PILean.Video.Mov

/-! # stub -/

namespace PILean.Video

open PILean.Anim

/-- stub -/
structure MovInfo where
  /-- stub -/
  codec : Codec
  /-- stub -/
  width : Nat
  /-- stub -/
  height : Nat
  /-- stub -/
  depth : Nat
  /-- stub -/
  timeScale : Nat
  /-- stub -/
  durations : Array Nat
  /-- stub -/
  sizes : Array Nat
  /-- stub -/
  offsets : Array Nat
  /-- stub -/
  keys : Array Bool
  /-- stub -/
  movieTimeScale : Nat
  /-- stub -/
  movieDuration : Nat
  /-- stub -/
  tracks : Nat
deriving Repr, Inhabited

/-- stub -/
def readMovInfo (_bytes : ByteArray) (_lim : Limits := {}) : Except AnimError MovInfo :=
  throw (.unsupported "not written")

/-- stub -/
def readMov (_bytes : ByteArray) (_lim : Limits := {}) : Except AnimError FrameSeq :=
  throw (.unsupported "not written")

end PILean.Video
