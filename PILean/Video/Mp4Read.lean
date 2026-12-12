/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILean.Video.MovRead
import PILean.Video.H264.Read
import PILean.Video.H264.Color

/-! # The MP4 reader (interface) -/

namespace PILean.Video

open Anim

/-- What the tables of an MP4 file say about its video track. -/
structure Mp4Info where
  /-- Width. -/
  width : Nat
  /-- Height. -/
  height : Nat
  /-- Time scale. -/
  timeScale : Nat
  /-- Durations. -/
  durations : Array Nat
  /-- Sizes. -/
  sizes : Array Nat
  /-- Key frames. -/
  keys : Array Bool
deriving Repr, Inhabited

/-- The tables of an MP4 file. -/
def readMp4Info (_bytes : ByteArray) (_lim : Limits := defaultLimits) :
    Except AnimError Mp4Info := throw (.unsupported "not yet")

/-- The Y′CbCr frames of an MP4 file and the decoder's counts. -/
def readMp4Ycc (_bytes : ByteArray) (_lim : Limits := defaultLimits) :
    Except AnimError (Array ByteArray × H264.Stats) := throw (.unsupported "not yet")

/-- The frames of an MP4 file as RGBA. -/
def readMp4 (_bytes : ByteArray) (_lim : Limits := defaultLimits) :
    Except AnimError FrameSeq := throw (.unsupported "not yet")

end PILean.Video
