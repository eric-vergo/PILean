/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Animation
import PILean.Video.Mov

/-!
# Animations as video

`Animation.toMov` writes an animation as a QuickTime movie with exact frames, beside
`Animation.toApng` and `Animation.toGif`.

## Main definitions

* `Animation.toMov`: the QuickTime file of an animation.

## Implementation notes

The frames are drawn and stored one at a time (`Video.Writer`). Thus the memory in use is the
samples made until now and one frame, not all frames.
-/

namespace PILean.Animation

/-- The animation as a QuickTime movie (`.mov`) with exact frames: see `FrameSeq.toMov`. Frame
`i` is the drawing at the time `i / fps`, and it is shown for `1 / fps` seconds. The frames are
drawn and stored one at a time, so the frames are never all in memory. -/
def toMov (a : Animation) (codec : Video.Codec := .animation) (alpha : Bool := false)
    (opts : Video.Options := {}) : Except Anim.AnimError ByteArray := do
  let mut w ← Video.Writer.new a.width a.height codec alpha opts
  for i in [0:a.frameCount] do
    w ← w.push (a.image i) (1, max a.fps 1)
  w.finish

end PILean.Animation
