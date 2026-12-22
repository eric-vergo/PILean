/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Bake
import PILean.Video.Mov
import PILean.Video.Mp4

/-!
# Scenes as video

`Scene.toMov` writes a scene as a QuickTime movie with exact frames, and `Scene.toMp4` as an MP4
file of H.264, the player copy. Frame `i` is the image of `Scene.Plan.frame i`, shown for
`1 / fps` seconds. Each frame is given to the writer as soon as it is drawn (`Video.Writer`,
`Video.Mp4Writer`), so the memory in use is the samples made until now, the finished frames of
the tasks that are running (at most `Scene.windowBytes`) and the canvases of those tasks (the
section "Bounds" of `PILean.Scene.Bake`), not all frames. The samples are bounded by
`Scene.BakeOptions.maxBytes`.

The files store no loop count, so a player loops them or not, as its user chooses, whatever the
loop of the scene is. The loop decides the frames: `Scene.frameTimes` and the seam of a crossfade.

What each file keeps, and which players have been tried, is stated at `FrameSeq.toMov` and
`FrameSeq.toMp4` and in `docs/DESIGN.md`.

## Main definitions

* `Scene.toMov`, `Scene.toMp4`.
-/

namespace PILean.Scene

open PILean.Picture

variable {K : Type} [Scalar K] [Approx K] [DecidableEq K] (s : Scene K)

/-- The text of an error of a video writer. -/
private def animError {α : Type} : Except Anim.AnimError α → Except String α
  | .ok a => .ok a
  | .error e => .error e.toString

/-- The scene as a QuickTime movie (`.mov`): see `FrameSeq.toMov`. With `alpha` the samples store
alpha; a movie with a clear ground needs `alpha` and `BakeOptions.background := false`. The codec
`raw` needs a width that is a multiple of 8. -/
def toMov (opts : BakeOptions := {}) (codec : Video.Codec := .animation) (alpha : Bool := false)
    (video : Video.Options := {}) : Except String ByteArray := do
  let p ← s.plan opts
  let w ← animError (Video.Writer.new p.width p.height codec alpha video)
  let w ← p.foldFrames (m := Except String) w fun w _ im => do
    let w ← animError (w.push im p.delay)
    if w.bytes > opts.maxBytes then throw s!"the samples have more than {opts.maxBytes} bytes"
    return w
  animError w.finish

/-- The scene as an MP4 file (`.mp4`) of H.264 High 4:4:4 Predictive, the player copy: see
`FrameSeq.toMp4` for what it keeps and what is known of players. The frames must be opaque, so
`BakeOptions.background` must be true. -/
def toMp4 (opts : BakeOptions := {}) (video : Video.Mp4Options := {}) :
    Except String ByteArray := do
  let p ← s.plan opts
  let w ← animError (Video.Mp4Writer.new p.width p.height video)
  let w ← p.foldFrames (m := Except String) w fun w _ im => do
    let w ← animError (w.push im p.delay)
    if w.bytes > opts.maxBytes then throw s!"the samples have more than {opts.maxBytes} bytes"
    return w
  animError w.finish

end PILean.Scene
