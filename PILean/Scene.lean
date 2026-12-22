/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Rate
import PILean.Scene.Basic
import PILean.Scene.Clip
import PILean.Scene.Near
import PILean.Scene.Effect
import PILean.Scene.Semantics
import PILean.Scene.Number
import PILean.Scene.Build
import PILean.Scene.Track
import PILean.Scene.Drawn
import PILean.Scene.Web
import PILean.Scene.Bake
import PILean.Scene.Video
import PILean.Scene.Slides

/-!
# The scene core

One model of animation over the picture core: a scene is a stage of named elements and a play of
clips with exact rational times, and `Scene.at` is its picture at each rational time. This module
gives all of it with one import.

## Main definitions

* `Scene`, `Scene.Clip`, `Scene.Act`, `Scene.Rate`: the data (`PILean.Scene.Basic`, `Rate`).
* `Clip.dur`, `Clip.cues`, `Clip.reverse`, `Clip.during`, `Clip.rate`: times and combinators
  (`PILean.Scene.Clip`).
* `Scene.at`, `Scene.stateAt`, `Scene.poseAt`, `Scene.problems`, `Scene.table`,
  `Scene.standingAt`: the denotation and what it claims (`PILean.Scene.Semantics`).
* `Scene.cameraAt`, `Scene.centerAt`, `Scene.Trail`: the camera, the center of an object, and trails
  (`PILean.Scene.Semantics`, `Basic`); `Scene.Near`: rational values near numbers that the field
  does not hold; `Scene.Effect`: what an effect draws (`PILean.Scene.Effect`).
* `Scene.number`, `Scene.readout`: displayed numbers (`PILean.Scene.Number`).
* `create`, `fadeIn`, `slide`, `turnAbout`, `paint`, `seq`, `together`, `lagged`, …: the surface
  (`PILean.Scene.Build`).
* `Scene.web`, `Scene.WebData`, `Scene.WebOptions`: the scene as one animated SVG file, with its
  pause points and stills (`PILean.Scene.Web`).
* `Scene.toGif`, `Scene.toApng`, `Scene.writePngs`, `Scene.toMov`, `Scene.toMp4`,
  `Scene.toSlides`: the files of a scene (`PILean.Scene.Bake`, `Video`, `Slides`), written from
  `Scene.at` at the frame times or at the pause points.
* `PILean.Scene.Proofs`: what is proved of every scene.
-/
