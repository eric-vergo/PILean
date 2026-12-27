/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanTest.Motion
import PILeanTest.MotionPanels

/-!
# Motions in the gallery's build

The three golden motions of `PILeanTest.Motion` and the golden picture of panels of
`PILeanTest.MotionPanels` as figures of the gallery's build (`lake exe pilean-build`), each marked
`@[figure illustration]`.
-/

namespace PILeanTest.MotionFigures

open PILean PILean.Plane PILeanTest.MotionChecks

/-- One point turned a quarter about the origin, then an idle step. -/
@[figure illustration] def turn : Motion := turnMotion

/-- A point turned about two centres in turn, with a rigid body, a point that appears and one that
slides. -/
@[figure illustration] def twoCentres : Motion := twoCentresMotion

/-- A disk turned a fifth about an outside centre. -/
@[figure illustration] def fifth : Motion := fifthMotion

/-- The golden picture of two panels on one clock (`PILeanTest.MotionPanels`), with its narrow
rendition. -/
@[figure illustration] def panels : MotionPanels := PILeanTest.MotionPanelsChecks.framesPanels

end PILeanTest.MotionFigures
