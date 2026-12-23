/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.Examples
import PILeanTest.Diagrams
import PILeanTest.AlgebraDiagrams
import PILeanTest.NumberDiagrams
import PILeanTest.Explorers
import PILeanTest.ComplexDiagrams
import PILeanTest.MotionFigures
import PILeanTest.TopologyPictures
import PILeanTest.AlgebraPictures
import PILeanTest.LogicPictures
import PILean.Trust.Build

/-!
# `pilean-build` for the gallery

`lake exe pilean-build [--out DIR] [--repo URL] [--commit SHA] [--check] [--require-standing]`
renders the gallery figures that have the attribute `figure` (see `PILean.Trust.Attr`), the
combinatorial diagrams of `PILeanTest.Diagrams` and the diagrams of algebra of
`PILeanTest.AlgebraDiagrams`, the plots and lattices of `PILeanTest.NumberDiagrams`, the motions
of `PILeanTest.MotionFigures` and the pictures of `PILeanTest.TopologyPictures`,
`PILeanTest.AlgebraPictures` and `PILeanTest.LogicPictures` among them, into a
directory and writes the manifest, or checks a directory against what the build produces. Exit
status 0, 1 if a file is stale, missing or extra or a figure cannot be rendered, 2 on a wrong
command line.
-/

-- `figures%` checks the link of each figure of the gallery again in this one declaration, so the
-- limit is on their sum
set_option maxHeartbeats 4000000 in
/-- The driver: the tagged figures of the library's gallery. -/
def main (args : List String) : IO UInt32 := PILean.Trust.buildMain figures% args
