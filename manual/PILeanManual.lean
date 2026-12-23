/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanVersoManual
import PILeanManual.GettingStarted
import PILeanManual.Guide
import PILeanManual.Trust
import PILeanManual.Api
import PILeanManual.Range
import PILeanManual.Licences

/-!
# PILean's manual

The root of the manual: getting started, the guide, trust and proofs, the API reference, the
checklist of the TikZ and Manim range and the list of figures. `Main.lean` generates it.
-/

open Verso.Genre Manual
open PILeanVerso.Manual

#doc (Manual) "PILean" =>
%%%
tag := "pilean"
authors := ["Eric Vergo", "Claude (Anthropic)"]
%%%

PILean is an image library that is written only in Lean. It has the role in Lean that Pillow has
in Python. PILean has these parts:

* colors, geometry and vector paths
* a canvas for drawings
* writers for SVG, PNG, PDF, GIF and video
* plots, and graphs of nodes and edges
* pictures of geometry, algebra and topology, with exact coordinates
* animations
* a trust layer that connects each image to the Lean that made it.

This manual is also a Lean program. When the manual is built, Lean elaborates its examples, and
the build makes its printed results and its pictures. The API reference comes from the
docstrings of the library.

The prose of this manual and the docstrings on its API pages use ASD-STE100 Simplified
Technical English, with American spelling. Code, commands, file names, identifiers and quoted
text do not change.

{include 1 PILeanManual.GettingStarted}

{include 1 PILeanManual.Guide}

{include 1 PILeanManual.Trust}

{include 1 PILeanManual.Api}

{include 1 PILeanManual.Range}

{include 1 PILeanManual.Licences}

{figure_list}
