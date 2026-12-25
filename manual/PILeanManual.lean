/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanVersoManual
import PILeanManual.Meta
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
open PILeanManual

#doc (Manual) "PILean" =>
%%%
tag := "pilean"
authors := ["Eric Vergo", "Claude (Anthropic)"]
%%%

PILean is a drawing and animation library for mathematics. It is written in Lean 4. You write a
picture as a Lean value, and PILean writes the files: SVG, PDF and PNG, and for an animation also a
page for the web, GIF, video and slides. Each picture has a light theme and a dark theme. The labels
are LaTeX.

::::pictures

:::figure PILeanManual.Plots.band (alt := "A wavy middle line that rises from 2 to about 3, inside a shaded band that widens from 0.8 to 1.8 across. A horizontal reference line at 3 is labeled 'threshold'.")
A mean and a band ({ref "plots"}[Plots])
:::

:::figure PILeanManual.TopologyGuide.knots (alt := "Three knot diagrams in a row: the trefoil with three crossings, the figure-eight knot with four crossings and an arrow, and in blue the knot 6₂ with six crossings. At each crossing the strand below has a gap.")
Three knots ({ref "topology"}[Knots, Surfaces and Complexes])
:::

:::figure ConstructionsGuide.ninePoint (alt := "A triangle A B C with its three altitudes, which meet at H. A blue circle goes through nine points: the middle of each side, the foot of each altitude, and the middle between H and each vertex.")
The nine-point circle ({ref "constructions"}[Constructions of Plane Geometry])
:::

:::figure HyperbolicGuide.modularDisk (alt := "The same triangles in the disk. The modular domain is a blue triangle with one vertex on the right side of the boundary, and the triangles become smaller near the boundary.")
The modular tiling ({ref "hyperbolic-plane"}[The Hyperbolic Plane])
:::

:::figure PILeanManual.AlgebraPicturesGuide.roots (alt := "Two systems of arrows from a point. The system A2 has six arrows of one length and two orange points, the fundamental weights. The system G2 has six short and six long arrows. In each system the dominant chamber is blue and the lines of the reflections are dashed.")
Two root systems ({ref "algebra-pictures"}[Roots, Strings and Spectral Sequences])
:::

:::figure PILeanManual.Start.pythagoras (alt := "A large square with four blue right triangles in its corners. The free area in the middle is a square with the label c². Three triangles move, and then the free area is two squares with the labels a² and b².")
A theorem as an animation ({ref "getting-started"}[Getting Started])
:::

::::

Coordinates can be exact. Thus Lean can check what a picture says. For example, a theorem can say
that a point is on a circle, or that a drawing has exactly the edges of a graph. An optional package
draws the objects of Mathlib ({ref "mathlib-objects"}[Drawing Mathlib Objects]).

# What Can I Draw?
%%%
tag := "what-can-i-draw"
%%%

* *All fields*: points, arrows, regions, nodes and labels ({ref "pictures"}[Pictures]), and many
  figures in one picture ({ref "panels"}[Several Figures in One Picture]).
* *Analysis*: graphs of functions, bands, scatter plots, bars, histograms and logarithmic axes
  ({ref "plots"}[Plots]), and zeros and poles ({ref "number-theory"}[Analysis and Number Theory]).
* *Geometry*: triangles, circles, tangents, inversions and conics
  ({ref "constructions"}[Constructions of Plane Geometry]), convex hulls and Voronoi diagrams
  ({ref "computational-geometry"}[Computational Geometry]), and
  {ref "hyperbolic-plane"}[the hyperbolic plane].
* *Topology*: knots, braids, surfaces, cobordisms, coverings and simplicial complexes
  ({ref "topology"}[Knots, Surfaces and Complexes]).
* *Algebra and categories*: commutative diagrams, Cayley tables and quivers
  ({ref "algebra"}[Algebra and Categories]), Dynkin diagrams, root systems, string diagrams and
  spectral sequences ({ref "algebra-pictures"}[Roots, Strings and Spectral Sequences]).
* *Combinatorics*: orders, Young diagrams, permutations, trees and lattice paths
  ({ref "combinatorics"}[Combinatorics and Order]), and {ref "graphs"}[graphs with their layouts].
* *Number theory*: sequences, sieves, spirals and lattices
  ({ref "number-theory"}[Analysis and Number Theory]).
* *Logic and computer science*: matrices, proof trees, syntax trees, automata and sorting networks
  ({ref "logic-pictures"}[Matrices, Proofs and Machines]).
* *Animations*: {ref "scenes"}[scenes] for all these pictures.
* *Objects of Mathlib*: a Cartan matrix, a `SimpleGraph`, the subgroups of a group, a `DFA`, a triangle
  and many others, in one call and with a theorem ({ref "mathlib-objects"}[Drawing Mathlib Objects]).

# What Is Not There
%%%
tag := "not-there"
%%%

PILean is a prototype. Names and defaults can change. These tools are planned, and PILean does not
have them now:

* contour lines, implicit curves, heat maps, and fields of vectors or slopes
* box plots and density curves
* a preview in the editor
* export to TikZ
* text that a reader can select in a PDF file. The labels are outlines.

PILean does not draw three-dimensional pictures. {ref "range"}[The range] compares PILean with
TikZ, pgfplots, tikz-cd, tkz-euclide and Manim, one capability in each row.

# About This Manual
%%%
tag := "about-manual"
%%%

This manual is also a Lean program. When the manual is built, Lean elaborates its examples, and
the build makes its printed results and its pictures. Each chapter shows the lines that start a
file, and a test compiles the code of each chapter as a reader copies it. The API reference comes
from the docstrings of the library.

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
