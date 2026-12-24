/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Color
import PILean.Geometry
import PILean.Outline
import PILean.Sort
import PILean.Svg
import PILean.Svg.Inert
import PILean.Png
import PILean.Pdf.Object
import PILean.Pdf.Write
import PILean.Pdf.Read
import PILean.Pdf.Check
import PILean.Pdf.Figures
import PILean.Anim
import PILean.Video
import PILean.Text.Engine
import PILean.Text.TeX
import PILean.Style
import PILean.Canvas
import PILean.Image.Basic
import PILean.Image.Ops
import PILean.Image.Proofs
import PILean.Exact
import PILean.Plot.Ticks
import PILean.Plot.Scale
import PILean.Plot.Sample
import PILean.CheckLevel
import PILean.Plot.Figure
import PILean.Plot.Check
import PILean.Plot.Proofs
import PILean.Plot.Exact
import PILean.Plane.Basic
import PILean.Plane.Frame
import PILean.Plane.Draw
import PILean.Plane.Check
import PILean.Plane.Render
import PILean.Plane
import PILean.Exact.Plane
import PILean.Exact.Algebraic
import PILean.Exact.Spec
import PILean.Exact.RealCyc
import PILean.Explorer
import PILean.Plane.Graph
import PILean.Plane.Motion
import PILean.Plane.MotionPlan
import PILean.Plane.MotionOutput
import PILean.Plane.MotionPanels
import PILean.Path.Morph
import PILean.Path.Tween
import PILean.Diagram.Basic
import PILean.Diagram.Graph
import PILean.Diagram.Hasse
import PILean.Diagram.Young
import PILean.Diagram.Perm
import PILean.Diagram.Path
import PILean.Diagram.Tree
import PILean.Diagram.SetSystem
import PILean.Diagram.CommDiagram
import PILean.Diagram.Group
import PILean.Diagram.Quiver
import PILean.Diagram.Sequence
import PILean.Diagram.Lattice
import PILean.Diagram.ZeroPole
import PILean.Raster.DomainColouring
import PILean.Graph.Fixed
import PILean.Graph.Model
import PILean.Graph.Layout
import PILean.Graph.Layering
import PILean.Graph.Ordering
import PILean.Graph.Compound
import PILean.Graph.Coordinates
import PILean.Graph.Route
import PILean.Graph.Nested
import PILean.Graph.Channel
import PILean.Graph.Bundle
import PILean.Graph.Layered
import PILean.Graph.Pack
import PILean.Graph.Web
import PILean.Graph.Simple
import PILean.Graph.Draw
import PILean.Graph.Check
import PILean.Graph.Dot
import PILean.Graph.Proofs
import PILean.Graph.Spec
import PILean.Graph.Straight
import PILean.Graph.Stress
import PILean.Graph.Planar
import PILean.Raster.Coverage
import PILean.Raster.Canvas
import PILean.Raster.Stroke
import PILean.Raster.Draw
import PILean.Raster.Blur
import PILean.Raster.SvgRender
import PILean.Panel.Basic
import PILean.Panel.CommDiagram
import PILean.Panel.CommGrid
import PILean.Panel.CommProofs
import PILean.Panel.CommRoute
import PILean.Panel.CommText
import PILean.Panel.Crowded
import PILean.Panel.Diagram
import PILean.Panel.Drawn
import PILean.Panel.Number
import PILean.Euclid
import PILean.Euclid.Circle
import PILean.Euclid.Conic
import PILean.Euclid.Draw
import PILean.Euclid.Field
import PILean.Euclid.Line
import PILean.Euclid.Proofs
import PILean.Euclid.Triangle
import PILean.Euclid.TriangleProofs
import PILean.CompGeom
import PILean.CompGeom.Convex
import PILean.CompGeom.Delaunay
import PILean.CompGeom.Draw
import PILean.CompGeom.Newton
import PILean.CompGeom.Voronoi
import PILean.Hyperbolic
import PILean.Hyperbolic.Disk
import PILean.Hyperbolic.Modular
import PILean.Hyperbolic.Proofs
import PILean.Hyperbolic.UHP
import PILean.Axes
import PILean.Axes.Basic
import PILean.Axes.Faithful
import PILean.Axes.Map
import PILean.Axes.Proofs
import PILean.Axes.Sample
import PILean.Axes.Series
import PILean.Panel.Graph
import PILean.Scene
import PILean.Scene.Basic
import PILean.Scene.Build
import PILean.Scene.Clip
import PILean.Scene.Effect
import PILean.Scene.Near
import PILean.Scene.Number
import PILean.Scene.Proofs
import PILean.Scene.Rate
import PILean.Scene.Semantics
import PILean.Scene.Bake
import PILean.Scene.Video
import PILean.Scene.Slides
import PILean.Raster.Redraw
import PILean.Raster.Proofs
import PILean.Compositor.Pixel
import PILean.Compositor.Span
import PILean.Compositor.Draw
import PILean.Compositor.Proofs
import PILean.Trust.Sha256
import PILean.Trust.Sha256Proofs
import PILean.Trust.Provenance
import PILean.Trust.Figure
import PILean.Trust.Motion
import PILean.Trust.SceneFigure
import PILean.Trust.Fingerprint
import PILean.Trust.Json
import PILean.Trust.Manifest
import PILean.Trust.Build
import PILean.Trust.Files
import PILean.Trust.Verify
import PILean.Version
import PILean.Picture
import PILean.Picture.Basic
import PILean.Picture.Boolean
import PILean.Picture.Build
import PILean.Picture.Faithful
import PILean.Picture.Floating
import PILean.Picture.Geometry
import PILean.Picture.Lawful
import PILean.Picture.Length
import PILean.Picture.Marks
import PILean.Picture.Meet
import PILean.Picture.Name
import PILean.Picture.Page
import PILean.Picture.Resolve
import PILean.Picture.Scalar
import PILean.Picture.Style
import PILean.Panel.Plane
import PILean.Algebra
import PILean.Algebra.Basic
import PILean.Algebra.Cartan
import PILean.Algebra.Coxeter
import PILean.Algebra.Dynkin
import PILean.Algebra.IndexLattice
import PILean.Algebra.RootSystem
import PILean.Algebra.SpectralScene
import PILean.Algebra.SpectralSequence
import PILean.Algebra.StringDiagram
import PILean.Algebra.Subgroup
import PILean.Algebra.Weights
import PILean.Logic
import PILean.Logic.Automaton
import PILean.Logic.Basic
import PILean.Logic.Derivation
import PILean.Logic.Natural
import PILean.Logic.Order
import PILean.Logic.RowOp
import PILean.Logic.Sorting
import PILean.Logic.SyntaxTree
import PILean.Logic.Table
import PILean.Logic.Venn
import PILean.Topology
import PILean.Topology.Basic
import PILean.Topology.Braid
import PILean.Topology.Cobordism
import PILean.Topology.Complex
import PILean.Topology.Covering
import PILean.Topology.KnotTable
import PILean.Topology.Laurent
import PILean.Topology.Link
import PILean.Topology.Polygon
import PILean.Topology.Reidemeister
import PILean.Topology.Surface
import PILean.Picture.TeXParts

/-!
# PILean

An image library written only in Lean. It has these parts:

* colors, geometry, paths and images
* a rasterizer with paints and compositing
* a compositor of display lists into BGRA pixel buffers (`PILean.Compositor`)
* writers for SVG, PNG, PDF, animated PNG, GIF, QuickTime and MP4
* pictures with exact coordinates and named elements (`PILean.Picture`), several figures in one
  picture (`PILean.Panel`, `PILean.Axes`), and animations as values (`PILean.Scene`)
* plots, plane figures and graphs
* constructions of plane geometry (`PILean.Euclid`), computational geometry (`PILean.CompGeom`) and
  the hyperbolic plane (`PILean.Hyperbolic`)
* diagrams of combinatorial objects and orders, drawn from their data (`PILean.Diagram`)
* knots, braids, surfaces, cobordisms, coverings and simplicial complexes as elements of a picture
  (`PILean.Topology`)
* Dynkin diagrams, Coxeter diagrams, root systems, string diagrams, lattices of subgroups and of fields, and spectral
  sequences as elements of a picture (`PILean.Algebra`)
* matrices, eliminations, derivations, syntax trees, automata, sorting networks and Venn diagrams as
  elements of a picture (`PILean.Logic`).

Refer to `README.md` and `docs/DESIGN.md`.
-/
