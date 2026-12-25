/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.ApiMeta
import PILeanManual.ApiCoverage
import PILeanManual.Api.PILean
import PILeanManual.Api.PILean.Algebra
import PILeanManual.Api.PILean.Algebra.Basic
import PILeanManual.Api.PILean.Algebra.Cartan
import PILeanManual.Api.PILean.Algebra.Coxeter
import PILeanManual.Api.PILean.Algebra.Dynkin
import PILeanManual.Api.PILean.Algebra.IndexLattice
import PILeanManual.Api.PILean.Algebra.RootSystem
import PILeanManual.Api.PILean.Algebra.SpectralScene
import PILeanManual.Api.PILean.Algebra.SpectralSequence
import PILeanManual.Api.PILean.Algebra.StringDiagram
import PILeanManual.Api.PILean.Algebra.Subgroup
import PILeanManual.Api.PILean.Algebra.Weights
import PILeanManual.Api.PILean.Anim
import PILeanManual.Api.PILean.Anim.Animation
import PILeanManual.Api.PILean.Anim.Apng
import PILeanManual.Api.PILean.Anim.ApngRead
import PILeanManual.Api.PILean.Anim.Compose
import PILeanManual.Api.PILean.Anim.Frames
import PILeanManual.Api.PILean.Anim.Gif
import PILeanManual.Api.PILean.Anim.GifRead
import PILeanManual.Api.PILean.Anim.Lzw
import PILeanManual.Api.PILean.Anim.Proofs
import PILeanManual.Api.PILean.Anim.Quantize
import PILeanManual.Api.PILean.Anim.Smil
import PILeanManual.Api.PILean.Anim.SmilEval
import PILeanManual.Api.PILean.Anim.SmilProofs
import PILeanManual.Api.PILean.Anim.Timeline
import PILeanManual.Api.PILean.Anim.TimelineProofs
import PILeanManual.Api.PILean.Axes
import PILeanManual.Api.PILean.Axes.Basic
import PILeanManual.Api.PILean.Axes.Faithful
import PILeanManual.Api.PILean.Axes.Map
import PILeanManual.Api.PILean.Axes.Proofs
import PILeanManual.Api.PILean.Axes.Sample
import PILeanManual.Api.PILean.Axes.Series
import PILeanManual.Api.PILean.Canvas
import PILeanManual.Api.PILean.CheckLevel
import PILeanManual.Api.PILean.Color
import PILeanManual.Api.PILean.CompGeom
import PILeanManual.Api.PILean.CompGeom.Convex
import PILeanManual.Api.PILean.CompGeom.Delaunay
import PILeanManual.Api.PILean.CompGeom.Draw
import PILeanManual.Api.PILean.CompGeom.Newton
import PILeanManual.Api.PILean.CompGeom.Voronoi
import PILeanManual.Api.PILean.Compositor.Draw
import PILeanManual.Api.PILean.Compositor.Pixel
import PILeanManual.Api.PILean.Compositor.Proofs
import PILeanManual.Api.PILean.Compositor.Span
import PILeanManual.Api.PILean.Diagram.Basic
import PILeanManual.Api.PILean.Diagram.CommDiagram
import PILeanManual.Api.PILean.Diagram.Graph
import PILeanManual.Api.PILean.Diagram.Group
import PILeanManual.Api.PILean.Diagram.Hasse
import PILeanManual.Api.PILean.Diagram.Lattice
import PILeanManual.Api.PILean.Diagram.Path
import PILeanManual.Api.PILean.Diagram.Perm
import PILeanManual.Api.PILean.Diagram.Quiver
import PILeanManual.Api.PILean.Diagram.Sequence
import PILeanManual.Api.PILean.Diagram.SetSystem
import PILeanManual.Api.PILean.Diagram.Tree
import PILeanManual.Api.PILean.Diagram.Young
import PILeanManual.Api.PILean.Diagram.ZeroPole
import PILeanManual.Api.PILean.Euclid
import PILeanManual.Api.PILean.Euclid.Circle
import PILeanManual.Api.PILean.Euclid.Conic
import PILeanManual.Api.PILean.Euclid.Draw
import PILeanManual.Api.PILean.Euclid.Field
import PILeanManual.Api.PILean.Euclid.Line
import PILeanManual.Api.PILean.Euclid.Proofs
import PILeanManual.Api.PILean.Euclid.Triangle
import PILeanManual.Api.PILean.Euclid.TriangleProofs
import PILeanManual.Api.PILean.Exact
import PILeanManual.Api.PILean.Exact.Algebraic
import PILeanManual.Api.PILean.Exact.Plane
import PILeanManual.Api.PILean.Exact.RealCyc
import PILeanManual.Api.PILean.Exact.Spec
import PILeanManual.Api.PILean.Explorer
import PILeanManual.Api.PILean.Geometry
import PILeanManual.Api.PILean.Graph.Bundle
import PILeanManual.Api.PILean.Graph.Channel
import PILeanManual.Api.PILean.Graph.Check
import PILeanManual.Api.PILean.Graph.Compound
import PILeanManual.Api.PILean.Graph.Coordinates
import PILeanManual.Api.PILean.Graph.Dot
import PILeanManual.Api.PILean.Graph.Draw
import PILeanManual.Api.PILean.Graph.Fixed
import PILeanManual.Api.PILean.Graph.Layered
import PILeanManual.Api.PILean.Graph.Layering
import PILeanManual.Api.PILean.Graph.Layout
import PILeanManual.Api.PILean.Graph.Model
import PILeanManual.Api.PILean.Graph.Nested
import PILeanManual.Api.PILean.Graph.Ordering
import PILeanManual.Api.PILean.Graph.Pack
import PILeanManual.Api.PILean.Graph.Planar
import PILeanManual.Api.PILean.Graph.Proofs
import PILeanManual.Api.PILean.Graph.Route
import PILeanManual.Api.PILean.Graph.Simple
import PILeanManual.Api.PILean.Graph.Simplex
import PILeanManual.Api.PILean.Graph.Spec
import PILeanManual.Api.PILean.Graph.Straight
import PILeanManual.Api.PILean.Graph.Stress
import PILeanManual.Api.PILean.Graph.Web
import PILeanManual.Api.PILean.Hyperbolic
import PILeanManual.Api.PILean.Hyperbolic.Disk
import PILeanManual.Api.PILean.Hyperbolic.Modular
import PILeanManual.Api.PILean.Hyperbolic.Proofs
import PILeanManual.Api.PILean.Hyperbolic.UHP
import PILeanManual.Api.PILean.Image.Basic
import PILeanManual.Api.PILean.Image.Ops
import PILeanManual.Api.PILean.Image.Proofs
import PILeanManual.Api.PILean.Logic
import PILeanManual.Api.PILean.Logic.Automaton
import PILeanManual.Api.PILean.Logic.Basic
import PILeanManual.Api.PILean.Logic.Derivation
import PILeanManual.Api.PILean.Logic.Natural
import PILeanManual.Api.PILean.Logic.Order
import PILeanManual.Api.PILean.Logic.RowOp
import PILeanManual.Api.PILean.Logic.Sorting
import PILeanManual.Api.PILean.Logic.SyntaxTree
import PILeanManual.Api.PILean.Logic.Table
import PILeanManual.Api.PILean.Logic.Venn
import PILeanManual.Api.PILean.Outline
import PILeanManual.Api.PILean.Panel.Basic
import PILeanManual.Api.PILean.Panel.CommDiagram
import PILeanManual.Api.PILean.Panel.CommGrid
import PILeanManual.Api.PILean.Panel.CommProofs
import PILeanManual.Api.PILean.Panel.CommRoute
import PILeanManual.Api.PILean.Panel.CommText
import PILeanManual.Api.PILean.Panel.Crowded
import PILeanManual.Api.PILean.Panel.Diagram
import PILeanManual.Api.PILean.Panel.Drawn
import PILeanManual.Api.PILean.Panel.Graph
import PILeanManual.Api.PILean.Panel.Number
import PILeanManual.Api.PILean.Panel.Plane
import PILeanManual.Api.PILean.Path.Morph
import PILeanManual.Api.PILean.Path.Tween
import PILeanManual.Api.PILean.Pdf.Check
import PILeanManual.Api.PILean.Pdf.Figures
import PILeanManual.Api.PILean.Pdf.Object
import PILeanManual.Api.PILean.Pdf.Read
import PILeanManual.Api.PILean.Pdf.Write
import PILeanManual.Api.PILean.Picture
import PILeanManual.Api.PILean.Picture.Basic
import PILeanManual.Api.PILean.Picture.Boolean
import PILeanManual.Api.PILean.Picture.Build
import PILeanManual.Api.PILean.Picture.Curve
import PILeanManual.Api.PILean.Picture.Decorate
import PILeanManual.Api.PILean.Picture.Faithful
import PILeanManual.Api.PILean.Picture.Floating
import PILeanManual.Api.PILean.Picture.Geometry
import PILeanManual.Api.PILean.Picture.Hiding
import PILeanManual.Api.PILean.Picture.Intersect
import PILeanManual.Api.PILean.Picture.Lawful
import PILeanManual.Api.PILean.Picture.Length
import PILeanManual.Api.PILean.Picture.Marks
import PILeanManual.Api.PILean.Picture.Meet
import PILeanManual.Api.PILean.Picture.Name
import PILeanManual.Api.PILean.Picture.Page
import PILeanManual.Api.PILean.Picture.Pattern
import PILeanManual.Api.PILean.Picture.Place
import PILeanManual.Api.PILean.Picture.Region
import PILeanManual.Api.PILean.Picture.Render
import PILeanManual.Api.PILean.Picture.Resolve
import PILeanManual.Api.PILean.Picture.Scalar
import PILeanManual.Api.PILean.Picture.Style
import PILeanManual.Api.PILean.Picture.TeXParts
import PILeanManual.Api.PILean.Picture.Theme
import PILeanManual.Api.PILean.Picture.Tips
import PILeanManual.Api.PILean.Picture.Visibility
import PILeanManual.Api.PILean.Plane
import PILeanManual.Api.PILean.Plane.Basic
import PILeanManual.Api.PILean.Plane.Check
import PILeanManual.Api.PILean.Plane.Draw
import PILeanManual.Api.PILean.Plane.Frame
import PILeanManual.Api.PILean.Plane.Graph
import PILeanManual.Api.PILean.Plane.Motion
import PILeanManual.Api.PILean.Plane.MotionOutput
import PILeanManual.Api.PILean.Plane.MotionPanels
import PILeanManual.Api.PILean.Plane.MotionPlan
import PILeanManual.Api.PILean.Plane.Render
import PILeanManual.Api.PILean.Plot.Check
import PILeanManual.Api.PILean.Plot.Exact
import PILeanManual.Api.PILean.Plot.Figure
import PILeanManual.Api.PILean.Plot.Proofs
import PILeanManual.Api.PILean.Plot.Sample
import PILeanManual.Api.PILean.Plot.Scale
import PILeanManual.Api.PILean.Plot.Ticks
import PILeanManual.Api.PILean.Png
import PILeanManual.Api.PILean.Png.Checksum
import PILeanManual.Api.PILean.Png.Deflate
import PILeanManual.Api.PILean.Png.Inflate
import PILeanManual.Api.PILean.Png.Proofs
import PILeanManual.Api.PILean.Png.Read
import PILeanManual.Api.PILean.Png.Tables
import PILeanManual.Api.PILean.Png.Types
import PILeanManual.Api.PILean.Png.Write
import PILeanManual.Api.PILean.Raster.Blur
import PILeanManual.Api.PILean.Raster.Canvas
import PILeanManual.Api.PILean.Raster.Coverage
import PILeanManual.Api.PILean.Raster.DomainColouring
import PILeanManual.Api.PILean.Raster.Draw
import PILeanManual.Api.PILean.Raster.Proofs
import PILeanManual.Api.PILean.Raster.Redraw
import PILeanManual.Api.PILean.Raster.SrgbTables
import PILeanManual.Api.PILean.Raster.Stroke
import PILeanManual.Api.PILean.Raster.SvgRender
import PILeanManual.Api.PILean.Scene
import PILeanManual.Api.PILean.Scene.Bake
import PILeanManual.Api.PILean.Scene.Basic
import PILeanManual.Api.PILean.Scene.Build
import PILeanManual.Api.PILean.Scene.Clip
import PILeanManual.Api.PILean.Scene.Drawn
import PILeanManual.Api.PILean.Scene.Effect
import PILeanManual.Api.PILean.Scene.Near
import PILeanManual.Api.PILean.Scene.Number
import PILeanManual.Api.PILean.Scene.Proofs
import PILeanManual.Api.PILean.Scene.Rate
import PILeanManual.Api.PILean.Scene.Semantics
import PILeanManual.Api.PILean.Scene.Slides
import PILeanManual.Api.PILean.Scene.Track
import PILeanManual.Api.PILean.Scene.Video
import PILeanManual.Api.PILean.Scene.Web
import PILeanManual.Api.PILean.Sort
import PILeanManual.Api.PILean.Style
import PILeanManual.Api.PILean.Svg
import PILeanManual.Api.PILean.Svg.Inert
import PILeanManual.Api.PILean.Text.Engine
import PILeanManual.Api.PILean.Text.Lettering
import PILeanManual.Api.PILean.Text.LetteringArrows
import PILeanManual.Api.PILean.Text.LetteringCompose
import PILeanManual.Api.PILean.Text.LetteringGlyphs
import PILeanManual.Api.PILean.Text.LetteringGreek
import PILeanManual.Api.PILean.Text.LetteringLatin
import PILeanManual.Api.PILean.Text.LetteringLower
import PILeanManual.Api.PILean.Text.LetteringMath
import PILeanManual.Api.PILean.Text.LetteringScripts
import PILeanManual.Api.PILean.Text.LetteringSymbols
import PILeanManual.Api.PILean.Text.LetteringTypo
import PILeanManual.Api.PILean.Text.TeX
import PILeanManual.Api.PILean.Text.TeXFull
import PILeanManual.Api.PILean.Text.TeXOutline
import PILeanManual.Api.PILean.Topology
import PILeanManual.Api.PILean.Topology.Basic
import PILeanManual.Api.PILean.Topology.Braid
import PILeanManual.Api.PILean.Topology.Cobordism
import PILeanManual.Api.PILean.Topology.Complex
import PILeanManual.Api.PILean.Topology.Covering
import PILeanManual.Api.PILean.Topology.KnotTable
import PILeanManual.Api.PILean.Topology.Laurent
import PILeanManual.Api.PILean.Topology.Link
import PILeanManual.Api.PILean.Topology.Polygon
import PILeanManual.Api.PILean.Topology.Reidemeister
import PILeanManual.Api.PILean.Topology.Surface
import PILeanManual.Api.PILean.Trust.Attr
import PILeanManual.Api.PILean.Trust.Audit
import PILeanManual.Api.PILean.Trust.AuditOutput
import PILeanManual.Api.PILean.Trust.AuditReplay
import PILeanManual.Api.PILean.Trust.AuditSources
import PILeanManual.Api.PILean.Trust.Build
import PILeanManual.Api.PILean.Trust.Decode
import PILeanManual.Api.PILean.Trust.Figure
import PILeanManual.Api.PILean.Trust.Files
import PILeanManual.Api.PILean.Trust.Fingerprint
import PILeanManual.Api.PILean.Trust.Json
import PILeanManual.Api.PILean.Trust.LeantexBuild
import PILeanManual.Api.PILean.Trust.Manifest
import PILeanManual.Api.PILean.Trust.Motion
import PILeanManual.Api.PILean.Trust.Opacity
import PILeanManual.Api.PILean.Trust.Provenance
import PILeanManual.Api.PILean.Trust.Renderer
import PILeanManual.Api.PILean.Trust.SceneFigure
import PILeanManual.Api.PILean.Trust.Sha256
import PILeanManual.Api.PILean.Trust.Sha256Proofs
import PILeanManual.Api.PILean.Trust.Untrusted
import PILeanManual.Api.PILean.Trust.Verify
import PILeanManual.Api.PILean.Version
import PILeanManual.Api.PILean.Video
import PILeanManual.Api.PILean.Video.Animation
import PILeanManual.Api.PILean.Video.Bytes
import PILeanManual.Api.PILean.Video.H264.Bits
import PILeanManual.Api.PILean.Video.H264.Color
import PILeanManual.Api.PILean.Video.H264.Encode
import PILeanManual.Api.PILean.Video.H264.Read
import PILeanManual.Api.PILean.Video.H264.Tables
import PILeanManual.Api.PILean.Video.Mov
import PILeanManual.Api.PILean.Video.MovRead
import PILeanManual.Api.PILean.Video.Mp4
import PILeanManual.Api.PILean.Video.Mp4Read
import PILeanManual.Api.PILean.Video.QtRle
import PILeanManual.Api.PILean.Video.QtRleRead

-- Written by `lake exe pilean-manual-pages`; `lake test` fails when it is stale.

open Verso.Genre Manual
open PILeanManual

#doc (Manual) "API Reference" =>
%%%
tag := "api"
%%%

The reference has one page for each module of the core. The pages are made from the
docstrings of the library when the manual is built. Each page starts with the documentation
of the module. Then it lists the public declarations of the module in source order
({ref "api-coverage"}[What the Reference Covers] tells which declarations are public).

These are the modules, grouped by their folder:

* *PILean*:
  {ref "api-PILean"}[`PILean`],
  {ref "api-PILean.Canvas"}[`PILean.Canvas`],
  {ref "api-PILean.CheckLevel"}[`PILean.CheckLevel`],
  {ref "api-PILean.Color"}[`PILean.Color`],
  {ref "api-PILean.Explorer"}[`PILean.Explorer`],
  {ref "api-PILean.Geometry"}[`PILean.Geometry`],
  {ref "api-PILean.Outline"}[`PILean.Outline`],
  {ref "api-PILean.Sort"}[`PILean.Sort`],
  {ref "api-PILean.Style"}[`PILean.Style`],
  {ref "api-PILean.Version"}[`PILean.Version`]
* *Algebra*:
  {ref "api-PILean.Algebra"}[`PILean.Algebra`],
  {ref "api-PILean.Algebra.Basic"}[`PILean.Algebra.Basic`],
  {ref "api-PILean.Algebra.Cartan"}[`PILean.Algebra.Cartan`],
  {ref "api-PILean.Algebra.Coxeter"}[`PILean.Algebra.Coxeter`],
  {ref "api-PILean.Algebra.Dynkin"}[`PILean.Algebra.Dynkin`],
  {ref "api-PILean.Algebra.IndexLattice"}[`PILean.Algebra.IndexLattice`],
  {ref "api-PILean.Algebra.RootSystem"}[`PILean.Algebra.RootSystem`],
  {ref "api-PILean.Algebra.SpectralScene"}[`PILean.Algebra.SpectralScene`],
  {ref "api-PILean.Algebra.SpectralSequence"}[`PILean.Algebra.SpectralSequence`],
  {ref "api-PILean.Algebra.StringDiagram"}[`PILean.Algebra.StringDiagram`],
  {ref "api-PILean.Algebra.Subgroup"}[`PILean.Algebra.Subgroup`],
  {ref "api-PILean.Algebra.Weights"}[`PILean.Algebra.Weights`]
* *Anim*:
  {ref "api-PILean.Anim"}[`PILean.Anim`],
  {ref "api-PILean.Anim.Animation"}[`PILean.Anim.Animation`],
  {ref "api-PILean.Anim.Apng"}[`PILean.Anim.Apng`],
  {ref "api-PILean.Anim.ApngRead"}[`PILean.Anim.ApngRead`],
  {ref "api-PILean.Anim.Compose"}[`PILean.Anim.Compose`],
  {ref "api-PILean.Anim.Frames"}[`PILean.Anim.Frames`],
  {ref "api-PILean.Anim.Gif"}[`PILean.Anim.Gif`],
  {ref "api-PILean.Anim.GifRead"}[`PILean.Anim.GifRead`],
  {ref "api-PILean.Anim.Lzw"}[`PILean.Anim.Lzw`],
  {ref "api-PILean.Anim.Proofs"}[`PILean.Anim.Proofs`],
  {ref "api-PILean.Anim.Quantize"}[`PILean.Anim.Quantize`],
  {ref "api-PILean.Anim.Smil"}[`PILean.Anim.Smil`],
  {ref "api-PILean.Anim.SmilEval"}[`PILean.Anim.SmilEval`],
  {ref "api-PILean.Anim.SmilProofs"}[`PILean.Anim.SmilProofs`],
  {ref "api-PILean.Anim.Timeline"}[`PILean.Anim.Timeline`],
  {ref "api-PILean.Anim.TimelineProofs"}[`PILean.Anim.TimelineProofs`]
* *Axes*:
  {ref "api-PILean.Axes"}[`PILean.Axes`],
  {ref "api-PILean.Axes.Basic"}[`PILean.Axes.Basic`],
  {ref "api-PILean.Axes.Faithful"}[`PILean.Axes.Faithful`],
  {ref "api-PILean.Axes.Map"}[`PILean.Axes.Map`],
  {ref "api-PILean.Axes.Proofs"}[`PILean.Axes.Proofs`],
  {ref "api-PILean.Axes.Sample"}[`PILean.Axes.Sample`],
  {ref "api-PILean.Axes.Series"}[`PILean.Axes.Series`]
* *CompGeom*:
  {ref "api-PILean.CompGeom"}[`PILean.CompGeom`],
  {ref "api-PILean.CompGeom.Convex"}[`PILean.CompGeom.Convex`],
  {ref "api-PILean.CompGeom.Delaunay"}[`PILean.CompGeom.Delaunay`],
  {ref "api-PILean.CompGeom.Draw"}[`PILean.CompGeom.Draw`],
  {ref "api-PILean.CompGeom.Newton"}[`PILean.CompGeom.Newton`],
  {ref "api-PILean.CompGeom.Voronoi"}[`PILean.CompGeom.Voronoi`]
* *Compositor*:
  {ref "api-PILean.Compositor.Draw"}[`PILean.Compositor.Draw`],
  {ref "api-PILean.Compositor.Pixel"}[`PILean.Compositor.Pixel`],
  {ref "api-PILean.Compositor.Proofs"}[`PILean.Compositor.Proofs`],
  {ref "api-PILean.Compositor.Span"}[`PILean.Compositor.Span`]
* *Diagram*:
  {ref "api-PILean.Diagram.Basic"}[`PILean.Diagram.Basic`],
  {ref "api-PILean.Diagram.CommDiagram"}[`PILean.Diagram.CommDiagram`],
  {ref "api-PILean.Diagram.Graph"}[`PILean.Diagram.Graph`],
  {ref "api-PILean.Diagram.Group"}[`PILean.Diagram.Group`],
  {ref "api-PILean.Diagram.Hasse"}[`PILean.Diagram.Hasse`],
  {ref "api-PILean.Diagram.Lattice"}[`PILean.Diagram.Lattice`],
  {ref "api-PILean.Diagram.Path"}[`PILean.Diagram.Path`],
  {ref "api-PILean.Diagram.Perm"}[`PILean.Diagram.Perm`],
  {ref "api-PILean.Diagram.Quiver"}[`PILean.Diagram.Quiver`],
  {ref "api-PILean.Diagram.Sequence"}[`PILean.Diagram.Sequence`],
  {ref "api-PILean.Diagram.SetSystem"}[`PILean.Diagram.SetSystem`],
  {ref "api-PILean.Diagram.Tree"}[`PILean.Diagram.Tree`],
  {ref "api-PILean.Diagram.Young"}[`PILean.Diagram.Young`],
  {ref "api-PILean.Diagram.ZeroPole"}[`PILean.Diagram.ZeroPole`]
* *Euclid*:
  {ref "api-PILean.Euclid"}[`PILean.Euclid`],
  {ref "api-PILean.Euclid.Circle"}[`PILean.Euclid.Circle`],
  {ref "api-PILean.Euclid.Conic"}[`PILean.Euclid.Conic`],
  {ref "api-PILean.Euclid.Draw"}[`PILean.Euclid.Draw`],
  {ref "api-PILean.Euclid.Field"}[`PILean.Euclid.Field`],
  {ref "api-PILean.Euclid.Line"}[`PILean.Euclid.Line`],
  {ref "api-PILean.Euclid.Proofs"}[`PILean.Euclid.Proofs`],
  {ref "api-PILean.Euclid.Triangle"}[`PILean.Euclid.Triangle`],
  {ref "api-PILean.Euclid.TriangleProofs"}[`PILean.Euclid.TriangleProofs`]
* *Exact*:
  {ref "api-PILean.Exact"}[`PILean.Exact`],
  {ref "api-PILean.Exact.Algebraic"}[`PILean.Exact.Algebraic`],
  {ref "api-PILean.Exact.Plane"}[`PILean.Exact.Plane`],
  {ref "api-PILean.Exact.RealCyc"}[`PILean.Exact.RealCyc`],
  {ref "api-PILean.Exact.Spec"}[`PILean.Exact.Spec`]
* *Graph*:
  {ref "api-PILean.Graph.Bundle"}[`PILean.Graph.Bundle`],
  {ref "api-PILean.Graph.Channel"}[`PILean.Graph.Channel`],
  {ref "api-PILean.Graph.Check"}[`PILean.Graph.Check`],
  {ref "api-PILean.Graph.Compound"}[`PILean.Graph.Compound`],
  {ref "api-PILean.Graph.Coordinates"}[`PILean.Graph.Coordinates`],
  {ref "api-PILean.Graph.Dot"}[`PILean.Graph.Dot`],
  {ref "api-PILean.Graph.Draw"}[`PILean.Graph.Draw`],
  {ref "api-PILean.Graph.Fixed"}[`PILean.Graph.Fixed`],
  {ref "api-PILean.Graph.Layered"}[`PILean.Graph.Layered`],
  {ref "api-PILean.Graph.Layering"}[`PILean.Graph.Layering`],
  {ref "api-PILean.Graph.Layout"}[`PILean.Graph.Layout`],
  {ref "api-PILean.Graph.Model"}[`PILean.Graph.Model`],
  {ref "api-PILean.Graph.Nested"}[`PILean.Graph.Nested`],
  {ref "api-PILean.Graph.Ordering"}[`PILean.Graph.Ordering`],
  {ref "api-PILean.Graph.Pack"}[`PILean.Graph.Pack`],
  {ref "api-PILean.Graph.Planar"}[`PILean.Graph.Planar`],
  {ref "api-PILean.Graph.Proofs"}[`PILean.Graph.Proofs`],
  {ref "api-PILean.Graph.Route"}[`PILean.Graph.Route`],
  {ref "api-PILean.Graph.Simple"}[`PILean.Graph.Simple`],
  {ref "api-PILean.Graph.Simplex"}[`PILean.Graph.Simplex`],
  {ref "api-PILean.Graph.Spec"}[`PILean.Graph.Spec`],
  {ref "api-PILean.Graph.Straight"}[`PILean.Graph.Straight`],
  {ref "api-PILean.Graph.Stress"}[`PILean.Graph.Stress`],
  {ref "api-PILean.Graph.Web"}[`PILean.Graph.Web`]
* *Hyperbolic*:
  {ref "api-PILean.Hyperbolic"}[`PILean.Hyperbolic`],
  {ref "api-PILean.Hyperbolic.Disk"}[`PILean.Hyperbolic.Disk`],
  {ref "api-PILean.Hyperbolic.Modular"}[`PILean.Hyperbolic.Modular`],
  {ref "api-PILean.Hyperbolic.Proofs"}[`PILean.Hyperbolic.Proofs`],
  {ref "api-PILean.Hyperbolic.UHP"}[`PILean.Hyperbolic.UHP`]
* *Image*:
  {ref "api-PILean.Image.Basic"}[`PILean.Image.Basic`],
  {ref "api-PILean.Image.Ops"}[`PILean.Image.Ops`],
  {ref "api-PILean.Image.Proofs"}[`PILean.Image.Proofs`]
* *Logic*:
  {ref "api-PILean.Logic"}[`PILean.Logic`],
  {ref "api-PILean.Logic.Automaton"}[`PILean.Logic.Automaton`],
  {ref "api-PILean.Logic.Basic"}[`PILean.Logic.Basic`],
  {ref "api-PILean.Logic.Derivation"}[`PILean.Logic.Derivation`],
  {ref "api-PILean.Logic.Natural"}[`PILean.Logic.Natural`],
  {ref "api-PILean.Logic.Order"}[`PILean.Logic.Order`],
  {ref "api-PILean.Logic.RowOp"}[`PILean.Logic.RowOp`],
  {ref "api-PILean.Logic.Sorting"}[`PILean.Logic.Sorting`],
  {ref "api-PILean.Logic.SyntaxTree"}[`PILean.Logic.SyntaxTree`],
  {ref "api-PILean.Logic.Table"}[`PILean.Logic.Table`],
  {ref "api-PILean.Logic.Venn"}[`PILean.Logic.Venn`]
* *Panel*:
  {ref "api-PILean.Panel.Basic"}[`PILean.Panel.Basic`],
  {ref "api-PILean.Panel.CommDiagram"}[`PILean.Panel.CommDiagram`],
  {ref "api-PILean.Panel.CommGrid"}[`PILean.Panel.CommGrid`],
  {ref "api-PILean.Panel.CommProofs"}[`PILean.Panel.CommProofs`],
  {ref "api-PILean.Panel.CommRoute"}[`PILean.Panel.CommRoute`],
  {ref "api-PILean.Panel.CommText"}[`PILean.Panel.CommText`],
  {ref "api-PILean.Panel.Crowded"}[`PILean.Panel.Crowded`],
  {ref "api-PILean.Panel.Diagram"}[`PILean.Panel.Diagram`],
  {ref "api-PILean.Panel.Drawn"}[`PILean.Panel.Drawn`],
  {ref "api-PILean.Panel.Graph"}[`PILean.Panel.Graph`],
  {ref "api-PILean.Panel.Number"}[`PILean.Panel.Number`],
  {ref "api-PILean.Panel.Plane"}[`PILean.Panel.Plane`]
* *Path*:
  {ref "api-PILean.Path.Morph"}[`PILean.Path.Morph`],
  {ref "api-PILean.Path.Tween"}[`PILean.Path.Tween`]
* *Pdf*:
  {ref "api-PILean.Pdf.Check"}[`PILean.Pdf.Check`],
  {ref "api-PILean.Pdf.Figures"}[`PILean.Pdf.Figures`],
  {ref "api-PILean.Pdf.Object"}[`PILean.Pdf.Object`],
  {ref "api-PILean.Pdf.Read"}[`PILean.Pdf.Read`],
  {ref "api-PILean.Pdf.Write"}[`PILean.Pdf.Write`]
* *Picture*:
  {ref "api-PILean.Picture"}[`PILean.Picture`],
  {ref "api-PILean.Picture.Basic"}[`PILean.Picture.Basic`],
  {ref "api-PILean.Picture.Boolean"}[`PILean.Picture.Boolean`],
  {ref "api-PILean.Picture.Build"}[`PILean.Picture.Build`],
  {ref "api-PILean.Picture.Curve"}[`PILean.Picture.Curve`],
  {ref "api-PILean.Picture.Decorate"}[`PILean.Picture.Decorate`],
  {ref "api-PILean.Picture.Faithful"}[`PILean.Picture.Faithful`],
  {ref "api-PILean.Picture.Floating"}[`PILean.Picture.Floating`],
  {ref "api-PILean.Picture.Geometry"}[`PILean.Picture.Geometry`],
  {ref "api-PILean.Picture.Hiding"}[`PILean.Picture.Hiding`],
  {ref "api-PILean.Picture.Intersect"}[`PILean.Picture.Intersect`],
  {ref "api-PILean.Picture.Lawful"}[`PILean.Picture.Lawful`],
  {ref "api-PILean.Picture.Length"}[`PILean.Picture.Length`],
  {ref "api-PILean.Picture.Marks"}[`PILean.Picture.Marks`],
  {ref "api-PILean.Picture.Meet"}[`PILean.Picture.Meet`],
  {ref "api-PILean.Picture.Name"}[`PILean.Picture.Name`],
  {ref "api-PILean.Picture.Page"}[`PILean.Picture.Page`],
  {ref "api-PILean.Picture.Pattern"}[`PILean.Picture.Pattern`],
  {ref "api-PILean.Picture.Place"}[`PILean.Picture.Place`],
  {ref "api-PILean.Picture.Region"}[`PILean.Picture.Region`],
  {ref "api-PILean.Picture.Render"}[`PILean.Picture.Render`],
  {ref "api-PILean.Picture.Resolve"}[`PILean.Picture.Resolve`],
  {ref "api-PILean.Picture.Scalar"}[`PILean.Picture.Scalar`],
  {ref "api-PILean.Picture.Style"}[`PILean.Picture.Style`],
  {ref "api-PILean.Picture.TeXParts"}[`PILean.Picture.TeXParts`],
  {ref "api-PILean.Picture.Theme"}[`PILean.Picture.Theme`],
  {ref "api-PILean.Picture.Tips"}[`PILean.Picture.Tips`],
  {ref "api-PILean.Picture.Visibility"}[`PILean.Picture.Visibility`]
* *Plane*:
  {ref "api-PILean.Plane"}[`PILean.Plane`],
  {ref "api-PILean.Plane.Basic"}[`PILean.Plane.Basic`],
  {ref "api-PILean.Plane.Check"}[`PILean.Plane.Check`],
  {ref "api-PILean.Plane.Draw"}[`PILean.Plane.Draw`],
  {ref "api-PILean.Plane.Frame"}[`PILean.Plane.Frame`],
  {ref "api-PILean.Plane.Graph"}[`PILean.Plane.Graph`],
  {ref "api-PILean.Plane.Motion"}[`PILean.Plane.Motion`],
  {ref "api-PILean.Plane.MotionOutput"}[`PILean.Plane.MotionOutput`],
  {ref "api-PILean.Plane.MotionPanels"}[`PILean.Plane.MotionPanels`],
  {ref "api-PILean.Plane.MotionPlan"}[`PILean.Plane.MotionPlan`],
  {ref "api-PILean.Plane.Render"}[`PILean.Plane.Render`]
* *Plot*:
  {ref "api-PILean.Plot.Check"}[`PILean.Plot.Check`],
  {ref "api-PILean.Plot.Exact"}[`PILean.Plot.Exact`],
  {ref "api-PILean.Plot.Figure"}[`PILean.Plot.Figure`],
  {ref "api-PILean.Plot.Proofs"}[`PILean.Plot.Proofs`],
  {ref "api-PILean.Plot.Sample"}[`PILean.Plot.Sample`],
  {ref "api-PILean.Plot.Scale"}[`PILean.Plot.Scale`],
  {ref "api-PILean.Plot.Ticks"}[`PILean.Plot.Ticks`]
* *Png*:
  {ref "api-PILean.Png"}[`PILean.Png`],
  {ref "api-PILean.Png.Checksum"}[`PILean.Png.Checksum`],
  {ref "api-PILean.Png.Deflate"}[`PILean.Png.Deflate`],
  {ref "api-PILean.Png.Inflate"}[`PILean.Png.Inflate`],
  {ref "api-PILean.Png.Proofs"}[`PILean.Png.Proofs`],
  {ref "api-PILean.Png.Read"}[`PILean.Png.Read`],
  {ref "api-PILean.Png.Tables"}[`PILean.Png.Tables`],
  {ref "api-PILean.Png.Types"}[`PILean.Png.Types`],
  {ref "api-PILean.Png.Write"}[`PILean.Png.Write`]
* *Raster*:
  {ref "api-PILean.Raster.Blur"}[`PILean.Raster.Blur`],
  {ref "api-PILean.Raster.Canvas"}[`PILean.Raster.Canvas`],
  {ref "api-PILean.Raster.Coverage"}[`PILean.Raster.Coverage`],
  {ref "api-PILean.Raster.DomainColouring"}[`PILean.Raster.DomainColouring`],
  {ref "api-PILean.Raster.Draw"}[`PILean.Raster.Draw`],
  {ref "api-PILean.Raster.Proofs"}[`PILean.Raster.Proofs`],
  {ref "api-PILean.Raster.Redraw"}[`PILean.Raster.Redraw`],
  {ref "api-PILean.Raster.SrgbTables"}[`PILean.Raster.SrgbTables`],
  {ref "api-PILean.Raster.Stroke"}[`PILean.Raster.Stroke`],
  {ref "api-PILean.Raster.SvgRender"}[`PILean.Raster.SvgRender`]
* *Scene*:
  {ref "api-PILean.Scene"}[`PILean.Scene`],
  {ref "api-PILean.Scene.Bake"}[`PILean.Scene.Bake`],
  {ref "api-PILean.Scene.Basic"}[`PILean.Scene.Basic`],
  {ref "api-PILean.Scene.Build"}[`PILean.Scene.Build`],
  {ref "api-PILean.Scene.Clip"}[`PILean.Scene.Clip`],
  {ref "api-PILean.Scene.Drawn"}[`PILean.Scene.Drawn`],
  {ref "api-PILean.Scene.Effect"}[`PILean.Scene.Effect`],
  {ref "api-PILean.Scene.Near"}[`PILean.Scene.Near`],
  {ref "api-PILean.Scene.Number"}[`PILean.Scene.Number`],
  {ref "api-PILean.Scene.Proofs"}[`PILean.Scene.Proofs`],
  {ref "api-PILean.Scene.Rate"}[`PILean.Scene.Rate`],
  {ref "api-PILean.Scene.Semantics"}[`PILean.Scene.Semantics`],
  {ref "api-PILean.Scene.Slides"}[`PILean.Scene.Slides`],
  {ref "api-PILean.Scene.Track"}[`PILean.Scene.Track`],
  {ref "api-PILean.Scene.Video"}[`PILean.Scene.Video`],
  {ref "api-PILean.Scene.Web"}[`PILean.Scene.Web`]
* *Svg*:
  {ref "api-PILean.Svg"}[`PILean.Svg`],
  {ref "api-PILean.Svg.Inert"}[`PILean.Svg.Inert`]
* *Text*:
  {ref "api-PILean.Text.Engine"}[`PILean.Text.Engine`],
  {ref "api-PILean.Text.Lettering"}[`PILean.Text.Lettering`],
  {ref "api-PILean.Text.LetteringArrows"}[`PILean.Text.LetteringArrows`],
  {ref "api-PILean.Text.LetteringCompose"}[`PILean.Text.LetteringCompose`],
  {ref "api-PILean.Text.LetteringGlyphs"}[`PILean.Text.LetteringGlyphs`],
  {ref "api-PILean.Text.LetteringGreek"}[`PILean.Text.LetteringGreek`],
  {ref "api-PILean.Text.LetteringLatin"}[`PILean.Text.LetteringLatin`],
  {ref "api-PILean.Text.LetteringLower"}[`PILean.Text.LetteringLower`],
  {ref "api-PILean.Text.LetteringMath"}[`PILean.Text.LetteringMath`],
  {ref "api-PILean.Text.LetteringScripts"}[`PILean.Text.LetteringScripts`],
  {ref "api-PILean.Text.LetteringSymbols"}[`PILean.Text.LetteringSymbols`],
  {ref "api-PILean.Text.LetteringTypo"}[`PILean.Text.LetteringTypo`],
  {ref "api-PILean.Text.TeX"}[`PILean.Text.TeX`],
  {ref "api-PILean.Text.TeXFull"}[`PILean.Text.TeXFull`],
  {ref "api-PILean.Text.TeXOutline"}[`PILean.Text.TeXOutline`]
* *Topology*:
  {ref "api-PILean.Topology"}[`PILean.Topology`],
  {ref "api-PILean.Topology.Basic"}[`PILean.Topology.Basic`],
  {ref "api-PILean.Topology.Braid"}[`PILean.Topology.Braid`],
  {ref "api-PILean.Topology.Cobordism"}[`PILean.Topology.Cobordism`],
  {ref "api-PILean.Topology.Complex"}[`PILean.Topology.Complex`],
  {ref "api-PILean.Topology.Covering"}[`PILean.Topology.Covering`],
  {ref "api-PILean.Topology.KnotTable"}[`PILean.Topology.KnotTable`],
  {ref "api-PILean.Topology.Laurent"}[`PILean.Topology.Laurent`],
  {ref "api-PILean.Topology.Link"}[`PILean.Topology.Link`],
  {ref "api-PILean.Topology.Polygon"}[`PILean.Topology.Polygon`],
  {ref "api-PILean.Topology.Reidemeister"}[`PILean.Topology.Reidemeister`],
  {ref "api-PILean.Topology.Surface"}[`PILean.Topology.Surface`]
* *Trust*:
  {ref "api-PILean.Trust.Attr"}[`PILean.Trust.Attr`],
  {ref "api-PILean.Trust.Audit"}[`PILean.Trust.Audit`],
  {ref "api-PILean.Trust.AuditOutput"}[`PILean.Trust.AuditOutput`],
  {ref "api-PILean.Trust.AuditReplay"}[`PILean.Trust.AuditReplay`],
  {ref "api-PILean.Trust.AuditSources"}[`PILean.Trust.AuditSources`],
  {ref "api-PILean.Trust.Build"}[`PILean.Trust.Build`],
  {ref "api-PILean.Trust.Decode"}[`PILean.Trust.Decode`],
  {ref "api-PILean.Trust.Figure"}[`PILean.Trust.Figure`],
  {ref "api-PILean.Trust.Files"}[`PILean.Trust.Files`],
  {ref "api-PILean.Trust.Fingerprint"}[`PILean.Trust.Fingerprint`],
  {ref "api-PILean.Trust.Json"}[`PILean.Trust.Json`],
  {ref "api-PILean.Trust.LeantexBuild"}[`PILean.Trust.LeantexBuild`],
  {ref "api-PILean.Trust.Manifest"}[`PILean.Trust.Manifest`],
  {ref "api-PILean.Trust.Motion"}[`PILean.Trust.Motion`],
  {ref "api-PILean.Trust.Opacity"}[`PILean.Trust.Opacity`],
  {ref "api-PILean.Trust.Provenance"}[`PILean.Trust.Provenance`],
  {ref "api-PILean.Trust.Renderer"}[`PILean.Trust.Renderer`],
  {ref "api-PILean.Trust.SceneFigure"}[`PILean.Trust.SceneFigure`],
  {ref "api-PILean.Trust.Sha256"}[`PILean.Trust.Sha256`],
  {ref "api-PILean.Trust.Sha256Proofs"}[`PILean.Trust.Sha256Proofs`],
  {ref "api-PILean.Trust.Untrusted"}[`PILean.Trust.Untrusted`],
  {ref "api-PILean.Trust.Verify"}[`PILean.Trust.Verify`]
* *Video*:
  {ref "api-PILean.Video"}[`PILean.Video`],
  {ref "api-PILean.Video.Animation"}[`PILean.Video.Animation`],
  {ref "api-PILean.Video.Bytes"}[`PILean.Video.Bytes`],
  {ref "api-PILean.Video.H264.Bits"}[`PILean.Video.H264.Bits`],
  {ref "api-PILean.Video.H264.Color"}[`PILean.Video.H264.Color`],
  {ref "api-PILean.Video.H264.Encode"}[`PILean.Video.H264.Encode`],
  {ref "api-PILean.Video.H264.Read"}[`PILean.Video.H264.Read`],
  {ref "api-PILean.Video.H264.Tables"}[`PILean.Video.H264.Tables`],
  {ref "api-PILean.Video.Mov"}[`PILean.Video.Mov`],
  {ref "api-PILean.Video.MovRead"}[`PILean.Video.MovRead`],
  {ref "api-PILean.Video.Mp4"}[`PILean.Video.Mp4`],
  {ref "api-PILean.Video.Mp4Read"}[`PILean.Video.Mp4Read`],
  {ref "api-PILean.Video.QtRle"}[`PILean.Video.QtRle`],
  {ref "api-PILean.Video.QtRleRead"}[`PILean.Video.QtRleRead`]

{include 1 PILeanManual.ApiCoverage}

{include 1 PILeanManual.Api.PILean}

{include 1 PILeanManual.Api.PILean.Algebra}

{include 1 PILeanManual.Api.PILean.Algebra.Basic}

{include 1 PILeanManual.Api.PILean.Algebra.Cartan}

{include 1 PILeanManual.Api.PILean.Algebra.Coxeter}

{include 1 PILeanManual.Api.PILean.Algebra.Dynkin}

{include 1 PILeanManual.Api.PILean.Algebra.IndexLattice}

{include 1 PILeanManual.Api.PILean.Algebra.RootSystem}

{include 1 PILeanManual.Api.PILean.Algebra.SpectralScene}

{include 1 PILeanManual.Api.PILean.Algebra.SpectralSequence}

{include 1 PILeanManual.Api.PILean.Algebra.StringDiagram}

{include 1 PILeanManual.Api.PILean.Algebra.Subgroup}

{include 1 PILeanManual.Api.PILean.Algebra.Weights}

{include 1 PILeanManual.Api.PILean.Anim}

{include 1 PILeanManual.Api.PILean.Anim.Animation}

{include 1 PILeanManual.Api.PILean.Anim.Apng}

{include 1 PILeanManual.Api.PILean.Anim.ApngRead}

{include 1 PILeanManual.Api.PILean.Anim.Compose}

{include 1 PILeanManual.Api.PILean.Anim.Frames}

{include 1 PILeanManual.Api.PILean.Anim.Gif}

{include 1 PILeanManual.Api.PILean.Anim.GifRead}

{include 1 PILeanManual.Api.PILean.Anim.Lzw}

{include 1 PILeanManual.Api.PILean.Anim.Proofs}

{include 1 PILeanManual.Api.PILean.Anim.Quantize}

{include 1 PILeanManual.Api.PILean.Anim.Smil}

{include 1 PILeanManual.Api.PILean.Anim.SmilEval}

{include 1 PILeanManual.Api.PILean.Anim.SmilProofs}

{include 1 PILeanManual.Api.PILean.Anim.Timeline}

{include 1 PILeanManual.Api.PILean.Anim.TimelineProofs}

{include 1 PILeanManual.Api.PILean.Axes}

{include 1 PILeanManual.Api.PILean.Axes.Basic}

{include 1 PILeanManual.Api.PILean.Axes.Faithful}

{include 1 PILeanManual.Api.PILean.Axes.Map}

{include 1 PILeanManual.Api.PILean.Axes.Proofs}

{include 1 PILeanManual.Api.PILean.Axes.Sample}

{include 1 PILeanManual.Api.PILean.Axes.Series}

{include 1 PILeanManual.Api.PILean.Canvas}

{include 1 PILeanManual.Api.PILean.CheckLevel}

{include 1 PILeanManual.Api.PILean.Color}

{include 1 PILeanManual.Api.PILean.CompGeom}

{include 1 PILeanManual.Api.PILean.CompGeom.Convex}

{include 1 PILeanManual.Api.PILean.CompGeom.Delaunay}

{include 1 PILeanManual.Api.PILean.CompGeom.Draw}

{include 1 PILeanManual.Api.PILean.CompGeom.Newton}

{include 1 PILeanManual.Api.PILean.CompGeom.Voronoi}

{include 1 PILeanManual.Api.PILean.Compositor.Draw}

{include 1 PILeanManual.Api.PILean.Compositor.Pixel}

{include 1 PILeanManual.Api.PILean.Compositor.Proofs}

{include 1 PILeanManual.Api.PILean.Compositor.Span}

{include 1 PILeanManual.Api.PILean.Diagram.Basic}

{include 1 PILeanManual.Api.PILean.Diagram.CommDiagram}

{include 1 PILeanManual.Api.PILean.Diagram.Graph}

{include 1 PILeanManual.Api.PILean.Diagram.Group}

{include 1 PILeanManual.Api.PILean.Diagram.Hasse}

{include 1 PILeanManual.Api.PILean.Diagram.Lattice}

{include 1 PILeanManual.Api.PILean.Diagram.Path}

{include 1 PILeanManual.Api.PILean.Diagram.Perm}

{include 1 PILeanManual.Api.PILean.Diagram.Quiver}

{include 1 PILeanManual.Api.PILean.Diagram.Sequence}

{include 1 PILeanManual.Api.PILean.Diagram.SetSystem}

{include 1 PILeanManual.Api.PILean.Diagram.Tree}

{include 1 PILeanManual.Api.PILean.Diagram.Young}

{include 1 PILeanManual.Api.PILean.Diagram.ZeroPole}

{include 1 PILeanManual.Api.PILean.Euclid}

{include 1 PILeanManual.Api.PILean.Euclid.Circle}

{include 1 PILeanManual.Api.PILean.Euclid.Conic}

{include 1 PILeanManual.Api.PILean.Euclid.Draw}

{include 1 PILeanManual.Api.PILean.Euclid.Field}

{include 1 PILeanManual.Api.PILean.Euclid.Line}

{include 1 PILeanManual.Api.PILean.Euclid.Proofs}

{include 1 PILeanManual.Api.PILean.Euclid.Triangle}

{include 1 PILeanManual.Api.PILean.Euclid.TriangleProofs}

{include 1 PILeanManual.Api.PILean.Exact}

{include 1 PILeanManual.Api.PILean.Exact.Algebraic}

{include 1 PILeanManual.Api.PILean.Exact.Plane}

{include 1 PILeanManual.Api.PILean.Exact.RealCyc}

{include 1 PILeanManual.Api.PILean.Exact.Spec}

{include 1 PILeanManual.Api.PILean.Explorer}

{include 1 PILeanManual.Api.PILean.Geometry}

{include 1 PILeanManual.Api.PILean.Graph.Bundle}

{include 1 PILeanManual.Api.PILean.Graph.Channel}

{include 1 PILeanManual.Api.PILean.Graph.Check}

{include 1 PILeanManual.Api.PILean.Graph.Compound}

{include 1 PILeanManual.Api.PILean.Graph.Coordinates}

{include 1 PILeanManual.Api.PILean.Graph.Dot}

{include 1 PILeanManual.Api.PILean.Graph.Draw}

{include 1 PILeanManual.Api.PILean.Graph.Fixed}

{include 1 PILeanManual.Api.PILean.Graph.Layered}

{include 1 PILeanManual.Api.PILean.Graph.Layering}

{include 1 PILeanManual.Api.PILean.Graph.Layout}

{include 1 PILeanManual.Api.PILean.Graph.Model}

{include 1 PILeanManual.Api.PILean.Graph.Nested}

{include 1 PILeanManual.Api.PILean.Graph.Ordering}

{include 1 PILeanManual.Api.PILean.Graph.Pack}

{include 1 PILeanManual.Api.PILean.Graph.Planar}

{include 1 PILeanManual.Api.PILean.Graph.Proofs}

{include 1 PILeanManual.Api.PILean.Graph.Route}

{include 1 PILeanManual.Api.PILean.Graph.Simple}

{include 1 PILeanManual.Api.PILean.Graph.Simplex}

{include 1 PILeanManual.Api.PILean.Graph.Spec}

{include 1 PILeanManual.Api.PILean.Graph.Straight}

{include 1 PILeanManual.Api.PILean.Graph.Stress}

{include 1 PILeanManual.Api.PILean.Graph.Web}

{include 1 PILeanManual.Api.PILean.Hyperbolic}

{include 1 PILeanManual.Api.PILean.Hyperbolic.Disk}

{include 1 PILeanManual.Api.PILean.Hyperbolic.Modular}

{include 1 PILeanManual.Api.PILean.Hyperbolic.Proofs}

{include 1 PILeanManual.Api.PILean.Hyperbolic.UHP}

{include 1 PILeanManual.Api.PILean.Image.Basic}

{include 1 PILeanManual.Api.PILean.Image.Ops}

{include 1 PILeanManual.Api.PILean.Image.Proofs}

{include 1 PILeanManual.Api.PILean.Logic}

{include 1 PILeanManual.Api.PILean.Logic.Automaton}

{include 1 PILeanManual.Api.PILean.Logic.Basic}

{include 1 PILeanManual.Api.PILean.Logic.Derivation}

{include 1 PILeanManual.Api.PILean.Logic.Natural}

{include 1 PILeanManual.Api.PILean.Logic.Order}

{include 1 PILeanManual.Api.PILean.Logic.RowOp}

{include 1 PILeanManual.Api.PILean.Logic.Sorting}

{include 1 PILeanManual.Api.PILean.Logic.SyntaxTree}

{include 1 PILeanManual.Api.PILean.Logic.Table}

{include 1 PILeanManual.Api.PILean.Logic.Venn}

{include 1 PILeanManual.Api.PILean.Outline}

{include 1 PILeanManual.Api.PILean.Panel.Basic}

{include 1 PILeanManual.Api.PILean.Panel.CommDiagram}

{include 1 PILeanManual.Api.PILean.Panel.CommGrid}

{include 1 PILeanManual.Api.PILean.Panel.CommProofs}

{include 1 PILeanManual.Api.PILean.Panel.CommRoute}

{include 1 PILeanManual.Api.PILean.Panel.CommText}

{include 1 PILeanManual.Api.PILean.Panel.Crowded}

{include 1 PILeanManual.Api.PILean.Panel.Diagram}

{include 1 PILeanManual.Api.PILean.Panel.Drawn}

{include 1 PILeanManual.Api.PILean.Panel.Graph}

{include 1 PILeanManual.Api.PILean.Panel.Number}

{include 1 PILeanManual.Api.PILean.Panel.Plane}

{include 1 PILeanManual.Api.PILean.Path.Morph}

{include 1 PILeanManual.Api.PILean.Path.Tween}

{include 1 PILeanManual.Api.PILean.Pdf.Check}

{include 1 PILeanManual.Api.PILean.Pdf.Figures}

{include 1 PILeanManual.Api.PILean.Pdf.Object}

{include 1 PILeanManual.Api.PILean.Pdf.Read}

{include 1 PILeanManual.Api.PILean.Pdf.Write}

{include 1 PILeanManual.Api.PILean.Picture}

{include 1 PILeanManual.Api.PILean.Picture.Basic}

{include 1 PILeanManual.Api.PILean.Picture.Boolean}

{include 1 PILeanManual.Api.PILean.Picture.Build}

{include 1 PILeanManual.Api.PILean.Picture.Curve}

{include 1 PILeanManual.Api.PILean.Picture.Decorate}

{include 1 PILeanManual.Api.PILean.Picture.Faithful}

{include 1 PILeanManual.Api.PILean.Picture.Floating}

{include 1 PILeanManual.Api.PILean.Picture.Geometry}

{include 1 PILeanManual.Api.PILean.Picture.Hiding}

{include 1 PILeanManual.Api.PILean.Picture.Intersect}

{include 1 PILeanManual.Api.PILean.Picture.Lawful}

{include 1 PILeanManual.Api.PILean.Picture.Length}

{include 1 PILeanManual.Api.PILean.Picture.Marks}

{include 1 PILeanManual.Api.PILean.Picture.Meet}

{include 1 PILeanManual.Api.PILean.Picture.Name}

{include 1 PILeanManual.Api.PILean.Picture.Page}

{include 1 PILeanManual.Api.PILean.Picture.Pattern}

{include 1 PILeanManual.Api.PILean.Picture.Place}

{include 1 PILeanManual.Api.PILean.Picture.Region}

{include 1 PILeanManual.Api.PILean.Picture.Render}

{include 1 PILeanManual.Api.PILean.Picture.Resolve}

{include 1 PILeanManual.Api.PILean.Picture.Scalar}

{include 1 PILeanManual.Api.PILean.Picture.Style}

{include 1 PILeanManual.Api.PILean.Picture.TeXParts}

{include 1 PILeanManual.Api.PILean.Picture.Theme}

{include 1 PILeanManual.Api.PILean.Picture.Tips}

{include 1 PILeanManual.Api.PILean.Picture.Visibility}

{include 1 PILeanManual.Api.PILean.Plane}

{include 1 PILeanManual.Api.PILean.Plane.Basic}

{include 1 PILeanManual.Api.PILean.Plane.Check}

{include 1 PILeanManual.Api.PILean.Plane.Draw}

{include 1 PILeanManual.Api.PILean.Plane.Frame}

{include 1 PILeanManual.Api.PILean.Plane.Graph}

{include 1 PILeanManual.Api.PILean.Plane.Motion}

{include 1 PILeanManual.Api.PILean.Plane.MotionOutput}

{include 1 PILeanManual.Api.PILean.Plane.MotionPanels}

{include 1 PILeanManual.Api.PILean.Plane.MotionPlan}

{include 1 PILeanManual.Api.PILean.Plane.Render}

{include 1 PILeanManual.Api.PILean.Plot.Check}

{include 1 PILeanManual.Api.PILean.Plot.Exact}

{include 1 PILeanManual.Api.PILean.Plot.Figure}

{include 1 PILeanManual.Api.PILean.Plot.Proofs}

{include 1 PILeanManual.Api.PILean.Plot.Sample}

{include 1 PILeanManual.Api.PILean.Plot.Scale}

{include 1 PILeanManual.Api.PILean.Plot.Ticks}

{include 1 PILeanManual.Api.PILean.Png}

{include 1 PILeanManual.Api.PILean.Png.Checksum}

{include 1 PILeanManual.Api.PILean.Png.Deflate}

{include 1 PILeanManual.Api.PILean.Png.Inflate}

{include 1 PILeanManual.Api.PILean.Png.Proofs}

{include 1 PILeanManual.Api.PILean.Png.Read}

{include 1 PILeanManual.Api.PILean.Png.Tables}

{include 1 PILeanManual.Api.PILean.Png.Types}

{include 1 PILeanManual.Api.PILean.Png.Write}

{include 1 PILeanManual.Api.PILean.Raster.Blur}

{include 1 PILeanManual.Api.PILean.Raster.Canvas}

{include 1 PILeanManual.Api.PILean.Raster.Coverage}

{include 1 PILeanManual.Api.PILean.Raster.DomainColouring}

{include 1 PILeanManual.Api.PILean.Raster.Draw}

{include 1 PILeanManual.Api.PILean.Raster.Proofs}

{include 1 PILeanManual.Api.PILean.Raster.Redraw}

{include 1 PILeanManual.Api.PILean.Raster.SrgbTables}

{include 1 PILeanManual.Api.PILean.Raster.Stroke}

{include 1 PILeanManual.Api.PILean.Raster.SvgRender}

{include 1 PILeanManual.Api.PILean.Scene}

{include 1 PILeanManual.Api.PILean.Scene.Bake}

{include 1 PILeanManual.Api.PILean.Scene.Basic}

{include 1 PILeanManual.Api.PILean.Scene.Build}

{include 1 PILeanManual.Api.PILean.Scene.Clip}

{include 1 PILeanManual.Api.PILean.Scene.Drawn}

{include 1 PILeanManual.Api.PILean.Scene.Effect}

{include 1 PILeanManual.Api.PILean.Scene.Near}

{include 1 PILeanManual.Api.PILean.Scene.Number}

{include 1 PILeanManual.Api.PILean.Scene.Proofs}

{include 1 PILeanManual.Api.PILean.Scene.Rate}

{include 1 PILeanManual.Api.PILean.Scene.Semantics}

{include 1 PILeanManual.Api.PILean.Scene.Slides}

{include 1 PILeanManual.Api.PILean.Scene.Track}

{include 1 PILeanManual.Api.PILean.Scene.Video}

{include 1 PILeanManual.Api.PILean.Scene.Web}

{include 1 PILeanManual.Api.PILean.Sort}

{include 1 PILeanManual.Api.PILean.Style}

{include 1 PILeanManual.Api.PILean.Svg}

{include 1 PILeanManual.Api.PILean.Svg.Inert}

{include 1 PILeanManual.Api.PILean.Text.Engine}

{include 1 PILeanManual.Api.PILean.Text.Lettering}

{include 1 PILeanManual.Api.PILean.Text.LetteringArrows}

{include 1 PILeanManual.Api.PILean.Text.LetteringCompose}

{include 1 PILeanManual.Api.PILean.Text.LetteringGlyphs}

{include 1 PILeanManual.Api.PILean.Text.LetteringGreek}

{include 1 PILeanManual.Api.PILean.Text.LetteringLatin}

{include 1 PILeanManual.Api.PILean.Text.LetteringLower}

{include 1 PILeanManual.Api.PILean.Text.LetteringMath}

{include 1 PILeanManual.Api.PILean.Text.LetteringScripts}

{include 1 PILeanManual.Api.PILean.Text.LetteringSymbols}

{include 1 PILeanManual.Api.PILean.Text.LetteringTypo}

{include 1 PILeanManual.Api.PILean.Text.TeX}

{include 1 PILeanManual.Api.PILean.Text.TeXFull}

{include 1 PILeanManual.Api.PILean.Text.TeXOutline}

{include 1 PILeanManual.Api.PILean.Topology}

{include 1 PILeanManual.Api.PILean.Topology.Basic}

{include 1 PILeanManual.Api.PILean.Topology.Braid}

{include 1 PILeanManual.Api.PILean.Topology.Cobordism}

{include 1 PILeanManual.Api.PILean.Topology.Complex}

{include 1 PILeanManual.Api.PILean.Topology.Covering}

{include 1 PILeanManual.Api.PILean.Topology.KnotTable}

{include 1 PILeanManual.Api.PILean.Topology.Laurent}

{include 1 PILeanManual.Api.PILean.Topology.Link}

{include 1 PILeanManual.Api.PILean.Topology.Polygon}

{include 1 PILeanManual.Api.PILean.Topology.Reidemeister}

{include 1 PILeanManual.Api.PILean.Topology.Surface}

{include 1 PILeanManual.Api.PILean.Trust.Attr}

{include 1 PILeanManual.Api.PILean.Trust.Audit}

{include 1 PILeanManual.Api.PILean.Trust.AuditOutput}

{include 1 PILeanManual.Api.PILean.Trust.AuditReplay}

{include 1 PILeanManual.Api.PILean.Trust.AuditSources}

{include 1 PILeanManual.Api.PILean.Trust.Build}

{include 1 PILeanManual.Api.PILean.Trust.Decode}

{include 1 PILeanManual.Api.PILean.Trust.Figure}

{include 1 PILeanManual.Api.PILean.Trust.Files}

{include 1 PILeanManual.Api.PILean.Trust.Fingerprint}

{include 1 PILeanManual.Api.PILean.Trust.Json}

{include 1 PILeanManual.Api.PILean.Trust.LeantexBuild}

{include 1 PILeanManual.Api.PILean.Trust.Manifest}

{include 1 PILeanManual.Api.PILean.Trust.Motion}

{include 1 PILeanManual.Api.PILean.Trust.Opacity}

{include 1 PILeanManual.Api.PILean.Trust.Provenance}

{include 1 PILeanManual.Api.PILean.Trust.Renderer}

{include 1 PILeanManual.Api.PILean.Trust.SceneFigure}

{include 1 PILeanManual.Api.PILean.Trust.Sha256}

{include 1 PILeanManual.Api.PILean.Trust.Sha256Proofs}

{include 1 PILeanManual.Api.PILean.Trust.Untrusted}

{include 1 PILeanManual.Api.PILean.Trust.Verify}

{include 1 PILeanManual.Api.PILean.Version}

{include 1 PILeanManual.Api.PILean.Video}

{include 1 PILeanManual.Api.PILean.Video.Animation}

{include 1 PILeanManual.Api.PILean.Video.Bytes}

{include 1 PILeanManual.Api.PILean.Video.H264.Bits}

{include 1 PILeanManual.Api.PILean.Video.H264.Color}

{include 1 PILeanManual.Api.PILean.Video.H264.Encode}

{include 1 PILeanManual.Api.PILean.Video.H264.Read}

{include 1 PILeanManual.Api.PILean.Video.H264.Tables}

{include 1 PILeanManual.Api.PILean.Video.Mov}

{include 1 PILeanManual.Api.PILean.Video.MovRead}

{include 1 PILeanManual.Api.PILean.Video.Mp4}

{include 1 PILeanManual.Api.PILean.Video.Mp4Read}

{include 1 PILeanManual.Api.PILean.Video.QtRle}

{include 1 PILeanManual.Api.PILean.Video.QtRleRead}
