/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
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
import PILean.Anim
import PILean.Anim.Animation
import PILean.Anim.Apng
import PILean.Anim.ApngRead
import PILean.Anim.Compose
import PILean.Anim.Frames
import PILean.Anim.Gif
import PILean.Anim.GifRead
import PILean.Anim.Lzw
import PILean.Anim.Proofs
import PILean.Anim.Quantize
import PILean.Anim.Smil
import PILean.Anim.SmilEval
import PILean.Anim.SmilProofs
import PILean.Anim.Timeline
import PILean.Anim.TimelineProofs
import PILean.Axes
import PILean.Axes.Basic
import PILean.Axes.Faithful
import PILean.Axes.Map
import PILean.Axes.Proofs
import PILean.Axes.Sample
import PILean.Axes.Series
import PILean.Canvas
import PILean.CheckLevel
import PILean.Color
import PILean.CompGeom
import PILean.CompGeom.Convex
import PILean.CompGeom.Delaunay
import PILean.CompGeom.Draw
import PILean.CompGeom.Newton
import PILean.CompGeom.Voronoi
import PILean.Compositor.Draw
import PILean.Compositor.Pixel
import PILean.Compositor.Proofs
import PILean.Compositor.Span
import PILean.Diagram.Basic
import PILean.Diagram.CommDiagram
import PILean.Diagram.Graph
import PILean.Diagram.Group
import PILean.Diagram.Hasse
import PILean.Diagram.Lattice
import PILean.Diagram.Path
import PILean.Diagram.Perm
import PILean.Diagram.Quiver
import PILean.Diagram.Sequence
import PILean.Diagram.SetSystem
import PILean.Diagram.Tree
import PILean.Diagram.Young
import PILean.Diagram.ZeroPole
import PILean.Euclid
import PILean.Euclid.Circle
import PILean.Euclid.Conic
import PILean.Euclid.Draw
import PILean.Euclid.Field
import PILean.Euclid.Line
import PILean.Euclid.Proofs
import PILean.Euclid.Triangle
import PILean.Euclid.TriangleProofs
import PILean.Exact
import PILean.Exact.Algebraic
import PILean.Exact.Plane
import PILean.Exact.RealCyc
import PILean.Exact.Spec
import PILean.Explorer
import PILean.Geometry
import PILean.Graph.Bundle
import PILean.Graph.Channel
import PILean.Graph.Check
import PILean.Graph.Compound
import PILean.Graph.Coordinates
import PILean.Graph.Dot
import PILean.Graph.Draw
import PILean.Graph.Fixed
import PILean.Graph.Layered
import PILean.Graph.Layering
import PILean.Graph.Layout
import PILean.Graph.Model
import PILean.Graph.Nested
import PILean.Graph.Ordering
import PILean.Graph.Pack
import PILean.Graph.Planar
import PILean.Graph.Proofs
import PILean.Graph.Route
import PILean.Graph.Simple
import PILean.Graph.Simplex
import PILean.Graph.Spec
import PILean.Graph.Straight
import PILean.Graph.Stress
import PILean.Graph.Web
import PILean.Hyperbolic
import PILean.Hyperbolic.Disk
import PILean.Hyperbolic.Modular
import PILean.Hyperbolic.Proofs
import PILean.Hyperbolic.UHP
import PILean.Image.Basic
import PILean.Image.Ops
import PILean.Image.Proofs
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
import PILean.Outline
import PILean.Panel.Basic
import PILean.Panel.CommDiagram
import PILean.Panel.CommGrid
import PILean.Panel.CommProofs
import PILean.Panel.CommRoute
import PILean.Panel.CommText
import PILean.Panel.Crowded
import PILean.Panel.Diagram
import PILean.Panel.Drawn
import PILean.Panel.Graph
import PILean.Panel.Number
import PILean.Panel.Plane
import PILean.Path.Morph
import PILean.Path.Tween
import PILean.Pdf.Check
import PILean.Pdf.Figures
import PILean.Pdf.Object
import PILean.Pdf.Read
import PILean.Pdf.Write
import PILean.Picture
import PILean.Picture.Basic
import PILean.Picture.Boolean
import PILean.Picture.Build
import PILean.Picture.Faithful
import PILean.Picture.Floating
import PILean.Picture.Geometry
import PILean.Picture.Hiding
import PILean.Picture.Lawful
import PILean.Picture.Length
import PILean.Picture.Marks
import PILean.Picture.Meet
import PILean.Picture.Name
import PILean.Picture.Page
import PILean.Picture.Resolve
import PILean.Picture.Scalar
import PILean.Picture.Style
import PILean.Picture.TeXParts
import PILean.Plane
import PILean.Plane.Basic
import PILean.Plane.Check
import PILean.Plane.Draw
import PILean.Plane.Frame
import PILean.Plane.Graph
import PILean.Plane.Motion
import PILean.Plane.MotionOutput
import PILean.Plane.MotionPanels
import PILean.Plane.MotionPlan
import PILean.Plane.Render
import PILean.Plot.Check
import PILean.Plot.Exact
import PILean.Plot.Figure
import PILean.Plot.Proofs
import PILean.Plot.Sample
import PILean.Plot.Scale
import PILean.Plot.Ticks
import PILean.Png
import PILean.Png.Checksum
import PILean.Png.Deflate
import PILean.Png.Inflate
import PILean.Png.Proofs
import PILean.Png.Read
import PILean.Png.Tables
import PILean.Png.Types
import PILean.Png.Write
import PILean.Raster.Blur
import PILean.Raster.Canvas
import PILean.Raster.Coverage
import PILean.Raster.DomainColouring
import PILean.Raster.Draw
import PILean.Raster.Proofs
import PILean.Raster.Redraw
import PILean.Raster.SrgbTables
import PILean.Raster.Stroke
import PILean.Raster.SvgRender
import PILean.Scene
import PILean.Scene.Bake
import PILean.Scene.Basic
import PILean.Scene.Build
import PILean.Scene.Clip
import PILean.Scene.Drawn
import PILean.Scene.Effect
import PILean.Scene.Near
import PILean.Scene.Number
import PILean.Scene.Proofs
import PILean.Scene.Rate
import PILean.Scene.Semantics
import PILean.Scene.Slides
import PILean.Scene.Track
import PILean.Scene.Video
import PILean.Scene.Web
import PILean.Sort
import PILean.Style
import PILean.Svg
import PILean.Svg.Inert
import PILean.Text.Engine
import PILean.Text.Lettering
import PILean.Text.LetteringArrows
import PILean.Text.LetteringCompose
import PILean.Text.LetteringGlyphs
import PILean.Text.LetteringGreek
import PILean.Text.LetteringLatin
import PILean.Text.LetteringLower
import PILean.Text.LetteringMath
import PILean.Text.LetteringScripts
import PILean.Text.LetteringSymbols
import PILean.Text.LetteringTypo
import PILean.Text.TeX
import PILean.Text.TeXFull
import PILean.Text.TeXOutline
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
import PILean.Trust.Attr
import PILean.Trust.Audit
import PILean.Trust.AuditOutput
import PILean.Trust.AuditReplay
import PILean.Trust.Build
import PILean.Trust.Decode
import PILean.Trust.Figure
import PILean.Trust.Files
import PILean.Trust.Fingerprint
import PILean.Trust.Json
import PILean.Trust.LeantexBuild
import PILean.Trust.Manifest
import PILean.Trust.Motion
import PILean.Trust.Opacity
import PILean.Trust.Provenance
import PILean.Trust.Renderer
import PILean.Trust.SceneFigure
import PILean.Trust.Sha256
import PILean.Trust.Sha256Proofs
import PILean.Trust.Untrusted
import PILean.Trust.Verify
import PILean.Version
import PILean.Video
import PILean.Video.Animation
import PILean.Video.Bytes
import PILean.Video.H264.Bits
import PILean.Video.H264.Color
import PILean.Video.H264.Encode
import PILean.Video.H264.Read
import PILean.Video.H264.Tables
import PILean.Video.Mov
import PILean.Video.MovRead
import PILean.Video.Mp4
import PILean.Video.Mp4Read
import PILean.Video.QtRle
import PILean.Video.QtRleRead

/-!
# The sources that `pilean-audit` is built from

`auditSources` pairs the path of every source file of PILean's library, of the audit's executable
and of the package's build configuration, and the build's record of LeAnTeX
(`.lake/build/leantex/BUILD`, `PILean.Trust.leantexBuildText`: its revision and the SHA-256 of its
sources, fonts and `.olean` files), with its text as it was when this module was compiled
(`include_str`). This module imports every other module of the library, so Lake compiles it again
when one of them changes. A test compares the list with the files in the repository
(`PILeanTest.AuditChecks`), so a new file cannot be left out.

`auditIdentity` is the SHA-256 of these texts and of the version of Lean, as lowercase hexadecimal
(`auditIdentityOf`).
`pilean-audit` prints it first. Two people who build `pilean-audit` from the same revision of
PILean's repository with the same Lean get the same identity, and `lake exe pilean-audit
--identity` prints it from a clean checkout (`docs/TRUST.md`, "The audit's identity").

`buildToolchainDir` and `buildPileanDir` are the folders of the `.olean` files of Lean and of
PILean's library that this module was compiled with, fixed at that time. The audit loads the
modules of Lean's own libraries and of PILean's library from these folders only. `buildLeantexDir`
is the workspace's LeAnTeX library. When a path consumer recompiles this module in PILean's
build folder, an identical build in PILean's own checkout provides a stable audit path. Lake
compares both full records before selecting that folder.

## Main definitions

* `auditSources`, `auditIdentity`
* `buildToolchainDir`, `buildPileanDir`, `buildLeantexDir`
-/

open Lean Elab Term

namespace PILean.Trust

/-- The path (from the repository's root) and the text of every file that the audit's identity
covers, sorted by path, as the files were when this module was compiled. -/
def auditSources : Array (String × String) := #[
  (".lake/build/leantex/BUILD", include_str "../../.lake/build/leantex/BUILD"),
  ("PILean.lean", include_str "../../PILean.lean"),
  ("PILean/Algebra.lean", include_str "../../PILean/Algebra.lean"),
  ("PILean/Algebra/Basic.lean", include_str "../../PILean/Algebra/Basic.lean"),
  ("PILean/Algebra/Cartan.lean", include_str "../../PILean/Algebra/Cartan.lean"),
  ("PILean/Algebra/Coxeter.lean", include_str "../../PILean/Algebra/Coxeter.lean"),
  ("PILean/Algebra/Dynkin.lean", include_str "../../PILean/Algebra/Dynkin.lean"),
  ("PILean/Algebra/IndexLattice.lean", include_str "../../PILean/Algebra/IndexLattice.lean"),
  ("PILean/Algebra/RootSystem.lean", include_str "../../PILean/Algebra/RootSystem.lean"),
  ("PILean/Algebra/SpectralScene.lean", include_str "../../PILean/Algebra/SpectralScene.lean"),
  ("PILean/Algebra/SpectralSequence.lean", include_str "../../PILean/Algebra/SpectralSequence.lean"),
  ("PILean/Algebra/StringDiagram.lean", include_str "../../PILean/Algebra/StringDiagram.lean"),
  ("PILean/Algebra/Subgroup.lean", include_str "../../PILean/Algebra/Subgroup.lean"),
  ("PILean/Algebra/Weights.lean", include_str "../../PILean/Algebra/Weights.lean"),
  ("PILean/Anim.lean", include_str "../../PILean/Anim.lean"),
  ("PILean/Anim/Animation.lean", include_str "../../PILean/Anim/Animation.lean"),
  ("PILean/Anim/Apng.lean", include_str "../../PILean/Anim/Apng.lean"),
  ("PILean/Anim/ApngRead.lean", include_str "../../PILean/Anim/ApngRead.lean"),
  ("PILean/Anim/Compose.lean", include_str "../../PILean/Anim/Compose.lean"),
  ("PILean/Anim/Frames.lean", include_str "../../PILean/Anim/Frames.lean"),
  ("PILean/Anim/Gif.lean", include_str "../../PILean/Anim/Gif.lean"),
  ("PILean/Anim/GifRead.lean", include_str "../../PILean/Anim/GifRead.lean"),
  ("PILean/Anim/Lzw.lean", include_str "../../PILean/Anim/Lzw.lean"),
  ("PILean/Anim/Proofs.lean", include_str "../../PILean/Anim/Proofs.lean"),
  ("PILean/Anim/Quantize.lean", include_str "../../PILean/Anim/Quantize.lean"),
  ("PILean/Anim/Smil.lean", include_str "../../PILean/Anim/Smil.lean"),
  ("PILean/Anim/SmilEval.lean", include_str "../../PILean/Anim/SmilEval.lean"),
  ("PILean/Anim/SmilProofs.lean", include_str "../../PILean/Anim/SmilProofs.lean"),
  ("PILean/Anim/Timeline.lean", include_str "../../PILean/Anim/Timeline.lean"),
  ("PILean/Anim/TimelineProofs.lean", include_str "../../PILean/Anim/TimelineProofs.lean"),
  ("PILean/Axes.lean", include_str "../../PILean/Axes.lean"),
  ("PILean/Axes/Basic.lean", include_str "../../PILean/Axes/Basic.lean"),
  ("PILean/Axes/Faithful.lean", include_str "../../PILean/Axes/Faithful.lean"),
  ("PILean/Axes/Map.lean", include_str "../../PILean/Axes/Map.lean"),
  ("PILean/Axes/Proofs.lean", include_str "../../PILean/Axes/Proofs.lean"),
  ("PILean/Axes/Sample.lean", include_str "../../PILean/Axes/Sample.lean"),
  ("PILean/Axes/Series.lean", include_str "../../PILean/Axes/Series.lean"),
  ("PILean/Canvas.lean", include_str "../../PILean/Canvas.lean"),
  ("PILean/CheckLevel.lean", include_str "../../PILean/CheckLevel.lean"),
  ("PILean/Color.lean", include_str "../../PILean/Color.lean"),
  ("PILean/CompGeom.lean", include_str "../../PILean/CompGeom.lean"),
  ("PILean/CompGeom/Convex.lean", include_str "../../PILean/CompGeom/Convex.lean"),
  ("PILean/CompGeom/Delaunay.lean", include_str "../../PILean/CompGeom/Delaunay.lean"),
  ("PILean/CompGeom/Draw.lean", include_str "../../PILean/CompGeom/Draw.lean"),
  ("PILean/CompGeom/Newton.lean", include_str "../../PILean/CompGeom/Newton.lean"),
  ("PILean/CompGeom/Voronoi.lean", include_str "../../PILean/CompGeom/Voronoi.lean"),
  ("PILean/Compositor/Draw.lean", include_str "../../PILean/Compositor/Draw.lean"),
  ("PILean/Compositor/Pixel.lean", include_str "../../PILean/Compositor/Pixel.lean"),
  ("PILean/Compositor/Proofs.lean", include_str "../../PILean/Compositor/Proofs.lean"),
  ("PILean/Compositor/Span.lean", include_str "../../PILean/Compositor/Span.lean"),
  ("PILean/Diagram/Basic.lean", include_str "../../PILean/Diagram/Basic.lean"),
  ("PILean/Diagram/CommDiagram.lean", include_str "../../PILean/Diagram/CommDiagram.lean"),
  ("PILean/Diagram/Graph.lean", include_str "../../PILean/Diagram/Graph.lean"),
  ("PILean/Diagram/Group.lean", include_str "../../PILean/Diagram/Group.lean"),
  ("PILean/Diagram/Hasse.lean", include_str "../../PILean/Diagram/Hasse.lean"),
  ("PILean/Diagram/Lattice.lean", include_str "../../PILean/Diagram/Lattice.lean"),
  ("PILean/Diagram/Path.lean", include_str "../../PILean/Diagram/Path.lean"),
  ("PILean/Diagram/Perm.lean", include_str "../../PILean/Diagram/Perm.lean"),
  ("PILean/Diagram/Quiver.lean", include_str "../../PILean/Diagram/Quiver.lean"),
  ("PILean/Diagram/Sequence.lean", include_str "../../PILean/Diagram/Sequence.lean"),
  ("PILean/Diagram/SetSystem.lean", include_str "../../PILean/Diagram/SetSystem.lean"),
  ("PILean/Diagram/Tree.lean", include_str "../../PILean/Diagram/Tree.lean"),
  ("PILean/Diagram/Young.lean", include_str "../../PILean/Diagram/Young.lean"),
  ("PILean/Diagram/ZeroPole.lean", include_str "../../PILean/Diagram/ZeroPole.lean"),
  ("PILean/Euclid.lean", include_str "../../PILean/Euclid.lean"),
  ("PILean/Euclid/Circle.lean", include_str "../../PILean/Euclid/Circle.lean"),
  ("PILean/Euclid/Conic.lean", include_str "../../PILean/Euclid/Conic.lean"),
  ("PILean/Euclid/Draw.lean", include_str "../../PILean/Euclid/Draw.lean"),
  ("PILean/Euclid/Field.lean", include_str "../../PILean/Euclid/Field.lean"),
  ("PILean/Euclid/Line.lean", include_str "../../PILean/Euclid/Line.lean"),
  ("PILean/Euclid/Proofs.lean", include_str "../../PILean/Euclid/Proofs.lean"),
  ("PILean/Euclid/Triangle.lean", include_str "../../PILean/Euclid/Triangle.lean"),
  ("PILean/Euclid/TriangleProofs.lean", include_str "../../PILean/Euclid/TriangleProofs.lean"),
  ("PILean/Exact.lean", include_str "../../PILean/Exact.lean"),
  ("PILean/Exact/Algebraic.lean", include_str "../../PILean/Exact/Algebraic.lean"),
  ("PILean/Exact/Plane.lean", include_str "../../PILean/Exact/Plane.lean"),
  ("PILean/Exact/RealCyc.lean", include_str "../../PILean/Exact/RealCyc.lean"),
  ("PILean/Exact/Spec.lean", include_str "../../PILean/Exact/Spec.lean"),
  ("PILean/Explorer.lean", include_str "../../PILean/Explorer.lean"),
  ("PILean/Geometry.lean", include_str "../../PILean/Geometry.lean"),
  ("PILean/Graph/Bundle.lean", include_str "../../PILean/Graph/Bundle.lean"),
  ("PILean/Graph/Channel.lean", include_str "../../PILean/Graph/Channel.lean"),
  ("PILean/Graph/Check.lean", include_str "../../PILean/Graph/Check.lean"),
  ("PILean/Graph/Compound.lean", include_str "../../PILean/Graph/Compound.lean"),
  ("PILean/Graph/Coordinates.lean", include_str "../../PILean/Graph/Coordinates.lean"),
  ("PILean/Graph/Dot.lean", include_str "../../PILean/Graph/Dot.lean"),
  ("PILean/Graph/Draw.lean", include_str "../../PILean/Graph/Draw.lean"),
  ("PILean/Graph/Fixed.lean", include_str "../../PILean/Graph/Fixed.lean"),
  ("PILean/Graph/Layered.lean", include_str "../../PILean/Graph/Layered.lean"),
  ("PILean/Graph/Layering.lean", include_str "../../PILean/Graph/Layering.lean"),
  ("PILean/Graph/Layout.lean", include_str "../../PILean/Graph/Layout.lean"),
  ("PILean/Graph/Model.lean", include_str "../../PILean/Graph/Model.lean"),
  ("PILean/Graph/Nested.lean", include_str "../../PILean/Graph/Nested.lean"),
  ("PILean/Graph/Ordering.lean", include_str "../../PILean/Graph/Ordering.lean"),
  ("PILean/Graph/Pack.lean", include_str "../../PILean/Graph/Pack.lean"),
  ("PILean/Graph/Planar.lean", include_str "../../PILean/Graph/Planar.lean"),
  ("PILean/Graph/Proofs.lean", include_str "../../PILean/Graph/Proofs.lean"),
  ("PILean/Graph/Route.lean", include_str "../../PILean/Graph/Route.lean"),
  ("PILean/Graph/Simple.lean", include_str "../../PILean/Graph/Simple.lean"),
  ("PILean/Graph/Simplex.lean", include_str "../../PILean/Graph/Simplex.lean"),
  ("PILean/Graph/Spec.lean", include_str "../../PILean/Graph/Spec.lean"),
  ("PILean/Graph/Straight.lean", include_str "../../PILean/Graph/Straight.lean"),
  ("PILean/Graph/Stress.lean", include_str "../../PILean/Graph/Stress.lean"),
  ("PILean/Graph/Web.lean", include_str "../../PILean/Graph/Web.lean"),
  ("PILean/Hyperbolic.lean", include_str "../../PILean/Hyperbolic.lean"),
  ("PILean/Hyperbolic/Disk.lean", include_str "../../PILean/Hyperbolic/Disk.lean"),
  ("PILean/Hyperbolic/Modular.lean", include_str "../../PILean/Hyperbolic/Modular.lean"),
  ("PILean/Hyperbolic/Proofs.lean", include_str "../../PILean/Hyperbolic/Proofs.lean"),
  ("PILean/Hyperbolic/UHP.lean", include_str "../../PILean/Hyperbolic/UHP.lean"),
  ("PILean/Image/Basic.lean", include_str "../../PILean/Image/Basic.lean"),
  ("PILean/Image/Ops.lean", include_str "../../PILean/Image/Ops.lean"),
  ("PILean/Image/Proofs.lean", include_str "../../PILean/Image/Proofs.lean"),
  ("PILean/Logic.lean", include_str "../../PILean/Logic.lean"),
  ("PILean/Logic/Automaton.lean", include_str "../../PILean/Logic/Automaton.lean"),
  ("PILean/Logic/Basic.lean", include_str "../../PILean/Logic/Basic.lean"),
  ("PILean/Logic/Derivation.lean", include_str "../../PILean/Logic/Derivation.lean"),
  ("PILean/Logic/Natural.lean", include_str "../../PILean/Logic/Natural.lean"),
  ("PILean/Logic/Order.lean", include_str "../../PILean/Logic/Order.lean"),
  ("PILean/Logic/RowOp.lean", include_str "../../PILean/Logic/RowOp.lean"),
  ("PILean/Logic/Sorting.lean", include_str "../../PILean/Logic/Sorting.lean"),
  ("PILean/Logic/SyntaxTree.lean", include_str "../../PILean/Logic/SyntaxTree.lean"),
  ("PILean/Logic/Table.lean", include_str "../../PILean/Logic/Table.lean"),
  ("PILean/Logic/Venn.lean", include_str "../../PILean/Logic/Venn.lean"),
  ("PILean/Outline.lean", include_str "../../PILean/Outline.lean"),
  ("PILean/Panel/Basic.lean", include_str "../../PILean/Panel/Basic.lean"),
  ("PILean/Panel/CommDiagram.lean", include_str "../../PILean/Panel/CommDiagram.lean"),
  ("PILean/Panel/CommGrid.lean", include_str "../../PILean/Panel/CommGrid.lean"),
  ("PILean/Panel/CommProofs.lean", include_str "../../PILean/Panel/CommProofs.lean"),
  ("PILean/Panel/CommRoute.lean", include_str "../../PILean/Panel/CommRoute.lean"),
  ("PILean/Panel/CommText.lean", include_str "../../PILean/Panel/CommText.lean"),
  ("PILean/Panel/Crowded.lean", include_str "../../PILean/Panel/Crowded.lean"),
  ("PILean/Panel/Diagram.lean", include_str "../../PILean/Panel/Diagram.lean"),
  ("PILean/Panel/Drawn.lean", include_str "../../PILean/Panel/Drawn.lean"),
  ("PILean/Panel/Graph.lean", include_str "../../PILean/Panel/Graph.lean"),
  ("PILean/Panel/Number.lean", include_str "../../PILean/Panel/Number.lean"),
  ("PILean/Panel/Plane.lean", include_str "../../PILean/Panel/Plane.lean"),
  ("PILean/Path/Morph.lean", include_str "../../PILean/Path/Morph.lean"),
  ("PILean/Path/Tween.lean", include_str "../../PILean/Path/Tween.lean"),
  ("PILean/Pdf/Check.lean", include_str "../../PILean/Pdf/Check.lean"),
  ("PILean/Pdf/Figures.lean", include_str "../../PILean/Pdf/Figures.lean"),
  ("PILean/Pdf/Object.lean", include_str "../../PILean/Pdf/Object.lean"),
  ("PILean/Pdf/Read.lean", include_str "../../PILean/Pdf/Read.lean"),
  ("PILean/Pdf/Write.lean", include_str "../../PILean/Pdf/Write.lean"),
  ("PILean/Picture.lean", include_str "../../PILean/Picture.lean"),
  ("PILean/Picture/Basic.lean", include_str "../../PILean/Picture/Basic.lean"),
  ("PILean/Picture/Boolean.lean", include_str "../../PILean/Picture/Boolean.lean"),
  ("PILean/Picture/Build.lean", include_str "../../PILean/Picture/Build.lean"),
  ("PILean/Picture/Curve.lean", include_str "../../PILean/Picture/Curve.lean"),
  ("PILean/Picture/Decorate.lean", include_str "../../PILean/Picture/Decorate.lean"),
  ("PILean/Picture/Faithful.lean", include_str "../../PILean/Picture/Faithful.lean"),
  ("PILean/Picture/Floating.lean", include_str "../../PILean/Picture/Floating.lean"),
  ("PILean/Picture/Geometry.lean", include_str "../../PILean/Picture/Geometry.lean"),
  ("PILean/Picture/Hiding.lean", include_str "../../PILean/Picture/Hiding.lean"),
  ("PILean/Picture/Intersect.lean", include_str "../../PILean/Picture/Intersect.lean"),
  ("PILean/Picture/Lawful.lean", include_str "../../PILean/Picture/Lawful.lean"),
  ("PILean/Picture/Length.lean", include_str "../../PILean/Picture/Length.lean"),
  ("PILean/Picture/Marks.lean", include_str "../../PILean/Picture/Marks.lean"),
  ("PILean/Picture/Meet.lean", include_str "../../PILean/Picture/Meet.lean"),
  ("PILean/Picture/Name.lean", include_str "../../PILean/Picture/Name.lean"),
  ("PILean/Picture/Page.lean", include_str "../../PILean/Picture/Page.lean"),
  ("PILean/Picture/Pattern.lean", include_str "../../PILean/Picture/Pattern.lean"),
  ("PILean/Picture/Place.lean", include_str "../../PILean/Picture/Place.lean"),
  ("PILean/Picture/Region.lean", include_str "../../PILean/Picture/Region.lean"),
  ("PILean/Picture/Render.lean", include_str "../../PILean/Picture/Render.lean"),
  ("PILean/Picture/Resolve.lean", include_str "../../PILean/Picture/Resolve.lean"),
  ("PILean/Picture/Scalar.lean", include_str "../../PILean/Picture/Scalar.lean"),
  ("PILean/Picture/Style.lean", include_str "../../PILean/Picture/Style.lean"),
  ("PILean/Picture/TeXParts.lean", include_str "../../PILean/Picture/TeXParts.lean"),
  ("PILean/Picture/Theme.lean", include_str "../../PILean/Picture/Theme.lean"),
  ("PILean/Picture/Tips.lean", include_str "../../PILean/Picture/Tips.lean"),
  ("PILean/Picture/Visibility.lean", include_str "../../PILean/Picture/Visibility.lean"),
  ("PILean/Plane.lean", include_str "../../PILean/Plane.lean"),
  ("PILean/Plane/Basic.lean", include_str "../../PILean/Plane/Basic.lean"),
  ("PILean/Plane/Check.lean", include_str "../../PILean/Plane/Check.lean"),
  ("PILean/Plane/Draw.lean", include_str "../../PILean/Plane/Draw.lean"),
  ("PILean/Plane/Frame.lean", include_str "../../PILean/Plane/Frame.lean"),
  ("PILean/Plane/Graph.lean", include_str "../../PILean/Plane/Graph.lean"),
  ("PILean/Plane/Motion.lean", include_str "../../PILean/Plane/Motion.lean"),
  ("PILean/Plane/MotionOutput.lean", include_str "../../PILean/Plane/MotionOutput.lean"),
  ("PILean/Plane/MotionPanels.lean", include_str "../../PILean/Plane/MotionPanels.lean"),
  ("PILean/Plane/MotionPlan.lean", include_str "../../PILean/Plane/MotionPlan.lean"),
  ("PILean/Plane/Render.lean", include_str "../../PILean/Plane/Render.lean"),
  ("PILean/Plot/Check.lean", include_str "../../PILean/Plot/Check.lean"),
  ("PILean/Plot/Exact.lean", include_str "../../PILean/Plot/Exact.lean"),
  ("PILean/Plot/Figure.lean", include_str "../../PILean/Plot/Figure.lean"),
  ("PILean/Plot/Proofs.lean", include_str "../../PILean/Plot/Proofs.lean"),
  ("PILean/Plot/Sample.lean", include_str "../../PILean/Plot/Sample.lean"),
  ("PILean/Plot/Scale.lean", include_str "../../PILean/Plot/Scale.lean"),
  ("PILean/Plot/Ticks.lean", include_str "../../PILean/Plot/Ticks.lean"),
  ("PILean/Png.lean", include_str "../../PILean/Png.lean"),
  ("PILean/Png/Checksum.lean", include_str "../../PILean/Png/Checksum.lean"),
  ("PILean/Png/Deflate.lean", include_str "../../PILean/Png/Deflate.lean"),
  ("PILean/Png/Inflate.lean", include_str "../../PILean/Png/Inflate.lean"),
  ("PILean/Png/Proofs.lean", include_str "../../PILean/Png/Proofs.lean"),
  ("PILean/Png/Read.lean", include_str "../../PILean/Png/Read.lean"),
  ("PILean/Png/Tables.lean", include_str "../../PILean/Png/Tables.lean"),
  ("PILean/Png/Types.lean", include_str "../../PILean/Png/Types.lean"),
  ("PILean/Png/Write.lean", include_str "../../PILean/Png/Write.lean"),
  ("PILean/Raster/Blur.lean", include_str "../../PILean/Raster/Blur.lean"),
  ("PILean/Raster/Canvas.lean", include_str "../../PILean/Raster/Canvas.lean"),
  ("PILean/Raster/Coverage.lean", include_str "../../PILean/Raster/Coverage.lean"),
  ("PILean/Raster/DomainColouring.lean", include_str "../../PILean/Raster/DomainColouring.lean"),
  ("PILean/Raster/Draw.lean", include_str "../../PILean/Raster/Draw.lean"),
  ("PILean/Raster/Proofs.lean", include_str "../../PILean/Raster/Proofs.lean"),
  ("PILean/Raster/Redraw.lean", include_str "../../PILean/Raster/Redraw.lean"),
  ("PILean/Raster/SrgbTables.lean", include_str "../../PILean/Raster/SrgbTables.lean"),
  ("PILean/Raster/Stroke.lean", include_str "../../PILean/Raster/Stroke.lean"),
  ("PILean/Raster/SvgRender.lean", include_str "../../PILean/Raster/SvgRender.lean"),
  ("PILean/Scene.lean", include_str "../../PILean/Scene.lean"),
  ("PILean/Scene/Bake.lean", include_str "../../PILean/Scene/Bake.lean"),
  ("PILean/Scene/Basic.lean", include_str "../../PILean/Scene/Basic.lean"),
  ("PILean/Scene/Build.lean", include_str "../../PILean/Scene/Build.lean"),
  ("PILean/Scene/Clip.lean", include_str "../../PILean/Scene/Clip.lean"),
  ("PILean/Scene/Drawn.lean", include_str "../../PILean/Scene/Drawn.lean"),
  ("PILean/Scene/Effect.lean", include_str "../../PILean/Scene/Effect.lean"),
  ("PILean/Scene/Near.lean", include_str "../../PILean/Scene/Near.lean"),
  ("PILean/Scene/Number.lean", include_str "../../PILean/Scene/Number.lean"),
  ("PILean/Scene/Proofs.lean", include_str "../../PILean/Scene/Proofs.lean"),
  ("PILean/Scene/Rate.lean", include_str "../../PILean/Scene/Rate.lean"),
  ("PILean/Scene/Semantics.lean", include_str "../../PILean/Scene/Semantics.lean"),
  ("PILean/Scene/Slides.lean", include_str "../../PILean/Scene/Slides.lean"),
  ("PILean/Scene/Track.lean", include_str "../../PILean/Scene/Track.lean"),
  ("PILean/Scene/Video.lean", include_str "../../PILean/Scene/Video.lean"),
  ("PILean/Scene/Web.lean", include_str "../../PILean/Scene/Web.lean"),
  ("PILean/Sort.lean", include_str "../../PILean/Sort.lean"),
  ("PILean/Style.lean", include_str "../../PILean/Style.lean"),
  ("PILean/Svg.lean", include_str "../../PILean/Svg.lean"),
  ("PILean/Svg/Inert.lean", include_str "../../PILean/Svg/Inert.lean"),
  ("PILean/Text/Engine.lean", include_str "../../PILean/Text/Engine.lean"),
  ("PILean/Text/Lettering.lean", include_str "../../PILean/Text/Lettering.lean"),
  ("PILean/Text/LetteringArrows.lean", include_str "../../PILean/Text/LetteringArrows.lean"),
  ("PILean/Text/LetteringCompose.lean", include_str "../../PILean/Text/LetteringCompose.lean"),
  ("PILean/Text/LetteringGlyphs.lean", include_str "../../PILean/Text/LetteringGlyphs.lean"),
  ("PILean/Text/LetteringGreek.lean", include_str "../../PILean/Text/LetteringGreek.lean"),
  ("PILean/Text/LetteringLatin.lean", include_str "../../PILean/Text/LetteringLatin.lean"),
  ("PILean/Text/LetteringLower.lean", include_str "../../PILean/Text/LetteringLower.lean"),
  ("PILean/Text/LetteringMath.lean", include_str "../../PILean/Text/LetteringMath.lean"),
  ("PILean/Text/LetteringScripts.lean", include_str "../../PILean/Text/LetteringScripts.lean"),
  ("PILean/Text/LetteringSymbols.lean", include_str "../../PILean/Text/LetteringSymbols.lean"),
  ("PILean/Text/LetteringTypo.lean", include_str "../../PILean/Text/LetteringTypo.lean"),
  ("PILean/Text/TeX.lean", include_str "../../PILean/Text/TeX.lean"),
  ("PILean/Text/TeXFull.lean", include_str "../../PILean/Text/TeXFull.lean"),
  ("PILean/Text/TeXOutline.lean", include_str "../../PILean/Text/TeXOutline.lean"),
  ("PILean/Topology.lean", include_str "../../PILean/Topology.lean"),
  ("PILean/Topology/Basic.lean", include_str "../../PILean/Topology/Basic.lean"),
  ("PILean/Topology/Braid.lean", include_str "../../PILean/Topology/Braid.lean"),
  ("PILean/Topology/Cobordism.lean", include_str "../../PILean/Topology/Cobordism.lean"),
  ("PILean/Topology/Complex.lean", include_str "../../PILean/Topology/Complex.lean"),
  ("PILean/Topology/Covering.lean", include_str "../../PILean/Topology/Covering.lean"),
  ("PILean/Topology/KnotTable.lean", include_str "../../PILean/Topology/KnotTable.lean"),
  ("PILean/Topology/Laurent.lean", include_str "../../PILean/Topology/Laurent.lean"),
  ("PILean/Topology/Link.lean", include_str "../../PILean/Topology/Link.lean"),
  ("PILean/Topology/Polygon.lean", include_str "../../PILean/Topology/Polygon.lean"),
  ("PILean/Topology/Reidemeister.lean", include_str "../../PILean/Topology/Reidemeister.lean"),
  ("PILean/Topology/Surface.lean", include_str "../../PILean/Topology/Surface.lean"),
  ("PILean/Trust/Attr.lean", include_str "../../PILean/Trust/Attr.lean"),
  ("PILean/Trust/Audit.lean", include_str "../../PILean/Trust/Audit.lean"),
  ("PILean/Trust/AuditOutput.lean", include_str "../../PILean/Trust/AuditOutput.lean"),
  ("PILean/Trust/AuditReplay.lean", include_str "../../PILean/Trust/AuditReplay.lean"),
  ("PILean/Trust/AuditSources.lean", include_str "../../PILean/Trust/AuditSources.lean"),
  ("PILean/Trust/Build.lean", include_str "../../PILean/Trust/Build.lean"),
  ("PILean/Trust/Decode.lean", include_str "../../PILean/Trust/Decode.lean"),
  ("PILean/Trust/Figure.lean", include_str "../../PILean/Trust/Figure.lean"),
  ("PILean/Trust/Files.lean", include_str "../../PILean/Trust/Files.lean"),
  ("PILean/Trust/Fingerprint.lean", include_str "../../PILean/Trust/Fingerprint.lean"),
  ("PILean/Trust/Json.lean", include_str "../../PILean/Trust/Json.lean"),
  ("PILean/Trust/LeantexBuild.lean", include_str "../../PILean/Trust/LeantexBuild.lean"),
  ("PILean/Trust/Manifest.lean", include_str "../../PILean/Trust/Manifest.lean"),
  ("PILean/Trust/Motion.lean", include_str "../../PILean/Trust/Motion.lean"),
  ("PILean/Trust/Opacity.lean", include_str "../../PILean/Trust/Opacity.lean"),
  ("PILean/Trust/Provenance.lean", include_str "../../PILean/Trust/Provenance.lean"),
  ("PILean/Trust/Renderer.lean", include_str "../../PILean/Trust/Renderer.lean"),
  ("PILean/Trust/SceneFigure.lean", include_str "../../PILean/Trust/SceneFigure.lean"),
  ("PILean/Trust/Sha256.lean", include_str "../../PILean/Trust/Sha256.lean"),
  ("PILean/Trust/Sha256Proofs.lean", include_str "../../PILean/Trust/Sha256Proofs.lean"),
  ("PILean/Trust/Untrusted.lean", include_str "../../PILean/Trust/Untrusted.lean"),
  ("PILean/Trust/Verify.lean", include_str "../../PILean/Trust/Verify.lean"),
  ("PILean/Version.lean", include_str "../../PILean/Version.lean"),
  ("PILean/Video.lean", include_str "../../PILean/Video.lean"),
  ("PILean/Video/Animation.lean", include_str "../../PILean/Video/Animation.lean"),
  ("PILean/Video/Bytes.lean", include_str "../../PILean/Video/Bytes.lean"),
  ("PILean/Video/H264/Bits.lean", include_str "../../PILean/Video/H264/Bits.lean"),
  ("PILean/Video/H264/Color.lean", include_str "../../PILean/Video/H264/Color.lean"),
  ("PILean/Video/H264/Encode.lean", include_str "../../PILean/Video/H264/Encode.lean"),
  ("PILean/Video/H264/Read.lean", include_str "../../PILean/Video/H264/Read.lean"),
  ("PILean/Video/H264/Tables.lean", include_str "../../PILean/Video/H264/Tables.lean"),
  ("PILean/Video/Mov.lean", include_str "../../PILean/Video/Mov.lean"),
  ("PILean/Video/MovRead.lean", include_str "../../PILean/Video/MovRead.lean"),
  ("PILean/Video/Mp4.lean", include_str "../../PILean/Video/Mp4.lean"),
  ("PILean/Video/Mp4Read.lean", include_str "../../PILean/Video/Mp4Read.lean"),
  ("PILean/Video/QtRle.lean", include_str "../../PILean/Video/QtRle.lean"),
  ("PILean/Video/QtRleRead.lean", include_str "../../PILean/Video/QtRleRead.lean"),
  ("PILeanTest/Audit.lean", include_str "../../PILeanTest/Audit.lean"),
  ("lakefile.lean", include_str "../../lakefile.lean"),
  ("lean-toolchain", include_str "../../lean-toolchain")]

/-- The version of Lean that this program runs: its version and the commit it was built from. -/
def leanVersionLine : String := s!"Lean {Lean.versionString}, commit {Lean.githash}"

/-- The identity of the audit (`auditIdentityOf` of `auditSources` and `leanVersionLine`). -/
def auditIdentity : String := auditIdentityOf leanVersionLine auditSources

/-- The term of the string literal of a folder found where this module is compiled: `dir` with
every symbolic link resolved. -/
def folderLiteral (dir : System.FilePath) : TermElabM Expr := do
  return mkStrLit (← IO.FS.realPath dir).toString

/-- `build_toolchain_dir%` is the library folder of the Lean that compiles the term (`getLibDir` of
the running `lean`), as a string literal. -/
elab "build_toolchain_dir%" : term => do folderLiteral (← getLibDir (← getBuildDir))

/-- The folder of LeAnTeX's `.olean` files of the workspace of PILean's package, when PILean's
package has one: the package's folder is the one above `.lake/build/lib/lean` of the folder
`pileanLib` of PILean's `.olean` files, and the folder is
`.lake/packages/leantex/.lake/build/lib/lean` in it, when it holds `LeAnTeX.olean`. This identifies
a candidate only. Lake checks the independent build record before selecting a separate copy. -/
def ownLeantexDir? (pileanLib : System.FilePath) : IO (Option System.FilePath) := do
  let some pkg := (List.range 4).foldl (init := some pileanLib) fun p _ => p.bind (·.parent)
    | return none
  let dir := pkg / ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib" / "lean"
  return if ← (dir / "LeAnTeX.olean").pathExists then some dir else none

/-- The audit directory selected by Lake. The path is a local build input, separate from the
portable LeAnTeX record. Only the imported library and a matching package copy are candidates. -/
elab "build_leantex_dir%" : term => do
  let audit ← findOLean `PILean.Trust.Audit
  let some lib := (`PILean.Trust.Audit).components.foldl (init := some audit)
      fun p _ => p.bind (·.parent)
    | throwError "no folder for {audit}"
  let some build := lib.parent.bind (·.parent) | throwError "no build folder for {lib}"
  let [workspace, selected] := (← IO.FS.readFile (build / "leantex" / "AUDIT_DIR")).splitOn "\n"
    | throwError "Invalid LeAnTeX audit paths. Rebuild PILean in the current workspace."
  for root in [`LeAnTeX, `LeAnTeXFonts] do
    let file ← findOLean root
    let some dir := file.parent | throwError "no folder for {file}"
    unless (← IO.FS.realPath dir).toString == workspace do
      throwError "{file} is outside {workspace}. Check LEAN_PATH and rebuild PILean."
  if selected == workspace then return mkStrLit selected
  if let some own ← ownLeantexDir? lib then
    if (← IO.FS.realPath own).toString == selected then return ← folderLiteral own
  throwError "LeAnTeX's audit folder changed. Rebuild PILean in the current workspace."

/-- `build_pilean_dir%` is the folder that the `.olean` file of `PILean.Trust.Audit` is found in
where the term is compiled, without the module's own part `PILean/Trust/Audit.olean`, as a string
literal. -/
elab "build_pilean_dir%" : term => do
  let file ← findOLean `PILean.Trust.Audit
  let some dir := (`PILean.Trust.Audit).components.foldl (init := some file)
      fun p _ => p.bind (·.parent)
    | throwError "no folder for {file}"
  folderLiteral dir

/-- The library folder of the Lean that this module was compiled with. -/
def buildToolchainDir : String := build_toolchain_dir%

/-- The folder of the `.olean` files of PILean's library that this module was compiled with. -/
def buildPileanDir : String := build_pilean_dir%

/-- The folder of the `.olean` files of LeAnTeX that this module was compiled with. -/
def buildLeantexDir : String := build_leantex_dir%

end PILean.Trust
