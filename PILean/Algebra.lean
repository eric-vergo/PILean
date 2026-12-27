/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Basic
import PILean.Algebra.Cartan
import PILean.Algebra.Dynkin
import PILean.Algebra.DynkinTable
import PILean.Algebra.Coxeter
import PILean.Algebra.RootSystem
import PILean.Algebra.Weights
import PILean.Algebra.StringDiagram
import PILean.Algebra.IndexLattice
import PILean.Algebra.Subgroup
import PILean.Algebra.SpectralSequence
import PILean.Algebra.SpectralScene

/-!
# Pictures of algebra and of categories

Dynkin and Coxeter diagrams, root systems of rank 2 and weight diagrams, string diagrams, lattices
of subgroups and of fields, and the pages of a spectral sequence. Each is algebraic data with a
`draw` function that gives an element of a picture, so it goes into a picture with everything else
that a picture can hold.
-/
