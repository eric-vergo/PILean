/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lake

/-!
# A library that a link of the example trusts

A Lake package of the test tree with two module roots, `ExampleTrustLib` and `ExampleTrustMore`.
The example links a figure drawn from both with a clause `trusting ExampleTrustLib,
ExampleTrustMore`, and another figure with a clause that names `ExampleTrustLib` only. Where the
site's table of figures imports both roots, PILean refuses the second link: the package holds a
module whose root the clause does not name.
-/

open Lake DSL

package «pilean-example-trust» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- The first root. -/
lean_lib ExampleTrustLib

/-- The second root. -/
lean_lib ExampleTrustMore
