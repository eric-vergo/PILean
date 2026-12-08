/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILean.Trust.AuditSources
import PILeanManual.ApiMeta

open Verso.Genre Manual
open PILeanManual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What the Reference Covers" =>
%%%
tag := "api-coverage"
%%%

The reference has one page for each module of the core: `PILean.lean` and each file below
`PILean/`. `lake exe pilean-manual-pages` finds the modules on disk and writes the page files.
Each page file holds only the name of the module, and `lake test` fails when the files are not
current. When the manual is built, the content of a page is read from the environment. It is the
docstrings of the module, then the Verso docstring block of each *public declaration* of the
module, in source order, with its signature.

The selection uses the shape of each name and what the environment records. It does not use
knowledge of how a declaration was made. A declaration of a module is public when all of these
conditions are true:

* The environment gives it a declaration range, that is, a position in the source of the module.
* It is not private.
* No component of its name starts with `_` or is a number.
* It is not the projection of a structure, a constructor or a recursor. The projections and the
  constructors are shown inside the block of their type, and they must have docstrings there. It
  is also not an auxiliary recursor or a `noConfusion` declaration.
* The declaration that its name is below is not an instance. A `deriving` clause puts what it
  defines below an instance.
* The declaration that its name is below is not a function, a value or a theorem. `let rec` and
  `where` put their helpers below these.

Thus the reference leaves out a declaration written by hand with such a name, as if it were
generated. Such a name is below an instance or a function, or has a component that starts with `_`.
Instances count as all other declarations do.

A public declaration is *covered* when it and the parts that its block shows have docstrings. It
is also covered when it is on the allow-list (`PILeanManual.apiAllowed?`). The allow-list has two
parts:

* the names of `PILeanManual.apiAllowList`, which is empty
* the instances without a docstring whose last name component starts with `inst`. Lean gives
  such names to an anonymous `instance` and to an instance from a `deriving` clause. But an
  instance that has such a name by hand is also allowed.

The page shows the reason under each allowed declaration. A public declaration that is not
covered stops the build of the manual. The manual's `lake test` counts again from the built
library, and checks that this sentence on the generated page has the same numbers:

{apiCoverage}
