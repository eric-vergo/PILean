/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.Trust.Sources
import PILeanManual.Trust.Builds
import PILeanManual.Trust.Proofs

open Verso.Genre Manual

#doc (Manual) "Trust and Proofs" =>
%%%
tag := "trust"
%%%

PILean is designed so that you can find the Lean that made an image. Three parts help with this
task. Each part shows less than its name can suggest. Thus each chapter also tells what its part
does not show. The three parts are:

* a *source record* in the file, which tells which declaration drew the file. The record is an
  unsigned statement by the writer of the file. A file has a record only if the file was written
  with one.
* a *build* that renders the declarations again, a *fingerprint* of each drawing and its
  declaration, a *manifest*, and two checkers.
* *theorems* about the Lean object that a picture is drawn from. For four kinds of picture, the
  library proves lemmas. From these lemmas, an author can state such a theorem and link it to the
  picture with `figure_links`. A picture has a theorem only if its author wrote one.

These three parts do not prove that the pixels are correct. The theorems are about exact
numbers and lists. The calculation from these numbers to pixels uses floating-point arithmetic.
Tests examine this calculation, but no theorem proves it.

{include 1 PILeanManual.Trust.Sources}

{include 1 PILeanManual.Trust.Builds}

{include 1 PILeanManual.Trust.Proofs}
