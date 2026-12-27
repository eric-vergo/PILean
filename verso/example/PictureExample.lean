/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PictureExample.Figures
import PictureExample.Diagrams
import PictureExample.Motions
import PictureExample.Blocks
import PictureExample.Trusted
import PictureExample.Refused
import PILean.Trust.Opacity

/-!
# The example's figures and theorems

The library of the example Blueprint: the figures and the theorems linked to them
(`PictureExample.Figures`, `PictureExample.Diagrams`), its motions (`PictureExample.Motions`),
two figures with theorems in code blocks of a chapter (`PictureExample.Blocks`), a
figure linked with a trusted library (`PictureExample.Trusted`) and a figure whose link the site's
table refuses (`PictureExample.Refused`).
-/

-- No statement of the example depends on how LeAnTeX sets a text (`PILean.Trust.Opacity`).
#assert_typesetter_opaque PictureExample
