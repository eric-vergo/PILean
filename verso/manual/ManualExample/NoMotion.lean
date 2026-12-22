/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanVersoManual
import ManualExample.Figures

/-!
# A manual without motions

A third, small document of the example's figures: a plot and the figures page. The adapter's
checks generate it and require that no page or file of its site carries the page player's script
or stylesheet.
-/

open Verso.Genre Manual
open PILeanVerso.Manual

#doc (Manual) "Figures without a motion" =>

# Pictures

:::figure ManualExample.trianglePlot (label := "triangle") (alt := "A line through the points (n, n(n+1)/2) for n from 0 to 12, rising from 0 to 78.") (links := ManualExample.trianglePoints_spec)
The triangular numbers.
:::

{figure_list}
