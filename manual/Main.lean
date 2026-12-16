/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual.Html.Style
import PILeanManual
import PILeanVersoManual
import PILean.Trust.Opacity

/-!
# `pilean-manual`

Generates the manual: `lake exe pilean-manual --output _out`. The figures' pages must show their
highlighted source: a module whose source cannot be highlighted fails the build
(`--figure-code required`).
-/

open Verso.Genre.Manual

-- Every theorem linked to a figure of the manual writes out the whole figure, with every
-- definition of the manual it is built from (`PILean.Trust.figurePinProblem?`).
#assert_figures_pinned PILeanManual

-- No statement of the manual depends on how LeAnTeX sets a text (`PILean.Trust.Opacity`).
#assert_typesetter_opaque PILeanManual

/-- Add the Reference stylesheet to the standard styles of the manual. -/
private def manualConfig : RenderConfig :=
  let base : RenderConfig := {}
  { base with
    extraCss := base.extraCss.insert ⟨Verso.Genre.Manual.Html.Css.referenceStyle⟩ }

/-- Generates the manual with its figures. -/
def main (args : List String) : IO UInt32 :=
  PILeanVerso.Manual.withFigures (%doc PILeanManual) site_figures%
      ("--figure-code" :: "required" :: args) fun doc args =>
    manualMain doc (options := args) (config := manualConfig)
