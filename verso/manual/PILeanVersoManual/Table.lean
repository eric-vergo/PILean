/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import PILean.Trust.Attr
import PILeanVersoManual.Themes
import PILeanVersoManual.PageMeta

/-!
# `site_figures%`

The term `site_figures%` is PILean's `figures%` for a site: every declaration with the attribute
`figure` in the environment where it is used, sorted by module and then name, each with the files
`SiteOutputs` gives (the light files and, where the figure has them, the dark ones) and with its
standing (`PILean.Trust.figureStandingDecls`, checked again in this environment, set on every output
with the libraries that its links trust and the checker, as `figures%` does). Each figure's picture
must be drawn from the value that the kernel checked (`PILean.Trust.figureCodeProblem?`), and the
compiled code of a picture of a trusted standing must give the value that the kernel's term gives
(`PILean.Trust.compiledPictureProblem?`), as for `figures%`. A site draws a figure by the
`SiteOutputs` instance that Lean finds here, written into the table, so the instance that the check
saw is the one that draws.

For a figure with an accepted linked theorem, this instance must be of the trusted libraries: Lean's
own, PILean's (this adapter's package with it) and those that the figure's links name
(`PILean.Trust.rendererProblem?`). The instance of `ToOutputs` that Lean finds here must also be the
one that each link was checked with, as for `figures%`. Otherwise PILean does not know what the
site draws beside the label of a theorem, and `site_figures%` fails. Where a `SiteFigures` is
expected (the argument of `PILeanVerso.withFigures`) it also holds what each figure's page shows of
the code (`figurePageData`); elsewhere it is the `Array PILean.Trust.FigureEntry` alone.
-/

namespace PILeanVerso

open Lean Elab Term PILean.Trust

/-- `site_figures%` is the table of every declaration with the attribute `figure` in the imported
modules and the current one so far, sorted by module and then name, each rendered to its
`SiteOutputs` files with its standing set (`figureStandingDecls`): a `SiteFigures` with the page
data of each figure where one is expected, an `Array PILean.Trust.FigureEntry` otherwise. -/
syntax (name := siteFiguresTerm) "site_figures%" : term

/-- The elaborator of `site_figures%`. -/
@[term_elab siteFiguresTerm]
def elabSiteFigures : TermElab := fun _ expected? => do
  let env ← getEnv
  let wantsPages ← match expected? with
    | some t => pure ((← instantiateMVars t).isConstOf ``SiteFigures)
    | none => pure false
  let mut entries := #[]
  let mut pages : Array Lean.Json := #[]
  checkFiguresAlike (sortedFigures env)
  for r in sortedFigures env do
    if let some m ← figureCodeProblem? r.decl then
      throwError "site_figures%: the picture of {r.decl} is not drawn from the value that the \
        kernel checked: {m}"
    let (s, trusted, decls) ← figureStandingDecls r
    if s matches .linked _ | .linkedFloating _ then
      if let some m ← compiledPictureProblem? r.decl then
        throwError "site_figures%: the picture of {r.decl} has the standing {s.word}, but {m}"
    unless s.theorems.isEmpty do
      let scope : TrustScope := { named := trusted, renderer := ``SiteOutputs }
      let mods ← trustedModules scope r.decl
      if let some m ← rendererProblem? ``SiteOutputs r.decl mods then
        throwError "site_figures%: the figure {r.decl} has the standing {s.word}, but the site \
          would not draw it from its value by a trusted library: {m}"
    let standing ← quoteStanding s
    let outputs ← outputsTerm ``SiteOutputs ``SiteOutputs.siteOutputs r
    let roots := (← trustedRootTexts trusted).map fun t => (quote t : Term)
    entries := entries.push (← `(PILean.Trust.FigureEntry.mk
        (PILean.Trust.SourceData.mk $(quote r.module.toString) $(quote r.decl.toString)
          $(quote r.file) $(quote r.line) $(quote r.column) $(quote r.sourceHash))
        (fun _ => PILean.Trust.withStandingUnchecked $standing $outputs #[$roots,*]
          $(quote checkerId))))
    if wantsPages then
      pages := pages.push (← pageWithHeaders env (← figurePageData r s decls))
  let table ← `(show Array PILean.Trust.FigureEntry from #[$entries,*])
  if wantsPages then
    let json := (toJson pages).compress
    elabTerm (← `(PILeanVerso.SiteFigures.mk $table $(quote json))) expected?
  else elabTerm table expected?

end PILeanVerso
