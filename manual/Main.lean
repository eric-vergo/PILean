/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual.Html.Style
import PILeanManual
import PILeanManual.CodeColors
import PILeanManual.Revision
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

/-- Keep the range tables in document order. When columns are too narrow, put the label
next to each value. The native headers supply the accessible names in both layouts.
A column is at least as wide as its longest word. Only code can break inside a word. On a narrow
screen the table of the objects of Mathlib has one block for each object. -/
private def tableStyle : String := r#"
footer[id^="pilean-"] { font-family: var(--verso-text-font-family); }
footer[id$="-source-revision"] code {
  white-space: normal;
  overflow-wrap: anywhere;
}

[id^="range-"] ~ table.tabular {
  width: 100%;
  border-spacing: 0.5rem 1rem;
}
table.tabular p {
  word-break: normal;
  overflow-wrap: break-word;
}
table.tabular th p { overflow-wrap: normal; }
table.tabular td code { overflow-wrap: anywhere; }
#mathlib-objects-table ~ table.tabular td {
  &:nth-child(1) { min-width: 11rem; }
  &:nth-child(2) { min-width: 13rem; }
  & code { font-size: 0.875em; }
}
[id^="range-"] ~ table.tabular td code {
  display: inline-block;
  max-width: 100%;
  overflow-wrap: anywhere;
  word-break: normal;
}

@media screen and (min-width: 70rem) {
  [id^="range-"] ~ table.tabular td:has(code) {
    min-width: 6.25rem;
  }
  table.tabular:not([id^="range-"] ~ table.tabular) td:has(> p > code:only-child) {
    min-width: 7.5rem;
  }
}

/* A table that is wider than a narrow screen scrolls in its own box, not with the page. */
@media screen and (max-width: 48rem) {
  table.tabular:not([id^="range-"] ~ table.tabular) {
    display: block;
    max-width: 100%;
    overflow-x: auto;
    & th, & td { min-width: 7.25rem; }
    & td code { overflow-wrap: anywhere; }
  }
  #mathlib-objects-table ~ table.tabular {
    & thead {
      position: absolute;
      width: 1px;
      height: 1px;
      overflow: hidden;
      clip-path: inset(50%);
    }
    & tbody { display: block; }
    & tbody tr {
      display: grid;
      gap: 0.35rem;
      border-top: 1px solid var(--verso-border-color, currentColor);
      padding-block: 0.75rem;
    }
    & td, & td:nth-child(1), & td:nth-child(2) { min-width: 0; padding: 0; }
    & td p { margin: 0; }
    & td:nth-child(4) p::before { content: "About: "; }
  }
}

@media (max-width: 70rem), print {
  [id^="range-table-"] ~ table.tabular {
    --first: "Capability";
    --second: "Reference";
    --third: "PILean today";
    --fourth: "This round";
    --fifth: "Planned example";
    --sixth: "What a link can state";
  }
  #range-table-7-7-2-the-twelve-showpieces ~ table.tabular {
    --first: "Showpiece";
    --second: "Mathlib declarations";
    --third: "Picture";
    --fourth: "Package";
    --fifth: "Standing expected";
    --sixth: "What the link states";
  }
  [id^="range-the-gallery-list-"] ~ table.tabular {
    --first: "Id";
    --second: "Picture";
    --third: "Area";
    --fourth: "The mathematics it shows";
    --fifth: "Capabilities it exercises";
    --sixth: "Needs";
  }
  [id^="range-the-reel-list-"] ~ table.tabular {
    --first: "Id";
    --second: "Scene";
    --third: "Manim example";
    --fourth: "What it shows";
    --fifth: "Features";
  }
  [id^="range-the-reel-list-"] ~ table.tabular:not(:has(th:nth-child(5))) {
    --third: "What it shows";
    --fourth: "Features";
  }
  #range-counts ~ table.tabular {
    --first: "Table";
    --second: "Rows";
    --third: "Present today";
    --fourth: "Partial today";
    --fifth: "Absent today";
    --sixth: "Delivered this round";
    --seventh: "Not supported this round";
  }

  [id^="range-"] ~ table.tabular:has(th:nth-child(4)) {
    display: block;
    & thead {
      position: absolute;
      width: 1px;
      height: 1px;
      overflow: hidden;
      clip-path: inset(50%);
    }
    & tbody { display: block; }
    & tbody tr {
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(min(100%, 18rem), 1fr));
      gap: 0.75rem 1rem;
      border-top: 1px solid var(--verso-border-color, currentColor);
      padding-block: 1rem;
      break-inside: avoid;
    }
    & td { min-width: 0; }
    & td::before {
      display: block;
      font-family: var(--verso-text-font-family);
      font-weight: bold;
      content: var(--label);
      content: var(--label) / "";
    }
    & td:nth-child(1) { --label: var(--first); }
    & td:nth-child(2) { --label: var(--second); }
    & td:nth-child(3) { --label: var(--third); }
    & td:nth-child(4) { --label: var(--fourth); }
    & td:nth-child(5) { --label: var(--fifth); }
    & td:nth-child(6) { --label: var(--sixth); }
    & td:nth-child(7) { --label: var(--seventh); }
  }
}
"#

/-- A block of code that is wider than its column shows that it scrolls: an edge in the color of the
text where the code goes on, and a scroll bar where the browser shows one. The two covers in the
color of the page move with the code and hide the edge at the end of the line, so the edge is seen
only on a side with more code. -/
private def codeStyle : String := r#"
main :is(pre, code.hl.lean.block) {
  --pilean-code-page: var(--verso-background-color);
  --pilean-code-edge: color-mix(in srgb, var(--verso-text-color) 45%, transparent);
  background:
    linear-gradient(to right, var(--pilean-code-page) 40%, transparent)
      left / 2.5rem 100% no-repeat local,
    linear-gradient(to left, var(--pilean-code-page) 40%, transparent)
      right / 2.5rem 100% no-repeat local,
    linear-gradient(to right, var(--pilean-code-edge), transparent)
      left / 0.75rem 100% no-repeat scroll,
    linear-gradient(to left, var(--pilean-code-edge), transparent)
      right / 0.75rem 100% no-repeat scroll;
  &::-webkit-scrollbar { height: 0.5rem; }
  &::-webkit-scrollbar-thumb { background: var(--pilean-code-edge); border-radius: 0.25rem; }
}
main .pilean-page-code :is(pre, code.hl.lean.block) { --pilean-code-page: var(--pilean-surface); }
@media print {
  main :is(pre, code.hl.lean.block) { background: none; }
}
"#

/-- The grid of pictures of the front page: as many columns as fit, one on a phone. -/
private def picturesStyle : String := r#"
.manual-pictures {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(min(100%, 15rem), 1fr));
  gap: 1.5rem;
  align-items: end;
  margin-block: 1.5rem;
}
.manual-pictures > * { min-width: 0; margin: 0; }
"#

/-- Add the Reference stylesheet, the style and the colors of the code blocks, the grid and the
range layout to the standard styles of the manual. -/
private def manualConfig (revision : Option String) : RenderConfig :=
  let base : RenderConfig := {}
  let footer : Lean.Html := match revision with
    | some rev => .element "footer" #[("id", "pilean-source-revision")] (.seq #[
        .text "PILean source revision ", .element "code" #[] (.text rev)])
    | none => .element "footer" #[("id", "pilean-local-preview")] (.text
        "Local preview. The generator and a clean checkout have no confirmed common revision.")
  { base with
    extraContents := base.extraContents.push footer
    extraCss := ((((base.extraCss.insert ⟨Verso.Genre.Manual.Html.Css.referenceStyle⟩).insert
      ⟨codeStyle⟩).insert ⟨PILeanManual.codeColorStyle⟩).insert ⟨picturesStyle⟩).insert
      ⟨tableStyle⟩ }

private def builtRevision : Option String := manual_revision%

/-- The manual and its test examples are separate Lean packages in one repository. -/
private def sourceOptions (o : PILeanVerso.SiteOptions) (file : String) : PILeanVerso.SiteOptions :=
  if file.startsWith "PILeanTest/" then { o with sourcePrefix := "" } else o

/-- Serialize names, ranges and complete source digests from the compiled page table
in name order. No files in the generated site or output directory supply these values. -/
private def compiledLocations (table : PILeanVerso.SiteFigures) : IO String := do
  let pages ← IO.ofExcept table.pages
  let used := PILeanVerso.Manual.usedFigures (%doc PILeanManual)
  let mut locations : Std.HashMap String PILeanVerso.CodeDecl := {}
  for use in used do
    let some p := pages[use.decl]? | throw <| IO.userError "Missing figure location."
    for d in #[p.figure] ++ p.theorems.map (·.decl) ++ p.related do
      if let some prior := locations[d.name]? then
        unless (prior.file, prior.line, prior.column, prior.endLine, prior.endColumn,
            prior.sourceHash) == (d.file, d.line, d.column, d.endLine, d.endColumn, d.sourceHash) do
          throw <| IO.userError "Conflicting declaration locations."
      locations := locations.insert d.name d
  let rows := locations.toArray.map (·.2) |>.qsort (·.name < ·.name)
  return (Lean.toJson rows).compress

/-- Save the compiled locations outside the site for comparison with the rendered links. -/
private def writeLocations (table : PILeanVerso.SiteFigures) (out : System.FilePath) : IO Unit := do
  let target := out / "pilean-locations.json"
  if (← target.symlinkMetadata.toBaseIO).toOption.any (·.type != .file) then
    throw <| IO.userError "Expected a regular location index."
  IO.FS.writeFile target (← compiledLocations table)

-- `site_figures%` checks the link of each figure of the manual again in this one declaration
set_option maxHeartbeats 2000000 in
/-- Use one source revision for the pages, figure manifests and reproduction commands.
Without matching build and checkout evidence, generate a labeled local preview. -/
def main (args : List String) : IO UInt32 := do
  let current ← PILeanManual.cleanRevision?
  let revision := if current == builtRevision then current else none
  let table : PILeanVerso.SiteFigures := site_figures%
  if args.contains "--location-digest" then
    unless args == ["--location-digest"] do return 2
    let some rev := revision
      | IO.eprintln "The generator does not match a clean checkout."; return 1
    let digest := PILean.Sha256.hex (PILean.Sha256.hashString (← compiledLocations table))
    IO.println s!"{rev} {digest}"
    return 0
  let opts : PILeanVerso.SiteOptions := {
    leanLinks := .none, commit := revision,
    repo := revision.map (fun _ => "https://github.com/eric-vergo/PILean"),
    sourcePrefix := if revision.isSome then "manual/" else "" }
  let args := "--figure-code" :: "required" :: args
  let .ok parsed := PILeanVerso.parseWrapperArgs opts args
    | IO.eprintln "Invalid figure options."; return 2
  if parsed.options.repo != opts.repo || parsed.options.commit != opts.commit ||
      parsed.options.sourcePrefix != opts.sourcePrefix ||
      ["--figure-repo", "--figure-commit", "--figure-source-prefix"].any
        (fun flag => args.count flag > 1) then
    IO.eprintln "Figure source options must match the manual checkout."
    return 2
  if revision.isNone then
    IO.eprintln "Local preview. Rebuild the generator in a clean checkout for source revisions."
  PILeanVerso.Manual.declStyleRef.set PILeanVerso.Manual.defaultDeclStyle
  PILeanManual.mathlibRevision.set revision
  let prior ← PILeanVerso.sourceOptionsRef.swap sourceOptions
  let code ← try
      PILeanVerso.withFiguresUsing (pure revision) PILeanVerso.Manual.pageBlocks
        (%doc PILeanManual) table args (options := opts) fun doc rest =>
          manualMain doc (options := rest) (config := manualConfig revision)
    finally
      PILeanVerso.sourceOptionsRef.set prior
  if code == 0 && revision.isSome && parsed.checkDir.isNone then
    writeLocations table (PILeanVerso.outputDir parsed.rest)
  if revision.isSome && (← PILeanManual.cleanRevision?) != revision then
    IO.eprintln "The manual checkout changed during generation."
    return 1
  return code
