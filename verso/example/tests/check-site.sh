#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
#
# Checks the example site end to end: it builds, its figures folder matches a fresh render and its
# manifest, every inline picture is the body of a file the manifest lists, every link reaches its
# file and element, two builds write the same bytes, the checks fail on damaged folders and pages,
# and the three link modes write the links they promise; a figure linked with a trusted library
# names it with its package, a figure whose link the table refused says so, and `pilean-audit`,
# run as the project's self-check, agrees with the manifest and refuses a forged one; the motions shown inline are their files'
# moving pictures, their pages say what they are, and each of these checks fails on a page or a
# folder damaged where it looks; a site of the example's figures without an explorer carries
# neither the explorers' script nor their stylesheet. It leaves the sites the browser check reads
# in SCRATCH: a (the default mode), site, none and sbs (side by side, links into the site), the
# Manual adapter's example in manual, the site without explorers in no-explorer, and both
# examples' motions with their expectations in motions
# (`example-test --motion-out`, `pilean-verso-manual-test --motion-out`). The checks of a site that
# are not about this example are PILean's site checks (tools/site), which it runs as one consumer.
#
#   tests/check-site.sh [SCRATCH]     (run from verso/example; LAKE names the lake to use)
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
# PILean's site checks (tools/site), which this script runs on the example as one site of many
site_checks=$(cd ../../tools/site && pwd)
lake=${LAKE:-lake}
# the generator builds the highlighted source of the figures' pages with this lake
export LAKE="$lake"
scratch=${1:-$(mktemp -d)}
mkdir -p "$scratch"
repo=https://github.com/eric-vergo/PILean
commit=0123456789abcdef0123456789abcdef01234567
flags=(--figure-repo "$repo" --figure-commit "$commit" --figure-source-prefix verso/example/
  --omit-build-time --omit-git-metadata --relative-source-paths)
gen=./.lake/build/bin/example-blueprint
fails=0
check() { if "$@"; then echo "ok: ${desc}"; else echo "FAIL: ${desc}"; fails=$((fails + 1)); fi; }

"$lake" build example-blueprint example-no-explorer example-test >/dev/null
(cd .. && cd .. && "$lake" build pilean-verify pilean-info pilean-audit >/dev/null)
verify=../../.lake/build/bin/pilean-verify
# the labels and texts of the standings, as PILean defines them, for page_check.py
words="$scratch/standing-words.json"
../../.lake/build/bin/pilean-info --standing-words > "$words"
word() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1], encoding="utf-8"))[sys.argv[2]])' "$words" "$1"; }
illustration_label=$(word illustration)
(cd ../manual && "$lake" build pilean-site-links pilean-verso-manual-example \
  pilean-verso-manual-test >/dev/null)
links=../manual/.lake/build/bin/pilean-site-links

desc="the adapter's checks hold (lake test)"; check "$lake" test
rm -rf "$scratch/motions"
desc="the example's motions are written for the browser checks"
check bash -c "./.lake/build/bin/example-test --motion-out '$scratch/motions' >/dev/null &&
  (cd ../manual && ./.lake/build/bin/pilean-verso-manual-test --motion-out '$scratch/motions') \
    >/dev/null"
rm -rf "$scratch/a" "$scratch/b"
desc="the site builds with confirmed source"
check "$gen" --output "$scratch/a" --figure-code required "${flags[@]}"
figs="$scratch/a/html-multi/-verso-data/pilean-figures"
desc="the figures folder has its manifest"; check test -f "$figs/manifest.json"
desc="pilean-verify accepts the folder"; check "$verify" "$figs"
desc="--check-figures accepts the folder"; check "$gen" --check-figures "$figs" "${flags[@]}"
desc="the manifest records the repository and commit"; check grep -q "\"commit\":\"$commit\"" "$figs/manifest.json"

desc="a second build writes the same bytes"
"$gen" --output "$scratch/b" "${flags[@]}" >/dev/null
check diff -r -q "$scratch/a" "$scratch/b"

# The explorers' script and stylesheet: on every page of a site with an explorer, in no page or
# file of a site without one (`example-no-explorer`: the diagrams, a plot, an inline picture, an
# animation and motions).
# A real stylesheet link on both pages and the exact rule in the linked file.
linked_rule() {
  local root="$1" css="$2" rule="$3"
  shift 3
  grep -qFx "$rule" "$root/-verso-data/$css" || return 1
  for page in "$@"; do
    grep -qF "<link rel=\"stylesheet\" href=\"-verso-data/$css\"" "$root/$page/index.html" ||
      return 1
  done
}
desc="the explorer pages load the rule that hides inactive frames"
check linked_rule "$scratch/a/html-multi" pilean-explorer.css \
  '.pilean-explorer-live .pilean-explorer-frame { display: none; }' \
  Pictures-from-declarations/Explorers Figures/Example.radiusExplorer
desc="a site with explorers loads their script on its pages and has its file"
check bash -c "grep -q '<script src=\"-verso-data/pilean-explorer.js\" defer=\"defer\">' \
    '$scratch/a/html-multi/Pictures-from-declarations/Explorers/index.html' &&
  grep -q '<script src=\"-verso-data/pilean-explorer.js\"' \
    '$scratch/a/html-multi/Figures/Example.radiusExplorer/index.html' &&
  test -f '$scratch/a/html-multi/-verso-data/pilean-explorer.js'"
plain="$scratch/no-explorer"
rm -rf "$plain"
desc="the site without explorers builds"
check ./.lake/build/bin/example-no-explorer --output "$plain" "${flags[@]}"
desc="without explorers, no page or file of the site names the explorers' script or stylesheet"
check bash -c "test -f '$plain/html-multi/index.html' && ! grep -rlI 'pilean-explorer' '$plain' >/dev/null"
desc="without explorers, the site has no file of the explorers' script"
check bash -c "test -z \"\$(find '$plain' -name '*pilean-explorer*')\""
desc="the pages without explorers load the rule that hides the narrow inline picture"
check linked_rule "$plain/html-multi" pilean-inline.css \
  '.pilean-inline-narrow { display: none; }' Pictures Figures/Example.windowInline
desc="without explorers, the motions, the inline picture with its stylesheet and the figures' pages are there"
check bash -c "grep -qE 'class=\"pilean-motion( |\")' '$plain/html-multi/Pictures/index.html' &&
  grep -q 'class=\"pilean-inline-frame' '$plain/html-multi/Pictures/index.html' &&
  test \"\$(grep -l 'data-pilean-page=' '$plain'/html-multi/Figures/*/index.html | wc -l | tr -d ' ')\" = 11"
desc="without explorers, the site's checks hold (markup, inline pictures, pages, links)"
check bash -c "python3 -I '$site_checks'/markup_check.py '$plain/html-multi' >/dev/null &&
  python3 -I '$site_checks'/inline_check.py '$plain/html-multi' >/dev/null &&
  python3 -I '$site_checks'/page_check.py '$plain/html-multi' --words '$words' >/dev/null &&
  '$links' '$plain/html-multi' --all >/dev/null"

page="$scratch/a/html-multi/Pictures-from-declarations/A-function/index.html"
desc="the page has the figure with its number"; check grep -q 'Figure 1.1.1' "$page"
desc="the page links the source at the commit"
check grep -q "$repo/blob/$commit/verso/example/PictureExample/Figures.lean#L" "$page"
desc="the page has the lean: link of the declaration"; check grep -q 'href="lean:decl/Example.cubicPlot"' "$page"
desc="the page names the theorem"; check grep -q 'lean:decl/Example.cubicPlot_spec' "$page"
desc="the page has a dark picture"; check grep -q 'Example.cubicPlot-dark.svg' "$page"
desc="the animation has its still frame for reduced motion"
check grep -q 'prefers-reduced-motion: reduce' "$scratch/a/html-multi/Pictures-from-declarations/Motion/index.html"
desc="the figures page lists twenty-six figures"
check test "$(grep -o 'class="pilean-index-title"' "$scratch/a/html-multi/Figures/index.html" | wc -l | tr -d ' ')" = 26
desc="no inline event handler and no script in the figures' markup"
check python3 -I "$site_checks"/markup_check.py "$scratch/a/html-multi" --min 5
desc="every inline picture is the body of a file the manifest lists"
check python3 -I "$site_checks"/inline_check.py "$scratch/a/html-multi"

# The figures' pages.
pages="$scratch/a/html-multi/Figures"
desc="every figure has a page"
check test "$(grep -l 'data-pilean-page=' "$pages"/*/index.html | wc -l | tr -d ' ')" = 26
desc="every figure's page agrees with the manifest (page_check.py)"
check python3 -I "$site_checks"/page_check.py "$scratch/a/html-multi" --words "$words" \
  --sources "$scratch/a/pilean-sources.json"
trusted_page="$scratch/a/html-multi/Figures/Example.trustedTitle/index.html"
refused_page="$scratch/a/html-multi/Figures/Example.refusedTitle/index.html"
trusted_roots="ExampleTrustLib (package pilean-example-trust), "
trusted_roots+="ExampleTrustMore (package pilean-example-trust)"
trusted_sentence=$(python3 -I -c 'import json, sys
w = json.load(open(sys.argv[1], encoding="utf-8"))
print(w["trusted"].replace("{L}", sys.argv[2]))' "$words" "$trusted_roots")
desc="a figure linked with a trusted library names each root with its package on its page"
check python3 -I -c 'import html, re, sys
text = html.unescape(re.sub(r"<[^>]*>", "", open(sys.argv[1], encoding="utf-8").read()))
sys.exit(0 if " ".join(sys.argv[2].split()) in " ".join(text.split()) else 1)' \
  "$trusted_page" "$trusted_sentence"
desc="its files record the roots with their package"
check grep -qF '"trusted":["ExampleTrustLib (package pilean-example-trust)","ExampleTrustMore '\
'(package pilean-example-trust)"]' "$figs/manifest.json"
desc="a figure whose only link the table refused says so on its page"
check bash -c "grep -qF \"$(word refusedIllustration)\" '$refused_page' &&
  grep -q 'data-pilean-standing=\"illustration\"' '$refused_page' &&
  grep -q '\"decl\":\"Example.refusedTitle\".*\"refused\":true' '$figs/manifest.json'"
desc="every figure's page names the checker that its files record"
checker=$(python3 -I -c 'import json, sys
print(json.load(open(sys.argv[1]))["files"][0]["checker"])' "$figs/manifest.json")
check grep -qF "PILean checker of the build: $checker." "$trusted_page"

# The audit: the build's .olean files, classified again and sent to the kernel again, against the
# manifest and the records. It runs with this repository's own PILean, which is the project's own
# copy here, so it runs as the project's self-check (`--self-check`) and says that it establishes
# nothing for a reader; a reader runs it from a PILean of their own (docs/TRUST.md). When the first
# check fails, the audit's own reasons are shown: a package's build folder with files of another
# version of Lean is one, and its message says what to delete.
audit=../../.lake/build/bin/pilean-audit
# The chapter imports PictureExample and registers the links for its two document theorems.
audit_args=(--self-check --project . --lib ../manual/.lake/build/lib/lean
  --lib ../.lake/build/lib/lean --lib tests/trustlib/.lake/build/lib/lean
  --module ExampleBlueprint.Blocks --trust ExampleTrustLib=pilean-example-trust
  --trust ExampleTrustMore=pilean-example-trust)
desc="pilean-audit (self-check) classifies every figure again and agrees with the manifest and \
its files"
check bash -c "'$audit' ${audit_args[*]} --manifest '$figs/manifest.json' > '$scratch/audit.log' &&
  grep -q '^self-check: this run uses the project.s own copy of PILean' '$scratch/audit.log' ||
  { grep -E '^(refused|difference|summary):' '$scratch/audit.log'; exit 1; }"
desc="the audit refuses only the link with an incomplete set of library roots"
check bash -c "grep -q ' refused-links=1 ' '$scratch/audit.log' &&
  grep -q '^  refused link: \"Example\.refusedTitle_spec\": .*ExampleTrustMore\.Note,' '$scratch/audit.log'"
rm -rf "$scratch/forged"; cp -R "$figs" "$scratch/forged"
python3 -I - "$scratch/forged/manifest.json" <<'PY'
import json, sys
p = sys.argv[1]
m = json.load(open(p, encoding="utf-8"))
for e in m["files"]:
    if e["decl"] == "Example.sketch":
        e["standing"] = "linked"
        e["theorems"] = ["Example.sketch_spec"]
json.dump(m, open(p, "w", encoding="utf-8"))
PY
desc="pilean-audit (self-check) reports a manifest that claims a standing the build does not give"
check bash -c "! '$audit' ${audit_args[*]} --manifest '$scratch/forged/manifest.json' \
    > '$scratch/forged.log' &&
  grep -q '^difference: .Example.sketch.: the manifest.s entry .PictureExample/Diagrams/Example.sketch.svg. claims the standing .linked., the audit gives illustration' '$scratch/forged.log'"
rm -rf "$scratch/forged" "$scratch/forged.log" "$scratch/audit.log"
cubic="$pages/Example.cubicPlot/index.html"
desc="a figure's source line links its page"
check grep -q 'class="pilean-page-link" href="Figures/Example.cubicPlot/' "$page"
desc="the figures page links each figure's page"
check test "$(grep -o 'class="pilean-page-link"' "$pages/index.html" | wc -l | tr -d ' ')" = 26
desc="every link PILean writes reaches its file and element (pilean-site-links)"
check "$links" "$scratch/a/html-multi"
desc="every link of the site reaches its file and element (pilean-site-links --all)"
check "$links" "$scratch/a/html-multi" --all
pagelink=$(grep -o 'class="pilean-page-link" href="Figures/Example.cubicPlot/#[^"]*"' "$page" |
  sed 's/.*#//; s/"$//')
anchor="<span class=\"pilean-figure-page-anchor\" aria-hidden=\"true\" id=\"$pagelink\"></span>"
desc="a figure's page link lands on the empty anchor at the start of the page"
check grep -qF "id=\"pilean-page-Example.cubicPlot\">$anchor<div class=\"pilean-page-picture\">" \
  "$cubic"
desc="a linked figure's page shows its theorem's statement as highlighted Lean"
check bash -c "grep -q 'class=\"pilean-page-decl pilean-page-theorem\" data-lean-decl=\"Example.cubicPlot_spec\"' '$cubic' && grep -q 'class=\"hl lean' '$cubic'"
desc="the page shows the definitions the figure is built from"
check bash -c "grep -q 'data-lean-decl=\"Example.cubicSeries\"' '$cubic' && grep -q 'data-lean-decl=\"Example.cubic\"' '$cubic'"
desc="the page links each declaration's source at the commit, over its lines"
check grep -q "$repo/blob/$commit/verso/example/PictureExample/Figures.lean#L[0-9]*-L[0-9]*" "$cubic"
desc="the page says how to reproduce the files"
check grep -q 'lake exe example-blueprint --check-figures _out/html-multi/-verso-data/pilean-figures --figure-repo' "$cubic"
two="$pages/Example.twoFrames/index.html"
desc="a page with more than 60 lines of code folds it, closed, after the animation"
fold='<details class="pilean-page-code-fold"><summary>Show the code: 12 declarations, '
check bash -c "grep -qF '$fold' '$two' && test \"\$(grep -o 'pilean-page-motion\"\|$fold' '$two' |
  head -n 1)\" = 'pilean-page-motion\"'"
desc="a page with less code shows it unfolded"
check bash -c "! grep -q '<details class=\"pilean-page-code-fold\"' '$cubic' && grep -q 'class=\"pilean-page-codes\"' '$cubic'"
desc="the stills of a motion's page are sized from the stills' widths"
check bash -c "grep -q 'class=\"pilean-page-motion-keys pilean-stills-w540 pilean-stills-n270\"' '$two' &&
  grep -qF '.pilean-stills-w540{--pilean-still-w:540px}.pilean-stills-n270{--pilean-still-n:270px}' '$two' &&
  grep -q 'class=\"pilean-page-motion-keys pilean-stills-w240\"' '$pages/Example.quarterTurn/index.html' &&
  ! grep -q 'style=\"--pilean-still' '$two'"
sketch="$pages/Example.sketch/index.html"
desc="an illustration's page says so and never names a linked theorem"
check bash -c "grep -qF '$illustration_label' '$sketch' && ! grep -q 'Linked theorem' '$sketch'"
odd=$(ls -d "$pages"/Example._hasse_* | head -n 1)/index.html
desc="a name with markup gets a page at an address of safe characters"
check bash -c "basename \"\$(dirname '$odd')\" | grep -qE '^[A-Za-z0-9._-]+$'"
desc="its page shows the name and the caption as text"
check bash -c "grep -q '&lt;/figcaption&gt;&lt;script&gt;alert(1)&lt;/script&gt;' '$odd' && ! grep -q '<b>\"&' '$odd' && ! grep -q '</figcaption><script>' '$odd'"
tamper_page() {
  rm -rf "$scratch/page"; cp -R "$scratch/a/html-multi" "$scratch/page"
  python3 -I - "$scratch/page/Figures/$1/index.html" "$2" "$3" <<'PY'
import sys
p, old, new = sys.argv[1:]
s = open(p, encoding="utf-8").read()
assert old in s
open(p, "w", encoding="utf-8").write(s.replace(old, new, 1))
PY
}
anchor='class="pilean-figure-page-anchor" aria-hidden="true" id="'
tamper_page Example.sketch "$anchor" "${anchor}x"
desc="the link check refuses a site whose page lost the element its links name"
check bash -c "'$links' '$scratch/page' |
  grep -q 'Figures/Example.sketch/index.html has no element with the id'"
tamper_page Example.sketch 'data-pilean-standing="illustration"' 'data-pilean-standing="linked"'
desc="the page check refuses a page whose standing was changed"
check bash -c "! python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' >/dev/null"
tamper_page Example.sketch "$illustration_label" "Linked theorem: X. $illustration_label"
desc="the page check refuses an illustration's page that names a linked theorem"
check bash -c "! python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' >/dev/null"
tamper_page Example.cubicPlot 'PILean did not check the rest of' 'PILean checked the rest of'
desc="the page check refuses a linked figure's page without what PILean did not check"
check bash -c "! python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' >/dev/null"
tamper_page Example.cubicPlot 'data-verdict="ok"' 'data-verdict="changed"'
desc="the page check refuses a page that shows another verdict"
check bash -c "! python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' >/dev/null"
# the manifest of the copy, with its format and the standing of its first entry with theorems set
tamper_manifest() {
  rm -rf "$scratch/page"; cp -R "$scratch/a/html-multi" "$scratch/page"
  python3 -I - "$scratch/page/-verso-data/pilean-figures/manifest.json" "$1" "$2" <<'PY'
import json, sys
p, fmt, standing = sys.argv[1:]
m = json.load(open(p, encoding="utf-8"))
m["format"] = fmt
decl = next(e["decl"] for e in m["files"] if "theorems" in e)
for e in m["files"]:
    if e["decl"] == decl and standing:
        e["standing"] = standing
json.dump(m, open(p, "w", encoding="utf-8"))
PY
}
tamper_manifest pilean-manifest-8 linked-floating
desc="the page check refuses linked-floating in a manifest of an earlier format"
check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
  grep -q 'which does not have it'"
tamper_manifest pilean-manifest-99 ''
desc="the page check refuses a manifest of an unknown format"
check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
  grep -q 'unknown format'"
rm -rf "$scratch/page"

# Keep the theorem's name. Damage its statement alone, or change the site index.
# Neither the structure of a declaration nor a second copy inside the site suffices.
desc="publication checks the theorem against this build's source outside the site"
rm -rf "$scratch/page"; cp -R "$scratch/a/html-multi" "$scratch/page"
check python3 -I - "$site_checks/page_check.py" "$scratch/page" "$words" \
    "$scratch/a/pilean-sources.json" <<'PY'
import re, subprocess, sys
from pathlib import Path
checker, site, words, sources = sys.argv[1:]
pages = Path(site) / "Figures"
young = pages / "Example.blockYoung/index.html"
hook = pages / "Example.blockHook/index.html"
index = Path(site) / "-verso-data/pilean-sources.json"
original = young.read_text(encoding="utf-8")
pattern = re.compile(r'<section class="pilean-page-decl pilean-page-theorem".*?</section>', re.S)
section = pattern.search(original)[0]
other = pattern.search(hook.read_text(encoding="utf-8"))[0]

# Verify the reason as well as the exit status, including a positive control.
def expect(reason="", reference=sources):
    run = subprocess.run([sys.executable, "-I", checker, site, "--words", words,
                          "--sources", reference], capture_output=True, text=True)
    assert run.returncode == int(bool(reason)) and reason in run.stdout, run

expect()
expect("cannot read source index", sources + ".missing")
header, delimiter, body = section.partition(">:</span>")
assert delimiter and ">140</span>" in body
for damaged in [section.replace(">140</span>", ">141</span>"),
                header + delimiter + "</code></div></section>",
                header + delimiter + other.split(delimiter, 1)[1]]:
    assert section != damaged
    young.write_text(original.replace(section, damaged), encoding="utf-8")
    expect("displayed source differs from the build for Example.blockYoung")
young.write_text(original.replace(section, ""), encoding="utf-8")
expect("the statements shown are of")
empty = header + delimiter + "</code></div></section>"
young.write_text(original.replace(section, empty), encoding="utf-8")
expect("missing or empty statement")
young.write_text(original, encoding="utf-8")
index.write_text("{}", encoding="utf-8")
expect("the site source index differs from the build")
index.unlink()
expect("cannot read source index")
PY
rm -rf "$scratch/page"

# A failed highlight build with valid files still present cannot show cached code. Check
# a declaration from a module and a theorem that also has a copy inside a document.
desc="a failed highlight build shows signatures and explains the omission"
check bash -c "LAKE=/usr/bin/false '$gen' --output '$scratch/preview' >'$scratch/preview.log' 2>&1 &&
  grep -q 'building the highlighted source failed' '$scratch/preview.log' &&
  grep -q 'Shown by its signature' '$scratch/preview/html-multi/Figures/Example.blockYoung/index.html' &&
  ! grep -q 'class=\"pilean-page-code\"' '$scratch/preview/html-multi/Figures/Example.blockYoung/index.html'"
desc="a failed highlight build cannot publish cached source"
check bash -c "! LAKE=/usr/bin/false '$gen' --figure-code required --output '$scratch/required' \
    >'$scratch/required.log' 2>&1 &&
  grep -q 'error: building the highlighted source failed' '$scratch/required.log'"
rm -rf "$scratch/preview"

# A successful command may still leave valid files for a different build. Keep the highlighted
# files and change a declaration without changing its name, truncate another file and give a
# third module the highlighted output of its neighbor. Use a copy to leave the build untouched.
copy=$(mktemp -d "$scratch/source-copy.XXXXXXXX")
mkdir -p "$copy/.lake/build"
cp -R lean-toolchain lake-manifest.json PictureExample ExampleBlueprint "$copy/"
cp -R .lake/build/highlighted "$copy/.lake/build/"
sed -i.orig 's/x \* x \* x - 3 \* x/x * x * x - 4 * x/' "$copy/PictureExample/Figures.lean"
: > "$copy/ExampleBlueprint/Blocks.lean"
hl="$copy/.lake/build/highlighted/PictureExample"
cp "$hl/Figures.json" "$hl/Diagrams.json"
# Supply only these sources. A cached document block cannot stand in for a missing theorem.
copied_source() (
  local exe="$PWD/$gen"
  cd "$copy"
  unset LEAN_SRC_PATH LEAN_PATH
  LAKE=/usr/bin/true "$exe" "$@"
)
# Require all three diagnostics in each mode, and a real preview with some confirmed code.
source_omissions() {
  local mode="$1" log="$copy/$1.log" level=warning
  local pages="$copy/$mode/html-multi/Figures"
  if [ "$mode" = required ]; then
    level=error
    if copied_source --figure-code "$mode" --output "$mode" >"$log" 2>&1; then return 1; fi
    test ! -d "$pages" || return 1
  else
    copied_source --figure-code "$mode" --output "$mode" >"$log" 2>&1 || return 1
    grep -q 'Shown by its signature' "$pages/Example.cubicPlot/index.html" || return 1
    grep -q 'class="pilean-page-code"' "$pages/Example.cubicPlot/index.html" || return 1
    grep -q 'Shown by its signature' "$pages/Example.blockYoung/index.html" || return 1
  fi
  for decl in Example.cubic Example.blockYoung_spec Example.divisorHasse; do
    grep -qF "figures: $level: $decl: no matching source" "$log" || return 1
  done
}
desc="a preview identifies omitted declarations and shows confirmed code"
check source_omissions highlight
desc="publication refuses changed, truncated and mismatched sources after a successful build"
check source_omissions required
rm -rf "$copy"

# The theorems stated in the code blocks of a chapter: each page shows the theorem's own lines,
# and the page check refuses a page whose code holds a fence, another command or another
# declaration.
code='<code class="hl lean block" data-lean-context="pilean-figure-page">'
for fig in Example.blockYoung Example.blockHook; do
  # the last line of the theorem's statement, which no other declaration of the block has
  case "$fig" in
    Example.blockYoung) last='blockCells = 5' ;;
    Example.blockHook) last='Example.hookShape.rows.length = 2' ;;
  esac
  desc="$fig's page shows its theorem's lines of the code block and nothing else of it"
  check bash -c "python3 -I - '$scratch/a/html-multi/Figures/$fig/index.html' '$last' <<'PY'
import html, re, sys
s = open(sys.argv[1], encoding='utf-8').read()
m = re.search(r'<section class=\"pilean-page-decl pilean-page-theorem\".*?</section>', s, re.S)
text = html.unescape(re.sub(r'<[^>]+>', '', m.group(0)))
assert 'theorem ' in text and text.rstrip().endswith(sys.argv[2]), text
for other in ['\x60\x60\x60', 'namespace', 'figure_links', 'end Example', 'blockYoung_rows',
              'blockCells :']:
    assert other not in text, other
PY"
done
for how in fence command declaration; do
  case "$how" in
    fence) extra='\x60\x60\x60Verso.Genre.Manual.InlineLean.lean' ;;
    command) extra='namespace Example' ;;
    declaration) extra='theorem blockYoung_rows : True' ;;
  esac
  tamper_page Example.blockYoung "$code" "$code$(printf "$extra")
"
  desc="the page check refuses a page whose code holds a $how besides the declaration"
  check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
    grep -q 'the code of Example.blockYoung_spec'"
done
rm -rf "$scratch/page"

# A page whose inline picture differs from its file.
rm -rf "$scratch/page"; cp -R "$scratch/a/html-multi" "$scratch/page"
explorers="$scratch/page/Pictures-from-declarations/Explorers/index.html"
python3 -I - "$explorers" <<'PY'
import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
i = s.index('id="inline-svg"')
j = s.index(' d="M', i)
open(p, "w", encoding="utf-8").write(s[:j] + ' d="M1 1 L2 2' + s[j + 5:])
PY
desc="the inline check refuses a page whose picture was changed"
check bash -c "python3 -I '$site_checks'/inline_check.py '$scratch/page' | grep -q '#inline-svg: differs from'"
rm -rf "$scratch/page"

# A page whose theme rules were changed: a dark colour swapped, a declaration added.
tamper_theme() {
  rm -rf "$scratch/page"; cp -R "$scratch/a/html-multi" "$scratch/page"
  python3 -I - "$explorers" "$1" <<'PY'
import re, sys
p, how = sys.argv[1], sys.argv[2]
s = open(p, encoding="utf-8").read()
i = s.index('class="pilean-theme"', s.index('id="inline-svg"'))
j = s.index("</style>", i)
css = s[i:j]
if how == "colour":
    m = re.search(r"\{fill:(#[0-9a-f]{6})\}", css)
    other = "#000000" if m.group(1) != "#000000" else "#ffffff"
    css = css[:m.start(1)] + other + css[m.end(1):]
else:
    css += "svg path{opacity:0}"
open(p, "w", encoding="utf-8").write(s[:i] + css + s[j:])
PY
}
tamper_theme colour
desc="the inline check refuses a page whose theme rules have another dark colour"
check bash -c "python3 -I '$site_checks'/inline_check.py '$scratch/page' | grep -q '#inline-svg: .*theme rules'"
tamper_theme rule
desc="the inline check refuses a page whose theme rules have a rule added"
check bash -c "python3 -I '$site_checks'/inline_check.py '$scratch/page' | grep -q '#inline-svg: .*theme rules'"
rm -rf "$scratch/page"

# Motions: each check fails on a page or a folder damaged where it looks. tamper_motion WHAT
# copies the site and changes one thing of a motion (a file is changed with its manifest's SHA-256
# and size, so that only the check of that thing can see it).
tamper_motion() {
  rm -rf "$scratch/page"; cp -R "$scratch/a/html-multi" "$scratch/page"
  python3 -I - "$scratch/page" "$1" <<'PY'
import hashlib, json, os, re, sys
site, how = sys.argv[1], sys.argv[2]
figs = os.path.join(site, "-verso-data", "pilean-figures")
page = os.path.join(site, "Pictures-from-declarations", "Motion", "index.html")
s = open(page, encoding="utf-8").read()
mpath = os.path.join(figs, "manifest.json")
man = json.load(open(mpath, encoding="utf-8"))
anim = "PictureExample/Motions/Example.quarterTurn.svg"
fpage = os.path.join(site, "Figures", "Example.quarterTurn", "index.html")


def refile(path, f):
    full = os.path.join(figs, path)
    data = f(open(full, encoding="utf-8").read()).encode()
    open(full, "wb").write(data)
    for e in man["files"]:
        if e["path"] == path:
            e["sha256"] = hashlib.sha256(data).hexdigest()
            e["bytes"] = len(data)
    json.dump(man, open(mpath, "w", encoding="utf-8"))


def once(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


if how == "live":
    i = s.index('id="quarter-motion-mw"')
    j = s.index(' d="M', i)
    s = s[:j] + ' d="M1 1 L2 2' + s[j + 5:]
elif how == "poster":
    s, n = re.subn(r'(id="quarter-motion-mw"[^>]*data-pilean-poster=")0"', r'\g<1>1"', s, count=1)
    assert n == 1
elif how == "style":
    refile(anim, lambda t: once(t, "{display:none}", "{display: none}"))
elif how == "poster-group":
    def shift(t):
        i = t.index('class="pilean-motion-poster"')
        j = t.index(' d="M', i)
        return t[:j] + ' d="M1 1 L2 2' + t[j + 5:]
    refile(anim, shift)
elif how == "still":
    i = s.index('class="pilean-motion-still"', s.index('id="quarter-motion-mw"'))
    j = s.index("Example.quarterTurn-key-0.svg", i)
    s = s[:j] + "Example.quarterTurn-key-1.svg" + s[j + len("Example.quarterTurn-key-0.svg"):]
elif how == "dark-stills":
    i = s.index('id="quarter-motion-keys"')
    j = s.index("</ol>", i)
    s = s[:i] + re.sub(r'<picture class="pilean-figure-dark">.*?</picture>', "", s[i:j]) + s[j:]
elif how == "non-still":
    # a key that is not a still (key 2 of announceTurns) listed among the stills
    i = s.index('id="announce-motion-keys"')
    j = s.index("<li", i)
    k = s.index("</li>", j) + len("</li>")
    item = s[j:k].replace("Example.announceTurns-key-0", "Example.announceTurns-key-2")
    assert item != s[j:k]
    s = s[:k] + item + s[k:]
elif how == "errors-left":
    for e in man["files"]:
        if e["decl"] == "Example.quarterTurn":
            e["errorsLeft"] = 1
    json.dump(man, open(mpath, "w", encoding="utf-8"))
elif how == "event":
    s = once(s, '<g class="pilean-motion-live">', '<g class="pilean-motion-live"><set '
             'attributeName="opacity" to="0" begin="click"/>')
elif how == "link":
    s = once(s, '<span class="pilean-motion-still"',
             '<a href="x">x</a><span class="pilean-motion-still"')
elif how.startswith("player-"):
    # the controls of the first motion of the page, up to its list of stills
    i = s.index('<div class="pilean-player" hidden')
    j = s.index('<ol class="pilean-motion-keys', i)
    box = s[i:j]
    button = '<button type="button" data-action="play"'
    s = s[:i] + {
        "player-missing": lambda: "",
        "player-shown": lambda: once(box, " hidden", ""),
        "player-cycle": lambda: once(box, 'data-duration="', 'data-duration="1'),
        "player-caption": lambda: once(box, ">Step 1 of 3: ", ">Step 1 of 3: Not "),
        "player-step": lambda: re.sub(r'data-time="[^"]*"', 'data-time="1"', box, count=1),
        "player-mark": lambda: re.sub(r'cx="[^"]*%"', 'cx="99%"', box, count=1),
        "player-poster": lambda: re.sub(r'data-poster="[^"]*"', 'data-poster="1"', box),
        "player-submit": lambda: once(box, button, button.replace('"button"', '"submit"')),
        "player-autofocus": lambda: once(box, button, button + ' autofocus=""'),
        "player-autocomplete": lambda: once(box, ' autocomplete="off"', ""),
        "player-nameless": lambda: once(box, 'aria-label="Play" ', ""),
        "player-once": lambda: once(box, " data-poster=", ' data-once data-poster='),
        "player-words": lambda: re.sub(r'data-say="Step 1 of 3: [^"]*"', 'data-say="Step 1 of 3: Q"',
                                       box, count=1),
        "player-silent": lambda: re.sub(r' data-say="[^"]*"', "", box, count=1),
        "player-formula-link": lambda: once(box, '<span class="bp_math_source"',
                                            '<a href="x">x</a><span class="bp_math_source"'),
        "player-formula-use": lambda: once(box, 'xlink:href="#', 'xlink:href="x.svg#'),
        "player-formula-event": lambda: once(box, '<wbr>', '<wbr onclick="x()">')
            if "<wbr>" in box else once(box, "<svg xmlns", '<svg onclick="x()" xmlns'),
        "player-link": lambda: once(box, ">Step 1 of 3: ", '>Step 1 of 3: <a href="x">x</a>'),
    }[how]() + s[j:]
elif how == "clock-mixed":
    s = once(s, 'repeatCount="indefinite"', 'repeatCount="1" fill="freeze"')
elif how == "clock-once":
    s = once(s, '<div class="pilean-player" hidden', '<div class="pilean-player" hidden data-once')
elif how == "clock-frozen":
    i = s.index('id="quarter-motion-mw"')
    j = s.index('<div class="pilean-player" hidden', i)
    s = s[:i] + s[i:j].replace('repeatCount="indefinite"', 'repeatCount="1" fill="freeze"') + s[j:]
elif how == "clock-length":
    s = re.sub(r'(<animate[^>]* dur=")', r'\g<1>1', s, count=1)
elif how == "still-formula-link":
    i = s.index('id="quarter-motion-keys"')
    j = s.index('<span class="bp_math_source"', i)
    s = s[:j] + '<a href="x">x</a>' + s[j:]
elif how == "button":
    s = once(s, '<span class="pilean-motion-still"',
             '<button type="button">x</button><span class="pilean-motion-still"')
elif how == "raw-actor":
    op = os.path.join(site, "Figures", "Example.oddMotion", "index.html")
    t = open(op, encoding="utf-8").read()
    open(op, "w", encoding="utf-8").write(once(
        t, "<code>&lt;script&gt;alert(3)&lt;/script&gt;", "<code><script>alert(3)</script>"))
elif how == "steps":
    t = open(fpage, encoding="utf-8").read()
    i = t.index("<tbody>")
    j = t.index("</tr>", i)
    open(fpage, "w", encoding="utf-8").write(t[:i + 7] + t[j + 5:])
elif how == "words":
    t = open(fpage, encoding="utf-8").read()
    open(fpage, "w", encoding="utf-8").write(
        once(t, "An animation drawn from 3 key frames", "An animation"))
open(page, "w", encoding="utf-8").write(s)
PY
}
for how in live poster style poster-group still dark-stills non-still errors-left \
    player-missing player-cycle player-caption player-step player-mark player-poster player-once \
    player-words player-silent; do
  tamper_motion "$how"
  desc="the inline check refuses a motion whose $how was changed"
  check bash -c "! python3 -I '$site_checks'/inline_check.py '$scratch/page' >/dev/null"
done
for how in event link raw-actor button player-shown player-submit player-autofocus \
    player-nameless player-autocomplete player-link player-formula-link player-formula-use player-formula-event \
    still-formula-link; do
  tamper_motion "$how"
  desc="the markup check refuses a motion with an added $how"
  check bash -c "! python3 -I '$site_checks'/markup_check.py '$scratch/page' >/dev/null"
done
for how in mixed once frozen length; do
  tamper_motion "clock-$how"
  desc="the markup check refuses a motion whose animations are not one film's ($how)"
  check bash -c "! python3 -I '$site_checks'/markup_check.py '$scratch/page' >/dev/null"
done
for how in steps words; do
  tamper_motion "$how"
  desc="the page check refuses a motion's page whose $how were changed"
  check bash -c "! python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' >/dev/null"
done
rm -rf "$scratch/page"
odd_motion="$scratch/a/html-multi/Figures/Example.oddMotion/index.html"
desc="a motion's strings are text in its step table and captions"
check bash -c "grep -qF '<code>&lt;script&gt;alert(3)&lt;/script&gt;\"&amp;'\"'\"'</code>' '$odd_motion' &&
  grep -qF '<span class=\"pilean-motion-panel\">&lt;/style&gt; url(\\#x) &lt;!--</span>' '$odd_motion' &&
  grep -qF 'Step 1 of 3: &lt;script&gt;alert(1)&lt;/script&gt; one.' '$odd_motion' &&
  ! grep -q '<script>alert' '$odd_motion'"
desc="a motion's caption links the motion switch"
check grep -q 'class="bp_motion_link" href="#bp-motion"' \
  "$scratch/a/html-multi/Pictures-from-declarations/Motion/index.html"

# The link modes.
warns="$scratch/site-warnings.txt"
desc="the site builds with links into the site"
check bash -c "'$gen' --output '$scratch/site' --figure-lean-links site ${flags[*]} 2>'$warns' >/dev/null"
got=$(sed -n 's/^figures: warning: \(.*\) has no place in the site.*/\1/p' "$warns" | LC_ALL=C sort | tr '\n' '|')
want='Example.circleAnimation_spec|Example.collatzPlot_spec|Example.divisorGraph_spec|'
want+='Example.divisorHasse_spec|Example.quarterTurn_spec|Example.reductionSquare_spec|'
want+='Example.trustedTitle_spec|'
want+='Example.«hasse <b>"&'"'"'_spec»|'
want+='Example.«odd "name" <a href=x> & '"'"'more'"'"'»|'
desc="it warns about exactly the declarations the site has no place for"; check test "$got" = "$want"
# Whether the markup of some figure of the site $1 matches the regular expression $2.
figures_have() {
  python3 -I - "$1" "$2" <<'PY'
import glob, re, sys
part = re.compile(r'<figure[^>]*class="pilean-figure.*?</figure>', re.S)
hits = [p for p in glob.glob(sys.argv[1] + "/**/index.html", recursive=True)
        for f in part.findall(open(p, encoding="utf-8").read()) if re.search(sys.argv[2], f)]
sys.exit(0 if hits else 1)
PY
}
figures_lack() { ! figures_have "$@"; }
desc="with links into the site, no figure has a lean: link"
check figures_lack "$scratch/site/html-multi" 'href="lean:'
desc="with links into the site, an inline element links to its Blueprint entry"
check grep -q 'href="Pictures-from-declarations/A-function/#--informal-external-decl-[0-9]*-Example___cubic" class="pilean-decl-link"' "$scratch/site/html-multi/Pictures-from-declarations/Explorers/index.html"
desc="the site builds without links"
check "$gen" --output "$scratch/none" --figure-lean-links none "${flags[@]}"
desc="with links into the site, every link PILean writes reaches its target"
check "$links" "$scratch/site/html-multi"
desc="without links, every link PILean writes reaches its target"
check "$links" "$scratch/none/html-multi"
desc="without links, no figure links a declaration"
check figures_lack "$scratch/none/html-multi" 'class="pilean-(decl|site|lean)-link"'
desc="without links, the figures page links no declaration"
check bash -c "! grep -qE 'class=\"pilean-(site|lean)-link\"' '$scratch/none/html-multi/Figures/index.html'"
desc="in the default mode, figures have lean: links"
check figures_have "$scratch/a/html-multi" 'href="lean:decl/Example\.cubic" class="pilean-decl-link"'
desc="the side-by-side site builds with links into the site"
check bash -c "'$gen' --output '$scratch/sbs' --side-by-side --figure-lean-links site ${flags[*]} >/dev/null 2>&1"
desc="side by side, every link of the site reaches its target"
check "$links" "$scratch/sbs/html-multi" --all
rm -rf "$scratch/manual"
desc="the Manual adapter's example builds"
check bash -c "cd ../manual && ./.lake/build/bin/pilean-verso-manual-example \
  --output '$scratch/manual' >/dev/null 2>&1"
desc="in the Manual adapter's example, every link of the site reaches its target"
check "$links" "$scratch/manual/html-multi" --all
desc="in the Manual adapter's example, every figure's page agrees with the manifest (page_check.py)"
check python3 -I "$site_checks"/page_check.py "$scratch/manual/html-multi" --words "$words"
# a page whose label is changed: the label of one standing replaced by another's
relabel() {
  rm -rf "$scratch/page"; cp -R "$scratch/manual/html-multi" "$scratch/page"
  python3 -I - "$scratch/page/Figures/ManualExample.$1/index.html" "$words" "$2" "$3" <<'PY'
import json, sys
p = sys.argv[1]
words = json.load(open(sys.argv[2], encoding="utf-8"))
s = open(p, encoding="utf-8").read()
old = words[sys.argv[3]]
assert old in s
open(p, "w", encoding="utf-8").write(s.replace(old, words[sys.argv[4]], 1))
PY
}
relabel vacuousOr partial linked
desc="the page check refuses a partial figure's page worded as a linked theorem"
check bash -c "! python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' >/dev/null"
relabel vacuousOr partial conditional
desc="the page check refuses a partial figure's page worded as a theorem under hypotheses"
check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
  grep -q 'ManualExample.vacuousOr/index.html: partial, but does not say so'"
relabel vacuousHypothesis conditional partial
desc="the page check refuses a conditional figure's page worded as a partial statement"
check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
  grep -q 'ManualExample.vacuousHypothesis/index.html: conditional, but does not say so'"
relabel trianglePlot linked partial
desc="the page check refuses a linked figure's page worded as a partial statement"
check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
  grep -q 'ManualExample.trianglePlot/index.html: linked, but does not say so'"
rm -rf "$scratch/page"; cp -R "$scratch/manual/html-multi" "$scratch/page"
# Format 5 has only linked, conditional and illustration. It has no checker or warnings.
python3 -I - "$scratch/page/-verso-data/pilean-figures/manifest.json" <<'PY'
import json, sys
path = sys.argv[1]
manifest = json.load(open(path, encoding="utf-8"))
assert manifest["format"] == "pilean-manifest-9"
manifest["format"] = "pilean-manifest-5"
for entry in manifest["files"]:
    if entry["standing"] == "partial":
        entry["standing"] = "conditional"
    entry.pop("checker", None)
    entry.pop("warnings", None)
json.dump(manifest, open(path, "w", encoding="utf-8"), ensure_ascii=False)
PY
desc="read from a manifest of an older format, a linked figure is unchecked, and its page is refused"
check bash -c "python3 -I '$site_checks'/page_check.py '$scratch/page' --words '$words' |
  grep -q 'ManualExample.trianglePlot/index.html: states linked .* records unchecked'"
desc="pilean-verify refuses files of the present record format listed by a manifest of an older one"
check bash -c "out=\$('$verify' '$scratch/page/-verso-data/pilean-figures'); test \$? = 1 &&
  ! grep -q '^ok' <<< \"\$out\" && grep -q '^source differs' <<< \"\$out\""
rm -rf "$scratch/page"
desc="built in GitHub Actions, the figures' pages link the run"
check bash -c "GITHUB_SERVER_URL=https://github.com GITHUB_REPOSITORY=o/r GITHUB_RUN_ID=77 \
  '$gen' --output '$scratch/ci' ${flags[*]} >/dev/null 2>&1 &&
  grep -q 'href=\"https://github.com/o/r/actions/runs/77\" class=\"pilean-page-ci-link\"' \
    '$scratch/ci/html-multi/Figures/Example.cubicPlot/index.html'"
desc="a malformed run is not linked"
check bash -c "GITHUB_SERVER_URL=https://github.com GITHUB_REPOSITORY=o/r GITHUB_RUN_ID='77\"><b>' \
  '$gen' --output '$scratch/ci' ${flags[*]} >/dev/null 2>&1 &&
  ! grep -q 'pilean-page-ci-link' '$scratch/ci/html-multi/Figures/Example.cubicPlot/index.html'"
rm -rf "$scratch/ci"
desc="an unknown link mode is refused"
check bash -c "! '$gen' --output '$scratch/c' --figure-lean-links web >/dev/null 2>&1"

# A directive used on a declaration it cannot show.
cat > "$scratch/Misuse.lean" <<'LEAN'
import VersoManual
import PILeanVerso
import PictureExample
open Verso.Genre Manual PILeanVerso
#doc (Manual) "A plot shown as an explorer" =>
:::figure_explorer Example.cubicPlot
A plot.
:::
LEAN
desc="figure_explorer on a plot is an error that names its type and what to use"
check bash -c "! '$lake' lean '$scratch/Misuse.lean' >'$scratch/misuse.log' 2>&1 &&
  grep -q 'Example.cubicPlot has the type PILean.Plot.Figure, not PILean.Explorer' '$scratch/misuse.log' &&
  grep -q 'use figure for a picture' '$scratch/misuse.log'"

# Damaged copies.
cp -R "$figs" "$scratch/damaged"
svg=$(find "$scratch/damaged" -name '*.svg' | sort | head -n 1)
printf ' ' >> "$svg"
desc="--check-figures refuses a changed file"
check bash -c "! '$gen' --check-figures '$scratch/damaged' ${flags[*]} >/dev/null"
desc="pilean-verify refuses a changed file"; check bash -c "! '$verify' '$scratch/damaged' >/dev/null"
rm -rf "$scratch/damaged"; cp -R "$figs" "$scratch/damaged"
rm "$(find "$scratch/damaged" -name '*.png' | sort | head -n 1)"
desc="--check-figures refuses a missing file"
check bash -c "'$gen' --check-figures '$scratch/damaged' ${flags[*]} | grep -q '^missing: '"
rm -rf "$scratch/damaged"; cp -R "$figs" "$scratch/damaged"
touch "$scratch/damaged/left-over.svg"
desc="--check-figures reports an extra file"
check bash -c "'$gen' --check-figures '$scratch/damaged' ${flags[*]} | grep -q '^extra: left-over.svg'"
desc="--check-figures with another commit sees every file as stale"
check bash -c "'$gen' --check-figures '$figs' --figure-repo '$repo' --figure-commit abcd | grep -q '^stale: '"

# A file left in the output from an earlier build.
touch "$figs/left-over.svg"
desc="a left-over file is reported, the build passes"
check bash -c "'$gen' --output '$scratch/a' ${flags[*]} 2>&1 | grep -q 'extra: left-over.svg'"
desc="--strict-figures fails on a left-over file"
check bash -c "! '$gen' --output '$scratch/a' --strict-figures ${flags[*]} >/dev/null 2>&1"
rm "$figs/left-over.svg"
desc="a bad repository is refused"
check bash -c "! '$gen' --output '$scratch/c' --figure-repo 'javascript:x' >/dev/null 2>&1"

# A figure whose link to its theorem is taken away: the build refuses a caption that still names
# the theorem, and without it the figure's page says it is an illustration.
figsrc=PictureExample/Diagrams.lean
chapter=ExampleBlueprint/Diagrams.lean
cp "$figsrc" "$scratch/Diagrams.lean.orig"; cp "$chapter" "$scratch/Chapter.lean.orig"
restore() {
  cp "$scratch/Diagrams.lean.orig" "$figsrc"; cp "$scratch/Chapter.lean.orig" "$chapter"
}
trap restore EXIT
grep -v '^figure_links divisorHasse divisorHasse_spec$' "$scratch/Diagrams.lean.orig" > "$figsrc"
"$lake" build example-blueprint >/dev/null
desc="without its link, a caption that names the theorem fails the build"
check bash -c "! '$gen' --output '$scratch/m' ${flags[*]} >'$scratch/m.log' 2>&1 &&
  grep -q 'figure_links Example.divisorHasse Example.divisorHasse_spec' '$scratch/m.log'"
sed 's/ (links := Example.divisorHasse_spec)//' "$scratch/Chapter.lean.orig" > "$chapter"
"$lake" build example-blueprint >/dev/null
desc="without its link, the figure's page says it is an illustration"
check bash -c "'$gen' --output '$scratch/m' ${flags[*]} >/dev/null 2>&1 &&
  grep -q 'data-pilean-standing=\"illustration\"' '$scratch/m/html-multi/Figures/Example.divisorHasse/index.html' &&
  ! grep -q 'Linked theorem' '$scratch/m/html-multi/Figures/Example.divisorHasse/index.html' &&
  python3 -I '$site_checks'/page_check.py '$scratch/m/html-multi' --words '$words'"
restore; trap - EXIT
"$lake" build example-blueprint +PictureExample.Diagrams:highlighted >/dev/null
rm -rf "$scratch/m" "$scratch/m.log" "$scratch/Diagrams.lean.orig" "$scratch/Chapter.lean.orig"

# A theorem weakened so that it no longer names the figure cannot be linked to it.
cat > "$scratch/Weakened.lean" <<'LEAN'
import PictureExample
theorem weakened : Example.divisibility.IsPartialOrder := ⟨by decide, by decide, by decide⟩
figure_links Example.divisorHasse weakened
LEAN
desc="figure_links refuses a theorem whose statement does not name the figure"
check bash -c "! '$lake' lean '$scratch/Weakened.lean' >'$scratch/weak.log' 2>&1 &&
  grep -q 'does not mention the figure Example.divisorHasse' '$scratch/weak.log'"

if [ "$fails" -eq 0 ]; then echo "check-site: all checks hold"; else echo "check-site: $fails failed"; exit 1; fi
