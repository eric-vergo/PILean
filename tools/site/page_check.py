# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
"""Checks the figures' pages of a built site against its figures folder's manifest:

    python3 -I tools/site/page_check.py SITE_DIR --words WORDS [--figures DIR] [--sources JSON]

SITE_DIR is the generator's `html-multi` folder; the figures folder is
`SITE_DIR/-verso-data/pilean-figures` unless `--figures` names another. WORDS is the JSON file
that `lake exe pilean-info --standing-words` prints: the labels of the standings and what PILean
checked of a theorem of each, as PILean defines them (`PILean.Trust.linkedLabel` and the others).
SOURCES is the generator's pilean-sources.json from outside the site, required for publishing.
Without --sources the check uses the copy under SITE_DIR/-verso-data. Its ordered declaration
names and SHA-256 digests come from the verified source ranges before the generator runs.
It is one of PILean's site checks (`tools/site/`).

Every figure the manifest lists (by its declaration) must have exactly one page in the site (an
element with `data-pilean-page`), and each page must agree with the manifest:

* the files it offers for download are the figure's files, with the manifest's size and SHA-256;
* the standing it states (`data-pilean-standing`, `data-pilean-theorems`) is the standing every
  file of the figure records in the manifest (`standing`, `theorems`). In a manifest of a format
  before `pilean-manifest-9`, the standings `linked`, `conditional` and `proved` (and `partial` in
  `pilean-manifest-8`) read as `unchecked`, which no page of a present build states;
* its words follow the standing. A figure whose standing is `linked`, `linked-floating`, `partial`
  or `conditional` has the label of WORDS of that name and none of the other labels; only a linked
  figure (`linked` or `linked-floating`) says "Linked theorem". It has a section with each theorem's statement, each followed by what PILean
  checked of it (`linkedChecked`, `partialChecked` or `conditionalChecked`, with the theorem for
  `{T}`), and not the other two texts. The theorem's name in that text is set apart in a `code`
  element of the class `pilean-standing-name`, so that a name cannot pass for PILean's words. A linked figure whose files record trusted libraries
  (`trusted`) has `linkedCheckedNamed` in place of `linkedChecked`. A figure whose files record
  trusted libraries says so (`trusted`, with the libraries for `{L}`); any other figure does not.
  An illustration has the label `illustration`, or `refusedIllustration` when its files record
  `refused`, and none of the others. No page says "Tied to its object" or "proved by";
* the label follows the lead `lead` ("Claimed by the build:"); a page of a figure with theorems
  says that the build claims the label (`claimLimit`), and every page has its section on how a
  reader establishes the label (`establish`), with each of its steps (`establishSteps`, an array)
  word for word. No page asks to compare the checker with a published value;
* a figure whose files record a checker (`checker`) names it (`checker`, with the checker for
  `{C}`); the files of one figure record one checker;
* every verdict of `pilean-verify` it shows is `ok`;
* the highlighted code of each declaration it shows (a `section.pilean-page-decl` with its
  `data-lean-decl` and its code in `.pilean-page-code`) is that declaration's alone: no line of it
  opens or closes a code block (a fence of three backticks or tildes), and outside comments
  exactly one line at the left margin declares something (`theorem`, `def`, `instance`, … after
  any attributes and modifiers), the declaration itself, by its name, and no line there is
  another command (`namespace`, `section`, `end`, `open`, `variable`, `set_option`,
  `figure_links`, `#…`, …; an `open` or `set_option` that ends in `in` belongs to the
  declaration);
* for a motion (its files record `kind` `motion`): the motion's sentence, "An animation drawn
  from N key frames; the stills are the key figures as drawn.", with N the manifest's `keys` (and
  ", S of them shown as stills" after "key frames" when the manifest lists the S keys that are
  stills, `stills`), followed by what the browser does between key frames; for a motion not
  checked strictly, what that means ("It was built at the check level …"); for a linked motion,
  what a theorem about a motion can state; the table of the steps (`table.pilean-motion-steps`)
  with one row for each of the N - 1 steps (besides the rows of rests, `tr.pilean-motion-rest`);
  and the S stills with their captions ("Step k of S: …", S = N when every key is a still); and
  its files are exactly those the adapters write for a motion (`motion_files`).

It prints one line per problem and exits 1 if there is any, 0 otherwise.
"""

import glob
import hashlib
import html.parser
import json
import os
import re
import sys

# a line at the left margin that declares something: attributes, modifiers, the keyword and the
# name (none for an anonymous instance)
DECLARES = re.compile(
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
    r"(class\s+inductive|theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|"
    r"axiom|example|irreducible_def)\b(?:\s+(?!:)((?:«[^»]*»|[^\s:({\[⦃«])+))?")
# a line at the left margin that is another command
COMMAND = re.compile(
    r"(namespace|section|end|open|variable|universe|set_option|figure_links|mutual|attribute|"
    r"export|omit|include)\b|#\w")
FENCE = re.compile(r"\s*(```|~~~)")


class Page(html.parser.HTMLParser):
    """Collects the page root's attributes, the downloads, verdicts, theorem sections and text."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = None
        self.downloads = []
        self.verdicts = []
        self.decls = []
        self.text = []
        self.steps = None
        self.in_body = False
        self.keys = 0
        # each declaration shown with its code: [name, code text]
        self.sections = []
        self.code = []
        self.section = None
        self.code_depth = 0
        self.names = []
        self.name = None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        cls = (a.get("class") or "").split()
        if "data-pilean-page" in a:
            if self.root is None:
                self.root = a
            else:
                self.root["twice"] = "yes"
        if tag == "a" and "pilean-page-download" in cls:
            self.downloads.append(a)
        if "pilean-page-verdict" in cls:
            self.verdicts.append(a.get("data-verdict"))
        if tag == "section" and "pilean-page-theorem" in cls:
            self.decls.append(a.get("data-lean-decl") or "")
        if tag == "section" and "pilean-page-decl" in cls:
            self.section = a.get("data-lean-decl")
            self.sections.append(self.section)
        if tag == "div" and self.code_depth:
            self.code_depth += 1
        elif tag == "div" and "pilean-page-code" in cls:
            self.code_depth = 1
            self.code.append([self.section, []])
        if tag == "table" and "pilean-motion-steps" in cls:
            self.steps = 0
        if tag == "tbody" and self.steps is not None:
            self.in_body = True
        if tag == "tr" and self.in_body and "pilean-motion-rest" not in cls:
            self.steps += 1
        if tag == "li" and "pilean-page-motion-key" in cls:
            self.keys += 1
        if tag == "code" and "pilean-standing-name" in cls:
            self.name = []

    def handle_endtag(self, tag):
        if tag == "tbody":
            self.in_body = False
        if tag == "code" and self.name is not None:
            self.names.append("".join(self.name))
            self.name = None

        if tag == "div" and self.code_depth:
            self.code_depth -= 1
        if tag == "section":
            self.section = None

    def handle_data(self, data):
        self.text.append(data)
        if self.name is not None:
            self.name.append(data)
        if self.code_depth:
            self.code[-1][1].append(data)


def without_comments(code):
    """The code with its comments (`-- …` to the end of the line, `/- … -/` nested, doc
    comments included) replaced by spaces, its line breaks kept."""
    out, i, depth = [], 0, 0
    while i < len(code):
        if code.startswith("/-", i):
            depth += 1
            i += 2
            out.append("  ")
        elif depth and code.startswith("-/", i):
            depth -= 1
            i += 2
            out.append("  ")
        elif not depth and code.startswith("--", i):
            j = code.find("\n", i)
            j = len(code) if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(code[i] if code[i] == "\n" or not depth else " ")
            i += 1
    return "".join(out)


def code_problems(decl, code):
    """Why the code shown for the declaration `decl` is not that declaration's alone."""
    problems = []
    if any(FENCE.match(line) for line in code.split("\n")):
        problems.append(f"the code of {decl} holds a code fence")
    declared, other = [], []
    for line in without_comments(code).split("\n"):
        if not line or line[0].isspace():
            continue
        m = DECLARES.match(line)
        if m:
            declared.append((m.group(2) or "").replace("«", "").replace("»", ""))
        elif COMMAND.match(line) and not line.rstrip().endswith(" in"):
            other.append(line.split()[0])
    if other:
        problems.append(f"the code of {decl} holds other commands: {other[:4]}")
    plain = decl.replace("«", "").replace("»", "")
    if len(declared) != 1:
        problems.append(f"the code of {decl} declares {len(declared)} things: {declared[:4]}")
    elif declared[0] and not (plain == declared[0] or plain.endswith("." + declared[0])):
        problems.append(f"the code of {decl} declares {declared[0]}")
    return problems


def motion_files(stem, keys, narrow, dark, rasters=False):
    """The files the Verso adapters write for a motion whose animated SVG is `stem.svg`, whose
    stills are the keys `keys` (a number `n`: the keys `0` to `n - 1`, every key a still; or the
    list of the keys that are stills, `stills` in the manifest), with a narrow rendition or not, a
    dark twin or not, and the APNG and GIF of its baked frames or not (`MotionFigure.rasters`):
    the animated SVG, the poster's PNG and PDF, the contact sheet's SVG, PNG and PDF, the SVG and
    PNG of each still (`-key-k`, `k` its key); with a narrow rendition its animated SVG and the
    SVG and PNG of each of its stills; with a dark twin the SVG of each still at each width
    (`-key-k-dark.svg`), all a page shows of the dark motion. So `7 + 6 s` files for `s` stills
    with a narrow rendition and a dark twin, `6 + 3 s` with a dark twin only, `7 + 4 s` and
    `6 + 2 s` without one."""
    keys = list(range(keys)) if isinstance(keys, int) else list(keys)
    out = [f"{stem}.svg", f"{stem}-poster.png", f"{stem}-poster.pdf", f"{stem}-keys.svg",
           f"{stem}-keys.png", f"{stem}-keys.pdf"]
    stems = [stem] + ([stem + "-narrow"] if narrow else [])
    if narrow:
        out.append(f"{stem}-narrow.svg")
    for s in stems:
        for k in keys:
            out += [f"{s}-key-{k}.svg", f"{s}-key-{k}.png"] + \
                ([f"{s}-key-{k}-dark.svg"] if dark else [])
    if rasters:
        out += [f"{stem}.png", f"{stem}.gif"]
    return sorted(out)


# The manifest format whose standings this check takes as recorded; in the earlier formats the
# standings `linked` and `conditional`, and `partial` in RICH_FORMAT, read as `unchecked`
# (`PILean.Trust.readStanding`). A standing word is compared whole: `linked-floating` is not
# `linked`.
FORMAT = "pilean-manifest-9"

# The earlier format that has the standing `partial`.
RICH_FORMAT = "pilean-manifest-8"

# Every earlier format that PILean's reader reads (`PILean.Trust.Manifest.parse`); a manifest of
# another format is refused, as the reader refuses it.
OLDER_FORMATS = (RICH_FORMAT, "pilean-manifest-5", "pilean-manifest-4", "pilean-manifest-3",
                 "pilean-manifest-2", "pilean-manifest-1")

# The standings with theorems, each with the keys of its label and of its text in WORDS.
THEOREM_STANDINGS = {
    "linked": ("linked", "linkedChecked"),
    "linked-floating": ("linkedFloating", "linkedFloatingChecked"),
    "partial": ("partial", "partialChecked"),
    "conditional": ("conditional", "conditionalChecked"),
    "unchecked": ("unchecked", None),
}

# The keys of WORDS that page_check.py needs.
WORD_KEYS = ("linked", "linkedFloating", "partial", "conditional", "unchecked", "illustration",
             "refusedIllustration", "lead", "linkedChecked", "linkedCheckedNamed",
             "linkedFloatingChecked", "linkedFloatingCheckedNamed", "partialChecked",
             "conditionalChecked", "trusted", "claimLimit", "establish", "checker")


def read_standing(word, older, rich=False):
    """A recorded standing as PILean's readers take it, or None for a standing that the format does
    not have: `linked-floating` in an earlier format. The word is compared whole."""
    if older and word == "linked-floating":
        return None
    if word == "proved" or (older and word in ("linked", "conditional")) or \
            (older and rich and word == "partial"):
        return "unchecked"
    return word


def main(site, words, figs=None, sources=None):
    problems = []
    figs = figs or os.path.join(site, "-verso-data", "pilean-figures")
    with open(os.path.join(figs, "manifest.json"), encoding="utf-8") as f:
        manifest = json.load(f)
    index = os.path.join(site, "-verso-data", "pilean-sources.json")
    try:
        with open(index, encoding="utf-8") as f:
            expected = json.load(f)
        if sources is not None:
            with open(sources, encoding="utf-8") as f:
                if expected != json.load(f):
                    print("the site source index differs from the build")
                    return 1
    except (OSError, ValueError) as e:
        print(f"cannot read source index: {e}")
        return 1
    fmt = manifest.get("format")
    if fmt != FORMAT and fmt not in OLDER_FORMATS:
        print(f"manifest: unknown format {fmt!r}")
        return 1
    older = fmt != FORMAT
    rich = fmt == RICH_FORMAT
    files = manifest["files"]
    for e in files:
        if "standing" in e:
            word = read_standing(e["standing"], older, rich)
            if word is None:
                problems.append(f"manifest: {e.get('decl')}: the standing {e['standing']!r} in a "
                                f"manifest of the format {fmt!r}, which does not have it")
                word = "unchecked"
            e["standing"] = word
    by_decl = {}
    for e in files:
        by_decl.setdefault(e["decl"], []).append(e)
    if not isinstance(expected, dict) or set(expected) != set(by_decl):
        print("the source index does not cover exactly the figures")
        return 1
    seen = {}
    for path in sorted(glob.glob(os.path.join(site, "**", "index.html"), recursive=True)):
        p = Page()
        with open(path, encoding="utf-8") as f:
            p.feed(f.read())
        if p.root is None:
            continue
        decl = p.root["data-pilean-page"]
        where = os.path.relpath(path, site)
        if "twice" in p.root:
            problems.append(f"{where}: more than one page root")
        if decl in seen:
            problems.append(f"{where}: a second page for {decl} ({seen[decl]})")
        seen[decl] = where
        entries = by_decl.get(decl, [])
        if not entries:
            problems.append(f"{where}: {decl} has no file in the manifest")
            continue
        prefix = "-verso-data/pilean-figures/"
        offered = {d.get("href", "").split(prefix, 1)[-1]: d for d in p.downloads}
        for e in entries:
            d = offered.pop(e["path"], None)
            if d is None:
                problems.append(f"{where}: does not offer {e['path']}")
            elif d.get("data-sha256") != e["sha256"] or d.get("data-bytes") != str(e["bytes"]):
                problems.append(f"{where}: {e['path']} has another size or SHA-256 than listed")
        for extra in offered:
            problems.append(f"{where}: offers {extra}, which is not the figure's file")
        standing = p.root.get("data-pilean-standing")
        theorems = p.root.get("data-pilean-theorems") or ""
        for e in entries:
            # the manifest lists the theorems as an array; the page's attribute joins them with
            # single spaces
            if e.get("standing") != standing or " ".join(e.get("theorems") or []) != theorems:
                problems.append(f"{where}: states {standing} {theorems!r}, {e['path']} records "
                                f"{e.get('standing')} {e.get('theorems')!r}")
        text = " ".join(" ".join(p.text).split())
        # the text as a reader sees it: the pieces of text side by side, as a name in a `code`
        # element sits inside its sentence
        flat = " ".join("".join(p.text).split())
        trusted = entries[0].get("trusted") or []
        refused = entries[0].get("refused") is True
        if any((e.get("trusted") or []) != trusted or (e.get("refused") is True) != refused
               for e in entries):
            problems.append(f"{where}: the files of {decl} record different trusted libraries")
        labels = {s: words[k] in text for s, (k, _) in THEOREM_STANDINGS.items()}
        if "Tied to its object" in text or "proved by" in text.lower():
            problems.append(f"{where}: says that the figure is tied to its object or proved")
        if standing in THEOREM_STANDINGS:
            others = [s for s in THEOREM_STANDINGS if s != standing and labels[s]]
            if not labels[standing] or others or \
                    (standing not in ("linked", "linked-floating") and "Linked theorem" in text):
                problems.append(f"{where}: {standing}, but does not say so, or says more "
                                f"({', '.join(others) or 'its label is missing'})")
            if not p.decls or not all(name.strip() for name in p.decls) or \
                    p.decls != entries[0].get("theorems") or " ".join(p.decls) != theorems:
                problems.append(f"{where}: the statements shown are of {p.decls}, not {theorems!r}")
            # the statements shown, by name (a name in guillemets may hold a space)
            key = THEOREM_STANDINGS[standing][1]
            if standing == "linked" and trusted:
                key = "linkedCheckedNamed"
            if standing == "linked-floating" and trusted:
                key = "linkedFloatingCheckedNamed"
            for t in p.decls:
                blocks = ["".join(parts).strip() for name, parts in p.code if name == t]
                if len(blocks) != 1 or not blocks[0] or blocks[0].endswith(":"):
                    problems.append(f"{where}: missing or empty statement for {t}")
                if key is None or words[key].replace("{T}", t) not in flat:
                    problems.append(f"{where}: does not say what PILean checked of {t}")
                if t not in p.names:
                    problems.append(f"{where}: does not set the name {t} apart in code where it "
                                    "says what PILean checked of it")
                for s, (_, other) in THEOREM_STANDINGS.items():
                    if s != standing and other is not None and \
                            words[other].replace("{T}", t) in text:
                        problems.append(f"{where}: says what PILean checks of a {s} theorem of {t}")
        else:
            if p.decls:
                problems.append(f"{where}: an illustration with theorem statements")
            if any(labels.values()) or "Linked theorem" in text:
                problems.append(f"{where}: an illustration that names a linked theorem")
            label = "refusedIllustration" if refused else "illustration"
            if words[label] not in text:
                problems.append(f"{where}: an illustration that does not say so")
        label_key = THEOREM_STANDINGS[standing][0] if standing in THEOREM_STANDINGS else (
            "refusedIllustration" if refused else "illustration")
        if words["lead"] + " " + words[label_key] not in text:
            problems.append(f"{where}: does not put \"{words['lead']}\" in front of its label")
        if standing in THEOREM_STANDINGS and standing != "unchecked" and \
                words["claimLimit"] not in text:
            problems.append(f"{where}: does not say that the build claims the label")
        if words["establish"] not in text:
            problems.append(f"{where}: does not say how a reader establishes the label")
        for step in words["establishSteps"]:
            if step not in text:
                problems.append(f"{where}: lacks the step {step!r} of establishing the label")
        if "Compare it with the value that is published" in text:
            problems.append(f"{where}: asks to compare the checker with a published value")
        checker = entries[0].get("checker")
        if any(e.get("checker") != checker for e in entries):
            problems.append(f"{where}: the files of {decl} record different checkers")
        if checker and words["checker"].replace("{C}", checker) not in text:
            problems.append(f"{where}: does not name the checker that its files record")
        if trusted:
            if words["trusted"].replace("{L}", ", ".join(trusted)) not in flat:
                problems.append(f"{where}: does not name the libraries that PILean trusted")
        elif words["trusted"].split("{L}")[0] in text:
            problems.append(f"{where}: names trusted libraries that its files do not record")
        motion = entries[0].get("kind") == "motion"
        if motion:
            n = entries[0].get("keys")
            stills = entries[0].get("stills")
            shown = len(stills) if stills is not None else n
            paths = sorted(e["path"] for e in entries)
            stem = min((p for p in paths if p.endswith(".svg")), key=len)[:-len(".svg")]
            want = motion_files(stem, stills if stills is not None else n, entries[0].get("narrow"),
                                any(p.endswith("-dark.svg") for p in paths),
                                f"{stem}.gif" in paths)
            if paths != want:
                missing = sorted(set(want) - set(paths))[:6]
                extra = sorted(set(paths) - set(want))[:6]
                what = f"missing {missing}, extra {extra}" if missing or extra else \
                    "a file listed twice"
                problems.append(f"{where}: the motion's files are not those the adapters write: "
                                f"{what}")
            frames = "key frame" if n == 1 else "key frames"
            if stills is not None:
                frames += (", 1 of them shown as a still" if shown == 1 else
                           f", {shown} of them shown as stills")
            said = (f"An animation drawn from {n} {frames}; the stills are the key figures as "
                    "drawn.")
            if said not in text:
                problems.append(f"{where}: a motion without its sentence ({said!r})")
            elif not ("Between key frames the browser" in text or
                      "Nothing moves between the key frames." in text):
                problems.append(f"{where}: a motion that does not say what the browser draws")
            strict = entries[0].get("checks") == "fail" and entries[0].get("errorsLeft") == 0
            if not strict and "It was built at the check level" not in text:
                problems.append(f"{where}: a motion not checked strictly that does not say so")
            if standing in ("linked", "linked-floating") and \
                    "A theorem about a motion can state its key figures" \
                    not in text:
                problems.append(f"{where}: a linked motion without what its theorem can state")
            if p.steps != n - 1:
                problems.append(f"{where}: a motion of {n} keys with {p.steps} rows of steps")
            if p.keys != shown or \
                    any(f"Step {k} of {shown}:" not in text for k in range(1, shown + 1)):
                problems.append(f"{where}: a motion of {shown} stills with {p.keys} captioned "
                                "stills")
        elif p.steps is not None or "An animation drawn from" in text:
            problems.append(f"{where}: motion words on the page of a figure that is no motion")
        if decl not in p.sections or p.sections != [name for name, _ in p.code]:
            problems.append(f"{where}: each declaration must have its own highlighted source")
        rows = [[name, hashlib.sha256("".join(parts).strip(" \t\r\n").encode()).hexdigest()]
                for name, parts in p.code]
        if rows != expected[decl]:
            problems.append(f"{where}: displayed source differs from the build for {decl}")
        for name, parts in p.code:
            if not name:
                problems.append(f"{where}: code without a declaration name")
                continue
            for problem in code_problems(name, "".join(parts)):
                problems.append(f"{where}: {problem}")
        for v in p.verdicts:
            if v != "ok":
                problems.append(f"{where}: shows the verdict {v}")
        if len(p.verdicts) != len(entries):
            problems.append(f"{where}: {len(p.verdicts)} verdicts for {len(entries)} files")
    for decl in by_decl:
        if decl not in seen:
            problems.append(f"{decl}: no page")
    for line in problems:
        print(line)
    return 1 if problems else 0


def usage():
    print("usage: page_check.py SITE_DIR --words WORDS [--figures DIR] [--sources JSON]")
    sys.exit(2)


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args:
        usage()
    site, opts = args[0], args[1:]
    if len(opts) % 2 or any(k not in ("--words", "--figures", "--sources") for k in opts[::2]):
        usage()
    opts = dict(zip(opts[::2], opts[1::2]))
    if "--words" not in opts:
        usage()
    with open(opts["--words"], encoding="utf-8") as f:
        words = json.load(f)
    steps = words.get("establishSteps")
    if not all(isinstance(words.get(k), str) and words[k] for k in WORD_KEYS) or \
            not isinstance(steps, list) or not steps or \
            not all(isinstance(t, str) and t for t in steps):
        print("the words file lacks a label or a text")
        sys.exit(2)
    sys.exit(main(site, words, opts.get("--figures"), opts.get("--sources")))
