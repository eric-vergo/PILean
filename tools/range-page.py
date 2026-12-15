# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
#
# Writes the manual page of the TikZ and Manim range from its master copy, and checks both.
#
#   python3 -I tools/range-page.py           checks the tables of docs/TIKZ-RANGE.md, writes
#                                            its section "Counts", and writes
#                                            manual/PILeanManual/Range.lean
#   python3 -I tools/range-page.py --check   changes nothing; fails when a file would change
#
# docs/TIKZ-RANGE.md is the master copy. The page has the same tables, cell for cell, and its
# own prose in Simplified Technical English, which is in tools/range-page/: `head.lean` (the
# start of the page), `intros.tsv` (titles and introductions of the sections, by the heading of
# the Markdown file) and `tail.lean` (the end of the page). The tests of the manual compare the
# tables of the two files again (`manual/ManualTest.lean`).
#
# Standard library only. Run it from the root of the repository.
import re
import sys

check_only = sys.argv[1:] == ["--check"]
if sys.argv[1:] not in ([], ["--check"]):
    sys.exit("usage: python3 -I tools/range-page.py [--check]")
MD, PAGE, PARTS = "docs/TIKZ-RANGE.md", "manual/PILeanManual/Range.lean", "tools/range-page"


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


# ---- the tables of the Markdown file ------------------------------------------------------------
text = read(MD)
lines = text.split("\n")
tables = []  # (h2, h3, header cells, rows)
h2 = h3 = ""
i = 0
while i < len(lines):
    ln = lines[i]
    if ln.startswith("## "):
        h2, h3 = ln[3:], ""
    elif ln.startswith("### "):
        h3 = ln[4:]
    if ln.startswith("|") and i + 1 < len(lines) and re.match(r"^\|(-+\|)+$", lines[i + 1]):
        head = cells(ln)
        rows = []
        j = i + 2
        while j < len(lines) and lines[j].startswith("|"):
            row = cells(lines[j])
            if len(row) != len(head):
                sys.exit(f"{MD}:{j + 1}: {len(row)} cells, the header has {len(head)}")
            if any(c == "" for c in row):
                sys.exit(f"{MD}:{j + 1}: empty cell")
            rows.append(row)
            j += 1
        tables.append((h2, h3, head, rows))
        i = j
        continue
    if len(ln) > 100:
        sys.exit(f"{MD}:{i + 1}: a line of prose is longer than 100 characters")
    i += 1

# ---- the counts ----------------------------------------------------------------------------------
KEYS = ("rows", "present", "partial", "absent", "delivered", "unsupported")
order, stats = [], {}
for h2_, h3_, head, rows in tables:
    if head[0] != "Capability":
        continue
    key = h2_.split(":")[0]
    if key not in stats:
        order.append(key)
        stats[key] = dict.fromkeys(KEYS, 0)
        stats[key]["name"] = h2_
    s = stats[key]
    for r in rows:
        s["rows"] += 1
        today = r[2].split(":")[0].split(" ")[0].split("(")[0].strip()
        if today not in ("present", "partial", "absent"):
            sys.exit(f"{MD}: the cell 'PILean today' of '{r[0][:50]}' starts with '{today}'")
        s[today] += 1
        if r[3].startswith("not supported this round"):
            s["unsupported"] += 1
            if r[4] != "none" or r[5] != "none":
                sys.exit(f"{MD}: the unsupported row '{r[0][:50]}' has an example or a link")
        else:
            if not re.match(r"^(kept|[A-Z][0-9])", r[3]):
                sys.exit(f"{MD}: the cell 'This round' of '{r[0][:50]}' names no package")
            s["delivered"] += 1
            if r[4] == "none" or r[5] == "none":
                sys.exit(f"{MD}: the delivered row '{r[0][:50]}' has no example or no link")
total = {k: sum(stats[t][k] for t in order) for k in KEYS}
count_head = ["Table", "Rows", "Present today", "Partial today", "Absent today",
              "Delivered this round", "Not supported this round"]
count_rows = [[stats[t]["name"]] + [str(stats[t][k]) for k in KEYS] for t in order]
count_rows.append(["All capability tables"] + [str(total[k]) for k in KEYS])
size = {h3_ or h2_: len(rows) for h2_, h3_, head, rows in tables if head[0] != "Capability"}
show, gallery = size["7.2 The twelve showpieces"], size["The gallery list (package G1)"]
reel = size["Scenes that match Manim's two-dimensional gallery examples"]
own = size["Scenes of PILean's own"]
count_lines = [
    "## Counts",
    "",
    "The counts are of the rows of the tables above. \"Delivered\" counts the rows that name a",
    "package, the rows marked \"kept\" among them.",
    "",
    "| " + " | ".join(count_head) + " |",
    "|" + "---|" * len(count_head),
] + ["| " + " | ".join(r) + " |" for r in count_rows] + [
    "",
    f"Other lists: {show} Mathlib showpieces; {gallery} gallery pictures;",
    f"{reel} reel scenes that match Manim's gallery and {own} scenes of PILean's own.",
    "Of the 27 examples of Manim's gallery, 22 have a scene and 5 are three-dimensional.",
    "",
]
start = lines.index("## Counts")
end = next(k for k in range(start + 1, len(lines)) if lines[k].startswith("## "))
new_text = "\n".join(lines[:start] + count_lines + lines[end:])

# ---- the manual page -------------------------------------------------------------------------------
# Outside a code span, the characters that Verso reads as markup are refused, so that the
# Markdown file stays plain and the two files have the same cells.
def verso_cell(c, where):
    for k, seg in enumerate(c.split("`")):
        bad = [ch for ch in seg if ch in "*_[]{}$<>\\#"]
        if k % 2 == 0 and bad:
            sys.exit(f"{MD}: markup character {bad} outside code in {where}: {c[:70]}")
    return c


RISKY = re.compile(r"^([-*+>#|]|[0-9]+[.)]|:::|%%%|```)")


def wrap(s, first, rest, width=100):
    """Greedy word wrap. A code span is one word. No continuation line starts like a block."""
    toks = [seg.replace(" ", "\x00") if k % 2 == 1 else seg for k, seg in enumerate(s.split("`"))]
    words = [w.replace("\x00", " ") for w in "`".join(toks).split(" ") if w != ""]
    out, cur = [], []
    for w in words:
        prefix = first if not out else rest
        if cur and len(prefix) + len(" ".join(cur + [w])) > width:
            out.append(cur)
            cur = [w]
        else:
            cur.append(w)
    out.append(cur)
    for n in range(1, len(out)):
        while out[n] and RISKY.match(out[n][0]) and len(out[n - 1]) > 1:
            out[n].insert(0, out[n - 1].pop())
    return [(first if n == 0 else rest) + " ".join(ws) for n, ws in enumerate(out)]


def verso_table(head, rows, where):
    out = [":::table +header"]
    for r in [head] + rows:
        out.append("*")
        for c in r:
            out += wrap(verso_cell(c, where), "  * ", "    ")
    out.append(":::")
    return out


SMALL = {"and", "of", "the", "a", "an", "to", "in", "on", "for", "that", "with", "by", "their"}


def title_case(s):
    out = []
    for n, w in enumerate(s.split(" ")):
        if w.startswith("`") or w.startswith("(`") or (n > 0 and w in SMALL):
            out.append(w)
        else:
            out.append("-".join(x[:1].upper() + x[1:] for x in w.split("-")))
    return " ".join(out)


def tag_of(title):
    return "range-" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")


page = read(f"{PARTS}/head.lean").rstrip("\n").split("\n")
intro = dict(ln.split("\t") for ln in read(f"{PARTS}/intros.tsv").strip().split("\n"))
used = set()
cur_h2 = None
for h2_, h3_, head, rows in tables:
    if h2_ in ("How to read the tables", "Counts"):
        continue
    if h2_ != cur_h2:
        cur_h2 = h2_
        title = intro["title:" + h2_]
        page += ["", f"# {title}", "%%%", f'tag := "{tag_of(title)}"', "%%%", ""]
        page += wrap(intro["text:" + h2_], "", "")
        used |= {"title:" + h2_, "text:" + h2_}
    if h3_:
        t3 = title_case(re.sub(r"^[0-9.]+ ", "", intro.get("title:" + h3_, h3_)))
        used.add("title:" + h3_)
        page += ["", f"## {t3}", "%%%", f'tag := "{tag_of(h2_.split(":")[0] + " " + h3_)}"', "%%%"]
        if "text:" + h3_ in intro:
            page += [""] + wrap(intro["text:" + h3_], "", "")
            used.add("text:" + h3_)
    page += [""] + verso_table(head, rows, h2_ + " / " + h3_)
page += ["", "# Counts", "%%%", 'tag := "range-counts"', "%%%", ""]
page += wrap(intro["text:Counts"], "", "")
page += [""] + verso_table(count_head, count_rows, "counts")
page += [""] + wrap(intro["text:Counts2"].format(show=show, gal=gallery, reel=reel, own=own), "", "")
used |= {"text:Counts", "text:Counts2"}
page += [""] + read(f"{PARTS}/tail.lean").rstrip("\n").split("\n")
unused = set(intro) - used
if unused:
    sys.exit(f"{PARTS}/intros.tsv: entries without a section: {sorted(unused)}")
for ln in page:
    if len(ln) > 100:
        sys.exit(f"the page would have a line longer than 100 characters: {ln[:80]}")
new_page = "\n".join(page) + "\n"

# ---- write or compare ------------------------------------------------------------------------------
changed = [p for p, new in ((MD, new_text), (PAGE, new_page)) if read(p) != new]
if check_only:
    if changed:
        sys.exit("not up to date (run python3 -I tools/range-page.py): " + ", ".join(changed))
else:
    for p, new in ((MD, new_text), (PAGE, new_page)):
        if p in changed:
            with open(p, "w", encoding="utf-8") as f:
                f.write(new)
print("\n".join(count_lines[5:5 + 2 + len(count_rows)]))
print(f"{len(tables)} tables; " + ("up to date" if not changed else "wrote " + ", ".join(changed)))
