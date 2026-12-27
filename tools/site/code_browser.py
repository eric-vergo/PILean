# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The browser check of the code blocks of the manual (one of PILean's site checks, `tools/site/`):

    python3 tools/site/code_browser.py SITE_DIR [--engine chromium|firefox|webkit]

SITE_DIR is the generator's `html-multi` folder. Checked on each page of the guide and on Getting
Started, in the light and the dark theme:

* on a desktop (1280 px), each Lean example fits its column. The examples with stored code
  (`div.manual-mathlib`) count too, with the statements that are not folded;
* on a desktop and on a phone, no short word of the text of a table is broken over two lines;
* on a desktop and on a phone (390 px), the page does not scroll sideways;
* a code block that is wider than its column shows it: before it is scrolled, its right edge is
  marked and its left edge is not; at the end of the line it is the reverse. The first such block of
  each page is looked at, on the screen.

The colors are read on each of these pages, and on the first `OTHERS` pages of the API, of the
figures and of the part on theorems: in the light and the dark theme of the system, and with each
theme set on the page against that of the system. Each word of code that the page shows has a
contrast of at least 4.5 with the color behind it, and the keywords have the color of `KEYWORDS`.

Last checks: without the style of the edge the look must find nothing, a pale color must fail, and
in a table with a narrow column a broken word must be found.
"""

import base64
import glob
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import site_browser  # noqa: E402

# the code blocks of the page, and those of them that are examples of a chapter
BLOCKS = "main :is(pre, code.hl.lean.block)"
STORED = "main .manual-mathlib > code.hl.lean.block"
EXAMPLES = f"main section > code.hl.lean.block, {STORED}"

# The words of at most twelve letters in the tables of the page, outside code, that are on more than
# one line.
BROKEN = """() => { const bad = [];
  for (const cell of document.querySelectorAll('main table :is(th, td)')) {
    const walk = document.createTreeWalker(cell, NodeFilter.SHOW_TEXT);
    while (walk.nextNode()) {
      const n = walk.currentNode;
      if (n.parentElement.closest('code, .hover-info, .katex')) continue;
      for (const m of n.data.matchAll(/\\p{L}+/gu)) {
        if (m[0].length > 12) continue;
        const r = document.createRange();
        r.setStart(n, m.index); r.setEnd(n, m.index + m[0].length);
        const tops = [...r.getClientRects()].filter(q => q.width > 0).map(q => Math.round(q.top));
        if (tops.length && Math.max(...tops) - Math.min(...tops) > 4) bad.push(m[0]); } } }
  return bad.slice(0, 5); }"""

# How far the background of the column `x` (counted from the right when negative) is from that of
# the middle half of the block, as the largest difference of a channel. The background is the most
# frequent color. The middle is more than one column, because in a block of one line a letter can
# cover most of a column.
EDGE = """async ([data, x]) => {
  const image = new Image(); image.src = 'data:image/png;base64,' + data; await image.decode();
  const c = document.createElement('canvas'); c.width = image.width; c.height = image.height;
  const g = c.getContext('2d', {willReadFrequently: true}); g.drawImage(image, 0, 0);
  const color = (u, w) => { const n = new Map(), d = g.getImageData(u, 0, w, image.height).data;
    for (let i = 0; i < d.length; i += 4) { const k = d.slice(i, i + 3).join();
      n.set(k, (n.get(k) || 0) + 1); }
    return [...n].sort((a, b) => b[1] - a[1])[0][0].split(',').map(Number); };
  const a = color(x < 0 ? image.width + x : x, 1), b = color(image.width >> 2, image.width >> 1);
  return Math.max(...a.map((v, i) => Math.abs(v - b[i]))); }"""

MARKED = 30
PLAIN = 4

# The color of keywords in each theme (`PILeanManual.lightCode`, `PILeanManual.darkCode`).
KEYWORDS = {"light": "rgb(26, 73, 184)", "dark": "rgb(143, 180, 255)"}
OTHERS = 6

# The words of code that a page shows, as the number of words and keywords, the colors of the
# keywords, and the words whose contrast is too low. The color behind a word is the first opaque
# color of its elements.
COLORS = """() => {
  const channels = c => (c.match(/[\\d.]+/g) || []).map(Number);
  const light = c => { const [r, g, b] = c.slice(0, 3).map(v => { v /= 255;
      return v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4; });
    return 0.2126 * r + 0.7152 * g + 0.0722 * b; };
  const behind = e => { for (; e; e = e.parentElement) {
      const c = channels(getComputedStyle(e).backgroundColor);
      if (c.length === 3 || c[3] === 1) return c; }
    return [255, 255, 255]; };
  let words = 0, keywords = 0; const colors = new Set(), low = new Set();
  for (const code of document.querySelectorAll('main :is(pre, code)')) {
    const walk = document.createTreeWalker(code, NodeFilter.SHOW_TEXT);
    while (walk.nextNode()) {
      const e = walk.currentNode.parentElement;
      if (!walk.currentNode.data.trim() || !e.checkVisibility() || e.closest('.hover-info')) continue;
      const style = getComputedStyle(e), a = light(channels(style.color)), b = light(behind(e));
      words += 1;
      if (e.matches('.keyword')) { keywords += 1; colors.add(style.color); }
      if ((Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05) < 4.5)
        low.add(e.className + ' ' + style.color + ' ' + walk.currentNode.data.slice(0, 30)); } }
  return [words, keywords, [...colors], [...low].slice(0, 5)]; }"""


def colors(page, theme):
    """The problems of the colors of code on the page in the theme, and the number of keywords."""
    page.add_style_tag(content="* { transition: none !important }")
    _, keywords, used, low = page.evaluate(COLORS)
    problems = [f"too little contrast: {w!r}" for w in low]
    problems += [f"a keyword has the color {c}" for c in used if c != KEYWORDS[theme]]
    return problems, keywords


def edges(bench, block, left):
    """The differences at the left and at the right edge of the block, scrolled to `left`. The page
    `bench` reads the picture: the policy of the site lets no page of it load one."""
    block.evaluate("(e, x) => { e.scrollLeft = x; }", left)
    block.page.wait_for_timeout(50)
    data = base64.b64encode(block.screenshot()).decode()
    border = block.evaluate("e => e.clientLeft")
    return bench.evaluate(EDGE, [data, border + 1]), bench.evaluate(EDGE, [data, -2])


def look(bench, page):
    """The first block of the page that is wider than its column, as its edges before it is scrolled
    and at the end of the line; `None` when all blocks fit."""
    for block in page.locator(BLOCKS).all():
        if block.is_visible() and block.evaluate("e => e.scrollWidth - e.clientWidth > 40"):
            block.scroll_into_view_if_needed()
            return edges(bench, block, 0) + edges(bench, block, 100000)
    return None


def shows(e):
    return e[0] <= PLAIN and e[1] >= MARKED and e[2] >= MARKED and e[3] <= PLAIN


def main(args):
    engine = site_browser.engine_option(args)
    if len(args) != 1:
        print(__doc__)
        return 2
    from playwright.sync_api import sync_playwright
    site = args[0]
    pages = sorted(os.path.relpath(f, site)[:-len("index.html")]
                   for d in ("Getting-Started", "Guide")
                   for f in glob.glob(os.path.join(site, d, "**", "index.html"), recursive=True))
    others = [name for d in ("API-Reference", "Figures", "Attach-a-Theorem-to-a-Figure")
              for name in sorted(
                  os.path.relpath(f, site)[:-len("index.html")]
                  for f in glob.glob(os.path.join(site, d, "**", "index.html"),
                                     recursive=True))[:OTHERS]]
    failures, examples, stored, looked, keywords = [], 0, 0, 0, 0
    _, origin = site_browser.serve(site)
    with sync_playwright() as p:
        browser = site_browser.launch(p, engine)
        bench = browser.new_page()
        for theme in ("light", "dark"):
            for width in (1280, 390):
                ctx, page = site_browser.new_page(
                    browser, viewport={"width": width, "height": 844}, color_scheme=theme)
                for name in pages:
                    where = f"{name} at {width} px, {theme}"
                    page.goto(origin + name)
                    if page.evaluate("document.documentElement.scrollWidth > innerWidth"):
                        failures.append(f"{where}: the page scrolls sideways")
                    failures += [f"{where}: a word of a table is broken: {w!r}"
                                 for w in page.evaluate(BROKEN)]
                    if width == 1280:
                        wide = page.locator(EXAMPLES).evaluate_all(
                            "es => [es.length, es.filter(e => e.scrollWidth > e.clientWidth)."
                            "map(e => e.textContent.slice(0, 60))]")
                        examples += wide[0]
                        stored += page.locator(STORED).count()
                        failures += [f"{where}: an example is too wide: {t!r}" for t in wide[1]]
                    seen = look(bench, page)
                    if seen is not None:
                        looked += 1
                        if not shows(seen):
                            failures.append(f"{where}: a wide block does not show it: {seen}")
                if width == 1280:
                    for name in pages + others:
                        page.goto(origin + name)
                        for shown in (theme, "dark" if theme == "light" else "light"):
                            if shown != theme:
                                page.evaluate(
                                    "t => document.documentElement.setAttribute('data-theme', t)",
                                    shown)
                            problems, n = colors(page, shown)
                            keywords += n
                            failures += [f"{name}, {shown} on a {theme} system: {m}"
                                         for m in problems]
                    page.goto(origin + "Guide/Plots/")
                    page.add_style_tag(content="main code .const { color: #777 !important }")
                    if not colors(page, theme)[0]:
                        failures.append("a pale color of code is not found")
                    page.goto(origin + "Guide/Drawing-Mathlib-Objects/")
                    page.add_style_tag(content="main table :is(th, td):last-child p "
                                       "{ width: 1ch; overflow-wrap: anywhere }")
                    if not page.evaluate(BROKEN):
                        failures.append("a broken word of a table is not found")
                if width == 390:
                    page.goto(origin + "Guide/Plots/")
                    page.add_style_tag(content=f"{BLOCKS} {{ background: none !important }}")
                    seen = look(bench, page)
                    if seen is None or shows(seen):
                        failures.append(f"without the style, the look finds the mark: {seen}")
                ctx.close()
        browser.close()
    if not (pages and examples and stored and looked and keywords and len(others) > 2 * OTHERS):
        failures.append("no page, no example, no stored example, no wide block or no keyword was "
                        "found")
    for f in failures:
        print("FAIL:", f)
    print(f"{engine}: {len(pages)} pages, {examples} examples measured ({stored} stored), "
          f"{looked} wide blocks looked at, {keywords} keywords, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
