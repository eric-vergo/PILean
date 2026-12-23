# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The browser check of the code blocks of the manual (one of PILean's site checks, `tools/site/`):

    python3 tools/site/code_browser.py SITE_DIR [--engine chromium|firefox|webkit]

SITE_DIR is the generator's `html-multi` folder. Checked on each page of the guide and on Getting
Started, in the light and the dark theme:

* on a desktop (1280 px), each Lean example fits its column;
* on a desktop and on a phone (390 px), the page does not scroll sideways;
* a code block that is wider than its column shows it: before it is scrolled, its right edge is
  marked and its left edge is not; at the end of the line it is the reverse. The first such block of
  each page is looked at, on the screen.

A last check takes the style of the edge away, and the look must then find nothing.
"""

import base64
import glob
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import site_browser  # noqa: E402

# the code blocks of the page, and those of them that are examples of a chapter
BLOCKS = "main :is(pre, code.hl.lean.block)"
EXAMPLES = "main section > code.hl.lean.block"

# How far the background of the column `x` (counted from the right when negative) is from that of
# the middle of the block, as the largest difference of a channel: in each picture row the most
# frequent color of the column, which no letter covers in all rows.
EDGE = """async ([data, x]) => {
  const image = new Image(); image.src = 'data:image/png;base64,' + data; await image.decode();
  const c = document.createElement('canvas'); c.width = image.width; c.height = image.height;
  const g = c.getContext('2d', {willReadFrequently: true}); g.drawImage(image, 0, 0);
  const color = u => { const n = new Map(), d = g.getImageData(u, 0, 1, image.height).data;
    for (let i = 0; i < d.length; i += 4) { const k = d.slice(i, i + 3).join();
      n.set(k, (n.get(k) || 0) + 1); }
    return [...n].sort((a, b) => b[1] - a[1])[0][0].split(',').map(Number); };
  const a = color(x < 0 ? image.width + x : x), b = color(image.width >> 1);
  return Math.max(...a.map((v, i) => Math.abs(v - b[i]))); }"""

MARKED = 30
PLAIN = 4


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
    failures, examples, looked = [], 0, 0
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
                    if width == 1280:
                        wide = page.locator(EXAMPLES).evaluate_all(
                            "es => [es.length, es.filter(e => e.scrollWidth > e.clientWidth)."
                            "map(e => e.textContent.slice(0, 60))]")
                        examples += wide[0]
                        failures += [f"{where}: an example is too wide: {t!r}" for t in wide[1]]
                    seen = look(bench, page)
                    if seen is not None:
                        looked += 1
                        if not shows(seen):
                            failures.append(f"{where}: a wide block does not show it: {seen}")
                if width == 390:
                    page.goto(origin + "Guide/Plots/")
                    page.add_style_tag(content=f"{BLOCKS} {{ background: none !important }}")
                    seen = look(bench, page)
                    if seen is None or shows(seen):
                        failures.append(f"without the style, the look finds the mark: {seen}")
                ctx.close()
        browser.close()
    if not pages or not examples or not looked:
        failures.append("no page, no example or no wide block was found")
    for f in failures:
        print("FAIL:", f)
    print(f"{engine}: {len(pages)} pages, {examples} examples measured, {looked} wide blocks "
          f"looked at, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
