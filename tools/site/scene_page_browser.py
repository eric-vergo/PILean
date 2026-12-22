# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The browser checks of scenes in pages, a plain HTML page and a page of a Verso site (one of
PILean's site checks, `tools/site/`):

    python3 tools/site/scene_page_browser.py DIR [--page URL SITE_DIR] [--shots DIR]
        [--engine chromium|firefox|webkit] [--defects]

DIR is what `pilean-verso-manual-test --scenes-out DIR` writes: the page `scenes.html`, the times
of each scene (`scenes.json`) and its pictures at its pause points, at its poster and at its end, drawn
from the scene without the animated file. With `--page` the checks are made on the page `URL` of the
site SITE_DIR instead, for the scenes of DIR that it shows. The page is served under the strict
content policy of `site_browser.serve`. Checked for each scene, in the light and the dark theme:

* `next` stops at each pause point in turn: the picture on the screen is the scene's picture there,
  up to antialiasing, the clock at most a millisecond after it (Firefox's clock has whole
  milliseconds), the caption shown is that step's, and it is said with the words of its formulas;
* the End key goes to the end of the scene, not into the seam after it;
* a scene without a loop, played over its end, stops there on its last picture, and replay plays it
  again; a scene with a loop goes on;
* with reduced motion the film waits on its poster;
* without scripts, in print, and without scripts under reduced motion, the stills are there with
  their captions, or the poster's when the scene has no pause point, and no control is;
* a formula of a caption stands on the line: it is as high as a letter or higher, and wide;
* no content-policy report, console error or request (from a site's page, none to another host).

With `--defects`, changes of the page are planted, and the check named for each must fail.
"""

import base64
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import site_browser  # noqa: E402

# The number of pixels of either picture that the other one does not explain: a channel must lie in
# the range of the other picture's pixels at most one pixel away, widened by 40 levels.
UNEXPLAINED = """async ([a, b]) => {
  const read = async data => {
    const image = new Image(); image.src = 'data:image/png;base64,' + data; await image.decode();
    const c = document.createElement('canvas'); c.width = image.width; c.height = image.height;
    const x = c.getContext('2d', {willReadFrequently: true}); x.drawImage(image, 0, 0);
    return x.getImageData(0, 0, image.width, image.height); };
  const p = await read(a), q = await read(b);
  const w = Math.min(p.width, q.width), h = Math.min(p.height, q.height);
  if (Math.abs(p.width - q.width) > 1 || Math.abs(p.height - q.height) > 1) return -1;
  const at = (s, x, y, k) => s.data[4 * (y * s.width + x) + k];
  const out = (x, y, s, t) => { for (let k = 0; k < 3; k++) { let lo = 255, hi = 0;
    for (let v = y - 1; v <= y + 1; v++) for (let u = x - 1; u <= x + 1; u++) {
      const c = at(t, u, v, k); lo = Math.min(lo, c); hi = Math.max(hi, c); }
    if (at(s, x, y, k) < lo - 40 || at(s, x, y, k) > hi + 40) return true; } return false; };
  let n = 0;
  for (let y = 2; y < h - 2; y++) for (let x = 2; x < w - 2; x++)
    if (out(x, y, p, q) || out(x, y, q, p)) n++;
  return n; }"""

# The number of such pixels that a picture may have: at the edge of a turned shape an engine can
# round a few of them otherwise when the picture is at a fraction of a pixel of the page.
STRAY = 8

STATE = """id => {
  const root = document.getElementById(id + '-motion');
  const shown = e => e && e.getClientRects().length > 0 &&
    getComputedStyle(e).visibility === 'visible' && e.getBoundingClientRect().width > 2;
  const box = root.querySelector('.pilean-player');
  const svg = root.querySelector('svg.pilean-motion-live');
  const items = [...root.querySelectorAll('.pilean-motion-key')];
  const captions = [...root.querySelectorAll('.pilean-player-caption')];
  return {live: root.classList.contains('pilean-player-live'), controls: shown(box),
    time: svg.getCurrentTime(), paused: svg.animationsPaused(),
    last: Number(box.dataset.last), poster: Number(box.dataset.poster),
    picture: shown(svg), captions: captions.length,
    caption: captions.filter(shown).map(c => captions.indexOf(c)),
    label: root.querySelector('[data-action=play]').getAttribute('aria-label'),
    said: root.querySelector('.pilean-player-status').textContent,
    stills: items.filter(i =>
      [...i.querySelectorAll('.pilean-motion-key-pic svg, img')].some(shown)).length,
    listed: items.filter(i => shown(i.querySelector('.pilean-motion-key-caption'))).length,
    formulas: captions.flatMap(c => [...c.querySelectorAll(
      '.pilean-formula svg, .pilean-formula .katex, .bp_math_static svg')].map(s => {
      const r = s.getBoundingClientRect(), f = parseFloat(getComputedStyle(c).fontSize);
      return [r.width / f, r.height / f]; }))}; }"""


class Scenes:
    """The scenes of a page and how a check opens it."""

    def __init__(self, c, browser, directory, url, scenes, prefixes, body=None,
                 site=False):
        self.c, self.browser, self.url, self.body = c, browser, url, body
        self.scenes, self.prefixes, self.directory = scenes, prefixes, directory
        self.site, self.origin = site, "/".join(url.split("/")[:3]) + "/"
        self.judge = browser.new_page(viewport={"width": 1440, "height": 900})

    def open(self, **kw):
        ctx, page = site_browser.new_page(self.browser, viewport={"width": 1440, "height": 900},
                                          **kw)
        page.errors = []
        page.on("console", lambda m: page.errors.append(m.text) if m.type == "error" else None)
        page.on("pageerror", lambda e: page.errors.append(str(e)))
        if self.body is not None:
            page.route(self.url, lambda r: r.fulfill(body=self.body, content_type="text/html"))
        page.goto(self.url)
        return ctx, page

    def differs(self, shot, name, theme):
        """How many pixels of `shot` are not those of the picture `name` drawn at its size."""
        with open(os.path.join(self.directory, f"{name}-{theme}.svg"), "rb") as f:
            data = base64.b64encode(f.read()).decode()
        size = self.judge.evaluate(
            """async d => { const i = new Image(); i.src = 'data:image/png;base64,' + d;
              await i.decode(); return [i.width, i.height]; }""", base64.b64encode(shot).decode())
        self.judge.set_content('<body style="margin:0">'
                               f'<img style="display:block;width:{size[0]}px"'
                               f' src="data:image/svg+xml;base64,{data}">')
        self.judge.evaluate("() => document.images[0].decode()")
        want = self.judge.screenshot(clip={"x": 0, "y": 0, "width": size[0], "height": size[1]})
        return self.judge.evaluate(UNEXPLAINED, [base64.b64encode(shot).decode(),
                                                 base64.b64encode(want).decode()])

    def step_checks(self, theme, shots=None):
        ctx, page = self.open(color_scheme=theme)
        asked = []
        page.on("request", lambda r: asked.append(r.url))
        for s in self.scenes:
            ident = self.prefixes.get(s["id"], s["id"])
            label = f"{s['id']} ({theme})"
            root = page.locator(f"[id='{ident}-motion']")
            root.scroll_into_view_if_needed()
            page.wait_for_timeout(300)
            st = page.evaluate(STATE, ident)
            self.c.check(f"{label}: the player runs", st["live"] and st["controls"] and
                         not st["paused"], str(st))
            picture = root.locator("svg.pilean-motion-live")
            root.locator("input").focus()
            page.keyboard.press("Home")
            root.locator("[data-action=play]").click()
            page.wait_for_timeout(100)
            if not page.evaluate(STATE, ident)["paused"]:
                root.locator("[data-action=play]").click()
            root.locator("input").focus()
            page.keyboard.press("Home")
            wrong = []
            n = len(s["pauses"])
            words = [f"Step {k + 1} of {n}: {w}" for k, w in enumerate(s["captions"])]
            # the first step can be at the start, where the film stands: go back to it
            for k in list(range(1, n)) + [0] if n else []:
                for _ in range(n + 1):
                    root.locator(f"[data-action={'next' if k else 'prev'}]").click()
                    st = page.evaluate(STATE, ident)
                    if st["caption"] == [k]:
                        break
                page.wait_for_timeout(100)
                picture.scroll_into_view_if_needed()
                shot = picture.screenshot()
                if shots:
                    with open(os.path.join(shots, f"{s['id']}-{k}-{theme}.png"), "wb") as f:
                        f.write(shot)
                off = self.differs(shot, f"{s['id']}-{k}", theme)
                if not 0 <= off <= STRAY or st["caption"] != [k] or st["said"] != words[k] or \
                        not -1e-5 <= st["time"] - s["pauses"][k] <= 1e-3:
                    wrong.append((k, off, st["caption"], st["said"], st["time"]))
            self.c.check(f"{label}: at each step the picture is the scene's, and its caption is "
                         "shown and said", not wrong and st["captions"] == n, str(wrong))
            self.c.check(f"{label}: the formulas of the captions stand on their lines",
                         len(st["formulas"]) == s["formulas"] and
                         all(w > 0.3 and h > 0.3 for w, h in st["formulas"]), str(st["formulas"]))
            root.locator("input").focus()
            page.keyboard.press("End")
            t = page.evaluate(STATE, ident)["time"]
            self.c.check(f"{label}: the end of the bar is the end of the scene",
                         abs(t - s["dur"]) < 0.0011, f"{t}, {s['dur']}")
            page.keyboard.press("ArrowLeft")
            root.locator("[data-action=play]").click()
            page.wait_for_timeout(900)
            st = page.evaluate(STATE, ident)
            if s["loops"]:
                self.c.check(f"{label}: after its end the scene starts again",
                             not st["paused"] and st["label"] == "Pause", str(st))
                continue
            off = self.differs(picture.screenshot(), f"{s['id']}-{n + 1}", theme)
            self.c.check(f"{label}: the scene stops at its end, on its last picture",
                         st["paused"] and st["label"] == "Play" and 0 <= off <= STRAY and
                         abs(st["time"] - s["dur"]) < 0.0011, f"{off} pixels, {st}")
            root.locator("[data-action=replay]").click()
            page.wait_for_timeout(200)
            st = page.evaluate(STATE, ident)
            self.c.check(f"{label}: replay plays it again from the start",
                         not st["paused"] and st["time"] < s["dur"], str(st))
        self.c.check(f"({theme}): no content-policy report, console error or request",
                     not (site_browser.figure_reports(page) or page.errors or
                          [u for u in asked if not (self.site and u.startswith(self.origin))]),
                     f"{site_browser.figure_reports(page)[:2]} {page.errors[:2]} {asked[:2]}")
        ctx.close()

    def poster_checks(self, theme):
        ctx, page = self.open(color_scheme=theme, reduced_motion="reduce")
        for s in self.scenes:
            ident = self.prefixes.get(s["id"], s["id"])
            picture = page.locator(f"[id='{ident}-motion'] svg.pilean-motion-live")
            picture.scroll_into_view_if_needed()
            page.wait_for_timeout(400)
            st = page.evaluate(STATE, ident)
            off = self.differs(picture.screenshot(), f"{s['id']}-{len(s['pauses'])}", theme)
            self.c.check(f"{s['id']} ({theme}): with reduced motion it waits on its poster",
                         st["paused"] and st["picture"] and 0 <= off <= STRAY, f"{off} pixels, {st}")
        ctx.close()

    def still_checks(self, theme):
        for how, kw in [("without scripts", {"java_script_enabled": False}),
                        ("without scripts, with reduced motion",
                         {"java_script_enabled": False, "reduced_motion": "reduce"}),
                        ("in print", {})]:
            ctx, page = self.open(color_scheme=theme, **kw)
            if how == "in print":
                page.emulate_media(media="print")
            page.wait_for_timeout(300)
            for s in self.scenes:
                ident = self.prefixes.get(s["id"], s["id"])
                st = page.evaluate(STATE, ident)
                n = len(s["pauses"])
                moving = how == "without scripts"
                self.c.check(f"{s['id']} ({theme}): {how} the stills are there with their "
                             "captions, and no control", st["stills"] == max(1, n) and st["listed"] == n and
                             not st["controls"] and st["picture"] == moving, str(st))
                still = page.locator(f"[id='{ident}-motion'] .pilean-motion-key").first.locator(
                    ".pilean-motion-key-pic svg:visible, .pilean-motion-key-pic img:visible").first
                still.scroll_into_view_if_needed()
                page.wait_for_timeout(200)
                # a site prints the light stills, and Firefox prints in the light color scheme
                paper = how == "in print" and (
                    self.site or self.browser.browser_type.name == "firefox")
                off = self.differs(still.screenshot(), f"{s['id']}-0",
                                   "light" if paper else theme)
                self.c.check(f"{s['id']} ({theme}): {how} the first still is the scene's picture",
                             0 <= off <= STRAY, f"{off} pixels")
            ctx.close()

    def all(self, shots=None):
        for theme in ("light", "dark"):
            self.c.section("steps", self.step_checks, theme, shots)
            self.c.section("poster", self.poster_checks, theme)
            self.c.section("stills", self.still_checks, theme)


# Planted defects of the plain page: a name, the text to replace, what replaces it, and words of the
# check that must fail.
DEFECTS = [
    ("a time that is before the jump at its pause point", 'data-time="0.33334"',
     'data-time="0.3333"', "at each step the picture"),
    ("the bar ends too early", 'data-last="3"', 'data-last="2.5"', "the end of the bar"),
    ("a scene without a loop starts again", ' data-once>', ">", "stops at its end"),
    ("the poster is the start", 'data-poster="2"', 'data-poster="0"', "waits on its poster"),
    ("a formula is not said", "data-say=", "data-was=", "at each step the picture"),
    ("the page has no rule for the stills", ".pilean-motion-key-pic {display:block}", "",
     "the stills are there"),
    ("the controls are there without scripts", 'class="pilean-player" hidden ',
     'class="pilean-player" ', "without scripts the stills"),
]


def main(argv):
    from playwright.sync_api import sync_playwright
    rest, page, shots = list(argv), None, None
    try:
        engine = site_browser.engine_option(rest)
        defects = "--defects" in rest
        rest = [a for a in rest if a != "--defects"]
        if "--shots" in rest:
            i = rest.index("--shots")
            shots = rest[i + 1]
            del rest[i:i + 2]
        if "--page" in rest:
            i = rest.index("--page")
            page = (rest[i + 1], rest[i + 2])
            del rest[i:i + 3]
        (directory,) = rest
    except (ValueError, IndexError) as e:
        print(f"scene_page_browser.py: {e}\n" + __doc__.split("\n\n")[1])
        return 2
    if shots:
        os.makedirs(shots, exist_ok=True)
    with open(os.path.join(directory, "scenes.json"), encoding="utf-8") as f:
        scenes = json.load(f)
    c = site_browser.Checks()
    url, site = page or ("scenes.html", directory)
    prefixes = {}
    source = url if url.endswith(".html") else url + "index.html"
    with open(os.path.join(site, source), encoding="utf-8") as f:
        text = f.read()
    if page:
        # the wrapper before the file that names the scene
        for s in scenes:
            at = text.find(f".{s['id']}-live.svg")
            if at >= 0:
                start = text.rfind(" data-bp-motion", 0, at)
                ident = text[start:].split('id="', 1)[1].split('"', 1)[0]
                prefixes[s["id"]] = ident[:-len("-motion")]
        scenes = [s for s in scenes if s["id"] in prefixes]
    shown = text.count("data-pilean-scene")
    c.check("every scene of the page is one that the checks know", 0 < shown == len(scenes),
            f"{shown} scenes in {source}, known: {[s['id'] for s in scenes]}")
    server, base = site_browser.serve(site)
    with sync_playwright() as p:
        browser = site_browser.launch(p, engine)
        Scenes(c, browser, directory, base + url, scenes, prefixes,
               site=page is not None).all(shots)
        if defects:
            for what, old, new, words in DEFECTS:
                kept = site_browser.Checks(keep=True)
                Scenes(kept, browser, directory, base + url, scenes, prefixes,
                       text.replace(old, new)).all()
                failed = [x for x in kept.lines if x.startswith("FAIL")]
                c.check(f"defect noticed: {what}", old in text and any(words in x for x in failed),
                        f"{old in text}, only {[x[:120] for x in failed]}")
        browser.close()
    server.shutdown()
    print(f"scenes in pages ({engine}): {c.count - c.failed} of {c.count} hold")
    return 1 if c.failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
