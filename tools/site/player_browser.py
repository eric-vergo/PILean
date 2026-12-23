# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""The browser checks of the page player of a site built with the Verso adapters (one of PILean's
site checks, `tools/site/`):

    python3 tools/site/player_browser.py SITE_DIR --expect DIR [--shots DIR]
        [--engine chromium|firefox|webkit] [--defects]

SITE_DIR and DIR are those of `motion_browser.py`, which checks the same pages as a reader without
the player's script has them. Here the script runs, and the player is used as a reader would use
it: with the mouse, the keyboard, a finger and the scroll bar. The site is served under the strict
content policy of `site_browser.serve`. Checked, on every page with a motion unless said otherwise:

* `view_checks`: a film starts by itself when it is scrolled into view and pauses when it leaves,
  goes on from where it was when it comes back, and only films in view play (a page with several);
* `play_checks`: the pause button holds the clock, also when the film leaves the view and comes
  back; play goes on from there; a click on the picture does the same; replay starts over; while
  the film plays the caption shown is the current step's, and nothing is announced;
* `step_checks`: next and previous stop at each step in turn, around the ends; there the clock is
  at the step's moment, every actor is where the expectations have the key's rest (0.05 px), in
  both renditions, exactly the step's caption is shown and it is said once, and the figure keeps
  its height; the still files the page lists are the pictures at these moments;
* `scrub_checks`: a click on each mark goes to its step (within a pixel of the bar); while the
  thumb is dragged the clock stands under it, and a film that played goes on when it is let go;
  the right end shows the last picture, not the first (also with a bar over the whole cycle,
  `whole_checks`);
* `keyboard_checks`: the tab key goes through play, the bar, previous, next and replay, and out of
  the player again, both ways; every stop has a ring of at least 3:1; space and the arrows work on
  the buttons, the picture and the bar without scrolling the page; keys with a modifier are left
  to the browser;
* `name_checks`: the names, roles and values of the controls in the accessibility tree;
* `quiet_checks`: with the system's reduced motion, and with the page's switch
  (`data-motion="reduce"`), at load and while the page is open, the film waits on its poster; its
  controls work; it does not start again by itself after it left the view; switching motion back on
  lets it play;
* `paper_checks`: in print the controls are away and the stills are shown; without scripts the
  picture moves (not in Firefox, which stops every SVG animation then), no control is shown, and
  the captioned stills are shown below it;
* `touch_checks`: at phone width with a finger: a tap on the buttons, the bar and the picture;
  controls of 44 px where the pointer is coarse;
* `look_checks`: from 1440 to 320 px the player stays in its figure and the page does not scroll
  sideways; in both themes the controls have a contrast of at least 3:1, the caption 4.5:1, and take
  the page's own (`--pilean-player-ink`, `--pilean-player-text`); a window made narrow while the
  film plays shows the other rendition at the same moment;
* `once_checks`: the page's first film served as one that is played once (`once_page`): it stops at
  its end by itself, on exactly the picture of its last step, and stays there, also after it left the view and came back and after motion was switched off and on; the
  play button, a click on the picture and replay start it over; the bar and the step buttons work
  from the end, and the picture, frozen there, moves again and is each step's still; the step buttons stop at the ends of the film; let go at the end of the bar, a film
  that played stands there; with the player's script blocked it plays once from the page's load and
  stays on its last picture. The same film as the page has it loops;
* `formula_checks`: every formula in the captions of the controls and under the stills is typeset,
  or its words are shown; the status region has words, no TeX; nothing in a caption is active; on
  a page without scripts the formulas typeset when the site was built are drawn, and of the others
  the words are shown and not the TeX source;
* on every page: no content-policy report about a figure, no console error, no alert, and no
  request while the player is used but for pictures of the page.

With `--defects` the checks are themselves checked: on the first page with several motions, the
script is served with one defect at a time (`DEFECTS`), and the check named for it must fail; on
the first page with a formula for the page's own typesetter, the stylesheet likewise
(`STYLE_DEFECTS`).
"""

import base64
import json
import math
import os
import itertools
import re
import sys

import motion_browser
from motion_browser import READ, contrast, first

SCRIPT = "**/pilean-player.js"
STYLE = "**/pilean-player.css"
TIME_TOL = 0.002
REST_TOL = 0.05
STEP_BUTTONS = {"next": "Next step", "prev": "Previous step"}

FILM = """(sid) => {
  const svg = document.getElementById(sid);
  const root = svg.closest('.pilean-motion');
  const box = root.querySelector('.pilean-player');
  const bar = box.querySelector('input');
  const shown = e => e.getClientRects().length > 0 && getComputedStyle(e).visibility === 'visible';
  const num = (e, k) => Number(e.dataset[k]);
  const svgs = [...root.querySelectorAll('svg.pilean-motion-live')];
  const ps = [...box.querySelectorAll('.pilean-player-caption')];
  return {live: root.classList.contains('pilean-player-live'), controls: shown(box),
    times: svgs.map(s => box.hasAttribute('data-once') ? s.getCurrentTime() :
      s.getCurrentTime() % num(box, 'duration')),
    paused: svgs.map(s => s.animationsPaused()), label: box.querySelector('button').ariaLabel ||
      box.querySelector('button').getAttribute('aria-label'),
    icons: [...box.querySelector('button').children].filter(shown).map(e =>
      e.getAttribute('class').replace('pilean-icon-', '')),
    value: Number(bar.value), words: bar.getAttribute('aria-valuetext'),
    fill: parseFloat(box.querySelector('.pilean-player-fill').getAttribute('width')),
    captions: ps.filter(shown).map(p => p.textContent),
    said: box.querySelector('.pilean-player-status').textContent,
    duration: num(box, 'duration'), first: num(box, 'first'), last: num(box, 'last'),
    poster: num(box, 'poster'),
    steps: ps.map(p => ({start: num(p, 'start'), time: num(p, 'time'), text: p.textContent,
      words: p.dataset.say || p.textContent})),
    height: (root.closest('figure') || root).getBoundingClientRect().height,
    scroll: window.scrollY,
    focus: document.activeElement && root.contains(document.activeElement) ?
      document.activeElement.dataset.action || document.activeElement.localName ||
      'stage' : null,
    opacity: getComputedStyle(svg).opacity,
    still: getComputedStyle(root.querySelector('.pilean-motion-still')).opacity};
}"""


class Film:
    """One motion of a page with the player's script, found by the id of its wide picture."""

    def __init__(self, page, sid):
        self.page, self.sid = page, sid
        self.root = page.locator(f"[id='{sid[:-len('-mw')]}']")
        self.stage = self.root.locator(".pilean-motion-stage")
        self.bar = self.root.locator("input")
        # a click on the picture is done away from its middle: any point of it must do
        self.spot = {"x": 12, "y": 12}

    def read(self):
        return self.page.evaluate(FILM, self.sid)

    def button(self, action):
        return self.root.locator(f"[data-action={action}]")

    def show(self):
        """Scrolls the middle of the film to the middle of the window."""
        self.page.evaluate("""sid => { const r = document.getElementById(sid).parentElement
          .getBoundingClientRect(); window.scrollTo(0, scrollY + r.top + r.height / 2 -
          innerHeight / 2); }""", self.sid)
        self.settle()

    def leave(self):
        """Scrolls the film out of the window, up or down, wherever the page has room."""
        out = self.page.evaluate("""sid => { const s = document.getElementById(sid).parentElement;
          for (const y of [0, document.documentElement.scrollHeight]) { window.scrollTo(0, y);
            const r = s.getBoundingClientRect(), h = Math.max(0, Math.min(innerHeight, r.bottom) -
              Math.max(0, r.top)); if (h < r.height / 5 && h < innerHeight / 5) return true; }
          return false; }""", self.sid)
        self.settle()
        return out

    def settle(self, ms=150):
        self.page.wait_for_timeout(ms)

    def seek(self, t):
        """Moves the bar's thumb to the time `t`, as a drag does."""
        self.bar.evaluate("""(b, t) => { b.value = String(t);
          b.dispatchEvent(new Event('input', {bubbles: true}));
          b.dispatchEvent(new Event('change', {bubbles: true})); }""", t)

    def pause(self):
        self.show()
        if self.read()["label"] == "Pause":
            self.button("play").click()

    def until(self, playing, wait=3000):
        """Waits, at most `wait` ms, until the film plays or stands (a page that draws slowly
        tells the script late that a film came into view)."""
        for _ in range(wait // 50):
            if (not any(self.read()["paused"])) == playing:
                break
            self.settle(50)

    def holds(self, ms=300):
        """Whether the clocks stand still for `ms`, with the time."""
        self.until(False)
        a = self.read()
        self.settle(ms)
        b = self.read()
        return a["times"] == b["times"] and all(b["paused"]), b["times"][0]

    def runs(self, ms=300):
        self.until(True)
        a = self.read()
        self.settle(ms)
        b = self.read()
        gone = (b["times"][0] - a["times"][0]) % b["duration"]
        return ms / 2000 < gone < ms / 1000 + 1.5 and not any(b["paused"]) and \
            b["label"] == "Pause"


def near(a, b, tol=TIME_TOL):
    return abs(a - b) <= tol


def caption_at(st, t):
    """The caption of the time `t`, from the steps' starts."""
    k = max([i for i, s in enumerate(st["steps"]) if t > s["start"] + 0.001], default=0)
    return st["steps"][k]["text"]


def view_checks(c, page, films, label):
    page.evaluate("window.scrollTo(0, 0)")
    for f in films:
        f.show()
    f = films[0]
    f.show()
    c.check(f"{label}: a film in view starts by itself", f.runs(), str(f.read()))
    if not f.leave():
        c.say(f"n/a: {label}: the page is too short to scroll the film out of view")
        return
    held, at = f.holds()
    c.check(f"{label}: a film out of view pauses", held and f.read()["label"] == "Play",
            str(f.read()))
    f.show()
    now = f.read()["times"][0]
    c.check(f"{label}: back in view it goes on from where it was",
            f.runs() and (now - at) % f.read()["duration"] < 1.5, f"{at} -> {now}")
    if len(films) > 2:
        # which films play, against how much of each is in view
        wrong = []
        for g in films:
            g.show()
            g.settle(250)
            for i, (part, paused) in enumerate(page.evaluate("""sids => sids.map(sid => {
              const s = document.getElementById(sid), r = s.parentElement.getBoundingClientRect();
              const h = Math.max(0, Math.min(innerHeight, r.bottom) - Math.max(0, r.top));
              return [Math.max(h / r.height, h / innerHeight), s.animationsPaused()]; })""",
                                                         [x.sid for x in films])):
                if (part > 0.55 and paused) or (part < 0.2 and not paused):
                    wrong.append((g.sid, films[i].sid, round(part, 2), paused))
        c.check(f"{label}: only the films in view play", not wrong, str(wrong[:4]))


def play_checks(c, page, f, label, reports_live=True):
    f.show()
    if f.read()["label"] == "Play":
        f.button("play").click()
    f.button("play").click()
    held, at = f.holds()
    c.check(f"{label}: the pause button holds the film, and is the play button then",
            held and f.read()["label"] == "Play" and f.read()["icons"] == ["play"], str(f.read()))
    if f.leave():
        f.show()
        held, again = f.holds()
        c.check(f"{label}: a film the reader paused stays so when it comes back into view",
                held and near(at, again), f"{at} -> {again}")
    f.button("play").click()
    c.check(f"{label}: play goes on from there, the button showing pause", f.runs() and
            f.read()["icons"] == ["pause"] and
            (f.read()["times"][0] - at) % f.read()["duration"] < 2, f"{at} -> {f.read()['times']}")
    f.stage.click(position=f.spot)
    held, _ = f.holds()
    c.check(f"{label}: a click on the picture pauses it, the picture still shown",
            held and f.read()["opacity"] == "1" and f.read()["still"] == "0", str(f.read()))
    f.stage.click(position=f.spot)
    c.check(f"{label}: another plays it", f.runs(), str(f.read()))
    f.button("replay").click()
    st = f.read()
    c.check(f"{label}: replay starts over", st["first"] - TIME_TOL <= st["times"][0] <
            st["first"] + 1 and f.runs(), str(st["times"]))
    # the captions while it plays: read together with the clock, over one cycle
    page.evaluate("window.__liveChanges.length = 0")
    seen, wrong = set(), []
    for _ in range(int(st["duration"] / 0.15) + 4):
        r = f.read()
        t = min(max(r["times"][0], r["first"]), r["last"])
        # a frame of grace about a step's start
        ok = {caption_at(r, t - 0.12), caption_at(r, t)}
        if len(r["captions"]) != 1 or r["captions"][0] not in ok:
            wrong.append((round(t, 2), r["captions"]))
        seen.update(r["captions"])
        page.wait_for_timeout(120)
    c.check(f"{label}: while it plays, the caption shown is the current step's, every step in turn",
            not wrong and len(seen) == len({s["text"] for s in st["steps"]}),
            f"{wrong[:3]} {sorted(seen)}")
    f.show()
    f.until(True)
    playing = sum(page.evaluate(PLAYING))
    per_frame = page.evaluate(HIDE_AND_SHOW)
    c.check(f"{label}: paused and played many times before the next frame, a film asks for one "
            "frame at a time", playing > 0 and per_frame <= playing + 0.2 and f.runs(),
            f"{per_frame} for {playing} films")
    f.seek(st["last"] - 0.3)
    f.until(True)
    f.settle(int((st["duration"] - st["last"] + st["first"]) * 1000) + 700)
    c.check(f"{label}: a film that is not played once goes on after its end", f.runs() and
            f.read()["times"][0] < st["last"] - 0.3, str(f.read()))
    c.check(f"{label}: nothing is announced while it plays",
            not page.evaluate("window.__liveChanges"), str(page.evaluate("window.__liveChanges")))


# Of each film of the page, whether it plays.
PLAYING = """() => [...document.querySelectorAll('.pilean-motion')].map(m =>
  m.querySelector('svg.pilean-motion-live').animationsPaused() ? 0 : 1)"""
# Hides and shows the page twenty times before the next frame, then counts the frames that the page
# asks for while thirty of them pass.
HIDE_AND_SHOW = """async () => {
  const ask = window.requestAnimationFrame.bind(window);
  let hidden = false, asked = 0;
  Object.defineProperty(document, 'hidden', {configurable: true, get: () => hidden});
  for (let i = 0; i < 40; i++) {
    hidden = !hidden; document.dispatchEvent(new Event('visibilitychange')); }
  delete document.hidden;
  window.requestAnimationFrame = f => { asked++; return ask(f); };
  for (let i = 0; i < 30; i++) await new Promise(r => ask(r));
  window.requestAnimationFrame = ask;
  return asked / 30; }"""


def rest_error(page, sid, rest):
    """How far the actors of the picture are from the rest's places, as the clock stands."""
    seen = page.evaluate(READ, [sid, None])
    worst = 0.0
    for a in rest["actors"]:
        xy = first(seen["actors"], a["id"])
        worst = math.inf if xy is None else max(worst, math.dist(xy, a["at"]))
    return worst


def step_checks(c, page, f, label, specs):
    f.pause()
    st = f.read()
    n = len(st["steps"])
    stills = [r for r in specs[0]["rests"] if r["still"]]
    narrow = [r for r in specs[1]["rests"] if r["still"]] if specs[1] else None
    c.check(f"{label}: there is a step for every still", n == len(stills), f"{n} {len(stills)}")
    k = [s["text"] for s in st["steps"]].index(st["captions"][0])
    bad, silent, heights = [], [], {round(st["height"])}
    for turn in ["next"] * (n + 1) + ["prev"] * (n + 1):
        page.evaluate("window.__liveChanges.length = 0")
        f.button(turn).click()
        k = (k + (1 if turn == "next" else -1)) % n
        want = st["steps"][k]
        r = f.read()
        err = rest_error(page, f.sid, stills[k])
        if narrow:
            err = max(err, rest_error(page, f.sid[:-2] + "mn", narrow[k]))
        if not all(near(t, want["time"]) for t in r["times"]) or not all(r["paused"]) or \
                r["captions"] != [want["text"]] or err > REST_TOL or r["label"] != "Play" or \
                not near(r["value"], want["time"]) or \
                not near(r["fill"], (want["time"] - r["first"]) / (r["last"] - r["first"]) * 100,
                         0.1):
            bad.append((turn, k, r["times"], want["time"], r["captions"], f"{err:.3g} px"))
        if r["said"] != want["words"]:
            silent.append((turn, k, r["said"]))
        heights.add(round(r["height"]))
    c.check(f"{label}: next and previous stop at every step, the picture its still, its caption "
            "shown, around the ends", not bad, str(bad[:2]))
    c.check(f"{label}: a step asked for is announced", not silent, str(silent[:2]))
    c.check(f"{label}: the figure keeps its height at every step", len(heights) == 1, str(heights))


def scrub_checks(c, page, f, label):
    f.pause()
    st = f.read()
    box = f.bar.bounding_box()
    # the thumb's middle goes from 6 px to 6 px before the end
    width = box["width"] - 12

    def x_of(t):
        return box["x"] + 6 + (t - st["first"]) / (st["last"] - st["first"]) * width
    y = box["y"] + box["height"] / 2
    pixel = (st["last"] - st["first"]) / width
    marks = f.root.locator(".pilean-player-mark").evaluate_all(
        "ms => ms.map(m => { const r = m.getBoundingClientRect(); return r.x + r.width / 2; })")
    off = [m - x_of(s["time"]) for m, s in zip(marks, st["steps"])]
    c.check(f"{label}: the marks are where the bar has the steps", len(marks) == len(st["steps"])
            and all(abs(o) < 0.6 for o in off), str(off))
    bad = []
    for m, s in zip(marks, st["steps"]):
        page.mouse.click(m, y)
        r = f.read()
        if not near(r["times"][0], s["time"], 1.6 * pixel) or r["captions"] != [
                caption_at(r, r["times"][0])] or not all(r["paused"]):
            bad.append((s["time"], r["times"], r["captions"]))
    c.check(f"{label}: a click on a mark goes to its step", not bad, str(bad[:2]))
    page.mouse.move(x_of(st["first"]), y)
    f.button("play").click()
    page.mouse.move(x_of(f.read()["value"]), y)
    page.mouse.down()
    middle = (st["first"] + st["last"]) / 2
    page.mouse.move(x_of(middle), y, steps=5)
    held, at = f.holds()
    c.check(f"{label}: while the thumb is dragged the film stands under it, the picture shown",
            held and near(at, middle, 1.6 * pixel) and f.read()["opacity"] == "1", f"{at} {middle}")
    page.mouse.up()
    c.check(f"{label}: let go, a film that played goes on", f.runs(), str(f.read()))
    f.pause()
    page.mouse.move(x_of(f.read()["value"]), y)
    page.mouse.down()
    page.mouse.move(box["x"] + box["width"] + 40, y, steps=5)
    page.mouse.up()
    r = f.read()
    c.check(f"{label}: the end of the bar shows the last picture", near(
        r["times"][0], min(r["last"], r["duration"]), 0.0015) and
        r["captions"] == [r["steps"][-1]["text"]] and all(r["paused"]), str(r["times"]))


def whole_checks(c, browser, base, url, sid, label, helpers):
    """A film as a scene with pause points gives it (the page's first film served so): the bar
    covers the whole cycle, and each step begins at the moment of the step before it. The end of
    the bar shows the last picture, although the exact end of a cycle that repeats is its start,
    and a step's stop shows its own caption, not the next one's."""
    ctx, page = helpers["new_page"](browser, viewport={"width": 1100, "height": 900})

    def rewrite(route):
        r = route.fetch()
        text = r.text()
        cycle = re.search(r'data-duration="([^"]*)"', text).group(1)
        text = re.sub(r'data-last="[^"]*"', f'data-last="{cycle}"', text, count=1)
        text = re.sub(r'(<input type="range" min="[^"]*" max=)"[^"]*"', rf'\1"{cycle}"', text,
                      count=1)
        box = text.index('<div class="pilean-player" hidden')
        end = text.index('<span class="pilean-player-status"', box)
        times = re.findall(r'data-time="([^"]*)"', text[box:end])
        starts = iter(["0"] + times)
        text = text[:box] + re.sub(r'data-start="[^"]*"', lambda _: f'data-start="{next(starts)}"',
                                   text[box:end]) + text[end:]
        route.fulfill(response=r, body=text)
    page.route(lambda u: u == base + url, rewrite)
    helpers["goto"](page, base + url)
    f = Film(page, sid)
    f.pause()
    f.bar.focus()
    page.keyboard.press("End")
    r = f.read()
    c.check(f"{label}: with a bar over the whole cycle, its end shows the cycle's last moment",
            r["last"] == r["duration"] and 0 < r["duration"] - r["times"][0] < 0.01 and
            r["captions"] == [r["steps"][-1]["text"]] and r["fill"] > 99.9, str(r))
    seen = []
    for s in r["steps"]:
        f.button("next").click()
        r = f.read()
        seen.append((s["text"], r["captions"], near(r["times"][0], s["time"])))
    c.check(f"{label}: where a step begins at the step before it, each stop has its own caption",
            all([a] == b and ok for a, b, ok in seen), str(seen))
    ctx.close()


# Records, in every frame after the player's own turn, the clock and whether it stands. It must be
# started while the film plays: the player's turn in a frame is then before this one.
WATCH = """sid => { const s = document.getElementById(sid); window.__frames = [];
  const look = () => { window.__frames.push([s.getCurrentTime(), s.animationsPaused()]);
    requestAnimationFrame(look); }; requestAnimationFrame(look); }"""


# The greatest difference of a channel of a pixel between two pictures of the same size. A browser
# does not draw an edge twice in quite the same way.
APART = """async pair => {
  const [a, b] = await Promise.all(pair.map(async data => {
    const i = new Image(); i.src = 'data:image/png;base64,' + data; await i.decode();
    const g = Object.assign(document.createElement('canvas'),
      {width: i.width, height: i.height}).getContext('2d');
    g.drawImage(i, 0, 0); return g.getImageData(0, 0, i.width, i.height).data; }));
  return a.length !== b.length ? 256 : a.reduce((m, x, k) => Math.max(m, Math.abs(x - b[k])), 0);
}"""
SAME_DRAWING = 24


def tied_checks(c, browser, base, url, sid, label, helpers):
    """The page's first film with its second step at the moment of the first, where it also begins, as
    two pause points at one time give it: every step can be gone to, both ways."""
    ctx, page = helpers["new_page"](browser, viewport={"width": 1100, "height": 900})

    def rewrite(route):
        r = route.fetch()
        text = r.text()
        box = text.index('<div class="pilean-player" hidden')
        end = text.index('<span class="pilean-player-status"', box)
        moment = re.search(r'data-time="([^"]*)"', text[box:end]).group(0)
        parts = text[box:end].split("data-start=")
        parts[2] = re.sub(r'^"[^"]*" data-time="[^"]*"', f'{moment[len("data-time="):]} {moment}',
                          parts[2])
        route.fulfill(response=r, body=text[:box] + "data-start=".join(parts) + text[end:])
    page.route(lambda u: u == base + url, rewrite)
    helpers["goto"](page, base + url)
    f = Film(page, sid)
    f.pause()
    f.button("next").click()
    st = f.read()
    n = len(st["steps"])
    k = [s["text"] for s in st["steps"]].index(st["captions"][0])
    seen = []
    for turn in ["next"] * n + ["prev"] * n:
        f.button(turn).click()
        k = (k + (1 if turn == "next" else -1)) % n
        r = f.read()
        want = st["steps"][k]
        if r["captions"] != [want["text"]] or r["said"] != want["words"] or \
                not near(r["times"][0], want["time"]):
            seen.append((turn, k, r["captions"], r["said"], r["times"]))
    c.check(f"{label}: two steps at one moment are both gone to, each with its caption, and the "
            "steps go on from them", st["steps"][0]["time"] == st["steps"][1]["time"] and not seen,
            str(seen[:2]))
    f.seek(st["steps"][0]["time"])
    c.check(f"{label}: at the moment where a step begins, the step before it is still the one shown",
            f.read()["captions"] == [st["steps"][0]["text"]], str(f.read()["captions"]))
    ctx.close()


def once_page(text):
    """The page `text` with its first film as one that is played once: its animations are played once
    and freeze, on the picture before the film's fade at the end of its cycle, which is left out, and
    the scrub bar goes to the end."""
    end = text.index('<div class="pilean-player" hidden')
    start = text.rindex('<div class="pilean-motion', 0, end)
    film = text[start:end].replace('repeatCount="indefinite"', 'repeatCount="1" fill="freeze"')
    film = re.sub(r'(<animate attributeName="opacity" values="0;1;(?:[0-9.]+;)*)0"', r'\g<1>1"', film)
    controls = text[end:].replace(" hidden", " hidden data-once", 1)
    cycle = re.search(r'data-duration="([^"]*)"', controls).group(1)
    controls = re.sub(r'data-last="[^"]*"', f'data-last="{cycle}"', controls, count=1)
    controls = re.sub(r'(<input type="range" min="[^"]*" max=)"[^"]*"', rf'\1"{cycle}"', controls,
                      count=1)
    return text[:start] + film + controls


def once_checks(c, browser, base, url, sid, label, helpers, spec):
    """The page's first film, served as one that is played once."""
    rests = [r for r in spec["rests"] if r["still"]]

    def rewrite(route):
        r = route.fetch()
        route.fulfill(response=r, body=once_page(r.text()))

    def drawn(page):
        """How far the picture is from its last step's still, and its opacity."""
        return rest_error(page, sid, rests[-1]), page.evaluate("""sid => [...document
          .getElementById(sid).querySelectorAll('g')].filter(g => [...g.children].some(
            a => a.getAttribute('attributeName') === 'opacity')).map(
              g => Number(getComputedStyle(g).opacity))""", sid)

    def whole(page):
        far, seen = drawn(page)
        return far <= REST_TOL and bool(seen) and seen[0] == 1
    ctx, page = helpers["new_page"](browser, viewport={"width": 1100, "height": 900})
    page.route(lambda u: u == base + url, rewrite)
    page.route(SCRIPT, lambda route: route.abort())
    helpers["goto"](page, base + url)
    # Chromium may not draw a picture that is out of view
    page.locator(f"[id='{sid}']").scroll_into_view_if_needed()
    length = page.evaluate("sid => Number(document.getElementById(sid).closest('.pilean-motion')"
                           ".querySelector('.pilean-player').dataset.duration)", sid)
    # an actor may end where it began, so the marks that come and go count too
    start = drawn(page)
    page.wait_for_timeout(int(length * 1000) + 1200)
    ended, moving = whole(page), start != drawn(page)
    page.wait_for_timeout(1500)
    c.check(f"{label}: without the player's script a film played once plays from the page's load "
            "and stays on its last picture", moving and ended and whole(page),
            f"{moving} {ended} {drawn(page)}")
    ctx.close()
    ctx, page = helpers["new_page"](browser, viewport={"width": 1100, "height": 900})
    page.route(lambda u: u == base + url, rewrite)
    helpers["goto"](page, base + url)
    f = Film(page, sid)
    f.show()
    c.check(f"{label}: a film played once starts by itself in view", f.runs(), str(f.read()))
    st = f.read()
    first_, last, steps = st["first"], st["last"], st["steps"]
    n = len(steps)

    def at_end(r):
        return all(near(t, last, 0.0015) for t in r["times"]) and all(r["paused"]) and \
            r["label"] == "Play" and near(r["value"], last, 0.0015) and r["fill"] > 99.9 and \
            r["captions"] == [steps[-1]["text"]]

    def to_end(wait=4000):
        """Plays the last moments; whether the film then stands at its end."""
        f.until(False, wait)
        return at_end(f.read())
    f.seek(last - 0.6)
    f.until(True)
    page.evaluate(WATCH, sid)
    ended = to_end()
    # longer than what is left of the cycle, and into the next one
    f.settle(int((st["duration"] - last) * 1000) + 1200)
    frames = page.evaluate("window.__frames")
    late = [t for t, still in frames if still and not near(t, last, 0.0015)]
    c.check(f"{label}: a film played once stops at its end by itself, and stays there",
            ended and at_end(f.read()) and not late and frames[-1][1], f"{f.read()} {late[:3]}")
    page.mouse.move(0, 0)
    shot = f.stage.screenshot()
    f.seek(steps[-1]["time"])
    still = f.stage.screenshot()
    f.seek(first_)
    begin = f.stage.screenshot()
    f.seek(last)
    blank = ctx.new_page()
    apart = [blank.evaluate(APART, [base64.b64encode(x).decode() for x in (shot, y)])
             for y in (still, begin)]
    blank.close()
    c.check(f"{label}: at the end of a film played once the picture is that of its last step, "
            "whole", apart[0] <= SAME_DRAWING < apart[1], str(apart))
    f.button("play").click()
    r = f.read()
    c.check(f"{label}: at the end, play starts the film over", first_ - TIME_TOL <=
            r["times"][0] < first_ + 1 and f.runs(), str(r["times"]))
    f.seek(last - 0.3)
    ended = to_end()
    if f.leave():
        f.show()
        f.settle(500)
        c.check(f"{label}: a film played once does not start again when it comes back into view",
                ended and at_end(f.read()), str(f.read()))
    page.evaluate("document.documentElement.setAttribute('data-motion', 'reduce')")
    f.settle()
    page.evaluate("document.documentElement.removeAttribute('data-motion')")
    f.settle(500)
    c.check(f"{label}: nor when motion was switched off and on", all(f.read()["paused"]) and
            f.read()["label"] == "Play", str(f.read()))
    f.seek(last)
    f.stage.click(position=f.spot)
    r = f.read()
    c.check(f"{label}: at the end, a click on the picture starts the film over",
            r["times"][0] < first_ + 1 and f.runs(), str(r["times"]))
    f.seek(last - 0.3)
    ended = to_end()
    f.button("replay").click()
    r = f.read()
    c.check(f"{label}: at the end, replay starts the film over", ended and
            r["times"][0] < first_ + 1 and f.runs(), f"{ended} {r['times']}")
    f.seek(last - 0.3)
    ended = to_end()
    middle = (first_ + last) / 2
    f.seek(middle)
    held, at = f.holds()
    f.button("play").click()
    on = f.runs() and f.read()["times"][0] > middle
    c.check(f"{label}: the bar goes back from the end, and play goes on from there",
            ended and held and near(at, middle, 0.002) and on, f"{ended} {at} {f.read()}")
    f.bar.focus()
    page.keyboard.press("End")
    c.check(f"{label}: the end key ends a film played once that plays", to_end(), str(f.read()))
    if n:
        # from the end back over every step, once more at the first one, and forward to the end
        want = [s["time"] for s in steps]
        path = (list(reversed(want)) if want[-1] < last - 0.001 else want[-2::-1]) + [want[0]]
        seen, wrong = [], []

        def look():
            """Whether the picture, sought back from its frozen end, is the still of its step."""
            t = f.read()["times"][0]
            for s, rest in zip(steps, rests):
                if near(t, s["time"]) and rest_error(page, sid, rest) > REST_TOL:
                    wrong.append((t, rest_error(page, sid, rest)))
            return t
        for _ in path:
            f.button("prev").click()
            seen.append(look())
            # through the frozen end and back again
            at = f.read()["times"][0]
            f.seek(last)
            f.seek(at)
            look()
        onward = (want + [last])[1:] + [last]
        ahead = []
        for _ in onward:
            f.button("next").click()
            ahead.append(look())
        c.check(f"{label}: gone back to from its frozen end, a film played once has every step's "
                "picture", not wrong, str(wrong[:3]))
        c.check(f"{label}: the step buttons go back from the end of a film played once and stop at "
                "its ends", all(near(a, b) for a, b in zip(seen + ahead, path + onward)),
                f"{seen} {path} {ahead} {onward}")
    f.seek(middle)
    f.button("play").click()
    f.until(True)
    box = f.bar.bounding_box()
    y = box["y"] + box["height"] / 2
    page.mouse.move(box["x"] + 6 + (f.read()["value"] - first_) / (last - first_) *
                    (box["width"] - 12), y)
    page.mouse.down()
    page.mouse.move(box["x"] + box["width"] + 40, y, steps=5)
    page.mouse.up()
    c.check(f"{label}: dragged to the end while it plays, a film played once stands there",
            to_end(), str(f.read()))
    ctx.close()


# The formulas of the captions of a page's films: where each is, how it is there and what is seen.
FORMULAS = """() => {
  const box = e => { if (!e) return 0; const r = e.getBoundingClientRect(); return r.width * r.height; };
  const out = [];
  for (const m of document.querySelectorAll('.pilean-motion, .pilean-page-motion'))
    for (const p of m.querySelectorAll('.pilean-player-caption, .pilean-motion-key-caption')) {
      // the list of key frames is there for assistive technology only while it is a box of 1 px
      const list = p.closest('.pilean-motion-keys');
      const laid = p.getClientRects().length > 0 &&
        !(list && list.getBoundingClientRect().width <= 2);
      for (const e of p.querySelectorAll('.pilean-formula, .bp_math_static')) {
        const code = e.querySelector(':scope > code'), words = e.querySelector('.pilean-formula-text');
        out.push(code ? {kind: 'page', laid, tex: !e.querySelector('.katex') && code.textContent,
            drawn: box(e.querySelector('.katex-html')), code: box(code), words: box(words)} :
          {kind: 'site', laid, drawn: [...e.querySelectorAll(':scope > svg')].reduce(
            (a, s) => a + box(s), 0), named: !!e.querySelector('math')}); }
    }
  return out; }"""
ACTIVE = """() => [...document.querySelectorAll('.pilean-player-caption, .pilean-motion-key-caption')]
  .flatMap(p => [...p.querySelectorAll('*')].filter(e => ['a', 'img', 'script', 'b', 'i', 'iframe',
      'input', 'form', 'object', 'button', 'image'].includes(e.localName) || [...e.attributes].some(
      a => a.name.startsWith('on') || /^\\s*javascript:/i.test(a.value))).map(e => e.outerHTML.slice(0, 90)))"""


# How far the page scrolls sideways, and the captions with a formula whose drawing (its pictures, or
# the innermost boxes of its text) goes past the caption's box above or below by more than
# a pixel (the box of a letter is higher than the letter).
ROOM = """() => [document.documentElement.scrollWidth - innerWidth,
  [...document.querySelectorAll('.pilean-player-caption, .pilean-page-motion-keys ' +
    '.pilean-motion-key-caption')].flatMap(e => {
      const box = e.getBoundingClientRect();
      return [...e.querySelectorAll('.bp_math_static > svg, .katex-html *')].filter(x =>
        x.localName === 'svg' || (!x.childElementCount && x.textContent.trim())).map(
          x => x.getBoundingClientRect()).filter(
            r => r.top < box.top - 1 || r.bottom > box.bottom + 1).map(
              r => [e.textContent.slice(0, 60), r.top - box.top, r.bottom - box.bottom]); })]"""


def formula_checks(c, page, films, label, browser, url, base, helpers):
    found = page.evaluate(FORMULAS)
    if not found:
        return
    # a formula that the page's typesetter refused is shown as its words
    wrong = [x for x in found if x["laid"] and not (
        x["drawn"] > 20 and x["named"] if x["kind"] == "site" else
        x["drawn"] > 20 and x["words"] == 0 if x["tex"] is False else
        x["words"] > 20 and x["code"] == 0)]
    c.check(f"{label}: every formula of a caption is typeset, or shown as words",
            any(x["laid"] for x in found) and not wrong, str(wrong[:3]))
    cut = page.evaluate(ROOM)[1]
    c.check(f"{label}: no caption cuts its formulas above or below", not cut, str(cut[:3]))
    active = page.evaluate(ACTIVE)
    c.check(f"{label}: nothing in a caption is active", not active, str(active[:3]))
    page.emulate_media(media="print")
    below = [x for x in page.evaluate(FORMULAS) if x["laid"]]
    wrong = [x for x in below if x["drawn"] <= 20 and not x.get("words")]
    page.emulate_media(media="screen")
    c.check(f"{label}: printed, the formulas under the stills are typeset", not wrong, str(wrong[:3]))
    for f in films:
        f.pause()
        said = []
        for s in f.read()["steps"]:
            f.button("next").click()
            said.append(f.read()["said"])
        # what stays TeX is a formula that has no words
        bad = [s for s in said if "$" in s or "\\frac" in s or "\\pi" in s]
        c.check(f"{label} {motion_browser.file_of(page, f.sid)}: the captions are said in words, "
                "their formulas too", bool(said) and not bad, str(bad[:2]))
    ctx, plain = helpers["new_page"](browser, java_script_enabled=False,
                                     viewport={"width": 1100, "height": 900})
    plain.goto(base + url)
    # a locator is read by Playwright's own script, which runs with the page's scripts off
    bad = []
    for p in plain.locator(".pilean-motion-key-caption").all():
        if not p.is_visible():
            continue
        for e in p.locator(".pilean-formula").all():
            if e.locator("code").is_visible() or not e.locator(".pilean-formula-text").is_visible():
                bad.append(e.inner_text())
        for e in p.locator(".bp_math_static > svg").all():
            box = e.bounding_box()
            if not box or box["width"] < 2 or box["height"] < 2:
                bad.append(str(box))
    c.check(f"{label}: without scripts a formula under a still is drawn, or shown as words",
            not bad, str(bad[:3]))
    ctx.close()
    if any(x["kind"] != "site" for x in found):
        hostile_formula_checks(c, browser, base, url, label, helpers)


def hostile_formula_checks(c, browser, base, url, label, helpers):
    """The page with the formulas that its own typesetter sets replaced in turn by a link to a script,
    markup in text, and markup in a command that no typesetter knows."""
    ctx, page = helpers["new_page"](browser, viewport={"width": 1100, "height": 900})
    alerts, turn = [], itertools.count()
    page.on("dialog", lambda d: (alerts.append(d.message), d.dismiss()))
    hostile = ["\\href{javascript:alert(5)}{x}", "\\text{&lt;img src=x onerror=alert(6)&gt; " + "and more " * 9 + "}",
               "\\nosuch{&lt;img src=x onerror=alert(7)&gt;}"]

    def rewrite(route):
        r = route.fetch()
        route.fulfill(response=r, body=re.sub(
            r'(<span class="pilean-formula"><code [^>]*>)[^<]*',
            lambda m: m.group(1) + hostile[next(turn) % 3], r.text()))
    page.route(lambda u: u == base + url, rewrite)
    helpers["goto"](page, base + url)
    active = page.evaluate(ACTIVE)
    c.check(f"{label}: a formula with a script address or markup does nothing", next(turn) > 2 and
            not active and not alerts, f"{active[:3]} {alerts}")
    page.set_viewport_size({"width": 320, "height": 900})
    past, cut = page.evaluate(ROOM)
    c.check(f"{label}: a formula wider than a small screen scrolls in its caption, not the page",
            past <= 0 and not cut, f"{past} {cut[:3]}")
    ctx.close()


RING = """() => { const e = document.activeElement, s = getComputedStyle(e);
  return [s.outlineStyle, parseFloat(s.outlineWidth), s.outlineColor]; }"""


def keyboard_checks(c, page, f, label, engine):
    f.pause()
    # WebKit follows the Mac's setting for the tab key, which leaves buttons out; Alt+Tab goes
    # through everything, as the setting's description says
    tab = "Alt+Tab" if engine == "webkit" else "Tab"
    back = "Alt+Shift+Tab" if engine == "webkit" else "Shift+Tab"
    f.button("play").focus()
    order, rings = [f.read()["focus"]], []
    bg = motion_browser.page_background(page)
    for _ in range(4):
        page.keyboard.press(tab)
        order.append(f.read()["focus"])
        ring = page.evaluate(RING)
        rings.append(ring[0] == "solid" and ring[1] >= 2 and contrast(ring[2], bg) >= 3)
    page.keyboard.press(tab)
    out = f.read()["focus"]
    c.check(f"{label}: the tab key goes through the controls in order and out of the player",
            order == ["play", "input", "prev", "next", "replay"] and out is None,
            f"{order} then {out}")
    c.check(f"{label}: every control has a visible ring at the keyboard", all(rings), str(rings))
    page.keyboard.press(back)
    order = [f.read()["focus"]]
    for _ in range(5):
        page.keyboard.press(back)
        order.append(f.read()["focus"])
    c.check(f"{label}: and back out before them", order == [
        "replay", "next", "prev", "input", "play", None], str(order))
    f.show()
    f.button("play").focus()
    at = f.read()["scroll"]
    page.keyboard.press("Space")
    on = f.runs()
    page.keyboard.press("Space")
    held, _ = f.holds()
    c.check(f"{label}: space on the button plays and pauses, once", on and held, f"{on} {held}")
    was = f.read()
    f.button("next").focus()
    page.keyboard.press("Space")
    r = f.read()
    c.check(f"{label}: space on the next button goes to the next step",
            r["captions"] != was["captions"] and all(r["paused"]) and any(
                near(r["times"][0], s["time"]) for s in r["steps"]), str(r["times"]))
    f.stage.click(position=f.spot)
    f.stage.click(position=f.spot)
    page.keyboard.press("Space")
    on = f.runs()
    page.keyboard.press("Space")
    held, _ = f.holds()
    c.check(f"{label}: space after a click on the picture plays and pauses", on and held,
            f"{on} {held}")
    st = f.read()
    texts = [s["text"] for s in st["steps"]]
    k = texts.index(st["captions"][0])
    page.keyboard.press("ArrowRight")
    r1 = f.read()
    page.keyboard.press("ArrowLeft")
    r2 = f.read()
    n = len(texts)
    c.check(f"{label}: the arrows go to the next and the previous step",
            near(r1["times"][0], st["steps"][(k + 1) % n]["time"]) and
            near(r2["times"][0], st["steps"][k]["time"]), f"{r1['times']} {r2['times']}")
    f.bar.focus()
    v = f.read()["times"][0]
    page.keyboard.press("ArrowRight")
    v1 = f.read()["times"][0]
    page.keyboard.press("ArrowLeft")
    v2 = f.read()["times"][0]
    page.keyboard.press("Home")
    v3 = f.read()["times"][0]
    page.keyboard.press("End")
    v4 = f.read()["times"][0]
    page.keyboard.press("PageDown")
    v5 = f.read()["times"][0]
    c.check(f"{label}: on the bar the arrows move a little, Home and End to the ends, Page Down "
            "to the previous step", 0.05 < v1 - v < 1 and near(v, v2, 0.01) and
            near(v3, st["first"]) and near(v4, st["last"], 0.0015) and
            near(v5, st["steps"][(n - 2) % n]["time"]), str([v, v1, v2, v3, v4, v5]))
    page.keyboard.press("Space")
    on = f.runs()
    page.keyboard.press("Space")
    c.check(f"{label}: space on the bar plays, and no key scrolled the page",
            on and f.read()["scroll"] == at, f"{on} {at} {f.read()['scroll']}")
    taken = page.evaluate("""sid => { const b = document.getElementById(sid).closest(
      '.pilean-motion').querySelector('input'); const out = [];
      for (const init of [{key: 'ArrowRight', altKey: true}, {key: 'ArrowLeft', metaKey: true},
        {key: ' ', ctrlKey: true}, {key: 'Tab'}, {key: 'Escape'}, {key: 'f'}]) {
        const e = new KeyboardEvent('keydown', {...init, bubbles: true, cancelable: true});
        if (!b.dispatchEvent(e)) out.push(init); } return out; }""", f.sid)
    c.check(f"{label}: keys with a modifier, Tab and other keys are left to the browser",
            not taken, str(taken))


def name_checks(c, page, f, label):
    f.pause()
    f.button("next").click()
    st = f.read()
    k = [s["text"] for s in st["steps"]].index(st["captions"][0])
    snap = f.root.aria_snapshot()
    m = re.search(r'group "([^"]*), controls"', snap)
    name = m.group(1) if m else "?"
    want = [f'group "{name}, animation"', 'button "Play"', 'button "Previous step"',
            'button "Next step"', 'button "Replay from the start"',
            f'slider "Position in the animation of {name}"', "status"]
    missing = [w for w in want if w not in snap]
    c.check(f"{label}: the controls have their names and roles", bool(m) and not missing,
            f"{missing} in {snap[:900]}")
    c.check(f"{label}: the bar says its step and seconds", (st["words"] or "").startswith(
        f"Step {k + 1} of {len(st['steps'])}, ") and st["words"].endswith(" seconds"),
        str(st["words"]))


def quiet_checks(c, browser, base, url, sid, label, helpers):
    new_page, goto = helpers["new_page"], helpers["goto"]
    for how in ("the system's reduced motion", "the page's switch"):
        kw = {"viewport": {"width": 1100, "height": 900}}
        system = how.startswith("the system")
        if system:
            kw["reduced_motion"] = "reduce"
        ctx, page = new_page(browser, **kw)
        if not system:
            # as the switch's own script does it, before the body is read
            page.add_init_script("""document.addEventListener('readystatechange', () =>
              document.documentElement.setAttribute('data-motion', 'reduce'), {once: true});""")
        goto(page, base + url)
        f = Film(page, sid)
        f.show()
        held, at = f.holds()
        st = f.read()
        grid = page.evaluate("""sid => { const k = document.getElementById(sid).closest(
          '.pilean-motion').querySelector('.pilean-motion-keys');
          return k ? k.getBoundingClientRect().height : 0; }""", sid)
        c.check(f"{label}: with {how} the film waits on its poster, its controls shown",
                held and near(at, st["poster"]) and st["controls"] and st["label"] == "Play" and
                st["opacity"] == "1" and grid <= 1, f"{held} {at} {st} {grid}")
        apart = []
        for _ in range(3):  # a browser gives the bar its old value back on most returns, not on all
            f.seek(st["last"])
            goto(page, base)
            page.go_back()
            page.wait_for_load_state("networkidle")
            f.show()
            r = f.read()
            t = r["times"][0]
            if not near(r["value"], t) or r["captions"] != [caption_at(r, t)] or not near(
                    r["fill"], (t - r["first"]) / (r["last"] - r["first"]) * 100, 0.1):
                apart.append((t, r["value"], r["fill"], r["captions"]))
        c.check(f"{label}: with {how}, back from another page, the bar, the caption and the picture "
                "are at one moment", not apart, str(apart))
        f.seek(st["poster"])
        f.button("next").click()
        r = f.read()
        c.check(f"{label}: with {how} the step buttons work", len(st["steps"]) < 2 or
                any(near(r["times"][0], s["time"]) for s in st["steps"]) and
                not near(r["times"][0], at), str(r["times"]))
        f.button("play").click()
        c.check(f"{label}: with {how} play plays", f.runs(), str(f.read()))
        if f.leave():
            f.show()
            held, _ = f.holds()
            c.check(f"{label}: with {how} it does not start again by itself", held, str(f.read()))
        if system:
            page.emulate_media(reduced_motion="no-preference")
        else:
            page.evaluate("document.documentElement.removeAttribute('data-motion')")
        f.settle()
        c.check(f"{label}: motion allowed again, the film in view plays", f.runs(), str(f.read()))
        if system:
            page.emulate_media(reduced_motion="reduce")
        else:
            page.evaluate("document.documentElement.setAttribute('data-motion', 'reduce')")
        f.settle()
        held, at = f.holds()
        c.check(f"{label}: {how} turned on stops it on its poster", held and
                near(at, st["poster"]), str(f.read()))
        ctx.close()


def paper_checks(c, browser, base, url, sid, label, helpers, engine):
    new_page, goto = helpers["new_page"], helpers["goto"]
    ctx, page = new_page(browser, viewport={"width": 1100, "height": 900})
    goto(page, base + url)
    f = Film(page, sid)
    f.show()
    page.emulate_media(media="print")
    f.settle()
    st, was = f.read(), page.evaluate(motion_browser.STATE, sid)
    stills = (was["live"] == "hidden" and was["keysDisplay"] == "grid" and was["shownStills"] > 0) \
        or (was["liveOpacity"] == "0" and was["still"] == "1")
    c.check(f"{label}: printed, the controls are away and the stills are there",
            not st["controls"] and stills, str(was))
    ctx.close()
    ctx = browser.new_context(java_script_enabled=False, viewport={"width": 1100, "height": 900})
    page = ctx.new_page()
    page.goto(base + url)
    f = Film(page, sid)
    pic = page.locator(f"[id='{sid}']")
    pic.scroll_into_view_if_needed()
    page.mouse.move(0, 0)
    shots = []
    for _ in range(12):
        shots.append(pic.screenshot())
        page.wait_for_timeout(400)
    # Firefox stops the clocks of every SVG picture when scripts are off
    moves = len(set(shots)) > 2 or engine == "firefox"
    if engine == "firefox":
        c.say(f"n/a: {label}: without scripts the picture moves (Firefox stops SVG animations "
              "then)")
    snap = f.root.aria_snapshot()
    listed = "pilean-motion-bare" in (f.root.get_attribute("class") or "") or "Step 1 of" in snap
    c.check(f"{label}: without scripts the picture moves, no control is shown, and the stills' "
            "captions are there", moves and listed and "button" not in snap and
            "slider" not in snap and not f.root.locator(".pilean-player").is_visible(),
            f"{len(set(shots))} pictures; {snap[:300]}")
    # a browser whose scripts are off says so (`scripting: none`); the stills are then shown
    grid = page.locator(f"[id='{sid[:-len('-mw')]}-keys']")
    if grid.count():
        c.check(f"{label}: without scripts the stills are shown below the picture",
                grid.bounding_box()["height"] > 100 and
                grid.bounding_box()["y"] >= pic.bounding_box()["y"] + pic.bounding_box()["height"],
                f"{grid.bounding_box()} {pic.bounding_box()}")
    ctx.close()


def touch_checks(c, browser, base, url, sid, label, helpers, engine):
    new_page, goto = helpers["new_page"], helpers["goto"]
    kw = {"viewport": {"width": 390, "height": 844}, "has_touch": True}
    if engine != "firefox":
        kw["is_mobile"] = True
    ctx, page = new_page(browser, **kw)
    goto(page, base + url)
    f = Film(page, sid)
    f.show()
    c.check(f"{label} (phone): the film in view starts by itself", f.runs(), str(f.read()))
    f.button("play").tap()
    held, _ = f.holds()
    f.stage.tap(position=f.spot)
    on = f.runs()
    f.stage.tap(position=f.spot)
    held2, _ = f.holds()
    c.check(f"{label} (phone): a tap on the button and on the picture pauses and plays",
            held and on and held2, f"{held} {on} {held2}")
    box = f.bar.bounding_box()
    f.bar.tap(position={"x": box["width"] / 2, "y": box["height"] / 2})
    r = f.read()
    c.check(f"{label} (phone): a tap on the bar goes there", near(
        r["times"][0], (r["first"] + r["last"]) / 2, (r["last"] - r["first"]) / 25), str(r))
    coarse = page.evaluate("matchMedia('(pointer: coarse)').matches")
    sizes = f.root.locator(".pilean-player button").evaluate_all(
        "bs => bs.map(b => { const r = b.getBoundingClientRect(); return [r.width, r.height]; })")
    least = 44 if coarse else 36
    c.check(f"{label} (phone): the buttons are at least {least} px", all(
        min(s) >= least for s in sizes), f"{sizes} coarse {coarse}")
    ctx.close()


COLOURS = """sid => { const b = document.getElementById(sid).closest('.pilean-motion')
  .querySelector('.pilean-player');
  return [getComputedStyle(b.querySelector('button')).color,
    getComputedStyle(b.querySelector('.pilean-player-mark')).fill,
    getComputedStyle(b.querySelector('.pilean-player-current')).color]; }"""
FITS = """() => { const out = []; for (const m of document.querySelectorAll('.pilean-motion')) {
    const f = m.getBoundingClientRect(), b = m.querySelector('.pilean-player');
    for (const e of [b, ...b.querySelectorAll('button, input, .pilean-player-current')]) {
      const r = e.getBoundingClientRect();
      if (r.left < f.left - 0.5 || r.right > f.right + 0.5 || r.width < 20)
        out.push([m.id, e.className || e.localName, r.left, r.right, f.left, f.right]); } }
  return [out, document.documentElement.scrollWidth - innerWidth]; }"""


def look_checks(c, browser, base, url, sid, label, helpers, shots=None, engine="chromium"):
    new_page, goto = helpers["new_page"], helpers["goto"]
    slug = label.strip("/").replace("/", "-").replace(" ", "-")
    for scheme in ("light", "dark"):
        ctx, page = new_page(browser, viewport={"width": 1440, "height": 900}, color_scheme=scheme)
        goto(page, base + url)
        f = Film(page, sid)
        bad = []
        for width in (1440, 1100, 768, 390, 320):
            page.set_viewport_size({"width": width, "height": 900})
            f.show()
            out, past = page.evaluate(FITS)
            if out or past > 0:
                bad.append((width, past, out[:2]))
            if shots and width in (1440, 390):
                page.screenshot(path=f"{shots}/player-{engine}-{slug}-{width}-{scheme}.png")
        c.check(f"{label} ({scheme}): from 1440 to 320 px the controls stay in their figure and "
                "the page does not scroll sideways", not bad, str(bad[:2]))
        bg = motion_browser.page_background(page)
        icon, mark, text = (contrast(x, bg) for x in page.evaluate(COLOURS, sid))
        c.check(f"{label} ({scheme}): controls of at least 3:1, the caption 4.5:1",
                icon >= 3 and mark >= 3 and text >= 4.5, f"{icon:.2f} {mark:.2f} {text:.2f}")
        page.evaluate("""() => { const s = document.documentElement.style;
          s.setProperty('--pilean-player-ink', 'rgb(90, 60, 30)');
          s.setProperty('--pilean-player-text', 'rgb(70, 50, 30)'); }""")
        page.wait_for_timeout(100)
        c.check(f"{label} ({scheme}): the page's own colours are the player's", page.evaluate(
            COLOURS, sid) == ["rgb(90, 60, 30)"] * 2 + ["rgb(70, 50, 30)"],
            str(page.evaluate(COLOURS, sid)))
        ctx.close()
    if f.sid[:-2] + "mn" not in helpers["narrow"]:
        return
    ctx, page = new_page(browser, viewport={"width": 1440, "height": 900})
    goto(page, base + url)
    f = Film(page, sid)
    f.show()
    page.set_viewport_size({"width": 390, "height": 844})
    f.show()
    a, b = f.read()["times"]
    shown = page.evaluate("s => getComputedStyle(document.getElementById(s)).visibility",
                          sid[:-2] + "mn")
    c.check(f"{label}: made narrow, the window shows the narrow rendition at the same moment, "
            "playing", shown == "visible" and abs(a - b) < 0.05 and f.runs(), f"{a} {b} {shown}")
    ctx.close()


def page_checks(c, browser, base, url, label, helpers, expect, shots=None, script=None,
                only=None, style=None):
    """The checks of the module docstring on the page `url`; `script` and `style` are served instead
    of the player's script and stylesheet when given (a planted defect), and `only` names the groups
    to run."""
    engine = helpers["engine"]
    open_page = helpers["new_page"]

    def new_page(browser_, **kw):
        ctx, page = open_page(browser_, **kw)
        if script is not None:
            page.route(SCRIPT, lambda r: r.fulfill(body=script, content_type="text/javascript"))
        if style is not None:
            page.route(STYLE, lambda r: r.fulfill(body=style, content_type="text/css"))
        return ctx, page
    helpers = dict(helpers, new_page=new_page)
    ctx, page = new_page(browser, viewport={"width": 1100, "height": 900})
    errors, asked = [], []
    page.on("console", lambda m: errors.append(m.text) if motion_browser.console_error(m)
            else None)
    page.on("pageerror", lambda e: errors.append(str(e)))
    helpers["goto"](page, base + url)
    page.on("request", lambda r: asked.append((r.resource_type, r.url)))
    sids = motion_browser.motion_ids(page)
    helpers["narrow"] = set(page.evaluate(
        "() => [...document.querySelectorAll('svg.pilean-motion-narrow')].map(s => s.id)"))
    films = [Film(page, s) for s in sids]
    ready = [f.read()["live"] and f.read()["controls"] for f in films]
    c.check(f"{label}: every film has its player", bool(films) and all(ready), str(ready))
    if not films or not all(ready):
        ctx.close()
        return
    hints = page.locator(".pilean-motion-hint").evaluate_all(
        "hs => hs.filter(h => h.getClientRects().length).length")
    c.check(f"{label}: the note about hovering is away where the player runs", hints == 0,
            str(hints))
    want = lambda g: only is None or g in only  # noqa: E731

    def specs_of(f):
        stem = os.path.join(expect, motion_browser.file_of(page, f.sid))
        out = []
        for path in (stem + ".json", stem + "-narrow.json"):
            out.append(None)
            if path.endswith("-narrow.json") and f.sid[:-2] + "mn" not in helpers["narrow"]:
                continue
            with open(path, encoding="utf-8") as h:
                out[-1] = json.load(h)
        return out
    if want("view"):
        c.section("view", view_checks, c, page, films, label)
    # every film of the page gets the checks that depend on its times; the first one, which shares
    # the script and the rules with the others, the rest
    for f in films:
        name = f"{label} {motion_browser.file_of(page, f.sid)}"
        if want("step"):
            c.section("step", step_checks, c, page, f, name, specs_of(f))
        if want("scrub"):
            c.section("scrub", scrub_checks, c, page, f, name)
    f, sid = films[0], films[0].sid
    specs, count = specs_of(f)[0], len(f.read()["steps"])
    if want("play"):
        c.section("play", play_checks, c, page, f, label)
    if want("keyboard"):
        c.section("keyboard", keyboard_checks, c, page, f, label, engine)
    if want("formula"):
        c.section("formula", formula_checks, c, page, films, label, browser, url, base, helpers)
    if want("name"):
        c.section("name", name_checks, c, page, f, label)
    reports = helpers["figure_reports"](page)
    other = [u for u in asked if u[0] != "image" or not u[1].startswith(base)]
    alerts = page.evaluate("window.__alerts")
    c.check(f"{label}: no content-policy report, console error, alert or request while the player "
            "is used", not (reports or errors or other or alerts),
            f"{reports[:2]} {errors[:2]} {other[:2]} {alerts[:2]}")
    ctx.close()
    if want("whole"):
        c.section("whole", whole_checks, c, browser, base, url, sid, label, helpers)
    if want("tied") and count > 1:
        c.section("tied", tied_checks, c, browser, base, url, sid, label, helpers)
    if want("once"):
        c.section("once", once_checks, c, browser, base, url, sid, label, helpers, specs)
    if want("quiet"):
        c.section("quiet", quiet_checks, c, browser, base, url, sid, label, helpers)
    if want("paper"):
        c.section("paper", paper_checks, c, browser, base, url, sid, label, helpers, engine)
    if want("touch"):
        c.section("touch", touch_checks, c, browser, base, url, sid, label, helpers, engine)
    if want("look"):
        # the film with a narrow rendition, if the page has one
        wide = next((s for s in sids if s[:-2] + "mn" in helpers["narrow"]), sid)
        c.section("look", look_checks, c, browser, base, url, wide, label, helpers, shots, engine)


# Planted defects: a name, the script's text to replace, what replaces it, the group that must
# notice, and words of the check that must fail.
DEFECTS = [
    ("every film starts at once, in view or not", "wanted && inView && !scrubbing",
     "wanted && !scrubbing", "view", "a film out of view pauses"),
    ("a film out of view plays on", "else if (part < LEAVE) {", "else if (part < -1) {", "view",
     "a film out of view pauses"),
    ("a film that comes back starts over", "        set(at);\n        svgs.forEach(function (s) "
     "{ s.unpause", "        set(first);\n        svgs.forEach(function (s) { s.unpause", "view",
     "goes on from where it was"),
    ("the reader's pause is forgotten", "if (part >= ENTER) inView = true;",
     "if (part >= ENTER) { inView = true; if (!off) wanted = true; }", "play",
     "a film the reader paused stays so"),
    ("the captions stay on the first step", "if (t > s.start + 0.001) k = i;", "", "play",
     "the caption shown is the current step's"),
    ("every caption is announced as the film plays", "current = k;",
     "current = k; say(k < 0 ? '' : steps[k].words);", "play", "nothing is announced"),
    ("a step stops at its start", "seek(past ? last : steps[k].time, k);",
     "seek(past ? last : steps[k].start, k);", "step",
     "stop at every step"),
    ("only the wide rendition follows", "svgs.forEach(function (s) { s.setCurrentTime(t); });",
     "svgs[0].setCurrentTime(t);", "step", "stop at every step"),
    ("a step is not announced", "say(steps[k].words);", "", "step", "is announced"),
    ("the end of the bar is the end of the cycle", "duration - BEFORE_END);", "duration);",
     "whole", "with a bar over the whole cycle"),
    ("the film runs on under the thumb", "wanted && inView && !scrubbing", "wanted && inView",
     "scrub", "while the thumb is dragged"),
    ("let go, the film stays paused", "scrubbing = false;", "scrubbing = false; wanted = false;",
     "scrub", "let go"),
    ("a step begins at its start", "t > s.start + 0.001", "t >= s.start - 0.001", "tied",
     "the step before it is still"),
    ("space on any button plays", "if (ev.target.closest && ev.target.closest(\"button\")) "
     "return;", "", "keyboard", "space on the next button"),
    ("the tab key is caught", "        default: return;", "        case \"Tab\": break;\n"
     "        default: return;", "keyboard", "the tab key goes through"),
    ("keys with a modifier are taken", "ev.ctrlKey || ev.metaKey || ev.altKey || ev.shiftKey",
     "false", "keyboard", "keys with a modifier"),
    ("the arrows scroll the page too", "ev.preventDefault();", "", "keyboard",
     "no key scrolled the page"),
    ("the bar says no step", "bar.setAttribute(\"aria-valuetext\", words);", "", "name",
     "the bar says its step"),
    ("reduced motion is ignored", "!!(query && query.matches)", "false", "quiet",
     "with the system's reduced motion the film waits"),
    ("the page's switch is ignored", "page.getAttribute(\"data-motion\") === \"reduce\"", "false",
     "quiet", "with the page's switch the film waits"),
    ("with motion off it waits at the start", "at = off ? poster : first", "at = first", "quiet",
     "waits on its poster"),
    ("with motion off it starts again by itself", "if (off) wanted = false;", "", "quiet",
     "does not start again by itself"),
    ("the TeX source of a caption is announced", "c.getAttribute(\"data-say\") || c.textContent",
     "c.textContent", "step", "is announced"),
    ("a film played once repeats", "box.hasAttribute(\"data-once\")", "false", "once",
     "stops at its end by itself"),
    ("a film played once stops too early", "if (once && now() >= last) { stop(last);",
     "if (once && now() >= last - 0.1) { stop(last - 0.1);", "once", "stops at its end by itself"),
    ("a film played once never stops its clock", "if (once && now() >= last) {",
     "if (once && now() >= last + 60) {", "once", "stops at its end by itself"),
    ("every film is played once", "box.hasAttribute(\"data-once\")", "true", "play",
     "goes on after its end"),
    ("back in view, a film played once starts again", "if (part >= ENTER) inView = true;",
     "if (part >= ENTER) { if (!inView && ended()) { wanted = true; at = first; } inView = true; }",
     "once", "when it comes back into view"),
    ("motion switched on, a film played once starts again", "wanted = false; stopped = true; "
     "settle(); }\n    // Runs", "wanted = false; settle(); }\n    // Runs", "once",
     "when motion was switched off and on"),
    ("at the end, play does nothing", "if (ended()) at = first;\n      wanted", "wanted", "once",
     "play starts the film over"),
    ("the steps of a film played once are counted around",
     "k = once ? Math.min(n - 1, Math.max(0, k)) : (k + n) % n;", "k = (k + n) % n;", "once",
     "stop at its ends"),
    ("from the end, the last step is skipped", "ended() && final >= 0", "false", "once",
     "go back from the end"),
]
DEFECTS += [
    ("each pause and play adds a frame loop", "if (!frame) frame = ", "frame = ", "play",
     "asks for one frame at a time"),
    ("a step asked for is known by its moment only", "held < 0 ? stepAt(t) : held", "stepAt(t)",
     "tied", "two steps at one moment"),
]
# Planted defects of the player's stylesheet, likewise.
STYLE_DEFECTS = [
    ("a formula is shown with its words", ".pilean-formula:has(.katex) > .pilean-formula-text",
     ".pilean-formula:has(.nothing) > .pilean-formula-text", "formula", "is typeset"),
    ("without scripts the TeX source is shown", ".pilean-formula:not(:has(.katex)) > code",
     ".pilean-formula:has(.nothing) > code", "formula", "without scripts a formula"),
    ("a wide formula widens the page", "overflow-x: auto; overflow-y: hidden;", "", "formula",
     "scrolls in its caption"),
    ("a fraction is cut off below", "padding-bottom: 0.3em;", "", "formula", "cuts its formulas"),
]


def defect_checks(c, browser, base, url, label, helpers, expect, source, defects=DEFECTS,
                  served="script"):
    """Each planted defect of the script (or of the stylesheet) is noticed by the check named for
    it. A rule of the stylesheet may stand in several places, and is changed in all."""
    import site_browser
    for what, old, new, group, words in defects:
        if source.count(old) != 1 and not (served == "style" and old in source):
            c.check(f"defect: {what}: can be planted", False, f"{source.count(old)} places")
            continue
        kept = site_browser.Checks(keep=True)
        broken = source.replace(old, new)
        page_checks(kept, browser, base, url, label, helpers, expect, only={group},
                    **{served: broken})
        failed = [x for x in kept.lines if x.startswith("FAIL")]
        c.check(f"defect noticed: {what}", any(words in x for x in failed),
                f"only {[x[:120] for x in failed]}")


def file_of_site(site, name):
    with open(os.path.join(site, "-verso-data", name), encoding="utf-8") as f:
        return f.read()


def page_of_site(site, url):
    with open(os.path.join(site, url, "index.html"), encoding="utf-8") as f:
        return f.read()


def site_checks(c, browser, base, site, helpers, expect, shots=None, defects=False, prefix=""):
    """The checks on every page of the site that shows a motion; with `defects` the planted
    defects too, on the page that shows the most."""
    pages = motion_browser.motion_pages(site)
    c.check(f"{prefix}the site has pages with motions", bool(pages), site)
    for url in pages:
        c.section(f"player of {url}", page_checks, c, browser, base, url, f"{prefix}{url or '/'}",
                  helpers, expect, shots)
    if defects and pages:
        # the page with the most films: some defects show only with several
        many = max(pages, key=lambda u: len(motion_browser.MOTION_MARK.findall(
            page_of_site(site, u))))
        c.section("planted defects", defect_checks, c, browser, base, many, many, helpers, expect,
                  file_of_site(site, "pilean-player.js"))
        # a page with a formula (a fraction, if there is one) that the page's own typesetter sets
        # under a still, on a site that has not typeset them all when it was built
        typeset = [u for u in pages if '<span class="pilean-formula">' in page_of_site(site, u)]
        c.check(f"{prefix}a page has a formula for the page's typesetter", bool(typeset) or any(
            'bp_math_static' in page_of_site(site, u) for u in pages), site)
        for url in sorted(typeset, key=lambda u: "\\frac" not in page_of_site(site, u))[:1]:
            c.section("planted defects of the stylesheet", defect_checks, c, browser, base, url,
                      url, helpers, expect, file_of_site(site, "pilean-player.css"), STYLE_DEFECTS,
                      "style")


def main(argv):
    from playwright.sync_api import sync_playwright
    import site_browser
    rest = list(argv[1:])
    opts = {}
    try:
        engine = site_browser.engine_option(rest)
    except ValueError as e:
        print(f"player_browser.py: {e}")
        return 2
    defects = "--defects" in rest
    rest = [a for a in rest if a != "--defects"]
    while rest and rest[0] in ("--expect", "--shots") and len(rest) >= 2:
        opts[rest[0]] = rest[1]
        rest = rest[2:]
    if not argv or "--expect" not in opts or rest:
        print("usage: player_browser.py SITE_DIR --expect DIR [--shots DIR] "
              "[--engine chromium|firefox|webkit] [--defects]")
        return 2
    helpers = {"new_page": site_browser.new_page, "goto": site_browser.goto,
               "figure_reports": site_browser.figure_reports, "engine": engine}
    c = site_browser.Checks()
    server, base = site_browser.serve(argv[0])
    with sync_playwright() as p:
        browser = site_browser.launch(p, engine)
        site_checks(c, browser, base, argv[0], helpers, opts["--expect"], opts.get("--shots"),
                    defects)
        browser.close()
    server.shutdown()
    print(f"player ({engine}): {c.count - c.failed} of {c.count} hold")
    return 1 if c.failed else 0


if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.exit(main(sys.argv[1:]))
