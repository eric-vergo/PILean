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
* on every page: no content-policy report about a figure, no console error, no alert, and no
  request while the player is used but for pictures of the page.

With `--defects` the checks are themselves checked: on the first page with several motions, the
script is served with one defect at a time (`DEFECTS`), and the check named for it must fail.
"""

import json
import math
import os
import re
import sys

import motion_browser
from motion_browser import READ, contrast, first

SCRIPT = "**/pilean-player.js"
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
    times: svgs.map(s => s.getCurrentTime() % num(box, 'duration')),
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
    steps: ps.map(p => ({start: num(p, 'start'), time: num(p, 'time'), text: p.textContent})),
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
    c.check(f"{label}: nothing is announced while it plays",
            not page.evaluate("window.__liveChanges"), str(page.evaluate("window.__liveChanges")))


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
        if r["said"] != want["text"]:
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
                only=None):
    """The checks of the module docstring on the page `url`; `script` is served instead of the
    player's script when given (a planted defect), and `only` names the groups to run."""
    engine = helpers["engine"]
    open_page = helpers["new_page"]

    def new_page(browser_, **kw):
        ctx, page = open_page(browser_, **kw)
        if script is not None:
            page.route(SCRIPT, lambda r: r.fulfill(body=script, content_type="text/javascript"))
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
    if want("play"):
        c.section("play", play_checks, c, page, f, label)
    if want("keyboard"):
        c.section("keyboard", keyboard_checks, c, page, f, label, engine)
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
     "current = k; say(k < 0 ? '' : captions[k].textContent);", "play", "nothing is announced"),
    ("a step stops at its start", "seek(steps[k].time);", "seek(steps[k].start);", "step",
     "stop at every step"),
    ("only the wide rendition follows", "svgs.forEach(function (s) { s.setCurrentTime(t); });",
     "svgs[0].setCurrentTime(t);", "step", "stop at every step"),
    ("a step is not announced", "say(captions[k].textContent);", "", "step", "is announced"),
    ("the end of the bar is the end of the cycle", "duration - BEFORE_END);", "duration);",
     "whole", "with a bar over the whole cycle"),
    ("the film runs on under the thumb", "wanted && inView && !scrubbing", "wanted && inView",
     "scrub", "while the thumb is dragged"),
    ("let go, the film stays paused", "scrubbing = false;", "scrubbing = false; wanted = false;",
     "scrub", "let go"),
    ("a step begins at its start", "t > s.start + 0.001", "t >= s.start - 0.001", "whole",
     "each stop has its own caption"),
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
]


def defect_checks(c, browser, base, url, label, helpers, expect, source):
    """Each planted defect of the script is noticed by the check named for it."""
    import site_browser
    for what, old, new, group, words in DEFECTS:
        if source.count(old) != 1:
            c.check(f"defect: {what}: can be planted", False, f"{source.count(old)} places")
            continue
        kept = site_browser.Checks(keep=True)
        broken = source.replace(old, new)
        page_checks(kept, browser, base, url, label, helpers, expect, script=broken, only={group})
        failed = [x for x in kept.lines if x.startswith("FAIL")]
        c.check(f"defect noticed: {what}", any(words in x for x in failed),
                f"only {[x[:120] for x in failed]}")


def script_of(site):
    with open(os.path.join(site, "-verso-data", "pilean-player.js"), encoding="utf-8") as f:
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
            open(os.path.join(site, u, "index.html"), encoding="utf-8").read())))
        c.section("planted defects", defect_checks, c, browser, base, many, many, helpers, expect,
                  script_of(site))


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
