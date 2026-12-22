# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Checks that the figures' markup in a built site has no script, no inline event handler and no
script address:

    python3 -I tools/site/markup_check.py SITE_DIR [--min N]

SITE_DIR is the generator's `html-multi` folder; at least N figures and lists must be found (1 by
default). It is one of PILean's site checks (`tools/site/`).

The pages are parsed as HTML; inside each `figure.pilean-figure`, the figures page's list and
each figure's page (`div.pilean-figure-page`), an
element named `script`, an attribute whose name starts with `on`, or an attribute value that
starts with `javascript:` (ignoring case and white space) is reported. Text, such as a caption
that spells out markup, is not markup and is not reported.

Inside a motion (`div.pilean-motion`, which must carry `data-bp-motion`) nothing may be active but
the page player's controls: outside them, besides the above, no link, form control, frame,
embedded object, `foreignObject`, `use` or `image`; no animation that starts or ends on anything
but the clock (`begin` and `end` must be clock values, as PILean writes them; not `indefinite`,
which would wait for a script), no `restart`; and no tab stop but the stage
(`div.pilean-motion-stage`, `tabindex="0"`).

The controls are one `div.pilean-player` at most, a child of the motion, and exactly what the
player needs (`Controls`): the group is `hidden` (it does nothing without the site's script) and
named; it holds no element and no attribute but those of `PLAYER_PARTS`, so no link, form, frame,
style, tab stop or autofocus; its buttons are `type="button"`, named, with the actions play and
replay, and previous and next together, once each; it has one named slider, whose range is not
empty; one polite status region, empty; and, exactly when it has the step buttons, the captions of
the steps, each with its times, and with text and formulas only.

The animations of a motion share one clock (one `begin` and one `dur`), and either all of them
repeat without end, or, exactly when the player's controls have `data-once`, all of them are played
once and freeze (`clock_problem`).

A formula of a caption, in the controls or under a still, is what the document's typesetter reads or
wrote (`Formula`), and nothing else: the source in a `code` element, for the page's KaTeX, with the
formula as words beside it; or the drawing, the MathML and the source of a formula typeset when the
site was built, whose references stay in the page.
"""

import glob
import html.parser
import re
import sys

INERT_IN_MOTION = {"a", "button", "input", "select", "textarea", "form", "iframe", "object",
                   "embed", "foreignobject", "use", "image", "area", "audio", "video"}
CLOCK = re.compile(r"^\s*[+-]?[0-9:.]+(h|min|s|ms)?(\s*;\s*[+-]?[0-9:.]+(h|min|s|ms)?)*\s*$")

NUMBER = re.compile(r"^\d+(\.\d+)?$")
ICON = {"class", "viewbox", "width", "height", "aria-hidden", "focusable"}
SHAPE = {"class", "x", "y", "width", "height", "cx", "cy", "r", "transform"}
# The elements of the player's controls, with the attributes each may have.
PLAYER_PARTS = {
    "div": {"class", "hidden", "role", "aria-label", "data-duration", "data-first", "data-last",
            "data-poster", "data-once"},
    "span": {"class", "role", "aria-live", "aria-atomic"},
    "p": {"class", "data-start", "data-time", "data-name", "data-say"},
    "button": {"type", "data-action", "aria-label", "title"},
    "input": {"type", "min", "max", "step", "value", "autocomplete", "aria-label"},
    "svg": ICON, "path": {"d", "fill"}, "rect": SHAPE, "circle": SHAPE}


# The start of a formula in a caption, by the class of its element: the elements below it with the
# attributes each may have.
BROWSER_FORMULA = "pilean-formula"
STATIC_FORMULA = "bp_math inline bp_math_static"
MATHML = {"math", "semantics", "annotation", "mrow", "mstyle", "mpadded", "mphantom", "mspace", "mi",
          "mn", "mo", "mtext", "mfrac", "msqrt", "mroot", "msup", "msub", "msubsup", "mover",
          "munder", "munderover", "mtable", "mtr", "mtd", "menclose"}
MATHML_ATTRS = {"xmlns", "class", "encoding", "displaystyle", "scriptlevel", "math-shift", "fence",
                "stretchy", "largeop", "movablelimits", "accent", "accentunder", "linethickness",
                "mathvariant", "form", "separator", "notation", "width", "height", "depth", "lspace",
                "rspace"}
BOX = {"x", "y", "width", "height", "transform", "fill"}
FORMULA_PARTS = {
    BROWSER_FORMULA: {"code": {"class", "data-bp-tex-prelude-id"}, "span": {"class"}},
    STATIC_FORMULA: dict(
        {tag: MATHML_ATTRS for tag in MATHML}, span={"class", "aria-hidden"}, wbr=set(),
        title=set(), defs={"data-bp-glyphs"}, path={"id", "d", "fill", "transform"},
        g={"transform", "fill"}, rect=BOX, use=BOX | {"xlink:href"},
        svg=BOX | {"xmlns", "xmlns:xlink", "viewbox", "style", "aria-hidden", "focusable",
                   "preserveaspectratio"})}
FORMULA_STYLE = re.compile(r"^vertical-align:-?[0-9.]+em;margin:0 -[0-9.]+em$")


class Formula:
    """A formula of a caption, as the parser meets it, and what is wrong with it."""

    def __init__(self, a):
        self.kind = a.get("class")
        self.bad = []
        self.depth = 0
        self.classes = []
        want = {"class"} if self.kind == BROWSER_FORMULA else {"class", "data-bp-math-rendered"}
        if set(a) != want:
            self.bad.append(f"a formula with the attributes {sorted(set(a) - want)}")

    @staticmethod
    def starts(tag, a):
        return tag == "span" and a.get("class") in FORMULA_PARTS

    def start(self, tag, a):
        parts = FORMULA_PARTS[self.kind]
        if tag not in parts:
            self.bad.append(f"a {tag} element in a formula")
        elif set(a) - parts[tag]:
            self.bad.append(f"the attributes {sorted(set(a) - parts[tag])} on a {tag} of a formula")
        elif tag == "use" and not (a.get("xlink:href") or "").startswith("#"):
            self.bad.append("a formula that takes a drawing from elsewhere")
        elif tag == "svg" and self.depth == 0 and a.get("aria-hidden") != "true":
            self.bad.append("a drawing of a formula that is not hidden from assistive technology")
        elif "style" in a and not FORMULA_STYLE.match(a["style"]):
            self.bad.append(f"the style {a['style'][:60]!r} in a formula")
        if self.depth == 0:
            self.classes.append((tag, a.get("class")))
        if tag not in Figures.VOID:
            self.depth += 1

    def finish(self):
        if self.kind == BROWSER_FORMULA:
            if self.classes not in ([("code", c), ("span", "pilean-formula-text")]
                                    for c in ("math inline", "bp_math inline")):
                self.bad.append(f"a formula that is not its source and its words: {self.classes}")
        elif [c for c in self.classes if c[0] == "math"] != [("math", "bp_math_mathml")]:
            self.bad.append("a formula typeset when the site was built without its MathML")
        return self.bad


class Controls:
    """The controls of one motion, as the parser meets them, and what is wrong with them."""

    def __init__(self, attrs):
        self.bad = []
        self.actions, self.sliders, self.status, self.captions = [], 0, 0, 0
        self.inside = []
        self.formula = None  # the formula being read, and the number of open elements before it
        if "hidden" not in attrs or attrs.get("role") != "group" or not attrs.get("aria-label"):
            self.bad.append("the player's controls are not a hidden, named group")
        self.start("div", attrs, root=True)

    def start(self, tag, a, root=False):
        if self.formula is not None:
            self.formula[0].start(tag, a)
            if tag not in Figures.VOID:
                self.inside.append(tag)
            return
        if self.inside and self.inside[-1] == "p" and Formula.starts(tag, a):
            self.formula = (Formula(a), len(self.inside))
            self.inside.append("formula")
            return
        if tag not in PLAYER_PARTS:
            self.bad.append(f"a {tag} element in the player's controls")
            return
        extra = sorted(set(a) - PLAYER_PARTS[tag])
        if extra:
            self.bad.append(f"the attributes {extra} on a {tag} of the player's controls")
        if not root and "hidden" in a:
            self.bad.append("a hidden part of the player's controls")
        cls = (a.get("class") or "").split()
        if tag == "button":
            self.actions.append(a.get("data-action"))
            if a.get("type") != "button" or not a.get("aria-label"):
                self.bad.append("a button of the player that is not a named type=button")
        elif tag == "input":
            self.sliders += 1
            lo, hi = a.get("min") or "", a.get("max") or ""
            if a.get("type") != "range" or not a.get("aria-label") or not NUMBER.match(lo) or \
                    not NUMBER.match(hi) or float(lo) >= float(hi):
                self.bad.append("the player's slider is not a named range that is not empty")
            if a.get("autocomplete") != "off":
                self.bad.append("the player's slider may be given an old value by the browser")
        elif tag == "p":
            self.captions += 1
            if "pilean-player-caption" not in cls or \
                    not all(NUMBER.match(a.get(k) or "") for k in ("data-start", "data-time")):
                self.bad.append("a paragraph of the player that is not a caption with its times")
        elif tag == "span" and ("role" in a or "aria-live" in a):
            self.status += 1
            if a.get("role") != "status" or a.get("aria-live") != "polite":
                self.bad.append("a live region of the player that is not a polite status")
        elif tag == "svg" and a.get("aria-hidden") != "true":
            self.bad.append("a drawing of the player that is not hidden from assistive technology")
        if "p" in self.inside:
            self.bad.append(f"a {tag} element in a caption of the player")
        if "status" in self.inside:
            self.bad.append(f"a {tag} element in the player's status region")
        if tag not in Figures.VOID:
            self.inside.append("status" if tag == "span" and "role" in a else tag)

    def end(self):
        if self.inside:
            self.inside.pop()
        if self.formula is not None:
            if len(self.inside) <= self.formula[1]:
                self.bad += self.formula[0].finish()
                self.formula = None
            else:
                self.formula[0].depth -= 1

    def text(self, data):
        if data.strip() and self.inside and self.inside[-1] != "p" and self.formula is None:
            self.bad.append(f"text in the player's controls outside its captions: {data[:40]!r}")

    def finish(self):
        steps = sorted(a or "" for a in self.actions)
        if steps not in (["play", "replay"], ["next", "play", "prev", "replay"]):
            self.bad.append(f"the player's buttons are {steps}")
        if self.sliders != 1 or self.status != 1:
            self.bad.append(f"the player has {self.sliders} sliders and {self.status} status "
                            "regions, not one of each")
        if ("prev" in steps) != (self.captions > 0):
            self.bad.append(f"the player has {self.captions} captions with the buttons {steps}")
        return self.bad


def clock_problem(animations, once):
    """None if the animations of a motion, each by its attributes, are those of one film, played
    once when `once`; else why not."""
    if len({(a.get("begin"), a.get("dur")) for a in animations}) > 1:
        return "a motion whose animations have different clocks"
    want = ("1", "freeze") if once else ("indefinite", None)
    for a in animations:
        have = (a.get("repeatcount"), a.get("fill"))
        if have != want and not (not once and have[0] == "indefinite"):
            return f"an animation with repeatCount and fill {have} in a motion that is played " + \
                ("once" if once else "again and again")
    return None


class Figures(html.parser.HTMLParser):
    """Collects what is active in figures and counts the figures seen."""

    VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source",
            "track", "wbr"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack = []
        self.seen = 0
        self.bad = []
        self.motion = None
        self.motions = 0
        self.player = None  # the controls being read, and the depth of their element
        self.players = 0
        self.formula = None  # the formula under a still being read, and the depth of its element
        self.formulas = 0

    @staticmethod
    def starts_part(tag, attrs):
        cls = (dict(attrs).get("class") or "").split()
        return (tag == "figure" and "pilean-figure" in cls) or \
            (tag == "div" and ("pilean-figure-list" in cls or "pilean-figure-page" in cls))

    def handle_starttag(self, tag, attrs):
        if not self.stack:
            if self.starts_part(tag, attrs):
                self.seen += 1
                self.stack = [tag]
            return
        if tag == "script":
            self.bad.append("a script element")
        cls = (dict(attrs).get("class") or "").split()
        if self.motion is None and tag == "div" and "pilean-motion" in cls:
            self.motion = len(self.stack)
            self.motions += 1
            self.had_player = False
            self.once = False
            self.animations = []
            if "data-bp-motion" not in dict(attrs):
                self.bad.append("a motion without data-bp-motion")
        elif self.player is not None:
            self.player[0].start(tag, {k.lower(): v or "" for k, v in attrs})
        elif self.formula is not None:
            self.formula[0].start(tag, {k.lower(): v or "" for k, v in attrs})
        elif self.motion is not None and self.stack[-1] == "p" and \
                Formula.starts(tag, {k.lower(): v or "" for k, v in attrs}):
            self.formula = (Formula({k.lower(): v or "" for k, v in attrs}), len(self.stack))
            self.formulas += 1
        elif self.motion is not None and tag == "div" and "pilean-player" in cls:
            if self.had_player or len(self.stack) != self.motion + 1:
                self.bad.append("a second player in a motion, or one that is not its child")
            self.had_player = True
            self.players += 1
            self.once = "data-once" in dict(attrs)
            self.player = (Controls({k.lower(): v or "" for k, v in attrs}), len(self.stack))
        elif self.motion is not None:
            a = {k.lower(): v for k, v in attrs}
            if tag in INERT_IN_MOTION:
                self.bad.append(f"a {tag} element in a motion")
            if tag in ("animate", "animatetransform", "set", "animatemotion"):
                self.animations.append(a)
                for k in ("begin", "end"):
                    if k in a and not CLOCK.match(a[k] or ""):
                        self.bad.append(f"an animation in a motion whose {k} is {a[k]!r}")
                if "restart" in a:
                    self.bad.append("an animation in a motion with restart")
            if "tabindex" in a and not (tag == "div" and "pilean-motion-stage" in cls and
                                        a["tabindex"] == "0"):
                self.bad.append(f"a tab stop in a motion ({tag})")
        for k, v in attrs:
            if k.lower().startswith("on"):
                self.bad.append(f"the attribute {k}")
            if v and "".join(v.split()).lower().startswith("javascript:"):
                self.bad.append(f"a script address in {k}")
        if tag not in self.VOID:
            self.stack.append(tag)

    def handle_startendtag(self, tag, attrs):
        inside = bool(self.stack)
        self.handle_starttag(tag, attrs)
        if inside and tag not in self.VOID and self.stack and self.stack[-1] == tag:
            self.handle_endtag(tag)

    def handle_endtag(self, tag):
        if tag not in self.stack:
            return
        while self.stack:
            top = self.stack.pop()
            if self.player is not None:
                if len(self.stack) <= self.player[1]:
                    self.bad += self.player[0].finish()
                    self.player = None
                else:
                    self.player[0].end()
            if self.formula is not None:
                if len(self.stack) <= self.formula[1]:
                    self.bad += self.formula[0].finish()
                    self.formula = None
                else:
                    self.formula[0].depth -= 1
            if top == tag:
                break
        if self.motion is not None and len(self.stack) <= self.motion:
            self.motion = None
            why = clock_problem(self.animations, self.once)
            if why:
                self.bad.append(why)

    def handle_data(self, data):
        if self.player is not None:
            self.player[0].text(data)


def main(root: str, least: int = 1) -> int:
    seen, bad, motions, players, formulas = 0, [], 0, 0, 0
    for path in sorted(glob.glob(root + "/**/index.html", recursive=True)):
        with open(path, encoding="utf-8") as f:
            p = Figures()
            p.feed(f.read())
        seen += p.seen
        motions += p.motions
        players += p.players
        formulas += p.formulas
        bad += [f"{path}: {b}" for b in p.bad]
    for line in bad:
        print(f"active markup in a figure: {line}")
    if seen < least:
        print(f"expected at least {least} figures and lists, found {seen}")
        return 1
    print(f"markup: {seen} figures and lists, none active, {motions} motions with nothing "
          f"active but the controls of {players} players, {formulas} formulas under their stills")
    return 1 if bad else 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if len(args) not in (1, 3) or (len(args) == 3 and args[1] != "--min"):
        print("usage: markup_check.py SITE_DIR [--min N]")
        sys.exit(2)
    sys.exit(main(args[0], int(args[2]) if len(args) == 3 else 1))
