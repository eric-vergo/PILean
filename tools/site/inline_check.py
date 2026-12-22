# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Checks that every inline picture of a built site is the body of a file the manifest lists.

    python3 -I tools/site/inline_check.py SITE_DIR [--figures DIR]

SITE_DIR is the generator's `html-multi` folder; the figures folder is
`SITE_DIR/-verso-data/pilean-figures` unless `--figures` names another, with its `manifest.json`.
It is one of PILean's site checks (`tools/site/`), which any site built with the Verso adapters
can run.

Each `svg.pilean-inline-svg` of a page must name its file of the figures folder
(`data-pilean-file`); the file must be listed in `manifest.json` with the SHA-256 of its bytes;
the page's theme `style` element must be, character for character, the rules the adapter derives
from the dark colours and tint opacities the manifest records for that file and from the
picture's id (none when the manifest records none); and the page's picture, once what the page
adds is taken away (that `style` element, the prefix of its ids, the links around elements that
name a declaration, the root's page attributes), must be the file's picture without its source
record (the `title`, `desc` and `metadata` the build puts first), element for element and
attribute for attribute. Other CSS of the page is not checked.

A motion's moving picture (the manifest's entry has `kind` `motion`) is checked against its
animated SVG file as `docs/TRUST.md` asks ("What a page that shows a motion must do"): the file's
own `title` and `desc` (when it has them) are skipped, then its source record; its `style` element
must be, character for character, the fixed reduced-motion rule (`Animation.reducedMotionStyle`);
its last element must be the poster group, which must be, element for element, the still of the
poster key the page names (`data-pilean-poster`, a key's index, which must be a key that is a still;
the file `-key-k.svg` beside the animated SVG, of the same rendition, listed in the manifest with
its SHA-256) with every id prefixed `poster-`
(after the background and the titles the file draws before its moving picture, which a picture of
panels does not repeat in it); and the page's picture must be the file's nodes between that
`style` element and the poster group, element for element, once what the page adds is taken away
(its prefix is also on every `data-pilean-actor`). The manifest must record the motion as checked
strictly: `checks` `fail` and `errorsLeft` 0. The pictures shown with a motion are its files'
too: the still over the moving picture (`span.pilean-motion-still`) is exactly the poster key's
still (`-key-k.svg` for the poster `k` the page names, with `-key-k-dark.svg` when the manifest
lists it, and the narrow rendition's `-narrow-key-k.svg` and its dark twin as the sources for
small screens when the motion has one), and the list of stills (`ol.pilean-motion-keys`, left out
only on the figure's page, `pilean-motion-bare`) has one item for each key that is a still (the
manifest's `stills`, every key when it lists none; still files exist for those keys only, named
by the key's index), in order: item `i`, of key `k`, shows exactly the files of key `k` likewise,
with its caption `Step i+1 of N: …`, `N` the number of stills.

The page player's controls (`div.pilean-player`, between the stage and the list) must be the
motion's (`player_problem`): the cycle is the manifest's; the scrub bar lies in it, with the bar's
ends the slider's; there is one caption for each still, `Step i+1 of N: …`, the same as those of
the stills the page lists next, in order, and holds no markup but its formulas, which it then has
as words too (`caption_problem`); each step begins at or before its moment, not
before the moment of the step before it, and all of them lie on the bar; the marks are where
the moments are; and the poster's moment is that of the poster key's step.

A scene's moving picture (the file `X-live.svg` beside `X.svg` and `X-poster.svg`) is compared with
its file like any other picture; its own `style` element, the first element after the record, is
part of what is compared, and may name nothing but its color classes. The pictures shown with it
are the scene's too (`scene_problem`): the still over it is the poster, the list has the still of
each pause point in order (the poster's when there is none), and the captions of the player's
controls are `Step i+1 of N: …`, the same as those of the stills, `N` the number of pause points
that have files.

Exit status 0 when every picture holds, 1 otherwise (each failure is printed).
"""

import glob
import hashlib
import html
import json
import os
import re
import sys
import xml.etree.ElementTree as ET
from fractions import Fraction

SVG_NS = "{http://www.w3.org/2000/svg}"
SOURCE_NS = "{https://github.com/eric-vergo/PILean/ns/source/1}"
ROOT_KEEP = ("width", "height", "viewBox")
# `Animation.reducedMotionStyle` (PILean/Anim/Animation.lean), the text of every motion file's
# `style` element.
REDUCED_MOTION = (".pilean-motion-poster{display:none}@media (prefers-reduced-motion: reduce)"
                  "{.pilean-motion-poster{display:inline}.pilean-motion-live"
                  "{visibility:hidden;opacity:0}}")
START = re.compile(r"<svg\b[^>]*\bclass=\"pilean-inline-svg[^\"]*\"[^>]*>")
TAG = re.compile(r"<(/?)svg\b[^>]*?(/?)>")


def inline_svgs(text):
    """The text of each inline picture of a page (nested `svg` elements counted), with the
    position where it ends."""
    out = []
    for m in START.finditer(text):
        depth, pos = 0, m.start()
        for t in TAG.finditer(text, m.start()):
            if t.group(1):
                depth -= 1
            elif not t.group(2):
                depth += 1
            if depth == 0:
                out.append((text[m.start():t.end()], t.end()))
                pos = t.end()
                break
        if pos == m.start():
            out.append((None, m.start()))
    return out


def unprefix(value, key, pfx):
    if key in ("id", "data-pilean-actor"):
        return value[len(pfx):] if value.startswith(pfx) else value
    if key == "href" or key.endswith("}href") or key.endswith(":href"):
        return "#" + value[len(pfx) + 1:] if value.startswith("#" + pfx) else value
    return value.replace("url(#" + pfx, "url(#")


def page_children(el, pfx):
    """The children of a page element as the file has them."""
    out = []
    for c in el:
        if c.tag == SVG_NS + "a" and "pilean-decl-link" in (c.get("class") or "").split():
            if len(c) != 1:
                raise ValueError("a declaration link that does not hold one element")
            inner = c[0]
            inner.tail = c.tail
            out.append(normal(inner, pfx))
        else:
            out.append(normal(c, pfx))
    return out


def normal(el, pfx):
    copy = ET.Element(el.tag, {k: unprefix(v, k, pfx) for k, v in el.attrib.items()})
    copy.text, copy.tail = el.text, el.tail
    copy.extend(page_children(el, pfx))
    return copy


def same(a, b, path="svg"):
    """None if the trees agree, else where they differ."""
    if a.tag != b.tag:
        return f"{path}: element {b.tag} in the file, {a.tag} in the page"
    if a.attrib != b.attrib:
        return f"{path}: attributes {b.attrib} in the file, {a.attrib} in the page"
    if (a.text or "").strip() != (b.text or "").strip():
        return f"{path}: text {b.text!r} in the file, {a.text!r} in the page"
    if len(a) != len(b):
        return f"{path}: {len(b)} children in the file, {len(a)} in the page"
    for i, (x, y) in enumerate(zip(a, b)):
        why = same(x, y, f"{path}/{y.tag.replace(SVG_NS, '')}[{i}]")
        if why:
            return why
    return None


def after_record(kids, own_head=False):
    """The children after the source record (`title`, `desc`, `metadata` with the record), which
    comes first, or, with `own_head`, after the file's own `title` and `desc` when it has them."""
    for start in ([0, 1, 2] if own_head else [0]):
        record = [k.tag for k in kids[start:start + 3]]
        own = [k.tag for k in kids[:start]]
        if own not in ([], [SVG_NS + "title"], [SVG_NS + "desc"],
                       [SVG_NS + "title", SVG_NS + "desc"]):
            continue
        if record == [SVG_NS + "title", SVG_NS + "desc", SVG_NS + "metadata"] and \
                kids[start + 2].find(SOURCE_NS + "source") is not None:
            return kids[start + 3:]
    raise ValueError("no source record at the start of the file")


def body_of(root, kids):
    body = ET.Element(root.tag, {k: v for k, v in root.attrib.items() if k in ROOT_KEEP})
    body.extend(kids)
    return body


def file_body(data):
    root = ET.fromstring(data)
    return body_of(root, after_record(list(root)))


def motion_parts(data):
    """The parts of a motion's animated SVG: the nodes the page shows (between the
    reduced-motion `style` element and the poster group), those of them before the moving
    picture's group, and the poster group; an error if the file is not made so."""
    root = ET.fromstring(data)
    kids = after_record(list(root), own_head=True)
    if not kids or kids[0].tag != SVG_NS + "style":
        raise ValueError("no reduced-motion style element after the source record")
    if (kids[0].text or "") != REDUCED_MOTION or len(kids[0]):
        raise ValueError("its style element is not the fixed reduced-motion rule")
    last = kids[-1]
    if last.tag != SVG_NS + "g" or last.get("class") != "pilean-motion-poster":
        raise ValueError("its last element is not the poster group")
    live = kids[1:-1]
    lead = []
    for k in live:
        if k.tag == SVG_NS + "g" and k.get("class") == "pilean-motion-live":
            break
        lead.append(k)
    else:
        raise ValueError("no moving picture (a group of class pilean-motion-live)")
    if sum(1 for _ in root.iter(SVG_NS + "style")) != 1:
        raise ValueError("a style element besides the reduced-motion rule")
    return body_of(root, live), lead, last


def poster_problem(poster, lead, still):
    """None if the poster group is the poster key's still with the prefix `poster-` on every id
    (after the nodes `lead` the file draws before its moving picture, when the still has them),
    else why not."""
    ids = [e.get("id") for e in poster.iter() if e.get("id") is not None]
    if any(not i.startswith("poster-") for i in ids):
        return "an id of the poster group lacks the prefix poster-"
    holder = ET.Element("x")
    holder.extend(normal(c, "poster-") for c in poster)
    shown = list(holder)
    kids = list(still)
    if len(kids) < len(shown):
        return f"the poster group has {len(shown)} elements, the still {len(kids)}"
    head, tail = kids[:len(kids) - len(shown)], kids[len(kids) - len(shown):]
    if head:
        why = same(body_of(still, lead), body_of(still, head), "still")
        if why:
            return f"the still does not start with what the file draws first: {why}"
    return same(body_of(still, shown), body_of(still, tail), "poster")


def dom_safe(s):
    """The id as the adapter writes it (`domSafe`): ASCII letters, digits, `-` and `_` kept."""
    return "".join(c if (c.isascii() and c.isalnum()) or c in "-_" else "_" for c in s)


def theme_css(pid, pairs, opacities):
    """The theme rules the adapter writes for a picture (`themeCss`), empty without any."""
    if not pairs and not opacities:
        return ""
    pid = dom_safe(pid)
    sel = f"#{pid}" if pid[:1].isalpha() else f'svg[id="{pid}"]'

    def rules(pre):
        out = "".join(f'{pre} {sel} [fill="{a}"]{{fill:{b}}}'
                      f'{pre} {sel} [stroke="{a}"]{{stroke:{b}}}' for a, b in pairs)
        return out + "".join(f'{pre} {sel} [fill-opacity="{a}"]{{fill-opacity:{b}}}'
                             for a, b in opacities)
    return (rules('html[data-theme="dark"]') + "@media (prefers-color-scheme: dark){" +
            rules('html:not([data-theme="light"])') + "}")


# What the style sheet of a scene's picture may have: rules for its color classes, in both themes.
SCENE_STYLE = re.compile(r"(?:(?::root(?::not\(\[data-theme=light\]\)|\[data-theme=dark\]) )?"
                         r"\.pilean-[a-z0-9-]+\{[a-z-]+:[#a-z0-9.]+\}|"
                         r"@media \(prefers-color-scheme:dark\)\{|\})*")


def page_theme(text, scene=False):
    """The text of the picture's theme `style` element, empty without one; an error if the
    picture has another `style` element. The picture of a scene (`scene`) has its own one."""
    root = ET.fromstring(text)
    styles = [k for k in root.iter(SVG_NS + "style")]
    kids = list(root)
    first = kids[0] if kids and kids[0].tag == SVG_NS + "style" and \
        kids[0].get("class") == "pilean-theme" else None
    if scene:
        if styles != kids[:1] or first is not None or styles[0].attrib or \
                not SCENE_STYLE.fullmatch(styles[0].text or ""):
            raise ValueError("a scene's style element other than one of color classes")
        return root.get("id") or "", ""
    if any(st is not first for st in styles):
        raise ValueError("a style element other than the theme's first one")
    return root.get("id") or "", (first.text or "") if first is not None else ""


def page_body(text):
    root = ET.fromstring(text)
    pfx = (root.get("id") or "") + "-"
    kids = list(root)
    if kids and kids[0].tag == SVG_NS + "style" and kids[0].get("class") == "pilean-theme":
        kids = kids[1:]
    body = ET.Element(root.tag, {k: v for k, v in root.attrib.items() if k in ROOT_KEEP})
    holder = ET.Element("x")
    holder.extend(kids)
    body.extend(page_children(holder, pfx))
    return body


def still_path(path, poster):
    """The file of key `poster`'s still beside the animated SVG `path` of a rendition."""
    return f"{path[:-len('.svg')]}-key-{poster}.svg"


def motion_problem(svg, data, figs, path, entry, manifest):
    """None if the page's moving picture `svg` is the motion file's, as the module says."""
    if entry.get("checks") != "fail" or entry.get("errorsLeft") != 0:
        return (f"the manifest records the motion at the check level {entry.get('checks')} "
                f"with {entry.get('errorsLeft')} errors left, not checked strictly")
    root = ET.fromstring(svg)
    poster = root.get("data-pilean-poster")
    if poster is None or not poster.isdigit():
        return "the page names no poster key (data-pilean-poster)"
    if int(poster) not in still_keys(entry):
        return f"the poster key {poster} is not one of the stills {still_keys(entry)}"
    live, lead, group = motion_parts(data)
    spath = still_path(path, poster)
    sentry = manifest.get(spath)
    if sentry is None:
        return f"the poster key's still {spath} is not in the manifest"
    with open(os.path.join(figs, spath), "rb") as f:
        sdata = f.read()
    if hashlib.sha256(sdata).hexdigest() != sentry["sha256"]:
        return f"{spath} does not have the manifest's SHA-256"
    why = poster_problem(group, lead, file_body(sdata))
    if why:
        return f"its poster group is not {spath}: {why}"
    return same(page_body(svg), live)


PLAYER = re.compile(r'</div>(<div class="pilean-player" [^>]*>.*?<span class="pilean-player-status"'
                    r'[^>]*></span></div>)', re.S)
CAPTION = re.compile(r'<p class="pilean-player-caption" data-start="([^"]*)" data-time="([^"]*)"'
                     r'(?: data-name="[^"]*")?(?: data-say="([^"]*)")?>(.*?)</p>', re.S)
LISTED = re.compile(r'<p class="pilean-motion-key-caption">(.*?)</p>', re.S)
# A formula of a caption: its source for the page's typesetter with the formula as words, or one
# typeset when the site was built.
FORMULA = re.compile(r'<span class="pilean-formula"><code class="(?:bp_)?math inline"[^>]*>[^<]*'
                     r'</code><span class="pilean-formula-text">([^<]*)</span></span>|'
                     r'<span class="bp_math inline bp_math_static"[^>]*>.*?'
                     r'<span class="bp_math_source" aria-hidden="true">[^<]*</span></span>', re.S)
KEYS = re.compile(r'<ol class="pilean-motion-keys(?: [^"]*)?"[^>]*>(.*?)</ol>', re.S)
WRAPPER = re.compile(r'<div class="(pilean-motion(?: [^"]*)?)"(?: data-pilean-scene)? '
                     r'data-bp-motion')


def refs(html, attr):
    """The paths below the figures folder that the attribute `attr` of the markup `html` names."""
    return sorted(re.findall(attr + r'="[^"]*?pilean-figures/([^"]+)"', html))


def key_files(stem, k, manifest, narrow):
    """The files a page shows for key `k` of the motion whose animated SVG is `stem.svg`: the
    `src`s (the light still and its dark twin, if listed) and the `srcset`s (the narrow
    rendition's, if it has one)."""
    def pair(s):
        return [p for p in (f"{s}-key-{k}.svg", f"{s}-key-{k}-dark.svg") if p in manifest]
    return sorted(pair(stem)), sorted(pair(stem + "-narrow") if narrow else [])


def caption_problem(caption, say):
    """None if the markup `caption` is text and formulas, and `say` (the attribute `data-say`, empty
    when there is none) the same as words exactly when there is a formula; else why not."""
    words, texts, last = [], [], 0
    for m in FORMULA.finditer(caption):
        texts.append(caption[last:m.start()])
        words.append(m.group(1))
        last = m.end()
    texts.append(caption[last:])
    if any("<" in t for t in texts):
        return f"the caption {caption[:120]!r} holds markup that is not a formula"
    if not words:
        return f"the caption {caption[:120]!r} has words of its own, but no formula" if say else None
    # a formula typeset when the site was built has its words only here
    plain = lambda t: re.escape(html.unescape(t))  # noqa: E731
    want = plain(texts[0]) + "".join(
        ("(?:.+?)" if w is None else plain(w)) + plain(t) for w, t in zip(words, texts[1:]))
    if not re.fullmatch(want, html.unescape(say), re.S):
        return f"the words {say!r} are not those of the caption {caption[:120]!r}"
    return None


def player_problem(player, entry, poster, listed):
    """None if the controls `player` (their markup) are the motion's, as the module docstring
    says, else why not. `listed` are the captions of the stills that follow in the page."""
    attrs = dict(re.findall(r'\b(data-[a-z]+)="([^"]*)"', player.split(">", 1)[0]))
    try:
        duration, first, last, at = (float(attrs["data-" + k])
                                     for k in ("duration", "first", "last", "poster"))
        found = CAPTION.findall(player)
        steps = [(float(a), float(t), html.unescape(c)) for a, t, _, c in found]
        slider = re.search(r'<input type="range" min="([^"]*)" max="([^"]*)"', player)
        ends = [float(x) for x in slider.groups()]
        marks = [float(x) for x in re.findall(
            r'<circle class="pilean-player-mark" cx="([^"]*)%"', player)]
    except (KeyError, ValueError, AttributeError) as e:
        return f"its times cannot be read ({e!r})"
    if abs(duration - float(Fraction(entry["cycle"]))) > 1e-4:
        return f"its cycle is {duration} s, the manifest's {entry['cycle']} s"
    if not 0 <= first < last <= duration or ends != [first, last]:
        return f"its bar covers {first} to {last} s (slider {ends}) of {duration} s"
    stills = still_keys(entry)
    n = len(stills)
    have = [c for _, _, c in steps]
    if len(have) != n or any(not c.startswith(f"Step {i + 1} of {n}: ")
                             for i, c in enumerate(have)):
        return f"its captions {have} are not the steps 1 to {n}"
    if have != listed[:n]:
        return f"its captions are {have}, those of the stills {listed[:n]}"
    for _, _, say, caption in found:
        why = caption_problem(caption, say)
        if why:
            return why
    if "data-once" in player.split(">", 1)[0]:
        return "it is played once, and a motion repeats"
    before = first
    for i, (start, time, _) in enumerate(steps):
        if not before <= start <= time <= last:
            return f"step {i + 1} (from {start} s, at {time} s) is out of order"
        before = time
    places = [(t - first) / (last - first) * 100 for _, t, _ in steps]
    if len(marks) != len(places) or any(abs(m - p) > 0.01 for m, p in zip(marks, places)):
        return f"its marks are at {marks} %, its steps at {places} %"
    if at != steps[stills.index(poster)][1]:
        return f"its poster is at {at} s, not at the moment of the step of key {poster}"
    return None


def stills_problem(text, end, path, manifest, entry, poster):
    """None if the pictures shown with the moving picture that ends at `end` are the motion's
    files, as the module docstring says, else why not."""
    stem = path[:-len(".svg")]
    narrow = f"{stem}-narrow.svg" in manifest
    m = re.compile(r'<span class="pilean-motion-still"[^>]*>(.*?)</span>', re.S).search(text, end)
    if m is None:
        return "no poster still over the moving picture"
    want = key_files(stem, poster, manifest, narrow)
    have = (refs(m.group(1), "src"), refs(m.group(1), "srcset"))
    if have != want:
        return f"the still over it shows {have}, not the poster key's files {want}"
    pm = PLAYER.match(text, m.end())
    if pm is None:
        return "no player's controls after the stage"
    listed = [html.unescape(c) for c in LISTED.findall(text, pm.end())]
    why = player_problem(pm.group(1), entry, poster, listed)
    if why:
        return f"the player's controls are not the motion's: {why}"
    if text.startswith('</div>', pm.end()):
        wrappers = list(WRAPPER.finditer(text, 0, end))
        bare = bool(wrappers) and "pilean-motion-bare" in wrappers[-1].group(1).split()
        return None if bare else "no list of stills, and not marked pilean-motion-bare"
    lm = KEYS.match(text, pm.end())
    if lm is None:
        return "no list of stills after the player's controls"
    items = re.findall(r'<li class="pilean-motion-key"[^>]*>(.*?)</li>', lm.group(1), re.S)
    stills = still_keys(entry)
    n = len(stills)
    if len(items) != n:
        return f"{len(items)} stills listed for the {n} keys that are stills {stills}"
    for i, (k, li) in enumerate(zip(stills, items)):
        want = key_files(stem, k, manifest, narrow)
        have = (refs(li, "src"), refs(li, "srcset"))
        if not want[0]:
            return f"key {k} is a still, but the manifest lists no file {stem}-key-{k}.svg"
        if have != want:
            return f"still {i + 1} (key {k}) shows {have}, not {want}"
        if f"Step {i + 1} of {n}: " not in li:
            return f"still {i + 1} (key {k}) has no caption Step {i + 1} of {n}"
    return None


def scene_stem(path, manifest):
    """The files' common name if `path` is the moving picture of a scene, else None."""
    stem = path[:-len("-live.svg")] if path.endswith("-live.svg") else None
    return stem if stem and f"{stem}.svg" in manifest and f"{stem}-poster.svg" in manifest else None


def scene_problem(text, end, stem, manifest):
    """None if what the page shows with the scene's moving picture that ends at `end` is the
    scene's, as the module docstring says, else why not."""
    def pair(name):
        return [p for p in (f"{stem}-{name}-dark.svg", f"{stem}-{name}.svg") if p in manifest]
    keys = []
    while f"{stem}-key-{len(keys)}.svg" in manifest:
        keys.append(f"key-{len(keys)}")
    n = len(keys)
    m = re.compile(r'<span class="pilean-motion-still"[^>]*>(.*?)</span></div>', re.S).match(
        text, end)
    if m is None or refs(m.group(1), "src") != pair("poster"):
        return "the still over it is not the poster"
    pm = PLAYER.match(text, m.end() - len("</div>"))
    after = pm.end() if pm else m.end()
    found = CAPTION.findall(pm.group(1)) if pm else []
    captions = [c for _, _, _, c in found]
    if pm and (len(captions) != n or any(not c.startswith(f"Step {i + 1} of {n}: ")
                                         for i, c in enumerate(captions))):
        return f"the player's {len(captions)} captions are not the steps 1 to {n}"
    for _, _, say, caption in found:
        why = caption_problem(caption, say)
        if why:
            return why
    lm = KEYS.match(text, after)
    if lm is None:
        wrappers = list(WRAPPER.finditer(text, 0, end))
        bare = bool(wrappers) and "pilean-motion-bare" in wrappers[-1].group(1).split()
        return None if bare else "no list of stills, and not marked pilean-motion-bare"
    items = re.findall(r'<li class="pilean-motion-key"[^>]*>(.*?)</li>', lm.group(1), re.S)
    if [refs(li, "src") for li in items] != [pair(k) for k in keys or ["poster"]]:
        return f"its list does not show the stills {keys or ['poster']} in order"
    listed = LISTED.findall(lm.group(1))
    if pm and listed != captions:
        return "the captions of its stills are not those of the player"
    return None


def still_keys(entry):
    """The keys of a motion that are stills, in order, from its manifest entry: its `stills`, or
    every key when it lists none."""
    return list(entry.get("stills") or range(entry.get("keys") or 0))


def main(site, figs=None):
    figs = figs or os.path.join(site, "-verso-data", "pilean-figures")
    with open(os.path.join(figs, "manifest.json"), encoding="utf-8") as f:
        manifest = {e["path"]: e for e in json.load(f)["files"]}
    checked, failures, motions, scenes = 0, [], 0, 0
    for page in sorted(glob.glob(os.path.join(site, "**", "index.html"), recursive=True)):
        with open(page, encoding="utf-8") as f:
            text = f.read()
        rel = os.path.relpath(page, site)
        for svg, end in inline_svgs(text):
            checked += 1
            if svg is None:
                failures.append(f"{rel}: an inline picture is not closed")
                continue
            m = re.search(r'data-pilean-file="([^"]*)"', svg.split(">", 1)[0])
            pid = re.search(r'\bid="([^"]*)"', svg.split(">", 1)[0])
            name = f"{rel} #{pid.group(1) if pid else '?'}"
            if not m:
                failures.append(f"{name}: names no file")
                continue
            path = m.group(1)
            entry = manifest.get(path)
            if entry is None or ".." in path.split("/"):
                failures.append(f"{name}: {path} is not in the manifest")
                continue
            with open(os.path.join(figs, path), "rb") as f:
                data = f.read()
            if hashlib.sha256(data).hexdigest() != entry["sha256"]:
                failures.append(f"{name}: {path} does not have the manifest's SHA-256")
                continue
            try:
                stem = scene_stem(path, manifest)
                pid_text, css = page_theme(svg, scene=stem is not None)
                want = theme_css(pid_text, entry.get("darkColours", []),
                                 entry.get("darkOpacities", []))
                if css != want:
                    why = "its theme rules are not those the manifest records"
                elif entry.get("kind") == "motion":
                    motions += 1
                    why = motion_problem(svg, data, figs, path, entry, manifest)
                    poster = ET.fromstring(svg).get("data-pilean-poster") or ""
                    if not why and "pilean-motion-wide" in (ET.fromstring(svg).get("class") or ""):
                        why = stills_problem(text, end, path, manifest, entry, int(poster))
                else:
                    why = same(page_body(svg), file_body(data))
                    if stem is not None:
                        scenes += 1
                        why = why or scene_problem(text, end, stem, manifest)
            except (ET.ParseError, ValueError) as e:
                why = f"cannot be read ({e})"
            if why:
                failures.append(f"{name}: differs from {path}: {why}")
    for line in failures:
        print(f"inline: {line}")
    print(f"inline: {checked - len(failures)} of {checked} inline pictures match their files "
          f"({motions} of them moving pictures of motions, {scenes} of scenes)")
    return 1 if failures or checked == 0 else 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if len(args) not in (1, 3) or (len(args) == 3 and args[1] != "--figures"):
        print("usage: inline_check.py SITE_DIR [--figures DIR]")
        sys.exit(2)
    sys.exit(main(args[0], args[2] if len(args) == 3 else None))
