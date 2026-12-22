# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
"""Planted defects of the pages with scenes, for `inline_check.py` and `markup_check.py`:

    python3 tools/site/scene_check_test.py SITE_DIR

SITE_DIR is the built example of `verso/manual` (its folder `html-multi`). Its page `Scenes` is
copied with the figures, both checks must pass on the copy, and for each planted change of the page
the check named must fail for the reason named. The site itself is not changed.
"""

import contextlib
import io
import os
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import inline_check  # noqa: E402
import markup_check  # noqa: E402

FILES = "ManualExample/Scenes/ManualExample.squareMoves"
# a name, the text of the page, what replaces its first place, the check, and words of its report
DEFECTS = [
    ("the picture is moved", 'transform="translate(640 360)"', 'transform="translate(0 0)"',
     inline_check, "attributes"),
    ("a style rule for the page", "<style>.pilean-fill", "<style>body{display:none}.pilean-fill",
     inline_check, "other than one of color classes"),
    ("the still over it is that of a pause point", f"{FILES}-poster.svg", f"{FILES}-key-0.svg",
     inline_check, "is not the poster"),
    ("a listed still is that of another pause point", f"{FILES}-key-1.svg", f"{FILES}-key-0.svg",
     inline_check, "does not show the stills"),
    ("a caption of the player is not that of the still", "Step 1 of 3: The square",
     "Step 1 of 3: A square", inline_check, "not those of the player"),
    ("a step is missing", "Step 1 of 3: ", "", inline_check, "are not the steps 1 to 3"),
    ("a link in a formula", '<code class="math inline">(-3, 0)</code>',
     '<code class="math inline">(-3, 0)</code><a href="https://example.org"></a>', markup_check,
     "a a element in a formula"),
    ("a formula without its words", '<span class="pilean-formula-text">2√2</span>', "",
     markup_check, "not its source and its words"),
    ("a caption is said with other words", 'data-say="Step 2 of 3: The center',
     'data-say="Step 2 of 3: The corner', inline_check, "are not those of the caption"),
    ("a scene without a loop is played again and again", ' data-once=""', "", markup_check,
     "again and again"),
    ("an element in a caption", "Step 1 of 3: ", "Step 1 of 3: <b>x</b>", markup_check,
     "a b element"),
]


def run(module, site):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = module.main(site)
    return code, out.getvalue()


def main(site):
    failed = 0

    def check(what, ok, detail=""):
        nonlocal failed
        failed += not ok
        print(f"{'ok' if ok else 'FAIL'}: {what}{'' if ok else ' ' + detail[:600]}")
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(os.path.join(site, "-verso-data"), os.path.join(tmp, "-verso-data"))
        os.makedirs(os.path.join(tmp, "Scenes"))
        with open(os.path.join(site, "Scenes", "index.html"), encoding="utf-8") as f:
            text = f.read()
        page = os.path.join(tmp, "Scenes", "index.html")

        def put(t):
            with open(page, "w", encoding="utf-8") as f:
                f.write(t)
        put(text)
        for module in (inline_check, markup_check):
            code, out = run(module, tmp)
            check(f"{module.__name__} passes on the page with scenes", code == 0, out)
        for what, old, new, module, words in DEFECTS:
            put(text.replace(old, new, 1))
            code, out = run(module, tmp)
            check(f"defect noticed: {what}", old in text and code != 0 and words in out, out)
    return 1 if failed else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: scene_check_test.py SITE_DIR")
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
