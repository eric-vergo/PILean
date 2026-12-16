# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
"""Mutation checks of the manual identity gate. Run with python3 -IB."""

import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

gate = runpy.run_path(str(Path(__file__).with_name("manual_revision.py")))
REV = "a" * 40
OTHER = "b" * 40
REPO = gate["REPO"]
FOOT = f'<footer id="pilean-source-revision">PILean source revision <code>{REV}</code></footer>'
START = '<html><body><div class="with-toc"><main><div class="content-wrapper">'
END = '<nav class="prev-next-buttons"></nav></div></main></div></body></html>'
FLAGS = f"--figure-repo {REPO} --figure-commit {REV} --figure-source-prefix manual/"
FIGURE = (f'<div data-pilean-page="example"><section class="pilean-page-provenance">'
          f'<dl><dt>Commit</dt><dd><code>{REV}</code></dd></dl></section>'
          f'<a class="pilean-repo-link" href="{REPO}/blob/{REV}/manual/X.lean">X</a>'
          f'<section class="pilean-page-reproduce"><pre><code>git checkout {REV}\n'
          f'lake build pilean-manual\nlake exe pilean-manual --output _out {FLAGS}\n'
          f'lake exe pilean-manual --check-figures dir {FLAGS}</code></pre></section></div>')


class RevisionTest(unittest.TestCase):
    """Exercise the same parser and inventory comparison as publication."""

    def test_placement(self):
        """Text, hidden markup and misplaced elements cannot supply an identity."""
        verify = lambda text: gate["Identity"](REV).verify(text)
        verify(START + FOOT + END)
        for bad in ["", FOOT * 2, FOOT.replace(REV, OTHER), FOOT.replace(REV, REV[:8]),
                    FOOT.replace("<footer", "<footer hidden"), "<!--"+FOOT+"-->",
                    "<script>"+FOOT+"</script>", "<template>"+FOOT+"</template>",
                    FOOT.replace("footer", "div"), FOOT.replace("id=", 'id="x" id='),
                    '<meta name="revision" content="wrong">'+FOOT, REV]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify(START + bad + END)
        with self.assertRaises(ValueError):
            verify(START.replace("<main>", "<main hidden>") + FOOT + END)

    def test_figure(self):
        """A matching footer cannot excuse a stale figure record or reproduction command."""
        verify = lambda fig: gate["Identity"](REV).verify(START + fig + FOOT + END)
        verify(FIGURE)
        for role in ["<code>", "/blob/", "git checkout ", "--figure-commit "]:
            with self.subTest(role=role), self.assertRaises(ValueError):
                verify(FIGURE.replace(role+REV, role+OTHER, 1))

    def test_checkout(self):
        """The actual clean checkout must have the expected full revision and source bytes."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            def git(*args):
                """Use only this private repository, with no external hooks or signing."""
                return subprocess.check_output(["git", "-c", "core.hooksPath=/dev/null",
                                                "-c", "commit.gpgSign=false",
                                                "-c", "user.name=Example",
                                                "-c", "user.email=test@example.org", *args],
                                               cwd=root)
            git("init", "-q")
            source = root / "manual.lean"
            source.write_bytes(b"example : True := trivial\n")
            git("add", "manual.lean")
            git("commit", "-qm", "Manual")
            rev = git("rev-parse", "HEAD").decode().strip()
            gate["checkout"](root, rev)
            for wrong in [rev[:8], OTHER]:
                with self.assertRaises(ValueError):
                    gate["checkout"](root, wrong)
            git("commit", "-q", "--allow-empty", "-m", "New revision")
            with self.assertRaises(ValueError):
                gate["checkout"](root, rev)
            rev = git("rev-parse", "HEAD").decode().strip()
            gate["checkout"](root, rev)
            extra = root / "extra.lean"
            extra.touch()
            with self.assertRaises(ValueError):
                gate["checkout"](root, rev)
            extra.unlink()
            git("update-index", "--assume-unchanged", "manual.lean")
            source.write_bytes(b"example : False := by trivial\n")
            with self.assertRaises(ValueError):
                gate["checkout"](root, rev)

    def test_site(self):
        """Check nonfigure pages, manifest, staged files, symlinks and missing paths."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ["index.html", "search/index.html", "find/index.html",
                         "API-Reference/index.html", "Guide/page.html"]:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(START + FOOT + END)
            folder = root / "-verso-data/pilean-figures"
            folder.mkdir(parents=True)
            (folder / "image").write_bytes(b"image")
            item = {"repo": REPO, "commit": REV, "path": "image",
                    "sha256": hashlib.sha256(b"image").hexdigest()}
            manifest = folder / "manifest.json"
            good = json.dumps({"files": [item]})
            manifest.write_text(good)
            check = lambda: gate["check"](root, root, REV)
            check()
            manifest.write_text(good.replace(REV, OTHER))
            with self.assertRaises(ValueError):
                check()
            manifest.write_text(good)
            with tempfile.TemporaryDirectory() as other:
                with self.assertRaises(ValueError):
                    gate["check"](root, Path(other), REV)
            page = root / "Guide/page.html"
            page.write_text(START + END)
            with self.assertRaises(ValueError):
                check()
            page.unlink()
            page.symlink_to("../index.html")
            with self.assertRaises(ValueError):
                check()
            page.unlink()
            (root / "find/index.html").unlink()
            with self.assertRaises(ValueError):
                check()


if __name__ == "__main__":
    unittest.main()
