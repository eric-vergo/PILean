# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
"""Mutation checks of the manual identity gate. Run with python3 -IB."""

import hashlib
import json
import os
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

gate = runpy.run_path(str(Path(__file__).with_name("manual_revision.py")))
REV = "a" * 40
OTHER = "b" * 40
REPO = gate["REPO"]
FOOT = f'<footer id="pilean-source-revision">PILean source revision <code>{REV}</code></footer>'
START = '<html><body><div class="with-toc"><main><div class="content-wrapper">'
END = '<nav class="prev-next-buttons"></nav></div></main></div></body></html>'
FLAGS = f"--figure-repo {REPO} --figure-commit {REV} --figure-source-prefix manual/"
DECLS = {"example": ("PILeanTest/X.lean", "PILeanTest/X.lean", 2, 4)}
LINK = (f'<a class="pilean-repo-link" href="{REPO}/blob/{REV}/PILeanTest/X.lean#L2-L4">'
        'PILeanTest/X.lean:2–4</a>')
FIGURE = (f'<div data-pilean-page="example"><section class="pilean-page-provenance">'
          f'<dl><dt>Commit</dt><dd><code>{REV}</code></dd></dl></section>'
          f'<h3><code class="pilean-decl">example</code> {LINK}</h3>'
          f'<section class="pilean-page-reproduce"><pre><code>git checkout {REV}\n'
          f'lake build pilean-manual\nlake exe pilean-manual --output _out {FLAGS}\n'
          f'lake exe pilean-manual --check-figures dir {FLAGS}</code></pre></section></div>')


class RevisionTest(unittest.TestCase):
    """Exercise the same parser and inventory comparison as publication."""

    def test_placement(self):
        """Text, hidden markup and misplaced elements cannot supply an identity."""
        verify = lambda text: gate["Identity"](REV, DECLS).verify(text)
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
        verify = lambda fig: gate["Identity"](REV, DECLS).verify(START + fig + FOOT + END)
        verify(FIGURE)
        for role in ["<code>", "/blob/", "git checkout ", "--figure-commit "]:
            with self.subTest(role=role), self.assertRaises(ValueError):
                verify(FIGURE.replace(role+REV, role+OTHER, 1))

        for link in ["", LINK * 2, LINK.replace("PILeanTest", "manual/PILeanTest"),
                     LINK.replace("#L2-L4", "#L1-L4"), LINK.replace(":2–4", ":2–5"),
                     LINK.replace("#L2-L4", "#L2-L4#L2-L4"), LINK.replace("#L2-L4", ""),
                     LINK.replace("X.lean", "Y.lean")]:
            with self.subTest(link=link), self.assertRaises(ValueError):
                verify(FIGURE.replace(LINK, link))

    def test_mathlib_file(self):
        """A link to a file of `with-mathlib/` names the revision and a tracked file."""
        verify = lambda link: gate["Identity"](
            REV, DECLS, {"with-mathlib/examples/x.svg", "README.md"}).verify(
                START + link + FOOT + END)
        link = (f'<a class="manual-mathlib-file" href="{REPO}/blob/{REV}/with-mathlib/examples/'
                'x.svg">x</a>')
        verify(link)
        for bad in [link.replace(REV, OTHER), link.replace(REV, "main"),
                    link.replace("x.svg", "y.svg"), link.replace("with-mathlib/examples/x.svg",
                    "README.md"), link.replace("x.svg", "../examples/x.svg"),
                    link.replace(' class="manual-mathlib-file"', ""),
                    link.replace("eric-vergo", "other"), link.replace("<a ", "<a hidden ")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify(bad)

    @patch("subprocess.check_output")
    def test_locations(self, query):
        """Match both source roots, exact Unicode ranges, tracked paths and compiled evidence."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            index = root / "locations.json"
            generator = root / "manual/.lake/build/bin/pilean-manual"
            generator.parent.mkdir(parents=True)
            generator.touch()

            def record(rows):
                """Simulate the generator output and the separate in-memory reference."""
                data = json.dumps(rows).encode()
                index.write_bytes(data)
                query.return_value = f"{REV} {hashlib.sha256(data).hexdigest()}\n".encode()

            for package, prefix in [("PILeanTest", ""), ("PILeanManual", "manual/")]:
                file = package + "/X.lean"
                target = prefix + file
                (root / target).parent.mkdir(parents=True)
                src = "def π :=\n  3"
                (root / target).write_text("-- test\n" + src + "\n")
                row = dict(name="example", file=file, line=2, column=0, endLine=3, endColumn=3,
                           sourceHash=hashlib.sha256(src.encode()).hexdigest())
                record([row])
                got = gate["locations"](index, root, {target}, REV)
                query.assert_called_with([str(generator), "--location-digest"], cwd=root / "manual",
                                     env=gate["git_environment"]())
                self.assertEqual(got["example"], (target, file, 2, 3))
                with self.assertRaises(ValueError):
                    gate["locations"](index, root, set(), REV)
                for bad in [[row, row], [dict(row, file="../X.lean")], [dict(row, line=1)],
                            [dict(row, endColumn=4)], [dict(row, sourceHash="stale")]]:
                    record(bad)
                    with self.assertRaises(ValueError):
                        gate["locations"](index, root, {target}, REV)

            record([row])
            for reply in [b"", query.return_value * 2, query.return_value.strip(),
                          query.return_value.replace(REV.encode(), OTHER.encode())]:
                with self.subTest(reply=reply), self.assertRaises(ValueError):
                    query.return_value = reply
                    gate["locations"](index, root, {target}, REV)
            record([row])
            generator.unlink()
            generator.symlink_to(index)
            with self.assertRaises(ValueError):
                gate["locations"](index, root, {target}, REV)

    @patch("subprocess.check_output")
    def test_coordinated_substitution(self, query):
        """A real neighboring definition cannot replace the named theorem in both index and HTML."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            generator = root / "manual/.lake/build/bin/pilean-manual"
            generator.parent.mkdir(parents=True)
            generator.touch()
            index = root / "locations.json"
            file = "PILeanTest/X.lean"
            (root / file).parent.mkdir()
            neighbor = "def square := 1"
            claim = "theorem example :\n    square = 1 :=\n  rfl"
            (root / file).write_text(neighbor + "\n" + claim + "\n")
            row = dict(name="example", file=file, line=2, column=0, endLine=4, endColumn=5,
                       sourceHash=hashlib.sha256(claim.encode()).hexdigest())
            index.write_text(json.dumps([row]))
            digest = hashlib.sha256(index.read_bytes()).hexdigest()
            query.return_value = f"{REV} {digest}\n".encode()

            def verify(html):
                """Read the index as the publication check does for each invocation."""
                declarations = gate["locations"](index, root, {file}, REV)
                gate["Identity"](REV, declarations).verify(START + html + FOOT + END)

            verify(FIGURE)
            forged = dict(row, line=1, endLine=1, endColumn=len(neighbor),
                          sourceHash=hashlib.sha256(neighbor.encode()).hexdigest())
            index.write_text(json.dumps([forged]))
            altered = FIGURE.replace("#L2-L4", "#L1").replace(":2–4", ":1")
            with self.assertRaisesRegex(ValueError, "compiled generator"):
                verify(altered)

    def test_redirected_checkout(self):
        """No initial Git command can write outside the private fixture repository."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            outside = root / "other"
            fixture = root / "fixture"
            fixture.mkdir()
            gate["git"](root, "init", "--template=", "-q", str(outside))

            def snapshot():
                """Include the dummy repository index, refs and objects in the comparison."""
                return {p: p.read_bytes() for p in outside.rglob("*") if p.is_file()}

            initial = snapshot()
            for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
                        "GIT_OBJECT_DIRECTORY", "GIT_NAMESPACE"]:
                with patch.dict(os.environ, {key: str(outside / ".git")}):
                    with self.assertRaisesRegex(ValueError, "ambiguous Git checkout"):
                        gate["git"](fixture, "init", "--template=", "-q", ".")
            with patch.dict(os.environ, {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.worktree",
                                         "GIT_CONFIG_VALUE_0": str(outside),
                                         "GIT_CONFIG_GLOBAL": str(outside / "config")}):
                child = gate["git_environment"]()
                self.assertNotIn(str(outside), str(child))
                self.assertEqual(child["GIT_ALLOW_PROTOCOL"], "")
                self.assertEqual(child["GIT_NO_LAZY_FETCH"], "1")
            self.assertEqual(initial, snapshot())
            self.assertFalse(any(fixture.iterdir()))

    def test_checkout(self):
        """The actual clean checkout must have the expected full revision and source bytes."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            def git(*args):
                """Use only this private repository, with no external hooks or signing."""
                return gate["git"](root, "-c", "user.name=Example",
                                   "-c", "user.email=test@example.org", *args)

            git("init", "--template=", "-q", ".")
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
            with patch.dict(os.environ, {"GIT_EXEC_PATH": "unused", "GIT_TEMPLATE_DIR": "unused",
                                         "GIT_CONFIG_PARAMETERS": "'color.ui=never'"}):
                gate["checkout"](root, rev)
            original = source.read_bytes()
            source.write_bytes(b"example : True := True.intro\n")
            git("add", "manual.lean")
            source.write_bytes(original)
            with self.assertRaises(ValueError):
                gate["checkout"](root, rev)
            git("add", "manual.lean")
            source.chmod(0o755)
            with self.assertRaises(ValueError):
                gate["checkout"](root, rev)
            source.chmod(0o644)
            attributes = root / ".git/info/attributes"
            attributes.parent.mkdir(exist_ok=True)
            attributes.write_text("manual.lean filter=fixture\n")
            git("config", "--local", "filter.fixture.clean", "echo ran >.git/called; sed s/dummy00/trivial/")
            source.write_bytes(original.replace(b"trivial", b"dummy00"))
            with self.assertRaises(ValueError):
                gate["checkout"](root, rev)
            self.assertFalse((root / ".git/called").exists())
            source.write_bytes(original)
            attributes.unlink()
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
            item = {"decl": "example", "file": "PILeanTest/X.lean", "line": 2,
                    "repo": REPO, "commit": REV, "path": "image",
                    "sha256": hashlib.sha256(b"image").hexdigest()}
            manifest = folder / "manifest.json"
            good = json.dumps({"files": [item]})
            manifest.write_text(good)
            check = lambda: gate["check"](root, root, REV, DECLS)
            check()
            manifest.write_text(good.replace(REV, OTHER))
            with self.assertRaises(ValueError):
                check()
            manifest.write_text(good)
            with tempfile.TemporaryDirectory() as other:
                with self.assertRaises(ValueError):
                    gate["check"](root, Path(other), REV, DECLS)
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
