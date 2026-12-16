# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
"""Check a PILean manual against the checkout and the fresh generator output before publication."""

import argparse
import hashlib
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import subprocess

REPO = "https://github.com/eric-vergo/PILean"
ROLE = "pilean-source-revision"
LABEL = "PILean source revision "
VOID = set("area base br col embed hr img input link meta param source track wbr".split())


def require(ok, reason):
    """Reject an unavailable or conflicting piece of publication evidence."""
    if not ok:
        raise ValueError(reason)


def checkout(root, revision):
    """Compare the supplied full revision to a fresh clean HEAD in this repository."""
    require(re.fullmatch("[0-9a-f]{40}", revision), "expected a full Git revision")
    require(not any(k in os.environ for k in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")),
            "ambiguous Git checkout")
    for args, expected in [(["rev-parse", "--show-prefix"], b"\n"),
                           (["status", "--porcelain=v1", "-uall", "--ignore-submodules=none"], b""),
                           (["rev-parse", "--verify", "HEAD^{commit}"], (revision+"\n").encode())]:
        out = subprocess.check_output(["git", *args], cwd=root)
        require(out == expected, "checkout is dirty or differs from the expected revision")
    # Read tracked bytes directly. Git status may omit a file marked assume-unchanged.
    tree = subprocess.check_output(["git", "--no-replace-objects", "ls-tree", "-rz", revision],
                                   cwd=root)
    for line in tree.split(b"\0")[:-1]:
        metadata, name = line.split(b"\t", 1)
        mode, kind, oid = metadata.split()
        path = root / os.fsdecode(name)
        require(mode in (b"100644", b"100755") and kind == b"blob" and path.is_file() and
                path.resolve() == path.absolute(), f"missing or linked source: {name!r}")
        data = path.read_bytes()
        digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        require(digest == oid.decode(), f"source differs from checkout: {name!r}")


class Identity(HTMLParser):
    """Read structural evidence, excluding comments, scripts and unrelated examples."""

    def __init__(self, revision):
        super().__init__()
        self.rev = revision
        self.stack = []
        self.events = []
        self.figure = False
        self.links = 0

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        cls = (values.get("class") or "").split()
        if tag == "meta" and (values.get("name") or "").lower() in {
                "revision", "source-revision", "commit", "pilean-revision"}:
            raise ValueError("unexpected revision metadata")
        if "data-pilean-page" in values:
            self.figure = True
        if any(v and ROLE in v.lower() for _, v in attrs):
            require(tag == "footer" and attrs == [("id", ROLE)], "invalid revision role")
            require(self.stack == [("html", []), ("body", []), ("div", [("class", "with-toc")]),
                                   ("main", []), ("div", [("class", "content-wrapper")])],
                    "misplaced or hidden revision")
            self.events.append("footer")
        if tag == "a":
            href = values.get("href") or ""
            if "pilean-repo-link" in cls or href.lower().startswith(REPO.lower()+"/blob/"):
                require(href.startswith(f"{REPO}/blob/{self.rev}/manual/"), "stale source link")
                self.links += 1
        if tag not in VOID:
            self.stack.append((tag, attrs))

    def handle_endtag(self, tag):
        for i in range(len(self.stack)-1, -1, -1):
            if self.stack[i][0] == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        path = [t for t, _ in self.stack]
        roles = [dict(a).get("class") for _, a in self.stack]
        if LABEL.strip() in data:
            require(data == LABEL and self.stack[-1:] == [("footer", [("id", ROLE)])],
                    "unexpected source revision label")
            self.events.append("label")
        if "pilean-page-provenance" in roles and data == "Commit":
            require(path[-2:] == ["dl", "dt"], "misplaced commit label")
            self.events.append("commit")
        if self.figure and "git checkout" in data:
            require("pilean-page-reproduce" in roles, "misplaced checkout command")
            require(path[-2:] == ["pre", "code"] and
                    data.splitlines()[0] == "git checkout " + self.rev and
                    data.count("git checkout") == 1, "incorrect checkout command")
            flags = f"--figure-repo {REPO} --figure-commit {self.rev} --figure-source-prefix manual/"
            require(data.count(flags) == data.count("--figure-commit") == 2,
                    "incorrect figure options")
            self.events.append("checkout")

    def verify(self, text):
        """The unique visible footer precedes Verso's closing navigation, on every page."""
        self.feed(text)
        self.close()
        footer = f'<footer id="{ROLE}">{LABEL}<code>{self.rev}</code></footer>'
        require(text.lower().count(ROLE) == 1 and text.count(LABEL) == 1 and
                "pilean-local-preview" not in text and
                text.count(footer+'<nav class="prev-next-buttons">') == 1,
                "missing, duplicate, stale or misplaced source revision")
        require(self.events == (["commit", "checkout"] if self.figure else []) + ["footer", "label"],
                "inconsistent revision evidence")
        if self.figure:
            row = f"<dt>Commit</dt><dd><code>{self.rev}</code></dd>"
            require(text.count("<dt>Commit</dt>") == text.count(row) == 1 and self.links,
                    "missing or stale figure provenance")


def inventory(root):
    """Reject links and special files before following any site path."""
    require(root.is_dir() and not root.is_symlink(), "expected a regular site directory")
    result = {}
    for path in root.rglob("*"):
        require(not path.is_symlink(), f"symbolic link: {path}")
        if path.is_dir():
            continue
        require(path.is_file(), f"not a regular file: {path}")
        name = path.relative_to(root).as_posix()
        if name not in (".git", ".nojekyll"):
            result[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return result


def unique_keys(pairs):
    """Refuse duplicate keys, including competing figure revisions."""
    require(len(dict(pairs)) == len(pairs), "duplicate manifest key")
    return dict(pairs)


def check(site, fresh, revision):
    """Require an exact copy of the fresh pages and assets and matching figure metadata."""
    files = inventory(site)
    require(files == inventory(fresh), "staged site differs from fresh generator output")
    for name in ["index.html", "find/index.html", "search/index.html", "API-Reference/index.html"]:
        require(name in files, f"missing {name}")
    for name in files:
        if name.lower().endswith((".html", ".htm")):
            try:
                Identity(revision).verify((site / name).read_text(encoding="utf-8"))
            except ValueError as error:
                raise ValueError(f"{name}: {error}") from error
    folder = "-verso-data/pilean-figures/"
    manifest = json.loads((site / folder / "manifest.json").read_bytes(), object_pairs_hook=unique_keys)
    require(manifest["files"], "empty figure manifest")
    for item in manifest["files"]:
        require(item.get("repo") == REPO and item.get("commit") == revision and
                files.get(folder + item["path"]) == item["sha256"],
                f"incorrect figure source or bytes: {item['path']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    parser.add_argument("fresh", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    try:
        checkout(Path.cwd(), args.revision)
        check(args.site, args.fresh, args.revision)
        checkout(Path.cwd(), args.revision)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
