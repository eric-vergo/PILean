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


def git_environment():
    """Reject redirected repositories before any command and isolate Git from user settings."""
    redirects = {"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
                 "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
                 "GIT_QUARANTINE_PATH", "GIT_SHALLOW_FILE"}
    if redirects.intersection(os.environ):
        raise ValueError("ambiguous Git checkout: remove Git redirections")
    return {"PATH": os.defpath, "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull, "GIT_ATTR_NOSYSTEM": "1",
            "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": "", "GIT_OPTIONAL_LOCKS": "0",
            "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_COUNT": "3",
            "GIT_CONFIG_KEY_0": "core.hooksPath", "GIT_CONFIG_VALUE_0": os.devnull,
            "GIT_CONFIG_KEY_1": "core.fsmonitor", "GIT_CONFIG_VALUE_1": "false",
            "GIT_CONFIG_KEY_2": "commit.gpgSign", "GIT_CONFIG_VALUE_2": "false"}


def git(root, *args):
    """Inspect or prepare the requested repository with no inherited Git configuration."""
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=root,
                                   env=git_environment())


def checkout(root, revision):
    """Compare the supplied full revision to a fresh clean HEAD in this repository."""
    require(re.fullmatch("[0-9a-f]{40}", revision), "expected a full Git revision")
    for args, expected in [(["rev-parse", "--show-prefix"], b"\n"),
                           (["ls-files", "--others", "--exclude-standard", "-z"], b""),
                           (["rev-parse", "--verify", "HEAD^{commit}"], (revision+"\n").encode())]:
        out = git(root, *args)
        require(out == expected, "checkout is dirty or differs from the expected revision")
    # Compare raw bytes without running repository-defined clean filters.
    tree = git(root, "ls-tree", "-rz", revision)
    tracked = set()
    expected_index = []
    for line in tree.split(b"\0")[:-1]:
        metadata, name = line.split(b"\t", 1)
        mode, kind, oid = metadata.split()
        expected_index.append(b"H " + mode + b" " + oid + b" 0\t" + name + b"\0")
        tracked.add(os.fsdecode(name))
        path = root / os.fsdecode(name)
        require(mode in (b"100644", b"100755") and kind == b"blob" and path.is_file() and
                path.resolve() == path.absolute(), f"missing or linked source: {name!r}")
        data = path.read_bytes()
        digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        require(digest == oid.decode() and bool(path.stat().st_mode & 0o100) == (mode == b"100755"),
                f"source differs from checkout: {name!r}")
    require(git(root, "ls-files", "-svz") == b"".join(expected_index),
            "manual requires a clean checkout with a matching ordinary index")
    return tracked


def locations(index, root, tracked, revision):
    """Bind the exact index bytes to the compiled generator before using any of its paths."""
    require(index.is_file() and not index.is_symlink(), "missing or linked declaration index")
    data = index.read_bytes()
    manual = root / "manual"
    generator = manual / ".lake/build/bin/pilean-manual"
    require(generator.is_file() and generator.resolve() == generator.absolute(),
            "missing or linked manual generator")
    reference = subprocess.check_output([str(generator), "--location-digest"], cwd=manual,
                                        env=git_environment())
    require(reference == f"{revision} {hashlib.sha256(data).hexdigest()}\n".encode("ascii"),
            "locations do not match the compiled generator and revision")
    result = {}
    for row in json.loads(data, object_pairs_hook=unique_keys):
        name, file = row["name"], row["file"]
        first, last = row["line"], row["endLine"]
        col, end = row["column"], row["endColumn"]
        require(re.fullmatch(r"(PILeanTest|PILeanManual)(/[A-Za-z0-9_]+)+\.lean", file),
                f"unexpected module path for {name}")
        target = ("manual/" if file.startswith("PILeanManual/") else "") + file
        require(target in tracked, f"untracked target for {name}")
        lines = (root / target).read_text(encoding="utf-8").split("\n")
        require(all(type(x) is int for x in [first, last, col, end]) and
                1 <= first <= last <= len(lines) and 0 <= col < len(lines[first-1]) and
                0 <= end <= len(lines[last-1]), f"invalid source range for {name}")
        selected = lines[first-1:last]
        selected[-1] = selected[-1][:end]
        selected[0] = selected[0][col:]
        text = "\n".join(selected)
        require(text and hashlib.sha256(text.encode()).hexdigest() == row["sourceHash"],
                f"declaration differs from checkout: {name}")
        value = (target, file, first, last)
        require(name not in result, f"duplicate location for {name}")
        result[name] = value
    return result


class Identity(HTMLParser):
    """Read structural evidence, excluding comments, scripts and unrelated examples."""

    def __init__(self, revision, declarations, tracked=frozenset()):
        super().__init__()
        self.rev = revision
        self.declarations = declarations
        self.tracked = tracked
        self.pending = None
        self.expected_text = None
        self.reading_name = False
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
        require(not self.reading_name and self.expected_text is None, "nested source identity")
        if tag == "code" and "pilean-decl" in cls:
            parent = self.stack[-1][0]
            role = dict(self.stack[-1][1]).get("class")
            if parent in ("dd", "h3") or role in ("pilean-source-item", "pilean-standing-theorem"):
                self.reading_name = True
        href = values.get("href") or ""
        if self.pending:
            label, link = self.pending
            require(tag == "a" and attrs == [("class", "pilean-repo-link"), ("href", link)],
                    f"incorrect or missing source link for {label}")
            self.pending = None
            self.expected_text = label
            self.links += 1
        elif "manual-mathlib-file" in cls:
            base = f"{REPO}/blob/{self.rev}/"
            require(tag == "a" and attrs == [("class", "manual-mathlib-file"), ("href", href)] and
                    href.startswith(base + "with-mathlib/") and href[len(base):] in self.tracked,
                    f"incorrect link to a file of pilean-mathlib: {href}")
        elif ("pilean-repo-link" in cls or "pilean-place" in cls or
              href.lower().startswith(REPO.lower()+"/blob/")):
            raise ValueError("unexpected source link or location")
        if tag not in VOID:
            self.stack.append((tag, attrs))

    def handle_endtag(self, tag):
        require(not self.reading_name and self.expected_text is None, "empty source identity")
        require(not self.pending or tag == "code", "missing source link")
        for i in range(len(self.stack)-1, -1, -1):
            if self.stack[i][0] == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        path = [t for t, _ in self.stack]
        roles = [dict(a).get("class") for _, a in self.stack]
        if self.reading_name:
            require(data in self.declarations, f"unknown source declaration: {data}")
            target, file, first, last = self.declarations[data]
            span = (path[-2] == "h3" or "pilean-page-provenance" in roles) and last > first
            label = f"{file}:{first}" + (f"–{last}" if span else "")
            link = f"{REPO}/blob/{self.rev}/{target}#L{first}" + (f"-L{last}" if span else "")
            self.reading_name = False
            self.pending = (label, link)
        elif self.expected_text is not None:
            require(data == self.expected_text, "incorrect source label")
            self.expected_text = None
        elif self.pending:
            require(not data.strip(), "unexpected text before source link")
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


def check(site, fresh, revision, declarations, tracked=frozenset()):
    """Require an exact copy of the fresh pages and assets and matching figure metadata."""
    files = inventory(site)
    require(files == inventory(fresh), "staged site differs from fresh generator output")
    for name in ["index.html", "find/index.html", "search/index.html", "API-Reference/index.html"]:
        require(name in files, f"missing {name}")
    for name in files:
        if name.lower().endswith((".html", ".htm")):
            try:
                Identity(revision, declarations, tracked).verify(
                    (site / name).read_text(encoding="utf-8"))
            except ValueError as error:
                raise ValueError(f"{name}: {error}") from error
    folder = "-verso-data/pilean-figures/"
    manifest = json.loads((site / folder / "manifest.json").read_bytes(), object_pairs_hook=unique_keys)
    require(manifest["files"], "empty figure manifest")
    for item in manifest["files"]:
        location = declarations.get(item.get("decl"))
        require(location and (item["file"], item["line"]) == location[1:3],
                f"incorrect manifest location: {item['path']}")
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
        require(Path.cwd() == Path(__file__).resolve().parents[2],
                "run the manual check from its own source checkout")
        tracked = checkout(Path.cwd(), args.revision)
        declarations = locations(args.fresh.parent / "pilean-locations.json", Path.cwd(),
                                 tracked, args.revision)
        check(args.site, args.fresh, args.revision, declarations, tracked)
        checkout(Path.cwd(), args.revision)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
