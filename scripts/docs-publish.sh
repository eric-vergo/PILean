#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
#
# Builds the manual on this machine and publishes it to the `gh-pages` branch, which GitHub
# Pages serves at https://eric-vergo.github.io/PILean/. There is no CI: this script is the only
# way the site is updated.
#
# Usage, from anywhere in the repository:
#
#   scripts/docs-publish.sh            # build, check, commit to gh-pages, push
#   scripts/docs-publish.sh --no-push  # build, check and commit in a temporary worktree, then stop
#                                      # (the worktree is kept and its path printed)
#
# Steps:
#   1. Refuses to run when tracked files have uncommitted changes, when there are untracked
#      files, or when HEAD is not origin/main (after a fetch). Thus the site matches a commit
#      that is on origin's main branch. The commit on gh-pages names that commit.
#   2. Rebuilds the generator with the current commit and a fresh output folder. Runs
#      `lake exe pilean-manual --output DIR` and `lake test` in manual/. The test checks API pages,
#      the figures against their manifest, and every link of a generated site, so a site is
#      published only from a build that passed.
#   3. Refuses a site with an address from the server's root: an attribute (`href`, `src`,
#      `srcset`, `poster`, `data`, `action`) or a CSS `url(…)` whose value starts with `/`. This
#      covers `/…` and `//host/…`, in double quotes, in single quotes or in none. GitHub Pages
#      serves the site below /PILean/, where such an address does not resolve.
#   4. Adds a temporary worktree of origin's gh-pages branch (or a new orphan branch if there is
#      none), replaces its files with the built site, adds `.nojekyll` (so that GitHub Pages
#      serves the folders whose names start with `-` or `_`), and commits.
#   5. Pushes that commit to origin's gh-pages as a fast-forward (never a force-push), then
#      removes the worktree and the temporary branch.

set -euo pipefail

push=1
case "${1:-}" in
  "") ;;
  --no-push) push=0 ;;
  *) echo "usage: scripts/docs-publish.sh [--no-push]" >&2; exit 2 ;;
esac

root=$(git rev-parse --show-toplevel)
cd "$root"

if ! git diff --quiet HEAD --; then
  echo "docs-publish: tracked files have uncommitted changes; commit them first" >&2
  exit 1
fi
if [ -n "$(git ls-files --others --exclude-standard)" ]; then
  echo "docs-publish: there are untracked files; commit, ignore or remove them first" >&2
  exit 1
fi
git fetch --quiet origin
if [ "$(git rev-parse HEAD)" != "$(git rev-parse refs/remotes/origin/main)" ]; then
  echo "docs-publish: HEAD is not origin/main; push or check out origin/main first" >&2
  exit 1
fi
rev=$(git rev-parse --verify HEAD^{commit})

# 2. Build and check the site from a clean output folder.
# The revision can change even if the Lean sources have identical bytes. Re-elaborate
# Main so its compiled revision and the initialized figure table belong to this checkout.
export LAKE_ARTIFACT_CACHE=false
for path in manual/.lake manual/.lake/build manual/.lake/build/lib manual/.lake/build/lib/lean; do
  if [ -L "$path" ]; then echo "docs-publish: linked build directory $path" >&2; exit 1; fi
done
mkdir -p manual/.lake
out=$(mktemp -d "$root/manual/.lake/publication.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
site="$out/html-multi"
sources="$out/pilean-sources.json"
words="$out/pilean-words.json"
rm -f manual/.lake/build/lib/lean/Main.trace manual/.lake/build/lib/lean/Main.olean
(cd manual && lake build pilean-manual && lake exe pilean-manual --output "$out" && lake test)
test -f "$site/index.html"
test -f "$sources" && test ! -L "$sources" || exit 1
python3 -IB tools/site/manual_revision_test.py
lake exe pilean-info --standing-words > "$words"

# 3. No address from the server's root.
q="[\"']?"
attr="(^|[[:space:]])(href|src|srcset|poster|data|action)=$q"
css="url\\([[:space:]]*$q"
bad="$( { grep -rIlE "${attr}/" --include='*.html' "$site"
  grep -rIlE "${css}/" --include='*.css' --include='*.html' "$site"; } | sort -u || true)"
if [ -n "$bad" ]; then
  echo "docs-publish: these files use an address from the server's root:" >&2
  echo "$bad" | head -20 >&2
  exit 1
fi

# 4. A temporary worktree of gh-pages.
branch="docs-publish-$$"
wt=$(mktemp -d "${TMPDIR:-/tmp}/pilean-gh-pages.XXXXXX")
cleanup() {
  git -C "$root" worktree remove --force "$wt" 2>/dev/null || rm -rf "$wt"
  git -C "$root" worktree prune
  git -C "$root" branch -D "$branch" >/dev/null 2>&1 || true
}
if [ "$push" = 1 ]; then trap 'cleanup; rm -rf "$out"' EXIT; fi

git fetch --quiet origin
if git rev-parse --verify --quiet refs/remotes/origin/gh-pages >/dev/null; then
  git worktree add --quiet -b "$branch" "$wt" origin/gh-pages
else
  git worktree add --quiet --orphan -b "$branch" "$wt"
fi

# Replace the worktree's files with the site (everything but .git).
find "$wt" -mindepth 1 -maxdepth 1 ! -name .git -exec rm -rf {} +
cp -R "$site"/. "$wt"/
touch "$wt/.nojekyll"
# Check the staged pages against the declaration ranges from this build.
python3 -IB tools/site/manual_revision.py "$wt" "$site" "$rev"
python3 -I tools/site/page_check.py "$wt" --words "$words" --sources "$sources"

git -C "$wt" add -A
if git -C "$wt" diff --cached --quiet; then
  echo "docs-publish: the site is unchanged; nothing to publish"
  exit 0
fi
git -C "$wt" commit --quiet -m "Manual built from $rev"

if [ "$push" = 0 ]; then
  echo "docs-publish: committed in $wt (branch $branch); not pushed"
  exit 0
fi

# 5. Fast-forward origin's gh-pages.
test "$(git rev-parse refs/remotes/origin/main)" = "$rev"
test -z "$(git -C "$wt" status --porcelain=v1 -uall)"
python3 -IB tools/site/manual_revision.py "$wt" "$site" "$rev"
git -C "$wt" push --quiet origin "HEAD:refs/heads/gh-pages"
echo "docs-publish: published the manual built from $rev"
