#!/bin/bash
# Create a task worktree with the shared Lean packages linked (lead, 2026-12-16; CLAUDE.md rule 13).
#
#   scripts/new_worktree.sh PATH BRANCH [BASE]     new branch BRANCH at BASE (default origin/main)
#   scripts/new_worktree.sh PATH --detach [BASE]   detached at BASE (reviews, merges)
#
# Always links PATH/.lake/packages to the shared checkout's packages, so no Lake command in the new
# worktree can start cloning the dependencies (2026-12-16: a worktree made without the link began a
# full Mathlib clone on its first `lake env lean`). Copy a build in afterwards if wanted
# (scripts/ci_local/sync_build.sh, or `cp -a` from a worktree at a nearby base).
#
# The shared checkout is $RISCH_SHARED (default /home/claude/risch). Refuses (creates nothing) when
#   - PATH already exists                                                       (exit 2)
#   - the shared checkout has no .lake/packages directory                       (exit 3)
#   - BASE does not resolve, or `git worktree add` fails                        (exit 4)
# and, after creating the worktree, fails loudly if the link or the pins do not check out (exit 5):
# lean-toolchain and lake-manifest.json must equal the shared checkout's, or the linked packages may
# be the wrong ones for the new branch. Self-test: scripts/test_new_worktree.sh.
set -u
shared=${RISCH_SHARED:-/home/claude/risch}
usage() { echo "usage: $0 PATH (BRANCH | --detach) [BASE]" >&2; exit 2; }
[ $# -ge 2 ] && [ $# -le 3 ] || usage
path=$1; branch=$2; base=${3:-origin/main}

[ ! -e "$path" ] || { echo "new_worktree: $path already exists" >&2; exit 2; }
[ -d "$shared/.lake/packages" ] && [ ! -L "$shared/.lake/packages" ] || {
  echo "new_worktree: no package directory at $shared/.lake/packages" >&2; exit 3; }

git -C "$shared" fetch -q origin 2>/dev/null || true
git -C "$shared" rev-parse --verify -q "$base^{commit}" > /dev/null || {
  echo "new_worktree: base $base does not resolve in $shared" >&2; exit 4; }
if [ "$branch" = "--detach" ]; then
  git -C "$shared" worktree add -q --detach "$path" "$base" || exit 4
else
  git -C "$shared" worktree add -q "$path" -b "$branch" "$base" || exit 4
fi

mkdir -p "$path/.lake" && ln -s "$shared/.lake/packages" "$path/.lake/packages" || {
  echo "new_worktree: could not link $path/.lake/packages" >&2; exit 5; }
[ "$(readlink -f "$path/.lake/packages")" = "$(readlink -f "$shared/.lake/packages")" ] || {
  echo "new_worktree: $path/.lake/packages does not point at the shared packages" >&2; exit 5; }
for f in lean-toolchain lake-manifest.json; do
  cmp -s "$path/$f" "$shared/$f" || {
    echo "new_worktree: $f differs from $shared's; the linked packages may not match this branch" >&2; exit 5; }
done
echo "new_worktree: $path ($( [ "$branch" = "--detach" ] && echo "detached" || echo "branch $branch") at $base); .lake/packages -> $shared/.lake/packages"
