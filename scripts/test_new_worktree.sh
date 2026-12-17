#!/bin/bash
# Self-test of scripts/new_worktree.sh, with negative controls (CLAUDE.md rule 9). Creates only detached
# worktrees under ~/scratch and removes them; creates no branch.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
nw="$here/scripts/new_worktree.sh"
shared=${RISCH_SHARED:-/home/claude/risch}
tmp=$HOME/scratch/test-new-worktree-$$
fail=0
ok() { echo "ok   $1"; }
bad() { echo "FAIL $1"; fail=1; }
cleanup() { git -C "$shared" worktree remove --force "$tmp/a" 2>/dev/null; rm -rf "$tmp"; git -C "$shared" worktree prune; }
trap cleanup EXIT
mkdir -p "$tmp"

# 1. positive: a detached worktree with the link
"$nw" "$tmp/a" --detach origin/main > /dev/null 2>&1; rc=$?
if [ $rc -eq 0 ] && [ -L "$tmp/a/.lake/packages" ] && \
   [ "$(readlink -f "$tmp/a/.lake/packages")" = "$(readlink -f "$shared/.lake/packages")" ]; then
  ok "detached worktree created with .lake/packages linked"
else bad "positive case (rc=$rc)"; fi

# 2. negative: the path exists
"$nw" "$tmp/a" --detach origin/main > /dev/null 2>&1; rc=$?
[ $rc -eq 2 ] && ok "refuses an existing path (exit 2)" || bad "existing path (rc=$rc)"

# 3. negative: a shared checkout without packages
mkdir -p "$tmp/fake"
RISCH_SHARED="$tmp/fake" "$nw" "$tmp/b" --detach origin/main > /dev/null 2>&1; rc=$?
[ $rc -eq 3 ] && [ ! -e "$tmp/b" ] && ok "refuses a shared checkout without packages (exit 3)" || bad "no packages (rc=$rc)"

# 4. negative: an unknown base
"$nw" "$tmp/c" --detach no-such-ref-$$ > /dev/null 2>&1; rc=$?
[ $rc -eq 4 ] && [ ! -e "$tmp/c" ] && ok "refuses an unknown base (exit 4)" || bad "unknown base (rc=$rc)"

# 5. negative: usage
"$nw" "$tmp/d" > /dev/null 2>&1; rc=$?
[ $rc -eq 2 ] && ok "refuses a missing argument (exit 2)" || bad "usage (rc=$rc)"

[ $fail -eq 0 ] && echo "new_worktree self-test passed (1 positive, 4 negative controls)" || echo "new_worktree self-test FAILED"
exit $fail
