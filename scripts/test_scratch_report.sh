#!/bin/bash
# Self-test of scripts/scratch_report.py, with negative controls (CLAUDE.md rule 9). Builds a throwaway
# repository with an origin and worktrees in its own temp root under ~/scratch (removed on exit):
#   positive: a merged, clean, 2-day-old worktree is listed as stale; one also named in a script under the
#             root is marked "skip (referenced by ...)"; an old test_* dir is listed;
#   negative: a dirty, an unmerged, a fresh and a busy (a process's cwd inside) worktree are not listed;
#   --stale-only --warn-above: a WARNING above the threshold, none at or below it.
set -u
here=$(cd "$(dirname "$0")/.." && pwd); R="$here/scripts/scratch_report.py"
root=$(mktemp -d "$HOME/scratch/scratchreport-selftest-XXXXXX"); pid=""
trap '[ -n "$pid" ] && kill "$pid" 2>/dev/null; rm -rf "$root"' EXIT
fails=0; ok() { echo "ok   $1"; }; bad() { echo "FAIL $1"; fails=$((fails + 1)); }
g() { git -c user.name=t -c user.email=t@t "$@"; }
git init -q --bare "$root/origin.git"
g init -q "$root/repo"; cd "$root/repo" && echo a >a && g add a && g commit -q -m base && g branch -M main \
  && g remote add origin "$root/origin.git" && g push -q origin main && g fetch -q origin
for w in stale referenced dirty fresh busy; do g worktree add -q --detach "$root/wt-$w" main; done
g worktree add -q -b side "$root/wt-unmerged" main && (cd "$root/wt-unmerged" && echo b >b && g add b && g commit -q -m side)
echo dirty >"$root/wt-dirty/a"
for w in stale referenced dirty unmerged busy; do touch -d '2 days ago' "$root/wt-$w"; done
mkdir -p "$root/tools" && echo "cp -r ~/scratch/$(basename "$root")/wt-referenced/node_modules ." >"$root/tools/use.sh"
# the report searches for "scratch/<path relative to --scratch>": --scratch is $root's parent
( cd "$root/wt-busy" && exec sleep 60 ) & pid=$!; sleep 0.3
mkdir -p "$root/test_old.X" && touch -d '5 days ago' "$root/test_old.X"
out=$(python3 "$R" --repo "$root/repo" --scratch "$root"); rc=$?
[ "$rc" -eq 0 ] && ok "report exits 0" || bad "report exit $rc"
grep -q "^- $root/wt-stale \[detached\]$" <<<"$out" && ok "merged, clean, idle worktree listed" || bad "stale not listed: $out"
grep -q "^- $root/wt-referenced \[detached\]  skip (referenced by .*use.sh)" <<<"$out" && ok "referenced worktree marked skip" || bad "referenced: $out"
for w in dirty unmerged fresh busy; do grep -q "wt-$w" <<<"$out" && bad "$w worktree listed" || ok "$w worktree not listed"; done
grep -q "^- $root/test_old.X$" <<<"$out" && ok "old test dir listed" || bad "test dir: $out"
o2=$(python3 "$R" --repo "$root/repo" --scratch "$root" --stale-only --warn-above 1)
grep -q '^stale merged worktrees: 2$' <<<"$o2" && grep -q '^WARNING: 2 stale merged worktrees (more than 1)' <<<"$o2" \
  && ok "warning above the threshold" || bad "warn-above 1: $o2"
o3=$(python3 "$R" --repo "$root/repo" --scratch "$root" --stale-only --warn-above 2)
grep -q WARNING <<<"$o3" && bad "warning at the threshold: $o3" || ok "no warning at the threshold"
python3 "$R" --repo "$root/nope" --scratch "$root" >/dev/null 2>&1; [ $? -ne 0 ] && ok "not a repository refused" || bad "bad repo accepted"
[ "$fails" -eq 0 ] && echo "test_scratch_report: all cases ok" || { echo "test_scratch_report: $fails FAILED"; exit 1; }
