#!/bin/bash
# Self-test of scripts/scratch_sweep.sh, with negative controls (CLAUDE.md rule 9). Works in its own temp
# root under ~/scratch (SCRATCH_DIR); touches nothing else. A fake "in use" process is `sleep` with its
# working directory in a test dir, killed by its PID.
set -u
here=$(cd "$(dirname "$0")/.." && pwd); S="$here/scripts/scratch_sweep.sh"
root=$(mktemp -d "$HOME/scratch/scratchsweep-selftest-XXXXXX"); pid=""
trap '[ -n "$pid" ] && kill "$pid" 2>/dev/null; rm -rf "$root"' EXIT
fails=0; ok() { echo "ok   $1"; }; bad() { echo "FAIL $1"; fails=$((fails + 1)); }
mk() { mkdir -p "$root/$1"; echo x >"$root/$1/f"; touch -d "$2" "$root/$1"; }
mk test_old.AAAAAA '5 days ago'; mk test-old2 '4 days ago'; mk test_new.BBBBBB '1 day ago'
mk keepme '10 days ago'; mk test_busy.CCCCCC '6 days ago'
( cd "$root/test_busy.CCCCCC" && exec sleep 60 ) & pid=$!; sleep 0.3
# dry run: nothing removed, the two old idle ones listed
out=$(SCRATCH_DIR=$root "$S" --dry-run); rc=$?
[ "$rc" -eq 0 ] && [ -d "$root/test_old.AAAAAA" ] && grep -q "would remove: $root/test_old.AAAAAA" <<<"$out" \
  && grep -q 'would remove 2, skipped 1' <<<"$out" && ok "dry run removes nothing, lists 2, skips the busy one" || bad "dry run: $out"
out=$(SCRATCH_DIR=$root "$S"); rc=$?
[ "$rc" -eq 0 ] && ok "sweep exits 0" || bad "sweep exit $rc: $out"
[ ! -e "$root/test_old.AAAAAA" ] && [ ! -e "$root/test-old2" ] && ok "old idle test dirs removed" || bad "old test dirs remain"
[ -d "$root/test_new.BBBBBB" ] && ok "a 1-day-old test dir kept" || bad "new test dir removed"
[ -d "$root/keepme" ] && ok "an old directory not named test_* kept" || bad "non-test dir removed"
[ -d "$root/test_busy.CCCCCC" ] && grep -q "skipped (in use): $root/test_busy.CCCCCC" <<<"$out" && ok "a test dir in use kept" || bad "busy dir: $out"
out=$(SCRATCH_DIR=$root SWEEP_DAYS=x "$S" 2>&1); [ $? -eq 2 ] && ok "bad SWEEP_DAYS refused (exit 2)" || bad "bad SWEEP_DAYS: $out"
out=$(SCRATCH_DIR=$root/nope "$S" 2>&1); [ $? -eq 2 ] && ok "missing root refused (exit 2)" || bad "missing root: $out"
[ "$fails" -eq 0 ] && echo "test_scratch_sweep: all cases ok" || { echo "test_scratch_sweep: $fails FAILED"; exit 1; }
