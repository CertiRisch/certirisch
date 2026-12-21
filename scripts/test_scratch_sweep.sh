#!/bin/bash
# Self-test of scripts/scratch_sweep.sh, with negative controls (CLAUDE.md rule 9). Works in its own temp
# root under ~/scratch (SCRATCH_DIR), with its own repository (SWEEP_REPO) and log dir (SWEEP_LOG_DIR); touches
# nothing else. A fake "in use" process is `sleep` with its
# working directory in a test dir, killed by its PID.
set -u
here=$(cd "$(dirname "$0")/.." && pwd); S="$here/scripts/scratch_sweep.sh"
root=$(mktemp -d "$HOME/scratch/scratchsweep-selftest-XXXXXX"); pid=""
trap '[ -n "$pid" ] && kill "$pid" 2>/dev/null; rm -rf "$root"' EXIT
fails=0; ok() { echo "ok   $1"; }; bad() { echo "FAIL $1"; fails=$((fails + 1)); }
mk() { mkdir -p "$root/$1"; echo x >"$root/$1/f"; touch -d "$2" "$root/$1"; }
# Directory names carry a random suffix made here, so no tracked file (this test included) names them; the
# reference cases name them in a fake repository (SWEEP_REPO) and in a script under the scratch root.
u=$(mktemp -u XXXXXXXX)
OLD=test_old.$u; OLD2=test-old2$u; NEW=test_new.$u; BUSY=test_busy.$u; KEEP=keepme$u
REFG=test_refgit.$u; REFS=test-refscratch.$u; FAILD=test_failed.$u; SELF=test_selfref.$u
mk "$OLD" '5 days ago'; mk "$OLD2" '4 days ago'; mk "$NEW" '1 day ago'
mk "$KEEP" '10 days ago'; mk "$BUSY" '6 days ago'
mk "$REFG" '7 days ago'; mk "$REFS" '7 days ago'; mk "$SELF" '7 days ago'
mk "$FAILD" '8 days ago'; echo "test_x.sh failed" >"$root/$FAILD/.selftest-failed"; touch -d '8 days ago' "$root/$FAILD"
# a file inside a candidate that names the candidate itself is not a reference (the scratch search skips it)
echo "# $SELF" >"$root/$SELF/run.sh"; touch -d '7 days ago' "$root/$SELF"
repo="$root/repo"; mkdir "$repo" && git -C "$repo" init -q && printf 'see ~/scratch/%s\n' "$REFG" >"$repo/refs.txt" \
  && git -C "$repo" add refs.txt && git -C "$repo" -c user.name=t -c user.email=t@t commit -q -m t
printf 'cd ~/scratch/%s\n' "$REFS" >"$root/helper.sh"
export SWEEP_REPO=$repo SWEEP_LOG_DIR=$root/logs
( cd "$root/$BUSY" && exec sleep 60 ) & pid=$!; sleep 0.3
# dry run: nothing removed, the four old idle unreferenced ones listed
out=$(SCRATCH_DIR=$root "$S" --dry-run); rc=$?
[ "$rc" -eq 0 ] && [ -d "$root/$OLD" ] && grep -q "would remove: $root/$OLD$" <<<"$out" \
  && grep -q 'would remove 4, skipped 3' <<<"$out" && [ ! -e "$root/logs" ] \
  && ok "dry run removes and logs nothing, lists 4, skips 3" || bad "dry run: $out"
out=$(SCRATCH_DIR=$root "$S"); rc=$?
[ "$rc" -eq 0 ] && ok "sweep exits 0" || bad "sweep exit $rc: $out"
[ ! -e "$root/$OLD" ] && [ ! -e "$root/$OLD2" ] && ok "old idle test dirs removed" || bad "old test dirs remain"
[ ! -e "$root/$SELF" ] && ok "a dir naming only itself is removed" || bad "self-referencing dir kept: $out"
[ -d "$root/$NEW" ] && ok "a 1-day-old test dir kept" || bad "new test dir removed"
[ -d "$root/$KEEP" ] && ok "an old directory not named test_* kept" || bad "non-test dir removed"
[ -d "$root/$BUSY" ] && grep -q "skipped (in use): $root/$BUSY" <<<"$out" && ok "a test dir in use kept" || bad "busy dir: $out"
# negative controls for the reference check (lead, 2026-12-21): a referenced old directory survives
[ -d "$root/$REFG" ] && grep -q "skipped (referenced by $repo/refs.txt): $root/$REFG" <<<"$out" \
  && ok "an old dir named in the repository kept" || bad "repo-referenced dir: $out"
[ -d "$root/$REFS" ] && grep -q "skipped (referenced by $root/helper.sh): $root/$REFS" <<<"$out" \
  && ok "an old dir named in a scratch script kept" || bad "scratch-referenced dir: $out"
grep -q 'removed 4, skipped 3, failed 0' <<<"$out" && ok "summary: removed 4, skipped 3" || bad "summary: $out"
# the removal log: one line per removed dir, with its age and whether its run failed
L=$root/logs/sweep.log
[ "$(wc -l <"$L" 2>/dev/null)" = 4 ] && ok "sweep.log has 4 lines" || bad "sweep.log: $(cat "$L" 2>&1)"
grep -qP "\tremoved\t$root/$FAILD\tage 8d\tfailed run: yes$" "$L" && ok "log: the marked dir, age 8d, failed run: yes" || bad "log (failed): $(cat "$L")"
grep -qP "\tremoved\t$root/$OLD\tage 5d\tfailed run: unknown$" "$L" && ok "log: an unmarked dir, age 5d, failed run: unknown" || bad "log (old): $(cat "$L")"
! grep -q -e "$REFG" -e "$REFS" -e "$NEW" -e "$BUSY" "$L" && ok "log names no kept dir" || bad "log names a kept dir"
out=$(SCRATCH_DIR=$root SWEEP_REPO=$root/nope "$S" 2>&1); [ $? -eq 2 ] && [ -d "$root/$NEW" ] \
  && ok "an unusable SWEEP_REPO refused (exit 2)" || bad "bad SWEEP_REPO: $out"
out=$(SCRATCH_DIR=$root SWEEP_DAYS=x "$S" 2>&1); [ $? -eq 2 ] && ok "bad SWEEP_DAYS refused (exit 2)" || bad "bad SWEEP_DAYS: $out"
out=$(SCRATCH_DIR=$root/nope "$S" 2>&1); [ $? -eq 2 ] && ok "missing root refused (exit 2)" || bad "missing root: $out"
[ "$fails" -eq 0 ] && echo "test_scratch_sweep: all cases ok" || { echo "test_scratch_sweep: $fails FAILED"; exit 1; }
