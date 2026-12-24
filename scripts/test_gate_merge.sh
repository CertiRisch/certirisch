#!/bin/bash
# Self-test of scripts/ci_local/gate_merge.sh (run: scripts/test_gate_merge.sh; no Lean; Podman, a
# few minutes). Proposal A's controls as scoped by the lead (2026-11-08: no documentation-only
# re-merge, so its positive control 7 is replaced by a negative one).
#
# Setup: a scratch bare repository is `origin` (its objects borrowed from this repository), with a
# `main` made from HEAD's tree plus the working tree's scripts/ (so uncommitted edits are tested),
# a stub ci.yml (ci.yml's real sorry/admit step, which pre-flight reads, then `sh ci-stub.sh`) and
# stubs scripts/run_tests.py, test_preflight.sh, test_docs_only.sh, ci_local/test_run_steps.py,
# ci_local/m3timeguard.sh and test_timing_run.sh, as in
# test_ci_local.sh. Each case's branch changes ci-stub.sh (how
# the gate behaves). The wrapper runs from a clone of origin, with a private CI_LOCAL_DIR. A
# "helper" moves origin's main during a gate without the lock (update-ref), as a merge made
# without the wrapper would.
#
#   1 (negative) a second gate_merge started while the first holds the lock prints "waiting" and
#     fetches only after the first has finished (timestamps);
#   2 (negative) main moves with code during the gate: no push, "main moved with code", exit 1,
#     lock released, record kept;
#   3 (negative) a move touching only notes/lemma-map.md (a file a check reads) counts as code;
#   3b (negative; replaces positive control 7) a documentation-only move: no push either;
#   4 (negative) a failing gate step: no push, the record (FAILED) kept, lock released;
#   5 (negative) SIGTERM during the gate: lock released (flock -n succeeds), nothing pushed, no
#     container left running;
#   6 (negative) a pre-flight failure (a sorry on the branch) stops it before the gate: no run
#     directory, so no container started;
#   6b (negative; lead, 2026-12-12) a stale user-level hook (the fake install differs from the
#     reference, as when main's hook changed and nobody refreshed): pre-flight fails with
#     "FAIL user-level hook", no run, no push, lock released. Every other case runs against a valid
#     fake install (RISCH_HOOK_HOME, RISCH_HOOK_REF, as test_preflight.sh), never the real
#     ~/.claude copy, so a branch that changes the hook can be tested before the refresh;
#   8 (positive) main does not move: the merge and its record reach origin in one push (origin's
#     reflog gains exactly one entry); the record commit adds only the record; T1: the merge's own
#     container build (a stub artifact) becomes the current seed, no pending seed left;
#   8b (positive) the gate runs without network (log and record say CI_LOCAL_NETWORK=none); 8c the
#     decision (gate_network.sh): a changed lake-manifest.json or fresh downloads give the network and the
#     reason, a caller's value is kept (lead, 2026-12-19);
#   8e (positive) the record's near-limit line is logged by gate_merge.sh twice (after the gate, at the end);
#   8d (positive) a record without the near-limit line: exit 0 and one push as before, no line logged; the
#     NEAR assignment survives set -e -o pipefail with the line absent (control: without `|| true` it exits)
#     (lead, 2026-12-21);
#   9 (positive) ci_local.sh under RISCH_GATE_LOCK_HELD does not wait for a held lock, while a
#     plain ci_local.sh still waits for it;
#   10 (close-on-exec) a long-lived process started by the gate (a podman shim leaves a detached
#     `sleep`, as conmon detaches) does not keep the lock after the wrapper exits.
#   11 (negative; memory wait, lead 2026-11-18) MemAvailable below the threshold until
#     RISCH_MEM_WAIT_MAX: exit 1, "memory wait gave up", nothing fetched, no gate run, no push,
#     lock released;
#   12 (positive) below, then freed during the wait: it waits, then gates and pushes;
#   13 ci_local.sh under RISCH_GATE_LOCK_HELD does not check memory (positive); a plain
#     ci_local.sh with memory short gives up (exit 2) before any run (negative).
#   14-17 (the CPU-load wait, lead 2026-11-26; a stub measurement, RISCH_LOAD_CMD): 14 (positive) a
#     quiet host: no wait, the record's "Load wait" line says 0 s; 15 busy, then quiet: it waits, the
#     record says how long; 16 busy past GATE_QUIET_MAX_SECS: it starts anyway, the record says
#     "timed out"; 17 (negative) a failing measurement: exit 2, nothing fetched, no gate run, no push.
#   14 also checks the record's "Lock wait" line says 0 s (the lock was free); 14b (positive; lead,
#     2026-12-20) another run holds the gate lock for about 5 s: the "Lock wait" line says it waited >= 4 s.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
REPO=$PWD
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_gate_merge.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
# the user-level hook check (pre-flight): a valid fake install under $T, never the real ~/.claude
# copy (lead, 2026-12-12); case 6b makes it stale
export RISCH_HOOK_HOME="$T/home" RISCH_HOOK_REF="$T/hook-ref.py"
cp scripts/hooks/no_pattern_kill.py "$RISCH_HOOK_REF"
python3 scripts/hooks/install_user_hook.py --home "$RISCH_HOOK_HOME" --ref-file "$RISCH_HOOK_REF" >/dev/null \
  || { echo "FAIL setup: fake user-level hook install"; exit 1; }
export CI_LOCAL_DIR="$T/ci" CI_LOCAL_CPUS=2
# the timing window (lead, 2026-12-17): runs here never freeze the real capped-build slice
export RISCH_BUILD_SLICE="rischbuildgmtest$$.slice" RISCH_TIMING_DIR="$T/timing.d"
unset RISCH_GATE_LOCK_HELD CI_LOCAL_RECORD_DIR RISCH_MEMINFO RISCH_MEM_WAIT_MAX RISCH_MEM_WAIT_POLL
# every case but 11-13 runs without the memory wait, so a busy machine cannot make it wait
export RISCH_MEM_WAIT_GB=0
# ... and without the CPU-load wait (cases 14-17 turn it on with a stub measurement)
export GATE_QUIET_CORES=0
unset RISCH_LOAD_CMD GATE_QUIET_WINDOW GATE_QUIET_MAX_SECS
mkdir -p "$CI_LOCAL_DIR"
fails=0
bad() { echo "FAIL $*"; fails=$((fails + 1)); }

GITC=(env GIT_AUTHOR_NAME=gate-merge-selftest GIT_AUTHOR_EMAIL=none GIT_AUTHOR_DATE='2026-01-01T00:00:00Z'
      GIT_COMMITTER_NAME=gate-merge-selftest GIT_COMMITTER_EMAIL=none GIT_COMMITTER_DATE='2026-01-01T00:00:00Z')
# commit PARENT MSG PATH=CONTENT...: PARENT's tree with files set (content "" with PATH=- deletes)
commit() {
  local parent=$1 msg=$2 idx="$T/index" e tree
  shift 2
  GIT_INDEX_FILE=$idx git read-tree "$parent"
  for e in "$@"; do
    GIT_INDEX_FILE=$idx git update-index --add --cacheinfo \
      "100644,$(printf '%s\n' "${e#*=}" | git hash-object -w --stdin),${e%%=*}"
  done
  tree=$(GIT_INDEX_FILE=$idx git write-tree); rm -f "$idx"
  "${GITC[@]}" git commit-tree "$tree" -p "$parent" -m "$msg"
}

# main: HEAD + working-tree scripts/ + stubs
idx="$T/index"
GIT_INDEX_FILE=$idx git read-tree HEAD
GIT_INDEX_FILE=$idx git add scripts
sorry_step=$(python3 -c "
import yaml; wf = yaml.safe_load(open('.github/workflows/ci.yml'))
s = [s for j in wf['jobs'].values() for s in j['steps'] if s.get('name') == 'Reject sorry and admit'][0]
print(s['run'])")
{
  printf 'name: CI\non: [workflow_dispatch]\njobs:\n  build:\n    runs-on: ubuntu-latest\n    steps:\n'
  printf '      - uses: actions/checkout@v4\n      - name: Reject sorry and admit\n        run: |\n'
  printf '%s\n' "$sorry_step" | sed 's/^/          /'
  # a build-stage step (its name puts it in S1): a branch's ci-build.sh, if any, makes build artifacts there
  # (T1: a seed keeps only the build stage's files)
  printf '      - name: Every Risch/*.lean imported from Risch.lean\n        run: if [ -f ci-build.sh ]; then sh ci-build.sh; fi\n'
  printf '      - name: stub\n        run: sh ci-stub.sh\n'
} >"$T/ci.yml"
printf '#!/usr/bin/env python3\nprint("run_tests stub")\n' >"$T/run_tests.py"
printf 'true\n' >"$T/ci-stub.sh"
# ci_local.sh's host self-tests (lead, 2026-11-11) run on main's own scripts; with this stub ci.yml
# the real ones would fail (test_docs_only.sh reads ci.yml; test_run_steps.py, host self-test H3
# since 2026-11-14, checks that every ci.yml step has a lane and that the real Test files and
# timing steps are planned, which a stub ci.yml cannot satisfy without running them), so they are
# stubs too, as in test_ci_local.sh. Their real behaviour is test_ci_local.sh's and the gate's
# concern (2026-11-15: the missing H3 stub failed 7 cases here).
printf 'echo test_preflight stub\n' >"$T/test_preflight.sh"
printf 'echo test_docs_only stub\n' >"$T/test_docs_only.sh"
printf 'print("test_run_steps stub")\n' >"$T/test_run_steps.py"
# ADR 0060's timing guard (2026-12-07) runs whenever the Lean lanes run, and the real one builds Lean: a stub,
# as in test_ci_local.sh. Its comment names the real script's command, because the real test_lean_caps.py (a
# host self-test here) requires each SHELL_EXEMPT script to still run lake. (The word comes from a variable so
# that this line is not itself read as an uncapped lake run.)
# scripts/test_timing_run.sh (a host self-test since 2026-12-23) is a stub too, as in test_ci_local.sh: the real
# one takes ~17 s per gate, and case 1 runs two gates one after the other under one 300 s limit (2026-12-23: with
# the real one the second gate ended at ~330 s and the case failed).
printf 'echo test_timing_run stub\n' >"$T/test_timing_run.sh"
tool=lake
printf '# stub of scripts/ci_local/m3timeguard.sh (the real one runs: %s build m3timeguard)\necho m3timeguard stub\n' \
  "$tool" >"$T/m3timeguard.sh"
for f in .github/workflows/ci.yml:ci.yml scripts/run_tests.py:run_tests.py ci-stub.sh:ci-stub.sh \
         scripts/test_preflight.sh:test_preflight.sh scripts/test_docs_only.sh:test_docs_only.sh \
         scripts/ci_local/test_run_steps.py:test_run_steps.py scripts/ci_local/m3timeguard.sh:m3timeguard.sh \
         scripts/test_timing_run.sh:test_timing_run.sh; do
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/${f#*:}"),${f%%:*}"
done
MAIN=$("${GITC[@]}" git commit-tree "$(GIT_INDEX_FILE=$idx git write-tree)" -p HEAD -m "gate_merge self-test main")
rm -f "$idx"

ORIGIN="$T/origin.git"
git init -q --bare "$ORIGIN"
echo "$(git rev-parse --path-format=absolute --git-common-dir)/objects" >"$ORIGIN/objects/info/alternates"
git -C "$ORIGIN" config core.logAllRefUpdates always
git -C "$ORIGIN" update-ref refs/heads/main "$MAIN"
git -C "$ORIGIN" symbolic-ref HEAD refs/heads/main
git clone -q --shared "$ORIGIN" "$T/work"
git -C "$T/work" config user.name gate-merge-selftest
git -C "$T/work" config user.email none
GM="$T/work/scripts/ci_local/gate_merge.sh"

reset_main() { git -C "$ORIGIN" update-ref refs/heads/main "$MAIN"; }
branch() {  # branch NAME STUB [PATH=CONTENT...]: origin/NAME := MAIN + ci-stub.sh := STUB (+ edits)
  local name=$1 stub=$2; shift 2
  git -C "$ORIGIN" update-ref "refs/heads/$name" "$(commit "$MAIN" "branch $name" "ci-stub.sh=$stub" "$@")"
}
origin_main() { git -C "$ORIGIN" rev-parse refs/heads/main; }
lock_free() { flock -n "$CI_LOCAL_DIR/lock" true; }
nruns() { ls "$CI_LOCAL_DIR/runs" 2>/dev/null | wc -l; }
# helper_move WHAT PATH=CONTENT: once a new gate run directory appears, move origin's main
helper_move() {
  local n0; n0=$(nruns)
  ( for _ in $(seq 120); do [ "$(nruns)" -gt "$n0" ] && break; sleep 0.5; done
    sleep 1
    git -C "$ORIGIN" update-ref refs/heads/main "$(commit "$MAIN" "moved without the lock: $1" "$2")" ) &
  HELPER=$!
}
gm() { timeout 300 "$GM" "$@" >"$T/$CASE.out" 2>&1; }  # 124: a deadlock
out_has() { grep -q -- "$1" "$T/$CASE.out"; }
ok() { echo "ok   $CASE"; }

# --- 8 (positive): no move: merge + record in one push
CASE=no-move; reset_main; branch b8 'true' "ci-build.sh=mkdir -p .lake/build/lib/lean && echo seed >.lake/build/lib/lean/SeedSelftest.olean"
n0=$(git -C "$ORIGIN" reflog show refs/heads/main | wc -l)
gm b8; rc=$?
top=$(origin_main)
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif [ "$(git -C "$ORIGIN" reflog show refs/heads/main | wc -l)" -ne $((n0 + 1)) ]; then bad "$CASE: not one push"
elif [ "$(git -C "$ORIGIN" rev-parse "$top^^1")" != "$MAIN" ] || [ "$(git -C "$ORIGIN" rev-parse "$top^^2")" != "$(git -C "$ORIGIN" rev-parse b8)" ]; then
  bad "$CASE: origin/main is not record-on-merge(main, b8)"
elif [ "$(git -C "$ORIGIN" diff --name-only "$top^" "$top")" != "notes/ci-runs/$(git -C "$ORIGIN" rev-parse "$top^").md" ]; then
  bad "$CASE: the record commit changes more than its record"
elif ! git -C "$ORIGIN" show "$top:notes/ci-runs/$(git -C "$ORIGIN" rev-parse "$top^").md" | grep -q '^## Run .*: passed$'; then
  bad "$CASE: the pushed record is not a passed run"
elif [ "$(readlink "$CI_LOCAL_DIR/seed/current")" != "$(git -C "$ORIGIN" rev-parse "$top^")" ] \
     || [ "$(cat "$CI_LOCAL_DIR/seed/current/build/lib/lean/SeedSelftest.olean" 2>/dev/null)" != seed ]; then
  bad "$CASE: T1: the pushed merge's build is not the current seed ($(ls -l "$CI_LOCAL_DIR/seed" 2>&1 | tr '\n' ' '))"
elif ls -d "$CI_LOCAL_DIR"/seed/pending-* >/dev/null 2>&1; then bad "$CASE: T1: a pending seed was left behind"
elif out_has "remove the merged branch's worktree now"; then bad "$CASE: a worktree named for removal, but b8 has none"
else ok; fi
lock_free || bad "$CASE: lock still held"

# --- 8b, 8c (the lead, 2026-12-19): gates run without network; a merge that changes lake-manifest.json
# gets the network and the reason on its record
rec_net() { git -C "$ORIGIN" show "$(origin_main):notes/ci-runs/$(git -C "$ORIGIN" rev-parse "$(origin_main)^").md" | grep -m1 '^- Container:'; }
CASE=net-none; reset_main; branch b8b 'true'
gm b8b; rc=$?
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has "gate network: CI_LOCAL_NETWORK=none"; then bad "$CASE: the log does not say CI_LOCAL_NETWORK=none"
elif ! rec_net | grep -q '; no network (CI_LOCAL_NETWORK=none); '; then bad "$CASE: record: $(rec_net)"
else ok; fi
# 8e (the lead, 2026-12-21): the near-limit line, written by ci_local.sh, is in the record and repeated by
# gate_merge.sh twice (after the gate, and as its last line)
if [ "$(grep -c '^gate_merge: \[[0-9.]*\] Near limit (>= 80% of its time limit): ' "$T/net-none.out")" -ne 2 ]; then
  bad "near-limit-logged: gate_merge did not log the near-limit line twice ($T/net-none.out)"
elif ! git -C "$ORIGIN" show "$(origin_main):notes/ci-runs/$(git -C "$ORIGIN" rev-parse "$(origin_main)^").md" \
       | grep -q '^- Near limit (>= 80% of its time limit): '; then
  bad "near-limit-logged: the record has no near-limit line"
else echo "ok   near-limit-logged"; fi
# 8d (the lead, 2026-12-21): a record without the near-limit line (the branch's ci_local.sh runs
# a near_limit.py that prints nothing): gate_merge continues as before, exit 0 and one push, and logs no
# near-limit line; its NEAR assignment also
# survives `set -e -o pipefail` with the line absent (control: the same assignment without `|| true` exits)
CASE=no-near-line; reset_main
branch b8d 'true' "scripts/ci_local/near_limit.py=import sys; sys.exit(0)  # prints no line (gate_merge self-test 8d)"
n0=$(git -C "$ORIGIN" reflog show refs/heads/main | wc -l)
gm b8d; rc=$?
top=$(origin_main)
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc, not 0 as with the line ($T/$CASE.out)"
elif [ "$(git -C "$ORIGIN" reflog show refs/heads/main | wc -l)" -ne $((n0 + 1)) ]; then bad "$CASE: not one push"
elif git -C "$ORIGIN" show "$top:notes/ci-runs/$(git -C "$ORIGIN" rev-parse "$top^").md" | grep -q '^- Near limit'; then
  bad "$CASE: the record has a near-limit line (the fixture did not remove it)"
elif ! git -C "$ORIGIN" show "$top:notes/ci-runs/$(git -C "$ORIGIN" rev-parse "$top^").md" | grep -q '^## Run .*: passed$'; then
  bad "$CASE: the pushed record is not a passed run"
elif out_has "Near limit"; then bad "$CASE: gate_merge logged a near-limit line the record does not have"
else ok; fi
lock_free || bad "$CASE: lock still held"
CASE=no-near-line-errexit
nearln=$(grep '^NEAR=' "$GM"); nearln=${nearln%%  #*}  # the assignment, without its trailing comment
printf '# a record without the line\n' >"$T/norec.md"
r_safe=$(REC="$T/norec.md" bash -e -o pipefail -c "$nearln"'; echo "continued:[$NEAR]"' 2>&1)
r_ctl=$(REC="$T/norec.md" bash -e -o pipefail -c "${nearln/ || true/}"'; echo "continued:[$NEAR]"' 2>&1)
if [ -z "$nearln" ] || [ "$nearln" = "${nearln/ || true/}" ]; then bad "$CASE: gate_merge.sh's NEAR line not found, or without '|| true'"
elif [ "$r_safe" != "continued:[]" ]; then bad "$CASE: under set -e -o pipefail the NEAR line did not continue: '$r_safe'"
elif [ -n "$r_ctl" ]; then bad "$CASE: control: without '|| true' the line continued ('$r_ctl'), so this case has no teeth"
else ok; fi
reset_main
# 8c: the decision itself (an end-to-end gate with a changed manifest would run the routed check on a cold
# build): unchanged manifest -> none; changed -> the network and the reason; fresh downloads -> the network;
# a caller's value -> as given
CASE=net-manifest
mc=$(commit "$MAIN" "manifest changed" "lake-manifest.json=$(git show "$MAIN:lake-manifest.json")
")
same=$(commit "$MAIN" "manifest unchanged" "ci-stub.sh=true")
gn() { ( unset CI_LOCAL_NETWORK CI_LOCAL_FRESH_DOWNLOADS; for e in "${@:3}"; do export "$e"; done
         . scripts/ci_local/gate_network.sh && gate_network "$1" "$2" && printf '%s|' "${GATE_NET[@]}" ); }
r1=$(gn "$MAIN" "$same"); r2=$(gn "$MAIN" "$mc"); r3=$(gn "$MAIN" "$same" CI_LOCAL_FRESH_DOWNLOADS=1)
r4=$(gn "$MAIN" "$mc" CI_LOCAL_NETWORK=none)
if [ "$r1" != "CI_LOCAL_NETWORK=none|" ]; then bad "$CASE: unchanged manifest gave '$r1'"
elif [ "$r2" != "CI_LOCAL_NETWORK=default|CI_LOCAL_NETWORK_REASON=lake-manifest.json changed: a new Mathlib cache may be needed|" ]; then
  bad "$CASE: changed manifest gave '$r2'"
elif [ "$r3" != "CI_LOCAL_NETWORK=default|CI_LOCAL_NETWORK_REASON=CI_LOCAL_FRESH_DOWNLOADS=1 needs it|" ]; then
  bad "$CASE: fresh downloads gave '$r3'"
elif [ "$r4" != "CI_LOCAL_NETWORK=none|" ]; then bad "$CASE: the caller's value was not kept: '$r4'"
else ok; fi
reset_main

# --- 1 (negative): a second run waits; fetches only after the first finished
CASE=waits; reset_main; branch b1a 'sleep 8'; branch b1b 'true'
timeout 300 "$GM" b1a >"$T/waits-1.out" 2>&1 &
p1=$!
for _ in $(seq 60); do grep -q 'holding' "$T/waits-1.out" && break; sleep 0.5; done
timeout 300 "$GM" b1b >"$T/waits-2.out" 2>&1; rc2=$?
wait "$p1"; rc1=$?
t1_end=$(sed -n 's/^gate_merge: \[\([0-9.]*\)\] pushed$/\1/p' "$T/waits-1.out")
t2_fetch=$(sed -n 's/^gate_merge: \[\([0-9.]*\)\] fetching origin$/\1/p' "$T/waits-2.out")
if [ "$rc1" -ne 0 ] || [ "$rc2" -ne 0 ]; then bad "$CASE: exits $rc1, $rc2 ($T/waits-*.out)"
elif ! grep -q 'waiting' "$T/waits-2.out"; then bad "$CASE: the second run did not print 'waiting'"
elif [ -z "$t1_end" ] || [ -z "$t2_fetch" ] || ! awk -v a="$t1_end" -v b="$t2_fetch" 'BEGIN { exit !(b >= a) }'; then
  bad "$CASE: the second run fetched at '$t2_fetch', before the first finished at '$t1_end'"
else ok; fi

# --- 2, 3, 3b (negative): main moves during the gate
move_case() {  # CASE WHAT PATH=CONTENT WANT-MESSAGE
  CASE=$1; reset_main; branch "b-$1" 'sleep 6'
  helper_move "$2" "$3"
  gm "b-$1"; local rc=$?
  wait "$HELPER"
  local moved; moved=$(git -C "$ORIGIN" rev-parse refs/heads/main)
  local gated; gated=$(sed -n 's/^gate_merge: \[[0-9.]*\] gate: scripts\/ci_local.sh \([0-9a-f]*\)$/\1/p' "$T/$CASE.out")
  if [ "$rc" -ne 1 ]; then bad "$CASE: exit $rc, wanted 1 ($T/$CASE.out)"
  elif ! out_has "$4"; then bad "$CASE: no '$4' ($T/$CASE.out)"
  elif [ "$(git -C "$ORIGIN" log -1 --format=%s "$moved")" != "moved without the lock: $2" ]; then
    bad "$CASE: origin/main was pushed over"
  elif ! lock_free; then bad "$CASE: lock still held"
  elif [ -z "$gated" ] || ! [ -f "$CI_LOCAL_DIR/records/$gated.md" ]; then bad "$CASE: record not kept"
  else ok; fi
}
move_case moved-code 'code' 'ci-other.txt=code' 'main moved with code during the gate'
move_case moved-lemma-map 'lemma map' 'notes/lemma-map.md=edited' 'main moved with code during the gate'
move_case moved-docs 'docs' 'notes/gate-merge-selftest.md=docs' 'main moved (documentation only) during the gate'

# --- 4 (negative): a failing gate step
CASE=gate-fails; reset_main; branch b4 'exit 1'
gm b4; rc=$?
gated=$(sed -n 's/^gate_merge: \[[0-9.]*\] gate: scripts\/ci_local.sh \([0-9a-f]*\)$/\1/p' "$T/$CASE.out")
if [ "$rc" -ne 1 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif [ "$(origin_main)" != "$MAIN" ]; then bad "$CASE: pushed"
elif ! grep -q '^## Run .*: FAILED$' "$CI_LOCAL_DIR/records/$gated.md" 2>/dev/null; then bad "$CASE: FAILED record not kept"
elif ! lock_free; then bad "$CASE: lock still held"
elif ls -d "$CI_LOCAL_DIR"/seed/pending-* >/dev/null 2>&1 || [ "$(readlink "$CI_LOCAL_DIR/seed/current" 2>/dev/null)" = "$gated" ]; then
  bad "$CASE: T1: a failed gate left a pending seed or became the seed"
else ok; fi

# --- 5 (negative): SIGTERM during the gate
CASE=sigterm; reset_main; branch b5 'sleep 60'
n0=$(nruns)
"$GM" b5 >"$T/$CASE.out" 2>&1 &
p=$!
for _ in $(seq 120); do [ "$(nruns)" -gt "$n0" ] && podman ps --format '{{.Names}}' | grep -q '^risch-ci-local-' && break; sleep 0.5; done
sleep 2
kill -TERM "$p"; wait "$p"; rc=$?
sleep 3
left=$(podman ps --format '{{.Names}}' | grep -c "^risch-ci-local-$(sed -n 's/^gate_merge: \[[0-9.]*\] gate: scripts\/ci_local.sh \([0-9a-f]\{12\}\).*/\1/p' "$T/$CASE.out")")
if [ "$rc" -eq 0 ]; then bad "$CASE: exit 0"
elif ! lock_free; then bad "$CASE: lock still held after SIGTERM"
elif [ "$(origin_main)" != "$MAIN" ]; then bad "$CASE: pushed"
elif [ "$left" -ne 0 ]; then bad "$CASE: a container is still running"
else ok; fi

# --- 6 (negative): pre-flight failure stops before the gate
CASE=preflight-fails; reset_main
branch b6 'true' "Risch/Examples/Positive.lean=$(git show HEAD:Risch/Examples/Positive.lean)
theorem gateMergeSelftest : (1 : Nat) = 2 := by sorry"
n0=$(nruns)
gm b6; rc=$?
if [ "$rc" -ne 1 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has 'pre-flight failed'; then bad "$CASE: no 'pre-flight failed'"
elif [ "$(nruns)" -ne "$n0" ]; then bad "$CASE: a gate run started"
elif [ "$(origin_main)" != "$MAIN" ]; then bad "$CASE: pushed"
elif ! lock_free; then bad "$CASE: lock still held"
else ok; fi

# --- 6b (negative): a stale user-level hook stops it at pre-flight
CASE=hook-stale; reset_main
branch b6b 'true'
printf '\n# main changed the hook; the installed copy was not refreshed\n' >>"$RISCH_HOOK_REF"
n0=$(nruns)
gm b6b; rc=$?
cp scripts/hooks/no_pattern_kill.py "$RISCH_HOOK_REF"  # valid again for the cases below
if [ "$rc" -ne 1 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has 'pre-flight failed'; then bad "$CASE: no 'pre-flight failed'"
elif ! out_has 'FAIL user-level hook'; then bad "$CASE: no 'FAIL user-level hook'"
elif [ "$(nruns)" -ne "$n0" ]; then bad "$CASE: a gate run started"
elif [ "$(origin_main)" != "$MAIN" ]; then bad "$CASE: pushed"
elif ! lock_free; then bad "$CASE: lock still held"
else ok; fi

# --- 9 (positive): ci_local.sh under RISCH_GATE_LOCK_HELD does not wait; plain ci_local.sh does
CASE=held-no-deadlock
# each run gets its own holder (ADR 0057 amendment D, 2026-11-24: the host phase now runs the real
# test_lean_caps.py, so the first run can outlast a single 10 s holder and the second would find the
# lock free). The holders exec sleep, so killing the PID releases the lock.
( exec 8>"$CI_LOCAL_DIR/lock"; flock 8; exec sleep 600 ) &
holder=$!
sleep 1
RISCH_GATE_LOCK_HELD=1 CI_LOCAL_RECORD_DIR="$T/rec9" timeout 300 "$T/work/scripts/ci_local.sh" "$MAIN" >"$T/held.out" 2>&1; rch=$?
kill "$holder" 2>/dev/null; wait "$holder" 2>/dev/null
( exec 8>"$CI_LOCAL_DIR/lock"; flock 8; exec sleep 10 ) &
holder=$!
sleep 1
s1=$(date +%s)
CI_LOCAL_RECORD_DIR="$T/rec9" "$T/work/scripts/ci_local.sh" "$MAIN" >"$T/plain.out" 2>&1; rcp=$?
s2=$(date +%s)
wait "$holder"
if [ "$rch" -ne 0 ] || [ "$rcp" -ne 0 ]; then bad "$CASE: exits $rch, $rcp ($T/held.out, $T/plain.out)"
elif grep -q 'waiting' "$T/held.out"; then bad "$CASE: ci_local.sh waited under RISCH_GATE_LOCK_HELD"
elif ! grep -q 'waiting' "$T/plain.out"; then bad "$CASE: plain ci_local.sh did not wait"
elif [ $((s2 - s1)) -lt 8 ]; then bad "$CASE: plain ci_local.sh did not wait for the holder ($((s2 - s1)) s)"
else ok; fi

# --- 10 (close-on-exec): a detached long-lived child of the gate does not keep the lock
CASE=close-on-exec; reset_main; branch b10 'true'
mkdir -p "$T/bin"
REAL_PODMAN=$(command -v podman)
printf '#!/bin/bash\nsetsid sleep 30 >/dev/null 2>&1 </dev/null &\necho $! >>"%s"\nexec %s "$@"\n' \
  "$T/shim.pids" "$REAL_PODMAN" >"$T/bin/podman"
chmod +x "$T/bin/podman"
PATH="$T/bin:$PATH" gm b10; rc=$?
holders=$(for p in $(cat "$T/shim.pids" 2>/dev/null); do ls -l "/proc/$p/fd" 2>/dev/null; done | grep -c "$CI_LOCAL_DIR/lock")
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! [ -s "$T/shim.pids" ]; then bad "$CASE: the podman shim never ran"
elif [ "$holders" -ne 0 ] || ! lock_free; then bad "$CASE: a detached child of the gate holds the lock"
else ok; fi
for p in $(cat "$T/shim.pids" 2>/dev/null); do kill "$p" 2>/dev/null; done   # by PID (CLAUDE.md rule 11)

# --- 11-13: the memory wait (lead, 2026-11-18), with a fake meminfo
MI="$T/meminfo"
meminfo() { printf 'MemTotal:       %d kB\nMemAvailable:   %d kB\n' $(($1 * 1048576)) $(($2 * 1048576)) >"$MI"; }
# 11 (negative): memory short until the maximum: exit 1, nothing fetched, no gate run, nothing pushed
CASE=mem-gives-up; reset_main; branch b11 'true'; meminfo 122 10
n0=$(nruns)
RISCH_MEM_WAIT_GB= RISCH_MEMINFO=$MI RISCH_MEM_WAIT_MAX=1 RISCH_MEM_WAIT_POLL=0.2 gm b11; rc=$?
if [ "$rc" -ne 1 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has 'waiting: MemAvailable 10.0 GB < 40.0 GB' || ! out_has 'memory wait gave up'; then bad "$CASE: no wait/give-up messages ($T/$CASE.out)"
elif out_has 'fetching origin'; then bad "$CASE: fetched after giving up"
elif [ "$(nruns)" -ne "$n0" ]; then bad "$CASE: a gate run started"
elif [ "$(origin_main)" != "$MAIN" ]; then bad "$CASE: pushed"
elif ! lock_free; then bad "$CASE: lock still held"
else ok; fi
# 12 (positive): memory short, then freed: it waits, then gates and pushes
CASE=mem-waits; reset_main; branch b12 'true'; meminfo 122 10
( sleep 3; meminfo 122 60 ) &
freer=$!
RISCH_MEM_WAIT_GB= RISCH_MEMINFO=$MI RISCH_MEM_WAIT_MAX=120 RISCH_MEM_WAIT_POLL=0.5 gm b12; rc=$?
wait "$freer"
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has 'waiting: MemAvailable' || ! out_has 'starting'; then bad "$CASE: did not wait ($T/$CASE.out)"
elif [ "$(git -C "$ORIGIN" rev-parse "$(origin_main)^^2")" != "$(git -C "$ORIGIN" rev-parse b12)" ]; then bad "$CASE: not pushed"
else ok; fi
# 13: ci_local.sh under RISCH_GATE_LOCK_HELD does not check memory (positive); a plain ci_local.sh
# gives up before any run (negative)
CASE=mem-ci-local; meminfo 122 10
n0=$(nruns)
RISCH_GATE_LOCK_HELD=1 RISCH_MEM_WAIT_GB= RISCH_MEMINFO=$MI RISCH_MEM_WAIT_MAX=1 CI_LOCAL_RECORD_DIR="$T/rec13" \
  timeout 300 "$T/work/scripts/ci_local.sh" "$MAIN" >"$T/mem-held.out" 2>&1; rch=$?
n1=$(nruns)
RISCH_MEM_WAIT_GB= RISCH_MEMINFO=$MI RISCH_MEM_WAIT_MAX=1 RISCH_MEM_WAIT_POLL=0.2 CI_LOCAL_RECORD_DIR="$T/rec13" \
  timeout 300 "$T/work/scripts/ci_local.sh" "$MAIN" >"$T/mem-plain.out" 2>&1; rcp=$?
if [ "$rch" -ne 0 ] || grep -q 'waiting:' "$T/mem-held.out"; then bad "$CASE: held: exit $rch or waited ($T/mem-held.out)"
elif [ "$rcp" -ne 2 ] || ! grep -q 'giving up, nothing started' "$T/mem-plain.out"; then bad "$CASE: plain: exit $rcp, wanted 2 with a give-up ($T/mem-plain.out)"
elif [ "$(nruns)" -ne "$n1" ] || [ "$n1" -ne $((n0 + 1)) ]; then bad "$CASE: runs $n0 -> $n1 -> $(nruns), wanted one (the held run)"
else ok; fi

# --- 14-17: the CPU-load wait (lead, 2026-11-26), with a stub measurement reading $LD
LD="$T/load"
printf '#!/bin/bash\nsleep 0.3\ncat "%s"\n' "$LD" >"$T/loadstub.sh"; chmod +x "$T/loadstub.sh"
printf '#!/bin/bash\necho "measurement broke" >&2; exit 1\n' >"$T/loadfail.sh"; chmod +x "$T/loadfail.sh"
rec_of() { local g; g=$(sed -n 's/^gate_merge: \[[0-9.]*\] gate: scripts\/ci_local.sh \([0-9a-f]*\)$/\1/p' "$T/$CASE.out")
  [ -n "$g" ] && cat "$CI_LOCAL_DIR/records/$g.md" 2>/dev/null; }
# 14 (positive): quiet: no wait
CASE=load-quiet; reset_main; branch b14 'true'; echo 1.0 >"$LD"
# standing cleanup rule 1 (lead, 2026-12-20): the branch has a worktree, which the passed push names for removal
git -C "$T/work" fetch -q origin b14 && git -C "$T/work" worktree add -q -b b14 "$T/wt-b14" FETCH_HEAD
GATE_QUIET_CORES=4 RISCH_LOAD_CMD="$T/loadstub.sh" gm b14; rc=$?
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has "remove the merged branch's worktree now (CLAUDE.md rule 23): git worktree remove $T/wt-b14"; then bad "$CASE: the branch's worktree was not named for removal"
elif out_has 'waiting:'; then bad "$CASE: waited on a quiet host"
elif ! rec_of | grep -q '^- Load wait (gate_merge.sh, before the gate): waited 0 s (busy cores at start 1.0'; then bad "$CASE: no 'waited 0 s' line in the record"
elif ! rec_of | grep -q '^- Lock wait (gate_merge.sh, the gate lock): waited 0 s (the lock was free)$'; then bad "$CASE: no lock-free 'Lock wait' line in the record"
else ok; fi
# 14b (positive; lead, 2026-12-20): another run holds the gate lock for 6 s: the record's "Lock wait" line says it waited
CASE=lock-waits; reset_main; branch b14b 'true'; echo 1.0 >"$LD"
( exec 8>"$CI_LOCAL_DIR/lock"; flock 8; exec sleep 6 ) & holder=$!
sleep 1
GATE_QUIET_CORES=4 RISCH_LOAD_CMD="$T/loadstub.sh" gm b14b; rc=$?
wait "$holder" 2>/dev/null
w=$(rec_of | sed -n 's/^- Lock wait (gate_merge.sh, the gate lock): waited \([0-9]*\) s (another run held the lock; waiting from .*, taken at .*)$/\1/p')
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif [ -z "$w" ]; then bad "$CASE: no 'Lock wait ... another run held the lock' line in the record"
elif [ "$w" -lt 4 ]; then bad "$CASE: the record says it waited $w s, the holder held the lock about 5 s"
else ok; fi
# 15 (positive): busy, then quiet: waits; the record says how long
CASE=load-waits; reset_main; branch b15 'true'; echo 9.0 >"$LD"
( sleep 3; echo 1.5 >"$LD" ) & quieter=$!
GATE_QUIET_CORES=4 RISCH_LOAD_CMD="$T/loadstub.sh" GATE_QUIET_MAX_SECS=120 gm b15; rc=$?
wait "$quieter"
w=$(rec_of | sed -n 's/^- Load wait (gate_merge.sh, before the gate): waited \([0-9]*\) s (busy cores at start 9.0, at the start of the gate 1.5;.*/\1/p')
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has 'waiting: 9.0 busy cores' || ! out_has 'starting$'; then bad "$CASE: no wait/start messages ($T/$CASE.out)"
elif [ -z "$w" ] || [ "$w" -lt 2 ]; then bad "$CASE: the record does not say it waited (got '$w')"
else ok; fi
# 16: busy past the maximum: starts anyway; the record says it timed out
CASE=load-timeout; reset_main; branch b16 'true'; echo 9.0 >"$LD"
GATE_QUIET_CORES=4 RISCH_LOAD_CMD="$T/loadstub.sh" GATE_QUIET_MAX_SECS=1 gm b16; rc=$?
if [ "$rc" -ne 0 ]; then bad "$CASE: exit $rc ($T/$CASE.out)"
elif ! out_has 'starting anyway'; then bad "$CASE: no 'starting anyway'"
elif ! rec_of | grep -q '^- Load wait (gate_merge.sh, before the gate): waited [0-9]* s, timed out (GATE_QUIET_MAX_SECS=1): started anyway'; then bad "$CASE: the record does not say it timed out"
else ok; fi
# 17 (negative): a failing measurement: exit 2, nothing started
CASE=load-measure-fails; reset_main; branch b17 'true'
n0=$(nruns)
GATE_QUIET_CORES=4 RISCH_LOAD_CMD="$T/loadfail.sh" gm b17; rc=$?
if [ "$rc" -ne 2 ]; then bad "$CASE: exit $rc, wanted 2 ($T/$CASE.out)"
elif ! out_has 'cannot measure'; then bad "$CASE: no 'cannot measure'"
elif out_has 'fetching origin'; then bad "$CASE: fetched after a failed measurement"
elif [ "$(nruns)" -ne "$n0" ]; then bad "$CASE: a gate run started"
elif [ "$(origin_main)" != "$MAIN" ]; then bad "$CASE: pushed"
elif ! lock_free; then bad "$CASE: lock still held"
else ok; fi

git worktree prune  # the wrapper's worktrees belong to $T/work, not to this repository
if [ "$fails" -eq 0 ]; then
  echo "test_gate_merge: all cases ok"
  chmod -R u+w "$T/ci/seed" 2>/dev/null  # T1 seeds are read-only by design
  rm -rf "$T"
else
  T_KEEP=1; echo "test_gate_merge: $fails case(s) failed; work files in $T"
  exit 1
fi
