#!/bin/bash
# The daily full run (lead, 2026-11-20): local CI on main's tip with every scope forced to always,
# its record kept like a gate's. The gates' path rules (routecheck, the mutation self-test's scope,
# the Lean lanes, the statement checks) skip what a merge does not touch; this run checks all of it
# once a day, so nothing a path rule skips goes unchecked for longer.
#
#   scripts/ci_local/daily_full.sh
#
# 1. Waits for a quiet machine before taking the lock (so a long wait never blocks a gate): the
#    5-minute load average (DAILY_LOADAVG, default /proc/loadavg) below DAILY_LOAD_MAX (default 4),
#    polled every DAILY_POLL s (default 120) for at most DAILY_WAIT_MAX s (default 21600, 6 h). If it
#    never gets quiet: exit 3, nothing run, nothing pushed (tomorrow's run tries again).
# 2. Takes $CI_LOCAL_DIR/lock (as scripts/ci_local/gate_merge.sh; waits for a running gate) and
#    exports RISCH_GATE_LOCK_HELD=1; then the memory wait (mem_wait.sh). Holds the lock to the end.
# 3. git fetch origin; a fresh detached worktree at origin/main ($CI_LOCAL_DIR/daily).
# 4. scripts/ci_local.sh on that commit with CI_LOCAL_ROUTECHECK, CI_LOCAL_MUTATE_SELFTEST,
#    CI_LOCAL_LEAN and CI_LOCAL_STATEMENTS all `always`; record in the worktree's notes/ci-runs/
#    (a copy in $CI_LOCAL_DIR/records/).
# 5. Commits the record whatever the result (a FAILED or ERROR record is the finding), checks that
#    the commit is documentation-only (scripts/ci_local/docs_only.sh), fetches, and pushes it to main
#    only if main has not moved; otherwise nothing is pushed and the record is kept.
# Writes one summary line to $CI_LOCAL_DIR/daily.last. Exits 0 when the run passed and its record
# was pushed; 1 when it did not pass (record pushed) or nothing was pushed; 2 on a usage or setup
# error; 3 when the machine never got quiet.
# DAILY_CI_LOCAL (default scripts/ci_local.sh, in the worktree) is for the self-test
# (scripts/ci_local/test_daily_full.sh), which also points CI_LOCAL_DIR and origin at scratch copies.
set -u
main() {
HERE="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
BASE=${CI_LOCAL_DIR:-$HOME/scratch/ci-local}
LOADAVG=${DAILY_LOADAVG:-/proc/loadavg}
LOAD_MAX=${DAILY_LOAD_MAX:-4}
POLL=${DAILY_POLL:-120}
WAIT_MAX=${DAILY_WAIT_MAX:-21600}
CI=${DAILY_CI_LOCAL:-scripts/ci_local.sh}

die() { echo "daily_full: $*" >&2; summary "FAIL error: $*"; exit 2; }
fail() { echo "daily_full: $*" >&2; summary "FAIL not pushed: $*"; exit 1; }
log() { echo "daily_full: [$(date -Is)] $*"; }
# one line: date, PASS / FAIL / NOT-RUN, the record path. $BASE/daily.last holds the latest (the main
# session reads it each morning and reports anything but PASS to the lead); $BASE/daily.history
# keeps every line
# 6. housekeeping (lead, 2026-12-20, standing cleanup rules 2 and 4), after the record is pushed; it never
# changes the result: the sweep of self-test dirs older than 3 days (scripts/scratch_sweep.sh; its output in
# $BASE/sweep.last), and once a week (no report in the last 6 days) the dry-run cleanup report
# (scripts/scratch_report.py) into $DAILY_REPORT_DIR (default ~/scratch/cleanup-logs)/report-<date>.txt, which
# the main session reads with daily.last and brings to the lead before anything is removed.
housekeeping() {
  if [ -f scripts/scratch_sweep.sh ]; then
    bash scripts/scratch_sweep.sh >"$BASE/sweep.last" 2>&1 9>&-
    log "scratch sweep: $(tail -n 1 "$BASE/sweep.last")"
  fi
  local rd=${DAILY_REPORT_DIR:-$HOME/scratch/cleanup-logs}
  if [ -f scripts/scratch_report.py ] && [ -z "$(find "$rd" -maxdepth 1 -name 'report-*.txt' -mtime -6 2>/dev/null)" ]; then
    mkdir -p "$rd" && python3 scripts/scratch_report.py --repo "$REPO" >"$rd/report-$(date +%F).txt" 2>&1 9>&-
    log "weekly scratch report: $rd/report-$(date +%F).txt"
  fi
  return 0
}
summary() {
  mkdir -p "$BASE" && echo "$(date -Is) $*" | tee -a "$BASE/daily.history" >"$BASE/daily.last"
}
[ $# -eq 0 ] || die "usage: scripts/ci_local/daily_full.sh (no arguments)"
case "$LOAD_MAX$POLL$WAIT_MAX" in *[!0-9.]*) die "bad DAILY_LOAD_MAX, DAILY_POLL or DAILY_WAIT_MAX" ;; esac

# 1. a quiet machine
t0=$(date +%s)
while :; do
  l=$(cut -d' ' -f2 "$LOADAVG" 2>/dev/null) || die "cannot read $LOADAVG"
  [ -n "$l" ] || die "cannot read the 5-minute load from $LOADAVG"
  if awk -v l="$l" -v m="$LOAD_MAX" 'BEGIN { exit !(l < m) }'; then log "quiet: 5-minute load $l"; break; fi
  if [ $(( $(date +%s) - t0 )) -ge "${WAIT_MAX%.*}" ]; then
    echo "daily_full: the 5-minute load stayed at or above $LOAD_MAX for ${WAIT_MAX} s (last $l): nothing run" >&2
    summary "NOT-RUN never quiet (5-minute load $l >= $LOAD_MAX for $WAIT_MAX s); no record"
    exit 3
  fi
  sleep "$POLL"
done

# 2. the lock, then memory
mkdir -p "$BASE" || die "cannot create $BASE"
exec 9>"$BASE/lock"
trap 'flock -u 9 2>/dev/null; exec 9>&-' EXIT
if ! flock -n 9; then
  echo "daily_full: another run holds $BASE/lock; waiting" >&2
  flock 9
fi
export RISCH_GATE_LOCK_HELD=1
log "holding $BASE/lock"
# shellcheck source=scripts/ci_local/mem_wait.sh
. "$HERE/mem_wait.sh" || die "cannot read $HERE/mem_wait.sh"
mem_wait daily_full
case $? in
  0) ;;
  1) fail "memory wait gave up: nothing run" ;;
  *) die "memory wait: bad settings" ;;
esac

# 3. a fresh worktree at origin/main
git -C "$REPO" fetch -q origin 9>&- || fail "git fetch origin failed"
OLD=$(git -C "$REPO" rev-parse origin/main) || die "no origin/main"
WT="$BASE/daily"
if [ -e "$WT" ]; then
  git -C "$REPO" worktree remove --force "$WT" 9>&- || die "cannot remove the previous $WT"
fi
git -C "$REPO" worktree prune
git -C "$REPO" worktree add -q --detach "$WT" "$OLD" 9>&- || die "cannot create the worktree $WT"
cd "$WT" || die "cannot enter $WT"

# 4. the full run
log "full run: $CI $OLD (every scope always)"
# CI_LOCAL_COLD=1 (T1, lead 2026-12-17): the daily run always builds from scratch, never from a seed,
# so a warm-build problem shows up here (the lead's safeguard: a daily failure where warm gates passed
# is reported, and warm builds stop until it is understood). No network in the container (the lead,
# 2026-12-19; a CI_LOCAL_NETWORK set by the caller is used as given)
env CI_LOCAL_RECORD_DIR="$WT/notes/ci-runs" CI_LOCAL_ROUTECHECK=always CI_LOCAL_MUTATE_SELFTEST=always \
  CI_LOCAL_LEAN=always CI_LOCAL_STATEMENTS=always CI_LOCAL_COLD=1 CI_LOCAL_NETWORK="${CI_LOCAL_NETWORK:-none}" \
  "$CI" "$OLD" 9>&-
grc=$?
REC="notes/ci-runs/$OLD.md"
[ -s "$REC" ] || fail "the run (exit $grc) wrote no record $REC; nothing pushed"
mkdir -p "$BASE/records" && cp "$REC" "$BASE/records/"
result=$(grep '^## Run ' "$REC" | tail -1 | sed 's/^## Run [^ ]*: //')  # "## Run <ISO time>: <result>"

# 5. commit the record (whatever the result), documentation only, push if main has not moved
git add -- "$REC" && git commit -q -m "CI record: daily full run on ${OLD:0:7}: $result (every scope always; scripts/ci_local/daily_full.sh)" -- "$REC" \
  || fail "cannot commit the record $REC; nothing pushed"
[ "$(scripts/ci_local/docs_only.sh "$OLD" HEAD 2>/dev/null)" = docs-only ] \
  || fail "the record commit is not documentation-only; nothing pushed; record kept: $WT/$REC"
git fetch -q origin 9>&- || fail "git fetch origin failed; nothing pushed; record kept: $WT/$REC"
NEW=$(git rev-parse origin/main)
[ "$NEW" = "$OLD" ] || fail "main moved during the run ($OLD -> $NEW); nothing pushed; record kept: $WT/$REC"
git push -q origin HEAD:main 9>&- || fail "git push rejected; nothing pushed; record kept: $WT/$REC"
log "pushed the record of ${OLD:0:7}: $result"
housekeeping
case "$result" in
  passed) summary "PASS ${OLD:0:12} record $REC (pushed; copy $BASE/records/$OLD.md)"; exit 0 ;;
  *) echo "daily_full: the full run on ${OLD:0:12} did not pass: $result (record pushed)" >&2
     summary "FAIL ${OLD:0:12} $result; record $REC (pushed; copy $BASE/records/$OLD.md)"; exit 1 ;;
esac
}
main "$@"; exit $?  # one line: bash parses it whole before running main
