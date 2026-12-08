#!/bin/bash
# Pause a long heavy run between batches while the gate lock is held (lead, 2026-12-07).
#
#   scripts/heavy_pause.sh [--poll SECS] [--max-wait SECS]
#
# Call it before each new batch of a long heavy run (a corpus sweep, a batch of probes): a loop
# `for b in ...; do scripts/heavy_pause.sh || exit; run_batch "$b"; done`, or from Python
# `subprocess.run([".../scripts/heavy_pause.sh"], check=True)`. Start the run itself through
# scripts/heavy_run.sh, which checks the lock only at start; this script is the check between
# batches.
#
# If the gate lock ($HOME/scratch/ci-local/lock) is free, it returns 0 at once and prints nothing.
# If it is held (a gate, or a docs merge), it prints one line on stderr and tests the lock again
# every --poll seconds (default 30), returning 0 once it is free, with one line saying how long it
# paused. So no new batch starts while a gate holds the lock: the batch already running finishes,
# and the host becomes quiet, so the gate's quiet-host wait (gate_merge.sh 1c: GATE_QUIET_CORES over
# GATE_QUIET_WINDOW, giving up after GATE_QUIET_MAX_SECS, 3600 s) succeeds within one batch. Keep
# batches well under that: 30 minutes at most.
#
# The lock is only tested, with a shared lock (`flock -n -s LOCK true`; lead, 2026-12-07), never
# held between tests, so a waiting gate gets it at once; a gate holds it exclusively, so the test
# fails while one runs, but two pausers or heavy runs testing at once never block each other. After --max-wait seconds (default 0: no limit) of pausing it exits 75 without
# waiting further. Usage errors, a missing lock file and a lock that cannot be opened exit 2.
#
# Self-test: scripts/test_heavy_run.sh (its heavy_pause cases).
set -u
POLL=30 MAXWAIT=0
usage() { echo "usage: scripts/heavy_pause.sh [--poll SECS] [--max-wait SECS]" >&2; exit 2; }
isnum() { [[ "$1" =~ ^[0-9]+(\.[0-9]+)?$ ]]; }
while [ "$#" -gt 0 ]; do
  case "$1" in
    --poll) [ "$#" -ge 2 ] && isnum "$2" || usage; POLL=$2; shift 2 ;;
    --max-wait) [ "$#" -ge 2 ] && [[ "$2" =~ ^[0-9]+$ ]] || usage; MAXWAIT=$2; shift 2 ;;
    *) usage ;;
  esac
done
# a zero poll would spin on the lock
awk -v p="$POLL" 'BEGIN { exit !(p > 0) }' || usage
LOCK="$HOME/scratch/ci-local/lock"
if [ ! -e "$LOCK" ]; then
  # flock would create a missing lock file; a missing one means a wrong $HOME or machine.
  echo "heavy_pause: gate lock $LOCK does not exist" >&2
  exit 2
fi
# test: 0 free, 75 held, 2 cannot test (the message is printed here)
test_lock() {
  flock -n -s -E 75 "$LOCK" true
  local rc=$?
  if [ "$rc" -ne 0 ] && [ "$rc" -ne 75 ]; then
    echo "heavy_pause: cannot test the gate lock $LOCK (flock exit $rc)" >&2
    return 2
  fi
  return "$rc"
}
test_lock; rc=$?
[ "$rc" -eq 0 ] && exit 0
[ "$rc" -eq 2 ] && exit 2
start=$EPOCHREALTIME
elapsed() { awk -v s="$start" -v e="$EPOCHREALTIME" 'BEGIN { printf "%.3f", e - s }'; }
echo "heavy_pause: the gate lock $LOCK is held: pausing before the next batch (testing every ${POLL} s)" >&2
while :; do
  if [ "$MAXWAIT" -gt 0 ] && awk -v e="$(elapsed)" -v m="$MAXWAIT" 'BEGIN { exit !(e >= m) }'; then
    echo "heavy_pause: still held after ${MAXWAIT} s: giving up (exit 75)" >&2
    exit 75
  fi
  sleep "$POLL"
  test_lock; rc=$?
  [ "$rc" -eq 2 ] && exit 2
  if [ "$rc" -eq 0 ]; then
    echo "heavy_pause: the gate lock is free after $(elapsed) s: continuing" >&2
    exit 0
  fi
done
