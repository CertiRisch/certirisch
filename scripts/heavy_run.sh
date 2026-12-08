#!/bin/bash
# Run a heavy job (corpus run, multi-file compile, long spike) only if the gate lock is free
# (CLAUDE.md rule 12, lead 2026-11-28).
#
#   scripts/heavy_run.sh COMMAND [ARG]...
#
# If the gate lock ($HOME/scratch/ci-local/lock) is not held exclusively (`flock -n -s LOCK true`
# succeeds), runs
# COMMAND with its arguments, unchanged, at `nice -n 19`, and exits with its status. The lock is
# only tested, never held: the job itself runs without it (heavy runs never take the gate lock).
# If the lock is held, prints a message on stderr and exits 75 without running anything. Usage
# errors, and a lock file that cannot be opened, exit 2 without running anything.
#
# The test takes a shared lock (lead, 2026-12-07): every holder that matters (gate_merge.sh,
# ci_local.sh, daily_full.sh, proclimit.gate_lock, docs merges) holds it exclusively, so it still
# refuses then, while two heavy runs checking at the same moment never refuse each other (with an
# exclusive test they did, exit 75).
#
# Not enforced here: the rule's limit of 8 concurrent jobs (set the job's own -j/--jobs), and a
# gate that takes the lock after the check (the check is at start only, as the rule says).
# Long runs check again between batches with scripts/heavy_pause.sh.
# Self-test: scripts/test_heavy_run.sh.
set -u
if [ "$#" -eq 0 ]; then
  echo "usage: scripts/heavy_run.sh COMMAND [ARG]..." >&2
  exit 2
fi
LOCK="$HOME/scratch/ci-local/lock"
if [ ! -e "$LOCK" ]; then
  # flock would create a missing lock file; a missing one means a wrong $HOME or machine.
  echo "heavy_run: gate lock $LOCK does not exist: not running" >&2
  exit 2
fi
flock -n -s -E 75 "$LOCK" true
rc=$?
if [ "$rc" -eq 75 ]; then
  echo "heavy_run: the gate lock $LOCK is held (a gate or a docs merge is running): not starting; retry when it is free" >&2
  exit 75
elif [ "$rc" -ne 0 ]; then
  echo "heavy_run: cannot test the gate lock $LOCK (flock exit $rc): not running" >&2
  exit 2
fi
# `--`: without it, `heavy_run.sh -n 0 CMD` would become `nice -n 19 -n 0 CMD`, which runs at 0.
exec nice -n 19 -- "$@"
