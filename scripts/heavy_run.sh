#!/bin/bash
# Run a heavy job (corpus run, multi-file compile, long spike) only if the gate lock is free
# (CLAUDE.md rule 12, lead 2026-11-28).
#
#   scripts/heavy_run.sh COMMAND [ARG]...
#   scripts/heavy_run.sh --light COMMAND [ARG]...
#
# If the gate lock ($HOME/scratch/ci-local/lock) is not held exclusively (`flock -n -s LOCK true`
# succeeds), runs
# COMMAND with its arguments, unchanged, at `nice -n 19` in a transient systemd scope in
# rischbg.slice (set to CPUWeight=idle first; exit 2 without running if that fails), and exits with
# its status. The lock is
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
#
# --light (lead, 2026-12-08, signed off): a light job (at most 2 Lean processes: a single compile, a
# short check) runs whether or not the lock is held, at nice 19, in a transient systemd scope in
# rischlight.slice. Before starting it, the slice is set (runtime, idempotent) to CPUQuota=200%
# and CPUWeight=idle. The quota is the slice's, so all light jobs together, from every session,
# get at most 2 CPUs' worth, however many processes they start. CPUWeight=idle lets them yield to
# any other cgroup that wants the CPU. Exits 2 without running if systemd-run or the slice
# setting fails (no silent unconfined start); likewise for heavy jobs; a scope systemd-run cannot make exits nonzero (its
# status) without running. scripts/capped.sh inside a light job keeps to the slice (CAPPED_SLICE). Measured, ~/scratch/cpuprio (2026-12-08): a
# 2-process light job costs a gate test file 1-2%. Why the slices: under cgroup v2, nice orders
# processes only within one cgroup; between cgroups the weights decide. A nice-19 busy loop in
# app.slice on the CPU of a gate-like compile in user.slice (podman's default) doubled its time
# (66.2 s -> 133.1 s); in a CPUWeight=idle slice it cost nothing (66.2 s). Not covered by weights:
# a busy SMT sibling (130.3 s) and the all-core clock drop (30 busy cores: 76.3 s).
# No swap in either slice (MemorySwapMax=0; lead, 2026-12-17): a light or heavy job fails at its
# memory cap instead of crawling in swap. Only the capped-build slice (scripts/build_run.sh) swaps.
# --light refuses `lake build` and run_negctl.sh (exit 2, nothing run; lead, 2026-12-17): builds go
# through scripts/build_run.sh or heavy mode.
# Self-test: scripts/test_heavy_run.sh.
set -u
usage() { echo "usage: scripts/heavy_run.sh [--light] COMMAND [ARG]..." >&2; exit 2; }
[ "$#" -eq 0 ] && usage
if [ "$1" = --light ]; then
  shift
  [ "$#" -eq 0 ] && usage
  # Not light (lead, 2026-12-17: multi-module builds ran under --light, which skips the lock): any
  # `lake build` (adjacent arguments, or inside one argument such as a `bash -c` string) and the
  # real-Lean negative controls (scripts/ci_local/run_negctl.sh). Refused before anything runs.
  # (the tool's name through a variable, so scripts/test_lean_caps.py's scan does not read this
  # message as an uncapped run)
  prev="" t=lake
  for a in "$@"; do
    if { [ "$prev" = lake ] && [ "$a" = build ]; } || [[ $a =~ (^|[^[:alnum:]_])lake[[:space:]]+build([^[:alnum:]_]|$) ]]; then
      echo "heavy_run: --light refuses \`$t build\` (it builds many modules): use scripts/build_run.sh MB -- $t build ... (a capped build, frozen during a gate's timing window), or heavy mode (scripts/heavy_run.sh without --light: waits for the gate lock); a single file is \`$t env lean FILE\`" >&2
      exit 2
    fi
    case ${a##*/} in
      run_negctl.sh)
        echo "heavy_run: --light refuses scripts/ci_local/run_negctl.sh (two gate runs): use heavy mode, or run it under the gate lock as a gate-like run" >&2
        exit 2 ;;
    esac
    prev=${a##*/}
  done
  SLICE=rischlight.slice
  if ! systemctl --user set-property --runtime "$SLICE" CPUQuota=200% CPUWeight=idle MemorySwapMax=0; then
    echo "heavy_run: cannot set $SLICE's CPU limits: not running" >&2
    exit 2
  fi
  # systemd-run --scope execs the command in the new scope (exit status passed through); it fails
  # before running anything if the scope cannot be made. `--` as below.
  # CAPPED_SLICE: scripts/capped.sh inside the job makes its scope in the same slice.
  export CAPPED_SLICE=$SLICE
  # An explicit unit name: systemd's default (run-p<PID>-…) would collide with that of a
  # capped.sh scope inside the job, which, through exec, has the same PID.
  exec systemd-run --user --scope --quiet --collect --slice="$SLICE" \
    --unit="rischlight-$$-${EPOCHREALTIME/./}.scope" -- nice -n 19 -- "$@"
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
# rischbg.slice at CPUWeight=idle (lead, 2026-12-08, signed off), as for light jobs but with no quota.
SLICE=rischbg.slice
if ! systemctl --user set-property --runtime "$SLICE" CPUWeight=idle MemorySwapMax=0; then
  echo "heavy_run: cannot set $SLICE's CPU weight: not running" >&2
  exit 2
fi
export CAPPED_SLICE=$SLICE
# `--`: without it, `heavy_run.sh -n 0 CMD` would become `nice -n 19 -n 0 CMD`, which runs at 0.
exec systemd-run --user --scope --quiet --collect --slice="$SLICE" \
  --unit="rischbg-$$-${EPOCHREALTIME/./}.scope" -- nice -n 19 -- "$@"
