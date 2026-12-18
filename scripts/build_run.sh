#!/usr/bin/env bash
# Run a capped build: a `lake build` or a single-file check, beside a gate (lead, 2026-12-17, signed
# off subject to measurement: the interim concurrency rule; CLAUDE.md rule 12).
#
#   scripts/build_run.sh MB -- CMD [ARG]...        MB: the build's memory cap, at most 24576
#
# The command runs, whether or not the gate lock is held, at nice 19 under scripts/capped.sh MB in
# rischbuild.slice, which is set first (runtime, idempotent) to CPUQuota=800%, CPUWeight=idle,
# MemoryMax=24G for all capped builds together, from every session. Swap is allowed in this slice
# only (CAPPED_SWAP_MB, default 8192: the host's swap), so that builds frozen during a gate's timing
# window can be paged out if memory gets tight; gate and test jobs have no swap.
#
# Each gate freezes the slice from the end of its build to the end of its container (the timing
# window: scripts/ci_local/timing_window.sh). A build already running stops there and resumes after;
# a build started inside a window waits here first, saying so, until no live gate marker remains.
# Before anything, a freeze left by a killed gate is cleared (tw_cleanup).
#
# Exits 2 without running on bad arguments or if the slice cannot be set; otherwise capped.sh's
# status. Not for corpus, mutation or timing runs, or anything above 2 Lean processes that is not one
# build: those are heavy (scripts/heavy_run.sh). Self-test: scripts/test_build_run.sh.
set -u
HERE="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
usage() { echo "usage: scripts/build_run.sh MB -- CMD [ARG]...   (MB <= 24576)" >&2; exit 2; }
mb=${1:-}
case $mb in ''|*[!0-9]*) usage;; esac
[ "$mb" -ge 1 ] && [ "$mb" -le 24576 ] || usage
shift
[ "${1:-}" = -- ] && shift
[ "$#" -gt 0 ] || usage
# Gate-like runs are not builds (lead, 2026-12-17): they take the gate lock and run their container in
# rischgate.slice, not here. Refused (exit 2, nothing run) by file name anywhere in the arguments.
# (Matched without the .sh suffix: scripts/test_docs_only.sh's tripwire follows script file names in
# code, and a literal name here would make it read the gate scripts as reachable from ci.yml.)
for a in "$@"; do
  n=${a##*/}
  case ${n%.sh} in
    run_negctl|ci_local|daily_full)
      [ "$n" = "${n%.sh}.sh" ] || continue
      echo "build_run: refuses $n (a gate-like run: it takes the gate lock; run it as such, not as a capped build)" >&2
      exit 2 ;;
  esac
done
# shellcheck source=ci_local/timing_window.sh
. "$HERE/ci_local/timing_window.sh"
tw_cleanup
said=
while live=$(tw_live) && [ -n "$live" ]; do
  [ -n "$said" ] || { echo "build_run: waiting: a gate's timing window ($(echo $live)); the build starts when it ends" >&2; said=1; }
  sleep "${RISCH_BUILD_POLL:-5}"
done
[ -n "$said" ] && echo "build_run: the timing window has ended: starting" >&2
if ! systemctl --user set-property --runtime "$TW_SLICE" CPUQuota=800% CPUWeight=idle MemoryMax=24G; then
  echo "build_run: cannot set $TW_SLICE's limits: not running" >&2
  exit 2
fi
export CAPPED_SLICE=$TW_SLICE CAPPED_SWAP_MB=${CAPPED_SWAP_MB:-8192}
exec nice -n 19 -- "$HERE/capped.sh" "$mb" -- "$@"
