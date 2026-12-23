#!/usr/bin/env bash
# Run a capped build: a `lake build` or a single-file check, beside a gate (lead, 2026-12-17, signed
# off subject to measurement: the interim concurrency rule; CLAUDE.md rule 12).
#
#   scripts/build_run.sh [--limit SECS] [--backstop SECS] MB -- CMD [ARG]...
#                                                  MB: the build's memory cap, at most 24576
#
# Time limits (lead, 2026-12-22): a gate's freeze must never trip them, so callers use these instead of
# wrapping the build in `timeout` (which counts wall-clock time, frozen or not, and kills at the thaw).
#   --limit SECS     the build's RUNNING time: polled every RISCH_BUILD_POLL s (default 5), an interval
#                    counts only if the slice was running (tw_state) at both of its ends, so time frozen,
#                    freezing or thawing never counts. Default: none.
#   --backstop SECS  wall-clock time since the command started, frozen or not (default 14400, 4 h: the
#                    signed rule-12 backstop on freezable work), so a build frozen for ever still ends.
# At either one the whole scope is stopped (SIGTERM to every process of the scope if it is running, then
# SIGKILL after RISCH_BUILD_GRACE s, default 15; SIGKILL at once if it is frozen), this prints to stderr
#   build_run: TIME LIMIT: ... | build_run: BACKSTOP: ...
# with the running, frozen and wall-clock seconds, and exits 124 (as `timeout`). SIGTERM, SIGINT or SIGHUP
# to build_run itself stops the scope the same way (exit 143, 130, 129).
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
usage() { echo "usage: scripts/build_run.sh [--limit SECS] [--backstop SECS] MB -- CMD [ARG]...   (MB <= 24576)" >&2; exit 2; }
limit= backstop=14400
while :; do
  case ${1:-} in
    --limit) limit=${2:-}; shift 2 || usage
             case $limit in ''|*[!0-9]*) usage;; esac; [ "$limit" -ge 1 ] || usage ;;
    --backstop) backstop=${2:-}; shift 2 || usage
                case $backstop in ''|*[!0-9]*) usage;; esac; [ "$backstop" -ge 1 ] || usage ;;
    *) break ;;
  esac
done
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
nice -n 19 -- "$HERE/capped.sh" "$mb" -- "$@" &
child=$!
poll=${RISCH_BUILD_POLL:-5} grace=${RISCH_BUILD_GRACE:-15}
# The scope's cgroup: systemd-run --scope moves the child (it then execs capped.sh --inner, same PID) into
# a scope under the slice. Read when needed, since the move happens just after the fork.
# cgroupfs files report size 0, so emptiness is read from the contents, never with test -s.
scope_busy() { [ -n "$(cat "/sys/fs/cgroup$1/cgroup.procs" 2>/dev/null)" ]; }
scope_cg() { local cg; cg=$(sed -n 's/^0:://p' "/proc/$child/cgroup" 2>/dev/null); [[ $cg == */$TW_SLICE/*.scope ]] && echo "$cg"; }
cg=
stop_scope() {  # stop every process of the build's scope (frozen or not)
  local c=${cg:-$(scope_cg)} i
  if [ -z "$c" ]; then kill -KILL "$child" 2>/dev/null; return; fi
  if [ "$(tw_state)" = running ]; then
    systemctl --user kill --signal=TERM "$(basename "$c")" 2>/dev/null
    for ((i = 0; i < grace * 5; i++)); do scope_busy "$c" || return; sleep 0.2; done
  fi
  # whatever is left (or all of it, frozen: a frozen process acts on SIGTERM only after the thaw)
  scope_busy "$c" || return
  echo 1 >"/sys/fs/cgroup$c/cgroup.kill" 2>/dev/null || systemctl --user kill --signal=KILL "$(basename "$c")" 2>/dev/null
}
on_signal() { stop_scope; wait "$child" 2>/dev/null; exit "$1"; }
trap 'on_signal 143' TERM; trap 'on_signal 130' INT; trap 'on_signal 129' HUP
start=$(date +%s); last=$start; prev=$(tw_state); run=0 why=
while kill -0 "$child" 2>/dev/null; do
  sleep "$poll" & wait $!
  [ -n "$cg" ] || cg=$(scope_cg)
  now=$(date +%s); st=$(tw_state)
  [ "$prev" = running ] && [ "$st" = running ] && run=$((run + now - last))
  prev=$st last=$now
  kill -0 "$child" 2>/dev/null || break
  if [ -n "$limit" ] && [ "$run" -ge "$limit" ]; then why=limit
  elif [ $((now - start)) -ge "$backstop" ]; then why=backstop
  else continue; fi
  wall=$((now - start))
  if [ "$why" = limit ]; then
    echo "build_run: TIME LIMIT: running time ${run} s reached the limit of ${limit} s (wall ${wall} s, not running $((wall - run)) s): $*" >&2
  else
    echo "build_run: BACKSTOP: wall-clock time ${wall} s reached the backstop of ${backstop} s (running ${run} s, slice $st): $*" >&2
  fi
  stop_scope
  wait "$child" 2>/dev/null
  exit 124
done
wait "$child"
