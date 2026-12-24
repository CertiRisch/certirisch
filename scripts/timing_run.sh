#!/usr/bin/env bash
# Run a timing measurement under the gate lock, with a time limit that ends every process it started
# (CLAUDE.md rule 12; replaces `flock ~/scratch/ci-local/lock timeout SECS CMD`).
#
#   scripts/timing_run.sh [--record FILE] SECS -- CMD [ARG]...
#
# Waits for the gate lock (exclusive), then runs CMD in a transient systemd scope of its own, with the
# lock's file descriptor closed, so no process CMD starts can hold the lock. When CMD exits, or after
# SECS seconds of wall-clock time, every process still in the scope is killed (SIGTERM, then SIGKILL
# after TIMING_RUN_GRACE s, default 10), and only then is the lock released.
#
# Backstop: the scope also has its own limit, RuntimeMaxSec = SECS + grace + TIMING_RUN_BACKSTOP_MARGIN
# (default 60) s, so systemd ends it even if this wrapper is killed with SIGKILL (the lock is then
# released at once, and the scope must not run on beside whatever takes the lock next).
#
# No fallback: before taking the lock, a probe scope is started; if systemd user scopes are not
# available in this shell (no user bus, no systemd-run), it refuses with a message and exits 2. It never
# runs CMD without the scope's protection.
#
# Why (2026-12-23): a timing run written as `flock LOCK /usr/bin/time timeout 360 certirisch ...` left a
# `--internal-child` process running for over 40 minutes after its parent ended. It had inherited the
# lock's descriptor, so it held the gate lock, and every gate and timing run waited behind it. `timeout`
# signals only its own child, and an orphan escapes both it and flock.
#
# Outcome: a last stderr line `timing_run: outcome=O rc=N wall=S leftovers=K`, and with --record FILE
# the same as one appended TSV line (time, outcome, rc, wall seconds, leftovers, command). Only
# outcome=ok is a timing; every other outcome is not, and must never be counted as one:
#   ok        CMD exited 0 within the limit and left no process behind
#   leftover  CMD exited 0, but processes it started were still running and had to be stopped
#   failed    CMD exited nonzero (not by a signal)
#   killed    CMD died of a signal (status 128+n: a memory cap, an outside kill)
#   timeout   the SECS limit ended it
#   stopped   this wrapper was stopped by SIGTERM, SIGINT or SIGHUP
# Exit: CMD's status (ok, leftover, failed, killed); 124 for timeout (as `timeout`, with a line
# `timing_run: TIME LIMIT: SECS s reached; stopped the scope`); 143, 130, 129 for stopped. Exits 2
# without running on bad arguments, a missing lock file, or no systemd user scopes.
#
# A timing run waits while a gate holds the lock, so start it in the background. The wait has no limit
# of its own; the SECS limit starts when CMD starts. RISCH_TIMING_LOCK overrides the lock path (self-test
# only). Self-test: scripts/test_timing_run.sh.
set -u
usage() { echo "usage: scripts/timing_run.sh [--record FILE] SECS -- CMD [ARG]..." >&2; exit 2; }
record=
if [ "${1:-}" = --record ]; then
  record=${2:-}; [ -n "$record" ] || usage; shift 2
fi
secs=${1:-}
case $secs in ''|*[!0-9]*) usage;; esac
[ "$secs" -ge 1 ] || usage
shift
[ "${1:-}" = -- ] || usage
shift
[ "$#" -gt 0 ] || usage
grace=${TIMING_RUN_GRACE:-10}
case $grace in ''|*[!0-9]*) grace=10;; esac
margin=${TIMING_RUN_BACKSTOP_MARGIN:-60}
case $margin in ''|*[!0-9]*) margin=60;; esac
backstop=$((secs + grace + margin))
LOCK=${RISCH_TIMING_LOCK:-$HOME/scratch/ci-local/lock}
if [ ! -e "$LOCK" ]; then
  # flock would create a missing lock file; a missing one means a wrong $HOME or machine.
  echo "timing_run: gate lock $LOCK does not exist: not running" >&2
  exit 2
fi
if ! probe=$(systemd-run --user --scope -q --collect -p RuntimeMaxSec=10 true 2>&1); then
  echo "timing_run: systemd user scopes are not available in this shell, so the run cannot be contained: not running (systemd-run: ${probe:-failed})" >&2
  exit 2
fi
exec 9<"$LOCK" || { echo "timing_run: cannot open $LOCK: not running" >&2; exit 2; }
if ! flock -n 9; then
  echo "timing_run: waiting for the gate lock $LOCK" >&2
  flock 9 || { echo "timing_run: cannot take $LOCK: not running" >&2; exit 2; }
fi

CMDLINE="$*"
unit="rischtiming-$$-$(date +%s%N).scope"
cg=
child=
leftovers=0
t0=$(date +%s%N)
finish() {  # outcome rc exit-status
  local wall
  wall=$(awk -v a="$t0" -v b="$(date +%s%N)" 'BEGIN { printf "%.3f", (b - a) / 1e9 }')
  echo "timing_run: outcome=$1 rc=$2 wall=$wall leftovers=$leftovers" >&2
  [ -z "$record" ] || printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$(date -Is)" "$1" "$2" "$wall" "$leftovers" "$CMDLINE" >>"$record"
  exit "$3"
}
scope_busy() { [ -n "$cg" ] && [ -n "$(cat "/sys/fs/cgroup$cg/cgroup.procs" 2>/dev/null)" ]; }
nprocs() { if [ -n "$cg" ]; then wc -l <"/sys/fs/cgroup$cg/cgroup.procs" 2>/dev/null || echo 0; else echo 0; fi; }
find_cg() {  # the scope's cgroup, from the child's own entry (systemd-run moves it just after the fork)
  local c
  c=$(sed -n 's/^0:://p' "/proc/$child/cgroup" 2>/dev/null)
  [[ $c == */"$unit" ]] && cg=$c
}
stop_scope() {
  local i
  [ -n "$cg" ] || find_cg
  if [ -z "$cg" ]; then  # not yet moved, or already gone: stop by unit name
    systemctl --user kill --signal=KILL "$unit" 2>/dev/null
    return
  fi
  scope_busy || return 0
  systemctl --user kill --signal=TERM "$unit" 2>/dev/null
  for ((i = 0; i < grace * 5; i++)); do scope_busy || return 0; sleep 0.2; done
  echo 1 >"/sys/fs/cgroup$cg/cgroup.kill" 2>/dev/null || systemctl --user kill --signal=KILL "$unit" 2>/dev/null
  for ((i = 0; i < 50; i++)); do scope_busy || return 0; sleep 0.1; done
}
on_signal() { stop_scope; wait "$child" 2>/dev/null; finish stopped "$1" "$1"; }
trap 'on_signal 143' TERM
trap 'on_signal 130' INT
trap 'on_signal 129' HUP

# 9<&- : the command and everything it starts run without the lock's descriptor.
systemd-run --user --scope -q --collect --unit="$unit" -p RuntimeMaxSec="$backstop" -- "$@" 9<&- &
child=$!
for ((i = 0; i < 50; i++)); do find_cg && break; kill -0 "$child" 2>/dev/null || break; sleep 0.02; done
start=$SECONDS
timed_out=0
while kill -0 "$child" 2>/dev/null; do
  [ -n "$cg" ] || find_cg
  if (( SECONDS - start >= secs )); then timed_out=1; break; fi
  sleep 0.2
done
if [ "$timed_out" = 1 ]; then
  echo "timing_run: TIME LIMIT: $secs s reached; stopped the scope" >&2
  stop_scope
  wait "$child" 2>/dev/null
  finish timeout 124 124
fi
wait "$child"
rc=$?
if [ -z "$cg" ]; then
  # The command ended before its cgroup was read: look the scope up by name, in case it lives on.
  cg=$(systemctl --user show -p ControlGroup --value "$unit" 2>/dev/null)
fi
if scope_busy; then
  leftovers=$(nprocs)
  stop_scope
  echo "timing_run: stopped $leftovers leftover process(es) after the command exited" >&2
fi
if [ "$rc" -ge 128 ]; then finish killed "$rc" "$rc"
elif [ "$rc" -ne 0 ]; then finish failed "$rc" "$rc"
elif [ "$leftovers" -gt 0 ]; then finish leftover 0 0
else finish ok 0 0
fi
