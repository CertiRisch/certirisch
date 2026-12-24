#!/usr/bin/env bash
# Self-test of scripts/timing_run.sh (timing runs under the gate lock; 2026-12-23). Host only (systemd
# --user). Uses a lock file of its own (RISCH_TIMING_LOCK), never the real gate lock.
# Cases: the status is passed on; the time limit ends the command and every process it started (also
# one that ignores SIGTERM), exit 124; a process left running after the command exits is stopped and
# does not keep the lock; no process the command starts inherits the lock's descriptor; the wrapper
# waits while the lock is held; SIGTERM to the wrapper stops the scope; bad arguments and a missing lock
# file run nothing (exit 2). Lead, 2026-12-23: SIGKILL to the wrapper releases the lock and the scope's
# own RuntimeMaxSec backstop then ends the command; without systemd user scopes it refuses (exit 2) and
# runs nothing; the outcome (ok, leftover, failed, killed, timeout, stopped) is printed and recorded
# (--record) separately, so a killed or timed-out run is never counted as a timing.
# Negative control: the old form `flock LOCK timeout SECS CMD` leaves an orphan holding the lock, which
# the orphan case must detect.
set -u
cd "$(dirname "$0")/.."
T="$HOME/scratch/test_timing_run.$$"
mkdir -p "$T"
L="$T/lock"; : >"$L"
export RISCH_TIMING_LOCK="$L" TIMING_RUN_GRACE=2
fail=0
cleanup() {
  local p
  for p in $(cat "$T"/pid* 2>/dev/null); do kill -9 "$p" 2>/dev/null; done
  if [ "$fail" = 0 ]; then rm -rf "$T"; else touch "$T/.selftest-failed"; echo "kept $T"; fi
}
trap cleanup EXIT
ok() { echo "ok   $1"; }
bad() { echo "FAIL $1"; fail=1; }
lock_free() { flock -n "$L" true; }
alive() { kill -0 "$1" 2>/dev/null; }
TR=scripts/timing_run.sh

# 1. statuses
$TR 30 -- true; rc=$?; [ "$rc" = 0 ] && ok "exit 0 passed on" || bad "exit 0: rc $rc"
$TR 30 -- sh -c 'exit 3'; rc=$?; [ "$rc" = 3 ] && ok "exit 3 passed on" || bad "exit 3: rc $rc"
lock_free && ok "lock free after the runs" || bad "lock held after the runs"

# 2. time limit: the command and its child both end, exit 124, quickly
t0=$SECONDS
# (output to a file, not $(...): a surviving child would hold the pipe open and hang the test)
$TR 2 -- sh -c 'sleep 300 & echo $! >"$1/pid2c"; echo $$ >"$1/pid2p"; wait' sh "$T" >"$T/out2" 2>&1; rc=$?; err=$(cat "$T/out2")
dt=$((SECONDS - t0))
c=$(cat "$T/pid2c" 2>/dev/null); p=$(cat "$T/pid2p" 2>/dev/null)
if [ "$rc" = 124 ] && grep -q 'TIME LIMIT' <<<"$err" && [ "$dt" -le 10 ] && [ -n "$c" ] && ! alive "$c" && ! alive "$p"; then
  ok "time limit: exit 124 after ${dt}s, command and child gone"
else bad "time limit: rc $rc, ${dt}s, child alive $(alive "$c" && echo yes || echo no), stderr: $err"; fi
lock_free && ok "lock free after the time limit" || bad "lock held after the time limit"

# 3. time limit, a child that ignores SIGTERM: SIGKILL after the grace
t0=$SECONDS
$TR 2 -- sh -c 'sh -c "trap \"\" TERM; echo \$\$ >\"$1/pid3\"; while :; do sleep 1; done" & wait' sh "$T" 2>/dev/null; rc=$?
dt=$((SECONDS - t0)); c=$(cat "$T/pid3" 2>/dev/null)
if [ "$rc" = 124 ] && [ -n "$c" ] && ! alive "$c" && [ "$dt" -le 15 ]; then ok "time limit: a TERM-ignoring child is killed (${dt}s)"
else bad "TERM-ignoring child: rc $rc, ${dt}s, alive $(alive "$c" && echo yes || echo no)"; fi

# 4. an orphan left after the command exits: stopped, reported, lock released at once
err=$($TR 30 -- sh -c 'setsid sleep 300 </dev/null >/dev/null 2>&1 & echo $! >"$1/pid4"; exit 0' sh "$T" 2>&1); rc=$?
c=$(cat "$T/pid4" 2>/dev/null)
if [ "$rc" = 0 ] && grep -q 'stopped 1 leftover' <<<"$err" && grep -q 'outcome=leftover rc=0' <<<"$err" && [ -n "$c" ] && ! alive "$c" && lock_free; then
  ok "orphan stopped and reported (outcome=leftover, not a timing), lock free, status 0 kept"
else bad "orphan: rc $rc, alive $(alive "$c" && echo yes || echo no), lock free $(lock_free && echo yes || echo no), stderr: $err"; fi

# 5. no descendant holds the lock's descriptor while running
$TR 30 -- sh -c 'sleep 30 & echo $! >"$1/pid5"; sleep 2' sh "$T" 2>/dev/null &
w=$!
for _ in $(seq 50); do [ -s "$T/pid5" ] && break; sleep 0.1; done
c=$(cat "$T/pid5" 2>/dev/null)
held=no
for f in /proc/"$c"/fd/*; do [ "$(readlink "$f" 2>/dev/null)" = "$L" ] && held=yes; done
wait "$w"
if [ -n "$c" ] && [ "$held" = no ]; then ok "descendant has no lock descriptor"; else bad "descendant holds the lock descriptor ($held, pid '$c')"; fi
alive "$c" && bad "descendant still alive after the wrapper" || ok "descendant stopped with the wrapper"

# 6. negative control: the old form leaves an orphan that keeps the lock
flock "$L" timeout 5 sh -c 'setsid sleep 60 </dev/null >/dev/null 2>&1 & echo $! >"$1/pid6"' sh "$T"
c=$(cat "$T/pid6" 2>/dev/null)
if [ -n "$c" ] && alive "$c" && ! lock_free; then ok "control: old flock+timeout form leaves an orphan holding the lock"
else bad "control did not reproduce the bug (orphan alive $(alive "$c" && echo yes || echo no), lock free $(lock_free && echo yes || echo no))"; fi
kill -9 "$c" 2>/dev/null
for _ in $(seq 50); do lock_free && break; sleep 0.1; done

# 7. waits while the lock is held
flock "$L" sleep 3 & h=$!
sleep 0.5
t0=$(date +%s%N)
err=$($TR 30 -- sh -c 'date +%s%N >"$1/start7"' sh "$T" 2>&1); rc=$?
wait "$h"
s=$(cat "$T/start7" 2>/dev/null || echo 0)
if [ "$rc" = 0 ] && grep -q 'waiting for the gate lock' <<<"$err" && [ $(( (s - t0) / 1000000 )) -ge 2000 ]; then ok "waits for the lock ($(( (s - t0) / 1000000 )) ms)"
else bad "lock wait: rc $rc, started after $(( (s - t0) / 1000000 )) ms, stderr: $err"; fi

# 8. SIGTERM to the wrapper stops the scope
$TR 300 -- sh -c 'sleep 300 & echo $! >"$1/pid8"; wait' sh "$T" 2>/dev/null &
w=$!
for _ in $(seq 50); do [ -s "$T/pid8" ] && break; sleep 0.1; done
kill -TERM "$w"; wait "$w"; rc=$?
c=$(cat "$T/pid8" 2>/dev/null)
sleep 0.3
if [ "$rc" = 143 ] && [ -n "$c" ] && ! alive "$c" && lock_free; then ok "SIGTERM: exit 143, scope stopped, lock free"
else bad "SIGTERM: rc $rc, child alive $(alive "$c" && echo yes || echo no)"; fi

# 9. bad arguments and a missing lock: exit 2, nothing run
for args in "" "--record" "0 -- touch $T/ran" "x -- touch $T/ran" "5 touch $T/ran" "5 --"; do
  # shellcheck disable=SC2086
  $TR $args 2>/dev/null; rc=$?
  if [ "$rc" = 2 ] && [ ! -e "$T/ran" ]; then ok "usage refused: '$args'"; else bad "usage '$args': rc $rc"; fi
done
RISCH_TIMING_LOCK="$T/missing" $TR 5 -- touch "$T/ran" 2>/dev/null; rc=$?
[ "$rc" = 2 ] && [ ! -e "$T/ran" ] && [ ! -e "$T/missing" ] && ok "missing lock file refused, not created" || bad "missing lock: rc $rc"

# 10. SIGKILL to the wrapper: the lock is free at once; the scope's backstop (RuntimeMaxSec) ends the command
TIMING_RUN_GRACE=1 TIMING_RUN_BACKSTOP_MARGIN=1 $TR 2 -- sh -c 'sleep 300 & echo $! >"$1/pid10"; wait' sh "$T" 2>/dev/null &
w=$!
for _ in $(seq 50); do [ -s "$T/pid10" ] && break; sleep 0.1; done
c=$(cat "$T/pid10" 2>/dev/null)
kill -KILL "$w"; wait "$w" 2>/dev/null
sleep 0.3
if lock_free; then ok "SIGKILL: lock released at once"; else bad "SIGKILL: lock still held"; fi
if [ -n "$c" ] && alive "$c"; then ok "SIGKILL: command still running just after (the backstop is what must end it)"
else bad "SIGKILL: command already gone (pid '$c'): the backstop case tests nothing"; fi
for _ in $(seq 100); do alive "$c" || break; sleep 0.1; done
if [ -n "$c" ] && ! alive "$c"; then ok "SIGKILL: backstop ended the scope (RuntimeMaxSec 4 s)"
else bad "SIGKILL: command still alive 10 s later: no backstop"; kill -9 "$c" 2>/dev/null; fi

# 11. no systemd user scopes: refused with a message, nothing run, no fallback
err=$(env -u XDG_RUNTIME_DIR -u DBUS_SESSION_BUS_ADDRESS $TR 5 -- touch "$T/ran11" 2>&1); rc=$?
if [ "$rc" = 2 ] && grep -q 'systemd user scopes are not available' <<<"$err" && [ ! -e "$T/ran11" ]; then ok "no user bus: refused, nothing run"
else bad "no user bus: rc $rc, ran $([ -e "$T/ran11" ] && echo yes || echo no), stderr: $err"; fi
mkdir -p "$T/fakebin"; printf '#!/bin/sh\necho "fake: no scopes" >&2\nexit 1\n' >"$T/fakebin/systemd-run"; chmod +x "$T/fakebin/systemd-run"
err=$(PATH="$T/fakebin:$PATH" $TR 5 -- touch "$T/ran11b" 2>&1); rc=$?
if [ "$rc" = 2 ] && grep -q 'fake: no scopes' <<<"$err" && [ ! -e "$T/ran11b" ]; then ok "systemd-run failing: refused, nothing run"
else bad "systemd-run failing: rc $rc, ran $([ -e "$T/ran11b" ] && echo yes || echo no), stderr: $err"; fi

# 12. outcomes recorded separately: only ok is a timing
R="$T/record.tsv"
$TR --record "$R" 30 -- true 2>/dev/null
$TR --record "$R" 30 -- sh -c 'exit 3' 2>/dev/null
$TR --record "$R" 30 -- sh -c 'kill -9 $$' 2>/dev/null
$TR --record "$R" 2 -- sleep 300 2>/dev/null
got=$(cut -f2,3 "$R" | tr '\t\n' ': ')
want='ok:0 failed:3 killed:137 timeout:124 '
[ "$got" = "$want" ] && ok "outcomes recorded: $got" || bad "outcomes: got '$got', want '$want'"
[ "$(awk -F'\t' 'NF == 6' "$R" | wc -l)" = 4 ] && ok "record lines have 6 fields" || bad "record fields: $(cat "$R")"
err=$($TR 30 -- sh -c 'exit 3' 2>&1)
grep -q 'outcome=failed rc=3 ' <<<"$err" && ok "outcome line on stderr" || bad "no outcome line: $err"

[ "$fail" = 0 ] && echo "test_timing_run: all ok" || echo "test_timing_run: FAILED"
exit "$fail"
