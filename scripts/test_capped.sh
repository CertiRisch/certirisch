#!/usr/bin/env bash
# Self-test of scripts/capped.sh and of proclimit's KILLED line (lead, 2026-12-07): a job over a small
# memory cap must print "KILLED: memory cap"; the same job under a large cap must not (negative
# control); exit statuses are kept. Host only (systemd --user).
set -u
cd "$(dirname "$0")/.."
fail=0
HOG='import sys
b = []
for _ in range(int(sys.argv[1])): b.append(bytearray(10 * 2**20))
print("hog done")'
check() {  # name, want_killed (1/0), want_rc_nonzero (1/0), command...
  local name=$1 wk=$2 wr=$3; shift 3
  local err rc
  err=$("$@" 2>&1 >/dev/null); rc=$?
  local got=0; grep -q '^KILLED: memory cap' <<<"$err" && got=1
  local rnz=0; [ "$rc" -ne 0 ] && rnz=1
  if [ "$got" = "$wk" ] && [ "$rnz" = "$wr" ]; then echo "ok   $name (rc $rc)"
  else echo "FAIL $name: KILLED line $got (want $wk), rc $rc (nonzero want $wr); stderr: $err"; fail=1; fi
}
# capped.sh: a direct hog, a hog under a parent shell (lake -> lean's shape), a hog whose parent
# exits 0 anyway (the kill must still be reported and the status made nonzero)
check "capped: hog over 200 MB" 1 1 scripts/capped.sh 200 -- python3 -c "$HOG" 60
check "capped: grandchild hog over 200 MB" 1 1 scripts/capped.sh 200 -- sh -c "python3 -c '$HOG' 60"
check "capped: parent exits 0 after its child's kill" 1 1 scripts/capped.sh 200 -- sh -c "python3 -c '$HOG' 60; exit 0"
# negative controls: the same work under a large cap, and a failing command that is not a kill
check "capped: hog under 4000 MB (negative control)" 0 0 scripts/capped.sh 4000 -- python3 -c "$HOG" 60
check "capped: exit 3, no kill (negative control)" 0 1 scripts/capped.sh 200 -- sh -c 'exit 3'
check "capped: bad usage" 0 1 scripts/capped.sh x -- true
# proclimit (summed-RSS cap): the CLI and run_limited print the same line on a memory kill
check "proclimit CLI: hog over 200 MB" 1 1 python3 scripts/proclimit.py --secs 60 --rss-mb 200 -- python3 -c "$HOG" 60
check "proclimit CLI: hog under 4000 MB (negative control)" 0 0 python3 scripts/proclimit.py --secs 60 --rss-mb 4000 -- python3 -c "$HOG" 60
# proclimit.run_lake_build's scope goes through capped.sh
check "proclimit.lake_build_scope: hog over 200 MB" 1 1 python3 -c "
import subprocess, sys; sys.path.insert(0, 'scripts'); import proclimit
sys.exit(subprocess.run(proclimit.lake_build_scope(200) + ['python3', '-c', sys.argv[1], '60']).returncode)" "$HOG"
# swap (lead, 2026-12-17): none by default (the scope's memory.swap.max is 0); CAPPED_SWAP_MB (only
# scripts/build_run.sh sets it) gives the scope that much; a malformed value is refused (exit 2)
SWAPQ='cat "/sys/fs/cgroup$(sed -n "s/^0:://p" /proc/self/cgroup)/memory.swap.max"'
sw=$(scripts/capped.sh 200 -- sh -c "$SWAPQ" 2>&1)
[ "$sw" = 0 ] && echo "ok   capped: no swap by default" || { echo "FAIL capped: memory.swap.max '$sw', want 0"; fail=1; }
sw=$(CAPPED_SWAP_MB=64 scripts/capped.sh 200 -- sh -c "$SWAPQ" 2>&1)
[ "$sw" = 67108864 ] && echo "ok   capped: CAPPED_SWAP_MB=64 gives 64 MB of swap (control)" || { echo "FAIL capped: memory.swap.max '$sw' with CAPPED_SWAP_MB=64, want 67108864"; fail=1; }
CAPPED_SWAP_MB=lots scripts/capped.sh 200 -- true 2>/dev/null; rc=$?
[ "$rc" = 2 ] && echo "ok   capped: malformed CAPPED_SWAP_MB refused" || { echo "FAIL capped: malformed CAPPED_SWAP_MB gave exit $rc, want 2"; fail=1; }
# --collect (lead, 2026-12-22): every capped scope, and build_run's (through capped.sh), is collected when it
# ends, failed or not. (1) the running scope's CollectMode; control: the same scope without --collect.
T=$(mktemp -d -p "$HOME/scratch" test_capped-XXXXXXXX)
UNIT='basename "$(sed -n "s/^0:://p" /proc/self/cgroup)" >"$0"; sleep 2'
cmode() { local u; for _ in $(seq 25); do [ -s "$1" ] && break; sleep 0.2; done; u=$(cat "$1" 2>/dev/null)
  systemctl --user show "$u" -p CollectMode --value 2>/dev/null; }
scripts/capped.sh 200 -- sh -c "$UNIT" "$T/u1" & p1=$!
# build_run with its own timing dir and slice: this test runs as a gate's host self-test, where the gate's
# timing-window marker is live and build_run would wait for it to end (never: the gate waits for this test)
TSL=rischbuildcaptest$$.slice
RISCH_TIMING_DIR="$T/td" RISCH_BUILD_SLICE=$TSL timeout -s KILL 60 \
  scripts/build_run.sh 200 -- sh -c "$UNIT" "$T/u2" 2>/dev/null & p2=$!
systemd-run --user --scope -q sh -c "$UNIT" "$T/u3" & p3=$!
m1=$(cmode "$T/u1"); m2=$(cmode "$T/u2"); m3=$(cmode "$T/u3"); wait "$p1" "$p2" "$p3"
systemctl --user stop "$TSL" 2>/dev/null
[ "$m1" = inactive-or-failed ] && echo "ok   capped.sh's scope: CollectMode=inactive-or-failed" || { echo "FAIL capped.sh's scope: CollectMode '$m1'"; fail=1; }
[ "$m2" = inactive-or-failed ] && echo "ok   build_run.sh's scope: CollectMode=inactive-or-failed" || { echo "FAIL build_run.sh's scope: CollectMode '$m2'"; fail=1; }
[ "$m3" = inactive ] && echo "ok   a scope without --collect: CollectMode=inactive (control)" || { echo "FAIL control scope: CollectMode '$m3'"; fail=1; }
# (2) a scope that fails (its stop times out: TimeoutStopSec=2, a process ignoring SIGTERM) leaves no unit with
# --collect; negative control: without --collect it leaves a failed unit (then reset here)
for c in collect nocollect; do
  u=zzcappedtest-$c-$$.scope; extra=(); [ "$c" = collect ] && extra=(--collect)
  ( systemd-run --user --scope -q --unit="$u" "${extra[@]}" -p TimeoutStopSec=2 -p OOMPolicy=continue sh -c 'trap "" TERM; sleep 30' 2>/dev/null ) & p=$!
  sleep 1; systemctl --user stop "$u" 2>/dev/null; wait "$p" 2>/dev/null
  st=$(systemctl --user show "$u" -p ActiveState --value 2>/dev/null); ld=$(systemctl --user show "$u" -p LoadState --value 2>/dev/null)
  if [ "$c" = collect ]; then
    [ "$ld" = not-found ] && echo "ok   a failed scope with --collect leaves no unit" || { echo "FAIL a failed scope with --collect: unit $ld/$st"; fail=1; }
  else
    [ "$st" = failed ] && echo "ok   the same failed scope without --collect leaves a failed unit (negative control)" \
      || { echo "FAIL control: without --collect the unit is $ld/$st, not failed"; fail=1; }
    systemctl --user reset-failed "$u" 2>/dev/null
  fi
done
rm -rf "$T"
# no scope left behind in the failed state (a backstop: with --collect nothing should reach it)
left=$(systemctl --user list-units --state=failed --no-legend 2>/dev/null | grep -c 'run-.*capped\|capped' || true)
[ "$left" = 0 ] && echo "ok   no failed capped scopes left" || { echo "FAIL $left failed scopes left"; fail=1; }
[ "$fail" = 0 ] && echo "test_capped: all passed" || echo "test_capped: FAILED"
exit "$fail"
