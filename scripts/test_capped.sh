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
# no scope left behind in the failed state
left=$(systemctl --user list-units --state=failed --no-legend 2>/dev/null | grep -c 'run-.*capped\|capped' || true)
[ "$left" = 0 ] && echo "ok   no failed capped scopes left" || { echo "FAIL $left failed scopes left"; fail=1; }
[ "$fail" = 0 ] && echo "test_capped: all passed" || echo "test_capped: FAILED"
exit "$fail"
