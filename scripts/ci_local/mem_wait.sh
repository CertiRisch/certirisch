# Sourced (bash): `mem_wait WHAT`, the memory wait before a gate or a long run starts (lead,
# 2026-11-18: the machine is shared, so a gate is never started into a squeeze). The Python twin is
# scripts/proclimit.py's `wait_for_memory`; both are tested by scripts/test_gate_lock.py (both
# implementations) and scripts/test_gate_merge.sh (gate_merge.sh end to end).
#
# Callers call it right after taking the gate lock (gate_merge.sh, ci_local.sh when it takes the
# lock itself, fullsuite.sh), never under a holder (RISCH_GATE_LOCK_HELD: the holder has checked).
#
# While MemAvailable is below the threshold it waits, printing a message on stderr when it starts
# waiting and every 300 s; it returns 0 once MemAvailable reaches the threshold. Threshold:
# RISCH_MEM_WAIT_GB if set (GB, 0 turns the wait off), else min(40 GB, MemTotal/3) (relative to
# MemTotal, CLAUDE.md rule 8). It gives up after RISCH_MEM_WAIT_MAX seconds (default 14400, 4 h):
# returns 1, and the caller starts nothing. A malformed RISCH_MEM_WAIT_GB or RISCH_MEM_WAIT_MAX
# returns 2. An unreadable or malformed meminfo: a warning, returns 0 (an advisory guard never
# blocks on its own failure). RISCH_MEMINFO (self-tests only): the meminfo file to read;
# RISCH_MEM_WAIT_POLL: seconds between checks (default 30).
mem_wait() {
  local what=$1 info=${RISCH_MEMINFO:-/proc/meminfo} poll=${RISCH_MEM_WAIT_POLL:-30}
  local max=${RISCH_MEM_WAIT_MAX:-14400} gb=${RISCH_MEM_WAIT_GB-} t0 said=-1 r thr avail e
  local num='^[0-9]+([.][0-9]+)?$'
  if [ -n "$gb" ] && ! [[ $gb =~ $num ]]; then
    echo "$what: bad RISCH_MEM_WAIT_GB=$gb" >&2; return 2
  fi
  if ! [[ $max =~ $num ]] || ! [[ $poll =~ $num ]]; then
    echo "$what: bad RISCH_MEM_WAIT_MAX=$max or RISCH_MEM_WAIT_POLL=$poll" >&2; return 2
  fi
  # elapsed seconds since t0, to 0.1 s (bash's $SECONDS is whole seconds)
  t0=${EPOCHREALTIME:-$(date +%s.%N)}
  while :; do
    e=$(awk -v a="$t0" -v b="${EPOCHREALTIME:-$(date +%s.%N)}" 'BEGIN { printf "%.1f", b - a }')
    r=$(awk -v g="$gb" '
      /^MemTotal:/ { t = $2 } /^MemAvailable:/ { a = $2 }
      END {
        if (t !~ /^[0-9]+$/ || a !~ /^[0-9]+$/ || t == 0) { print "bad"; exit }
        if (g != "") thr = g * 1048576; else { thr = 40 * 1048576; if (t / 3 < thr) thr = t / 3 }
        printf "%d %d\n", thr, a
      }' "$info" 2>/dev/null) || r=bad
    if [ -z "$r" ] || [ "$r" = bad ]; then
      echo "$what: WARNING: cannot read MemTotal/MemAvailable from $info; not waiting for memory" >&2
      return 0
    fi
    read -r thr avail <<<"$r"
    if [ "$thr" -eq 0 ] || [ "$avail" -ge "$thr" ]; then
      [ "$said" -ge 0 ] && echo "$what: MemAvailable $(awk -v a="$avail" 'BEGIN { printf "%.1f", a / 1048576 }') GB after $e s of waiting; starting" >&2
      return 0
    fi
    if awk -v e="$e" -v m="$max" 'BEGIN { exit !(e >= m) }'; then
      echo "$what: MemAvailable still below the threshold after $e s (RISCH_MEM_WAIT_MAX=$max); giving up, nothing started" >&2
      return 1
    fi
    if [ "$said" -lt 0 ] || [ $((SECONDS - said)) -ge 300 ]; then
      awk -v a="$avail" -v t="$thr" -v w="$what" -v p="$poll" -v m="$max" 'BEGIN {
        printf "%s: waiting: MemAvailable %.1f GB < %.1f GB (another workload?); checking every %s s, giving up after %s s\n", w, a / 1048576, t / 1048576, p, m }' >&2
      said=$SECONDS
    fi
    # in the background, so a trapped signal interrupts the wait at once; without the lock's fds
    sleep "$poll" 8>&- 9>&- &
    wait $!
  done
}
