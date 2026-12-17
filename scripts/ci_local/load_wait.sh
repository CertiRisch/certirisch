# Sourced (bash): `load_wait WHAT`, the CPU-load wait before a gate starts (lead, 2026-11-26: gate
# 7968e45c started into ~16 busy cores of other work and a 300 s budget timed out; "gates stop
# starting into contention"). The memory twin is scripts/ci_local/mem_wait.sh. Tested by
# scripts/test_gate_merge.sh (gate_merge.sh end to end, with a stub measurement).
#
# gate_merge.sh calls it right after taking the gate lock and the memory wait, before fetching. Why
# under the lock (not before it): everything that would contend for a quiet machine through this
# repository's tools (other gates, run_tests.py, fullsuite.sh, the timing scripts) waits on the same
# lock, so holding it while waiting queues them behind this gate instead of letting one of them
# start the moment the host is quiet and make it busy again; and a wait before the lock could see a
# quiet host, then queue behind another gate for an hour, and start into whatever load is there by
# then, unchecked. The cost: while this gate waits, those runs wait too (they would have waited for
# the gate anyway). Load from outside the lock (other sessions' compiles, the owner's workloads) is
# what the wait is for.
#
# "Load" is the whole host's busy cores (/proc/stat, non-idle jiffies over a window, times the core
# count): before the gate starts there is no container, so all of it is outside the gate, the
# record's "other cores" (scripts/ci_local/host_monitor.py). It includes the calling session's own
# processes: a session must not compile while it starts a gate.
#
# While the mean over GATE_QUIET_WINDOW seconds (default 60) is at or above GATE_QUIET_CORES
# (default 4; 0 turns the wait off) it measures again, printing a message on stderr when it starts
# waiting and every 300 s. After GATE_QUIET_MAX_SECS (default 3600) it stops waiting and returns 0
# anyway, saying so (the record then says "timed out"; rule 12's Busy: yes exception covers what
# follows). Returns 2 on malformed settings or a failed measurement (no silent start). Sets
# LOAD_WAIT_SUMMARY, the record's "Load wait" line (gate_merge.sh passes it to ci_local.sh as
# CI_LOCAL_LOAD_WAIT). RISCH_LOAD_CMD (self-tests only): a command run as `CMD WINDOW` that prints
# the busy cores over that window (one number) instead of the /proc/stat measurement.
#
# Defaults: 4 cores is an eighth of this 32-core host and twice the record's Busy threshold (2 cores
# in 10% of samples): 2 would hold gates for an idle language server or the owner's background
# work; the failed gate saw a mean of 15.9, and gate 925e743a passed at a mean of 4.8 (Busy: yes).
# A 60 s window ignores a short compile. One hour bounds the delay a busy afternoon can cause.
# Capped builds (scripts/build_run.sh, rischbuild.slice; lead, 2026-12-17) are left out: they may run
# beside a gate and are frozen in its timing window, so they must not hold a gate back. Their CPU
# (the slice's cpu.stat usage_usec over the same window) is subtracted. RISCH_BUILD_SLICE_DIR:
# self-tests only.
load_build_usec() {
  local d=${RISCH_BUILD_SLICE_DIR:-/sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service/${RISCH_BUILD_SLICE:-rischbuild.slice}}
  if [ -r "$d/cpu.stat" ]; then awk '$1 == "usage_usec" { print $2 }' "$d/cpu.stat"; else echo 0; fi
}
load_busy_cores() {  # WINDOW: busy cores over WINDOW seconds, from /proc/stat, less capped builds
  local w=$1 a b ua ub
  a=$(head -1 /proc/stat) || return 1
  ua=$(load_build_usec)
  sleep "$w" 8>&- 9>&- &
  wait $! || return 1
  b=$(head -1 /proc/stat) || return 1
  ub=$(load_build_usec)
  awk -v a="$a" -v b="$b" -v n="$(nproc)" -v ua="${ua:-0}" -v ub="${ub:-0}" -v w="$w" 'BEGIN {
    split(a, x, " "); split(b, y, " "); t = 0; i = 0
    for (k = 2; k in y; k++) { d = y[k] - x[k]; t += d; if (k == 5 || k == 6) i += d }
    if (t <= 0 || n !~ /^[0-9]+$/) exit 1
    c = (t - i) / t * n - (ub > ua ? (ub - ua) / 1e6 / w : 0)
    printf "%.1f\n", (c < 0 ? 0 : c) }'
}

load_wait() {
  local what=$1 thr=${GATE_QUIET_CORES:-4} w=${GATE_QUIET_WINDOW:-60} max=${GATE_QUIET_MAX_SECS:-3600}
  local num='^[0-9]+([.][0-9]+)?$' t0 e cores first="" said=-1
  LOAD_WAIT_SUMMARY=""
  if ! [[ $thr =~ $num ]] || ! [[ $w =~ $num ]] || ! [[ $max =~ $num ]]; then
    echo "$what: bad GATE_QUIET_CORES=$thr, GATE_QUIET_WINDOW=$w or GATE_QUIET_MAX_SECS=$max" >&2
    return 2
  fi
  if awk -v t="$thr" 'BEGIN { exit !(t == 0) }'; then
    LOAD_WAIT_SUMMARY="off (GATE_QUIET_CORES=0)"; return 0
  fi
  t0=${EPOCHREALTIME:-$(date +%s.%N)}
  while :; do
    if [ -n "${RISCH_LOAD_CMD:-}" ]; then cores=$($RISCH_LOAD_CMD "$w" 8>&- 9>&-)
    else cores=$(load_busy_cores "$w"); fi
    if [ $? -ne 0 ] || ! [[ $cores =~ $num ]]; then
      echo "$what: cannot measure the host's CPU load (got '${cores:-}'); not starting" >&2
      return 2
    fi
    [ -z "$first" ] && first=$cores
    e=$(awk -v a="$t0" -v b="${EPOCHREALTIME:-$(date +%s.%N)}" 'BEGIN { printf "%.0f", b - a }')
    if awk -v c="$cores" -v t="$thr" 'BEGIN { exit !(c < t) }'; then
      LOAD_WAIT_SUMMARY="waited $e s (busy cores at start $first, at the start of the gate $cores; threshold $thr over $w s)"
      [ "$said" -ge 0 ] && echo "$what: $cores busy cores after $e s of waiting; starting" >&2
      return 0
    fi
    if awk -v e="$e" -v m="$max" 'BEGIN { exit !(e >= m) }'; then
      LOAD_WAIT_SUMMARY="waited $e s, timed out (GATE_QUIET_MAX_SECS=$max): started anyway (busy cores at start $first, at the start of the gate $cores; threshold $thr over $w s)"
      echo "$what: still $cores busy cores after $e s (GATE_QUIET_MAX_SECS=$max); starting anyway" >&2
      return 0
    fi
    if [ "$said" -lt 0 ] || [ $((SECONDS - said)) -ge 300 ]; then
      echo "$what: waiting: $cores busy cores on the host >= $thr (other sessions' work?); measuring every $w s, starting anyway after $max s" >&2
      said=$SECONDS
    fi
  done
}
