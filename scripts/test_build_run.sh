#!/bin/bash
# Self-test of scripts/build_run.sh and scripts/ci_local/timing_window.sh (the interim concurrency
# rule; lead, 2026-12-17), and of load_wait.sh's leaving capped builds out. Host only (systemd --user:
# freezing a slice is the point). Uses its own slice (rischbuildtestPID.slice; no "-": systemd reads a dash in a slice name as nesting) and marker directory,
# never the real rischbuild.slice or ~/scratch/ci-local/timing.d.
#
# Positive cases and negative controls:
#   - usage: no MB, MB 0, MB over 24576, non-numeric MB, no command: exit 2, nothing run
#   - the command runs in the slice, at nice 19, under capped.sh's scope with MB and 8192 MB of swap;
#     the slice has CPUQuota=800%, CPUWeight=idle, MemoryMax=24G
#   - a live gate marker: the build waits (not run within 3 s), says so, and starts when the marker
#     goes; stale markers (dead PID; past deadline; malformed) are removed and do not hold it
#   - freezing: a running build makes no progress while a marker is entered, resumes on leave; with
#     two markers, leaving one keeps the slice frozen (two gates' windows); tw_cleanup thaws a frozen
#     slice with no live marker (a killed gate) and leaves one with a live marker frozen
#   - tw_hold on an inactive slice: no error (no builds, nothing to freeze)
#   - load_wait's load_busy_cores leaves the slice's CPU out (4 busy loops in it: ~4 cores less than
#     the same measurement without the subtraction, taken over the same interval)
set -u
cd "$(dirname "$0")/.."
ROOT=$(pwd)
mkdir -p "$HOME/scratch"
T=$(mktemp -d -p "$HOME/scratch" test_build_run-XXXXXXXX)
export RISCH_BUILD_SLICE="rischbuildtest$$.slice" RISCH_TIMING_DIR="$T/timing.d" RISCH_BUILD_POLL=1
# The user manager's cgroup, where systemd --user puts the test's slice: a fixed path, as load_wait.sh's, not
# derived from this process's own cgroup (under cron that is system.slice/cron.service, which has no user@ part,
# so the slice's cpu.stat was not found and the load-wait case read 0.0; daily runs 66931aec, 61a07829).
CGB=/sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service
FAILS=0 N=0 PIDS=()
ok()  { N=$((N+1)); echo "ok   $1"; }
bad() { N=$((N+1)); FAILS=$((FAILS+1)); echo "FAIL $1: $2"; }
cleanup() {
  local p
  for p in "${PIDS[@]}"; do kill "$p" 2>/dev/null; done
  systemctl --user thaw "$RISCH_BUILD_SLICE" 2>/dev/null
  systemctl --user stop "$RISCH_BUILD_SLICE" 2>/dev/null
}
trap cleanup EXIT
if ! systemctl --user show-environment >/dev/null 2>&1; then
  echo "test_build_run: no systemd user manager here (host-only test): FAILED"; exit 1
fi
. scripts/ci_local/timing_window.sh
. scripts/ci_local/load_wait.sh
BR=scripts/build_run.sh

# --- usage ---
for args in "" "0 -- true" "24577 -- true" "x -- true" "100 --"; do
  rm -f "$T/ran"
  # shellcheck disable=SC2086
  timeout 20 $BR $args >/dev/null 2>&1; rc=$?
  [ "$rc" = 2 ] && [ ! -e "$T/ran" ] && ok "usage '$args': exit 2" || bad "usage '$args'" "rc=$rc"
done

# --- the slice, nice, the scope's caps ---
out=$(timeout 60 $BR 512 -- sh -c 'cg=$(sed -n "s/^0:://p" /proc/self/cgroup); s=/sys/fs/cgroup$(dirname "$cg"); echo "$cg $(nice) $(cat /sys/fs/cgroup$cg/memory.max) $(cat /sys/fs/cgroup$cg/memory.swap.max) $(cat $s/cpu.max | tr " " /) $(cat $s/cpu.idle) $(cat $s/memory.max)"' 2>&1); rc=$?
read -r cg ni mm sm q i m <<<"$out"
[ "$rc" = 0 ] && [[ $cg == */$RISCH_BUILD_SLICE/* ]] && ok "runs in the build slice" || bad "slice" "rc=$rc out=$out"
[ "$ni" = 19 ] && ok "runs at nice 19" || bad "nice" "$ni"
[ "$mm" = $((512 * 1048576)) ] && [ "$sm" = $((8192 * 1048576)) ] && ok "scope: MemoryMax 512 MB, swap 8192 MB" || bad "scope caps" "memory.max=$mm swap.max=$sm"
[ "$q" = "800000/100000" ] && [ "$i" = 1 ] && [ "$m" = $((24 * 1073741824)) ] && ok "slice: CPUQuota=800%, CPUWeight=idle, MemoryMax=24G" \
  || bad "slice limits" "cpu.max=$q cpu.idle=$i memory.max=$m"
timeout 60 $BR 512 -- sh -c 'exit 3' 2>/dev/null; rc=$?
[ "$rc" = 3 ] && ok "the command's status is passed through" || bad "status" "rc=$rc"

# --- gate-like runs are refused (lead, 2026-12-17), by file name, nothing run; stubs, so a broken
# guard cannot start a real gate run; control: another script name runs
mkdir -p "$T/stub"
for n in run_negctl.sh ci_local.sh daily_full.sh other_tool.sh; do printf '#!/bin/sh\ntouch "%s/ran-%s"\n' "$T" "$n" >"$T/stub/$n"; chmod +x "$T/stub/$n"; done
for n in run_negctl.sh ci_local.sh daily_full.sh; do
  for form in "$T/stub/$n" "bash $T/stub/$n"; do
    rm -f "$T/ran-$n"
    # shellcheck disable=SC2086
    timeout 20 $BR 512 -- $form 2>"$T/err"; rc=$?
    [ "$rc" = 2 ] && [ ! -e "$T/ran-$n" ] && grep -q "refuses $n" "$T/err" && ok "refuses $form" || bad "refuses $form" "rc=$rc err=$(cat "$T/err")"
  done
done
rm -f "$T/ran-other_tool.sh"; timeout 60 $BR 512 -- "$T/stub/other_tool.sh" 2>/dev/null; rc=$?
[ "$rc" = 0 ] && [ -e "$T/ran-other_tool.sh" ] && ok "runs another script (control)" || bad "other script" "rc=$rc"

# --- markers: a live one holds a new build; stale ones do not ---
sleep 600 & holder=$!; PIDS+=("$holder")
mkdir -p "$RISCH_TIMING_DIR"
echo "$holder $(( $(date +%s) + 600 )) $(date +%s)" >"$RISCH_TIMING_DIR/gateA"
rm -f "$T/ran"
timeout 3 $BR 512 -- touch "$T/ran" 2>"$T/err"
[ ! -e "$T/ran" ] && grep -q "waiting: a gate's timing window (gateA)" "$T/err" && ok "a live marker: the build waits and says so" \
  || bad "live marker" "ran=$([ -e "$T/ran" ] && echo yes) err=$(cat "$T/err")"
$BR 512 -- touch "$T/ran" 2>"$T/err" & b=$!; PIDS+=("$b")
sleep 2; rm -f "$RISCH_TIMING_DIR/gateA"
for _ in $(seq 30); do [ -e "$T/ran" ] && break; sleep 0.5; done
wait "$b"
[ -e "$T/ran" ] && grep -q "the timing window has ended: starting" "$T/err" && ok "the build starts when the marker goes" \
  || bad "marker gone" "err=$(cat "$T/err")"
sleep 0.1 & dead=$!; wait "$dead"
for kind in dead-pid past-deadline malformed; do
  case $kind in
    dead-pid) echo "$dead $(( $(date +%s) + 600 )) 0" ;;
    past-deadline) echo "$holder $(( $(date +%s) - 1 )) 0" ;;
    malformed) echo "not a marker" ;;
  esac >"$RISCH_TIMING_DIR/stale-$kind"
  rm -f "$T/ran"
  timeout 20 $BR 512 -- touch "$T/ran" 2>"$T/err"
  [ -e "$T/ran" ] && [ ! -e "$RISCH_TIMING_DIR/stale-$kind" ] && grep -q "removed stale marker stale-$kind" "$T/err" \
    && ok "a stale marker ($kind) is removed and does not hold the build" || bad "stale $kind" "err=$(cat "$T/err")"
done

# --- freezing a running build ---
: >"$T/ticks"
$BR 512 -- sh -c 'while :; do date +%s.%N >>"$0"; sleep 0.2; done' "$T/ticks" 2>/dev/null & b=$!; PIDS+=("$b")
for _ in $(seq 50); do [ -s "$T/ticks" ] && break; sleep 0.2; done
tw_enter gateA "$holder" $(( $(date +%s) + 600 )) 2>"$T/err"
sleep 0.5; n1=$(wc -l <"$T/ticks"); sleep 3; n2=$(wc -l <"$T/ticks")
[ "$(tw_state)" = frozen ] && [ "$n1" = "$n2" ] && ok "entered: the running build is frozen (no progress in 3 s)" \
  || bad "freeze" "state=$(tw_state) ticks $n1 -> $n2 err=$(cat "$T/err")"
# control: the same 3 s unfrozen make progress (below, after leave)
tw_enter gateB "$holder" $(( $(date +%s) + 600 ))
tw_leave gateA
sleep 1; n1=$(wc -l <"$T/ticks"); sleep 2; n2=$(wc -l <"$T/ticks")
[ "$(tw_state)" = frozen ] && [ "$n1" = "$n2" ] && ok "two windows: leaving one keeps the slice frozen" || bad "two windows" "state=$(tw_state) ticks $n1 -> $n2"
tw_leave gateB
sleep 1; n1=$(wc -l <"$T/ticks"); sleep 2; n2=$(wc -l <"$T/ticks")
[ "$(tw_state)" = running ] && [ "$n2" -gt "$n1" ] && ok "left: thawed, the build progresses again (control)" || bad "thaw" "state=$(tw_state) ticks $n1 -> $n2"
# a killed gate: frozen with no marker -> tw_cleanup thaws; with a live marker it stays frozen
systemctl --user freeze "$RISCH_BUILD_SLICE"
echo "$holder $(( $(date +%s) + 600 )) 0" >"$RISCH_TIMING_DIR/gateC"
tw_cleanup 2>"$T/err"
[ "$(tw_state)" = frozen ] && ok "cleanup with a live marker: stays frozen (control)" || bad "cleanup live" "state=$(tw_state)"
rm -f "$RISCH_TIMING_DIR/gateC"
tw_cleanup 2>"$T/err"
[ "$(tw_state)" = running ] && grep -q "no live gate marker: thawing" "$T/err" && ok "cleanup: a frozen slice with no live marker is thawed" \
  || bad "cleanup stale" "state=$(tw_state) err=$(cat "$T/err")"
# a build started while the slice is frozen by a live marker waits (not frozen half-started)
kill "$b" 2>/dev/null; wait "$b" 2>/dev/null
# tw_hold on an inactive slice
RISCH_BUILD_SLICE="rischbuildnone$$.slice" bash -c '. scripts/ci_local/timing_window.sh; tw_hold' 2>"$T/err"; rc=$?
[ "$rc" = 0 ] && ok "tw_hold on an inactive slice: no error" || bad "tw_hold inactive" "rc=$rc err=$(cat "$T/err")"

# --- load_wait leaves capped builds out: the subtraction equals the slice's own CPU over the same
# interval (measured, not assumed: on a busy host an idle-weight slice gets fewer cores than its
# loops want; 2026-12-17, a fixed "about 4 cores" check failed at 2.5 under load) ---
$BR 512 -- sh -c 'for j in 1 2 3 4; do timeout 12 sh -c "while :; do :; done" & done; wait' 2>/dev/null & b=$!; PIDS+=("$b")
sleep 2
SLD="$CGB/$RISCH_BUILD_SLICE"
u0=$(awk '$1 == "usage_usec" { print $2 }' "$SLD/cpu.stat" 2>/dev/null)
(load_busy_cores 6 >"$T/with") &
w1=$!
(RISCH_BUILD_SLICE_DIR=/nonexistent load_busy_cores 6 >"$T/without") &
w2=$!
wait "$w1" "$w2"
u1=$(awk '$1 == "usage_usec" { print $2 }' "$SLD/cpu.stat" 2>/dev/null)
wait "$b"
if [ -z "$u0" ] || [ -z "$u1" ]; then
  bad "load wait subtraction" "cannot read $SLD/cpu.stat (u0='$u0' u1='$u1')"
else
d=$(awk -v a="$(cat "$T/without")" -v b="$(cat "$T/with")" 'BEGIN { printf "%.1f", a - b }')
used=$(awk -v a="${u0:-0}" -v b="${u1:-0}" 'BEGIN { printf "%.1f", (b - a) / 1e6 / 6 }')
awk -v d="$d" -v u="$used" 'BEGIN { exit !(u >= 0.5 && d - u < 0.8 && u - d < 0.8) }' \
  && ok "load wait: the slice's CPU is left out (difference $d cores; the slice used $used)" \
  || bad "load wait subtraction" "with $(cat "$T/with"), without $(cat "$T/without"), difference $d, slice used $used"
fi

kill "$holder" 2>/dev/null
if [ "$FAILS" = 0 ]; then echo "test_build_run: all $N cases ok"; rm -rf "$T"; exit 0
else echo "test_build_run: $FAILS of $N FAILED (kept $T)"; exit 1; fi
