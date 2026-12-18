#!/bin/bash
# Self-test of scripts/heavy_run.sh (lead, 2026-11-28): runs only when the gate lock is free, at
# nice 19, never holding the lock; refuses (exit 75, nothing run) when the lock is held. With
# --light (lead, 2026-12-08, signed off): runs even while the lock is held, in rischlight.slice
# (2 CPUs in all, CPUWeight=idle); heavy jobs run in rischbg.slice (CPUWeight=idle).
# And of scripts/heavy_pause.sh (lead, 2026-12-07): between batches, returns at once when the lock
# is free, waits while it is held without ever holding it, gives up after --max-wait (exit 75).
# Usage: scripts/test_heavy_run.sh   (from anywhere)
# Uses its own lock under a temporary $HOME, never the real gate lock.
set -u
HR="$(cd "$(dirname "$0")" && pwd)/heavy_run.sh"
mkdir -p "$HOME/scratch"
T=$(mktemp -d -p "$HOME/scratch" test_heavy_run-XXXXXXXX)
FH="$T/home"                       # the fake $HOME heavy_run.sh sees
mkdir -p "$FH/scratch/ci-local"
LOCK="$FH/scratch/ci-local/lock"
: >"$LOCK"
FAILS=0 N=0 HOLDER=
ok()  { N=$((N+1)); echo "ok   $1"; }
bad() { N=$((N+1)); FAILS=$((FAILS+1)); echo "FAIL $1: $2"; }
# never leave a holder behind, whatever happens (it would keep the fake lock and outlive the test)
trap '[ -n "$HOLDER" ] && kill_tree "$HOLDER"' EXIT

# run ARGS...: heavy_run.sh with the fake HOME, bounded at 20 s (a heavy_run that waited for the
# lock instead of refusing would otherwise hang the test); sets RC, OUT, ERR
run() {
  HOME="$FH" timeout 20 "$HR" "$@" >"$T/out" 2>"$T/err"; RC=$?
  OUT=$(cat "$T/out"); ERR=$(cat "$T/err")
}
# hold MODE STYLE: STYLE direct (flock's own child holds it) or inherited (a grandchild inherits
# the fd, as a gate's runner children do). Waits until the holder reports it has the lock.
hold() {
  rm -f "$T/ready"
  if [ "$2" = direct ]; then
    flock "$1" "$LOCK" sh -c 'touch "$0"; exec sleep 300' "$T/ready" & HOLDER=$!
  else
    flock "$1" "$LOCK" sh -c 'touch "$0"; sleep 300 & wait' "$T/ready" & HOLDER=$!
  fi
  for _ in $(seq 300); do [ -e "$T/ready" ] && return 0; sleep 0.1; done
  echo "test_heavy_run: could not take the fake lock"; release; exit 1
}
# kill_tree PID: this test's own holder and its descendants, by PID (CLAUDE.md rule 11)
kill_tree() { local c; for c in $(ps -o pid= --ppid "$1" 2>/dev/null); do kill_tree "$c"; done; kill "$1" 2>/dev/null; }
release() {
  kill_tree "$HOLDER"; wait "$HOLDER" 2>/dev/null; HOLDER=
  for _ in $(seq 300); do flock -n "$LOCK" true 2>/dev/null && return 0; sleep 0.1; done
  echo "test_heavy_run: the fake lock is still held after release"; exit 1
}

# Where there is no systemd user manager (the gate's container: no systemd at all), heavy_run.sh
# refuses every job, exit 2, nothing run (checked first, below). The lock logic is then tested with
# pass-through stubs on PATH: systemctl succeeds, systemd-run runs what follows its `--`. The cases
# that read real cgroups (slices, limits, quota, capped.sh nesting) are host-only: they print "skip"
# lines, not "ok", and run wherever a user manager exists (the host self-test run after every change
# to these scripts; CLAUDE.md rule 12). (Gate d3659f2e, 2026-12-08, failed 24 of 56 cases without
# this.)
SKIPS=0
# skip NAME: allowed only where there is no user manager (lead, 2026-12-08); on a host with one, a
# skip is a failure, so the host run always covers the host-only cases
skip() {
  if [ "$SD" = yes ]; then bad "$1" "skipped although a systemd user manager exists"
  else SKIPS=$((SKIPS+1)); echo "skip $1 (no systemd user manager here: host-only)"; fi
}
# RISCH_TEST_FORCE_SKIP (self-check of the rule above only): call skip once on a host with a manager
if systemctl --user show-environment >/dev/null 2>&1; then
  SD=yes
  [ -n "${RISCH_TEST_FORCE_SKIP:-}" ] && skip "forced skip (RISCH_TEST_FORCE_SKIP)"
else
  SD=no
  rm -f "$T/marker"
  HOME="$FH" timeout 20 "$HR" touch "$T/marker" >"$T/out" 2>"$T/err"; RC=$?
  [ "$RC" = 2 ] && [ ! -e "$T/marker" ] && ok "no user manager: the real heavy_run.sh refuses, exit 2, nothing run" \
    || bad "no user manager: refusal" "rc=$RC err=$(cat "$T/err")"
  HOME="$FH" timeout 20 "$HR" --light touch "$T/marker" >"$T/out" 2>"$T/err"; RC=$?
  [ "$RC" = 2 ] && [ ! -e "$T/marker" ] && ok "no user manager: --light refuses too, exit 2, nothing run" \
    || bad "no user manager: --light refusal" "rc=$RC err=$(cat "$T/err")"
  mkdir -p "$T/nosd"
  printf '#!/bin/sh\nexit 0\n' >"$T/nosd/systemctl"
  printf '#!/bin/sh\nwhile [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done\n[ "$#" -gt 0 ] && shift\nexec "$@"\n' >"$T/nosd/systemd-run"
  chmod +x "$T/nosd/systemctl" "$T/nosd/systemd-run"
  export PATH="$T/nosd:$PATH"
fi

# --- positive controls: lock free ---
run echo hello
[ "$RC" = 0 ] && [ "$OUT" = hello ] && ok "free: runs the command" || bad "free: runs" "rc=$RC out=$OUT err=$ERR"

run sh -c 'exit 3'
[ "$RC" = 3 ] && ok "free: the command's exit status is passed through" || bad "free: status" "rc=$RC"

run nice
[ "$RC" = 0 ] && [ "$OUT" = 19 ] && ok "free: runs at nice 19" || bad "free: nice" "rc=$RC out=$OUT"

run printf '[%s]' -n 'a b' -- ''
[ "$RC" = 0 ] && [ "$OUT" = '[-n][a b][--][]' ] && ok "free: arguments passed verbatim" \
  || bad "free: arguments" "rc=$RC out=$OUT"

run flock -n "$LOCK" true
[ "$RC" = 0 ] && ok "free: the job runs without holding the lock" || bad "free: lock held during job" "rc=$RC err=$ERR"

# --- negative controls: lock held ---
for mode in -x; do
  for style in direct inherited; do
    hold "$mode" "$style"
    rm -f "$T/marker"; s=$(date +%s)
    run touch "$T/marker"
    e=$(( $(date +%s) - s ))
    if [ "$RC" = 75 ] && [ ! -e "$T/marker" ] && [ "$e" -lt 5 ] && grep -q "is held" "$T/err"; then
      ok "held ($mode, $style): refuses at once, exit 75, nothing run"
    else bad "held ($mode, $style)" "rc=$RC marker=$([ -e "$T/marker" ] && echo yes || echo no) ${e}s err=$ERR"; fi
    release
  done
done

# --- the test is a shared lock (lead, 2026-12-07): another check never refuses it ---
# a check in progress holds the lock shared; with it held (directly, or by an inherited fd), a run
# still starts
for style in direct inherited; do
  hold -s "$style"
  rm -f "$T/marker"
  run touch "$T/marker"
  [ "$RC" = 0 ] && [ -e "$T/marker" ] && ok "shared holder ($style; another check): runs, not refused" \
    || bad "shared holder ($style)" "rc=$RC err=$ERR"
  release
done
# two simultaneous checks both succeed: while a third check holds the lock shared, two heavy runs
# started together both run
hold -s direct
rm -f "$T/m1" "$T/m2"
( HOME="$FH" timeout 20 "$HR" touch "$T/m1"; echo $? >"$T/r1" ) & A1=$!
( HOME="$FH" timeout 20 "$HR" touch "$T/m2"; echo $? >"$T/r2" ) & A2=$!
wait "$A1" "$A2"
[ "$(cat "$T/r1")" = 0 ] && [ "$(cat "$T/r2")" = 0 ] && [ -e "$T/m1" ] && [ -e "$T/m2" ] \
  && ok "simultaneous checks: two heavy runs started together (a third check holding it) both run" \
  || bad "simultaneous checks" "rc=$(cat "$T/r1"),$(cat "$T/r2")"
release
# a check still refuses while the lock is held exclusively (as every gate and lock taker holds it),
# here through an inherited fd
hold -x inherited
rm -f "$T/marker"
run touch "$T/marker"
[ "$RC" = 75 ] && [ ! -e "$T/marker" ] && ok "exclusive holder (a gate): still refused, exit 75" \
  || bad "exclusive holder" "rc=$RC"
release

# --- adversarial: option injection into nice ---
run -n 0 sh -c nice
if [ "$RC" != 0 ] && [ "$OUT" != 0 ]; then ok "forgery: '-n 0 CMD' does not lower the niceness (not run)"
else bad "forgery: -n 0" "rc=$RC out=$OUT"; fi

# --- usage and lock errors ---
run
[ "$RC" = 2 ] && ok "no command: exit 2" || bad "no command" "rc=$RC"

mv "$LOCK" "$LOCK.away"; rm -f "$T/marker"
run touch "$T/marker"
[ "$RC" = 2 ] && [ ! -e "$T/marker" ] && [ ! -e "$LOCK" ] && ok "missing lock file: exit 2, not run, not created" \
  || bad "missing lock" "rc=$RC created=$([ -e "$LOCK" ] && echo yes || echo no)"
rm -f "$LOCK"; mv "$LOCK.away" "$LOCK"

if [ "$(id -u)" != 0 ]; then
  chmod 000 "$LOCK"; rm -f "$T/marker"
  run touch "$T/marker"
  [ "$RC" = 2 ] && [ ! -e "$T/marker" ] && ok "unopenable lock: exit 2 (not 'held'), not run" || bad "unopenable lock" "rc=$RC err=$ERR"
  chmod 644 "$LOCK"
else
  echo "note unopenable-lock case not run as root (permissions do not apply)"
fi

# --- the negative controls are not vacuous: after release the same command runs ---
rm -f "$T/marker"
run touch "$T/marker"
[ "$RC" = 0 ] && [ -e "$T/marker" ] && ok "released: the refused command now runs" || bad "released" "rc=$RC"

# ===== scripts/heavy_pause.sh: the check between batches (lead, 2026-12-07) =====
HP="$(cd "$(dirname "$0")" && pwd)/heavy_pause.sh"
# All heavy_pause cases are behavioural: they wait for observed states (the pauser's "pausing" line,
# a gate's blocked flock in /proc/locks) rather than fixed sleeps, and check ordering, with time
# bounds of 10 s or more, so a busy host slows them but does not fail them (lead, 2026-12-07).
# prun ARGS...: heavy_pause.sh with the fake HOME, bounded at 60 s; sets RC, OUT, ERR, EL (seconds)
prun() {
  local s; s=$(date +%s.%N)
  HOME="$FH" timeout 60 "$HP" "$@" >"$T/out" 2>"$T/err"; RC=$?
  EL=$(awk -v s="$s" -v e="$(date +%s.%N)" 'BEGIN { printf "%.1f", e - s }')
  OUT=$(cat "$T/out"); ERR=$(cat "$T/err")
}
lt() { awk -v a="$1" -v b="$2" 'BEGIN { exit !(a < b) }'; }
now() { date +%s.%N; }
# wait_text FILE TEXT: until FILE contains TEXT, at most 30 s; 1 if it never does
wait_text() { for _ in $(seq 300); do grep -q "$2" "$1" 2>/dev/null && return 0; sleep 0.1; done; return 1; }
# wait_blocked: until some process is blocked waiting for the fake lock (a "->" line in /proc/locks
# for its inode), at most 30 s
INO=$(stat -c %i "$LOCK")
wait_blocked() { for _ in $(seq 300); do grep -q -- "-> FLOCK .*:$INO " /proc/locks && return 0; sleep 0.1; done; return 1; }
# bg_pause ARGS...: a pauser in the background (stderr to $T/perr; "rc time" to $T/pdone when it
# returns); sets PP
bg_pause() {
  rm -f "$T/perr" "$T/pdone"
  ( HOME="$FH" timeout 60 "$HP" "$@" 2>"$T/perr"; echo "$? $(now)" >"$T/pdone" ) & PP=$!
}
# drop_holder: kill the holder without waiting for the lock to come free (release() waits, which
# would absorb a hold by the pauser)
drop_holder() { kill_tree "$HOLDER"; wait "$HOLDER" 2>/dev/null; HOLDER=; }

prun --poll 0.1
[ "$RC" = 0 ] && [ -z "$ERR$OUT" ] && lt "$EL" 10 && ok "pause, free: returns 0 within 10 s, silently" \
  || bad "pause, free" "rc=$RC ${EL}s err=$ERR"

# a shared holder (another check, or another pauser testing) never makes it pause
hold -s direct
prun --poll 0.1
[ "$RC" = 0 ] && [ -z "$ERR" ] && lt "$EL" 10 && ok "pause, shared holder (another check): returns 0 without pausing" \
  || bad "pause, shared holder" "rc=$RC ${EL}s err=$ERR"
release

for style in direct inherited; do
  hold -x "$style"
  bg_pause --poll 0.2
  if wait_text "$T/perr" pausing; then
    rel=$(now); drop_holder; wait "$PP"; read -r prc pt <"$T/pdone"
    if [ "$prc" = 0 ] && ! lt "$pt" "$rel" && grep -q "free after" "$T/perr"; then
      ok "pause, held ($style): pauses, and returns 0 only after the release"
    else bad "pause, held ($style)" "rc=$prc at $pt, released $rel, err=$(cat "$T/perr")"; fi
  else bad "pause, held ($style)" "no 'pausing' line within 30 s"; drop_holder; wait "$PP"; fi
done

hold -x inherited
prun --poll 0.2 --max-wait 2
if [ "$RC" = 75 ] && ! lt "$EL" 2 && lt "$EL" 30 && grep -q "giving up" "$T/err" && ! flock -n "$LOCK" true; then
  ok "pause, held (-x): --max-wait 2 gives up with 75, not before 2 s (${EL}s); the holder keeps the lock"
else bad "pause, max-wait" "rc=$RC ${EL}s err=$ERR"; fi
release

# a gate blocked on the lock gets it within 10 s of its release while a pauser polls, and the
# pauser does not resume while the gate holds it
hold -x direct
rm -f "$T/gate_got" "$T/gate_done"
flock -x "$LOCK" sh -c 'date +%s.%N >"$0"; sleep 3; date +%s.%N >"$1"' "$T/gate_got" "$T/gate_done" & GP=$!
if wait_blocked; then
  bg_pause --poll 0.2
  if wait_text "$T/perr" pausing; then
    rel=$(now); drop_holder; wait "$GP"; wait "$PP"
    got=$(cat "$T/gate_got" 2>/dev/null); gd=$(cat "$T/gate_done" 2>/dev/null); read -r prc pt <"$T/pdone"
    if [ -n "$got" ] && [ -n "$gd" ] && lt "$(awk -v a="$got" -v b="$rel" 'BEGIN { print a - b }')" 10 \
       && [ "$prc" = 0 ] && { lt "$pt" "$got" || ! lt "$pt" "$gd"; }; then
      ok "pause vs a waiting gate: the gate takes the lock within 10 s of its release; the pauser does not resume while the gate holds it"
    else bad "pause vs gate" "got=$got rel=$rel done=$gd pauser=$prc@$pt"; fi
  else bad "pause vs gate" "no 'pausing' line within 30 s"; drop_holder; wait "$GP"; wait "$PP"; fi
else bad "pause vs gate" "the gate's flock never blocked on the lock"; drop_holder; wait "$GP"; fi

# the pauser never holds the lock itself: pausing with a 15 s poll, after the holder releases it,
# 10 probes over the next second find it free (a pauser that slept holding the lock would hold it
# for 15 s and block them all)
hold -x direct
bg_pause --poll 15
if wait_text "$T/perr" pausing; then
  drop_holder; sleep 1
  free=0
  for _ in $(seq 10); do flock -n "$LOCK" true && free=$((free+1)); sleep 0.1; done
  kill_tree "$PP"; wait "$PP" 2>/dev/null
  [ "$free" -ge 8 ] && ok "pause: never holds the lock while pausing ($free of 10 probes free)" \
    || bad "pause: holds the lock" "free probes $free of 10"
else bad "pause: never holds" "no 'pausing' line within 30 s"; drop_holder; kill_tree "$PP"; wait "$PP" 2>/dev/null; fi
for _ in $(seq 300); do flock -n "$LOCK" true && break; sleep 0.1; done

# end to end: a 3-batch loop; a gate takes the lock after batch 1 starts and holds it 3 s; batch 2
# starts only after the gate releases it, and all 3 batches run
rm -f "$T/batches" "$T/gate_done" "$T/ready"
for b in 1 2 3; do
  HOME="$FH" timeout 60 "$HP" --poll 0.2 2>/dev/null || { echo "pause failed" >>"$T/batches"; break; }
  echo "$b $(now)" >>"$T/batches"
  if [ "$b" = 1 ]; then
    flock -x "$LOCK" sh -c 'touch "$0"; sleep 3; date +%s.%N >"$1"' "$T/ready" "$T/gate_done" & GP=$!
    for _ in $(seq 300); do [ -e "$T/ready" ] && break; sleep 0.1; done
  fi
done
wait "$GP"
b2=$(awk '$1 == 2 { print $2 }' "$T/batches"); gd=$(cat "$T/gate_done" 2>/dev/null)
if [ "$(wc -l <"$T/batches")" = 3 ] && [ -n "$b2" ] && [ -n "$gd" ] && ! lt "$b2" "$gd"; then
  ok "pause, batch loop: batch 2 starts after the gate releases the lock; all 3 batches run"
else bad "pause, batch loop" "batches=$(tr '\n' ' ' <"$T/batches") gate_done=$gd"; fi

prun --poll 0.1
[ "$RC" = 0 ] && flock -n "$LOCK" true && ok "pause: does not hold the lock after returning" || bad "pause: after" "rc=$RC"

for args in "--poll 0" "--poll x" "--poll" "--max-wait -1" "--max-wait 1.5" "--bogus" "extra"; do
  # shellcheck disable=SC2086
  prun $args
  [ "$RC" = 2 ] && ok "pause, usage error '$args': exit 2" || bad "pause, usage '$args'" "rc=$RC"
done

mv "$LOCK" "$LOCK.away"
prun --poll 0.1
[ "$RC" = 2 ] && [ ! -e "$LOCK" ] && ok "pause, missing lock file: exit 2, not created" \
  || bad "pause, missing lock" "rc=$RC created=$([ -e "$LOCK" ] && echo yes || echo no)"
rm -f "$LOCK"; mv "$LOCK.away" "$LOCK"

if [ "$(id -u)" != 0 ]; then
  chmod 000 "$LOCK"
  prun --poll 0.1
  [ "$RC" = 2 ] && grep -q "cannot test" "$T/err" && ok "pause, unopenable lock: exit 2 (not a pause, not 'free')" \
    || bad "pause, unopenable lock" "rc=$RC err=$ERR"
  chmod 644 "$LOCK"
else
  echo "note pause unopenable-lock case not run as root (permissions do not apply)"
fi

# --- --light (lead, 2026-12-08, signed off): runs even while the lock is held, nice 19, in
# rischlight.slice (slice-wide CPUQuota=200%, CPUWeight=idle); capped.sh inside keeps to the slice ---
CGB=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup | sed 's#\(/user@[0-9]*\.service\)/.*#\1#')
run --light echo hello
[ "$RC" = 0 ] && [ "$OUT" = hello ] && ok "light: runs the command" || bad "light: runs" "rc=$RC out=$OUT err=$ERR"
run --light sh -c 'exit 3'
[ "$RC" = 3 ] && ok "light: the command's exit status is passed through" || bad "light: status" "rc=$RC"
run --light nice
[ "$RC" = 0 ] && [ "$OUT" = 19 ] && ok "light: runs at nice 19" || bad "light: nice" "rc=$RC out=$OUT"
run --light printf '[%s]' -n 'a b' -- '' --light
[ "$RC" = 0 ] && [ "$OUT" = '[-n][a b][--][][--light]' ] && ok "light: arguments passed verbatim" \
  || bad "light: arguments" "rc=$RC out=$OUT"
if [ "$SD" = yes ]; then
  # the slice's swap setting is a runtime property that outlives the job: reset it first, so the
  # check below sees what this run of heavy_run.sh set (not a value left by an earlier run)
  systemctl --user set-property --runtime rischlight.slice MemorySwapMax=infinity
  run --light cat /proc/self/cgroup
  case $OUT in */rischlight.slice/*) ok "light: the job is in rischlight.slice";; *) bad "light: slice" "rc=$RC out=$OUT";; esac
  q=$(cat "$CGB/rischlight.slice/cpu.max" 2>/dev/null); i=$(cat "$CGB/rischlight.slice/cpu.idle" 2>/dev/null)
  [ "$q" = "200000 100000" ] && [ "$i" = 1 ] && ok "light: the slice has CPUQuota=200% and CPUWeight=idle" \
    || bad "light: slice limits" "cpu.max=$q cpu.idle=$i"
  w=$(cat "$CGB/rischlight.slice/memory.swap.max" 2>/dev/null)
  [ "$w" = 0 ] && ok "light: the slice has no swap (MemorySwapMax=0)" || bad "light: swap" "memory.swap.max=$w"
  CAP="$(dirname "$HR")/capped.sh"
  run --light "$CAP" 512 -- cat /proc/self/cgroup
  case $OUT in */rischlight.slice/*) ok "light: capped.sh inside the job stays in the slice";; *) bad "light: capped.sh slice" "rc=$RC out=$OUT err=$ERR";; esac
  # control: capped.sh outside a light job goes to systemd's default slice (the case above is not vacuous)
  OUT=$(env -u CAPPED_SLICE "$CAP" 512 -- cat /proc/self/cgroup)
  case $OUT in */rischlight.slice/*) bad "capped.sh alone: slice" "out=$OUT";; *) ok "capped.sh alone is not in rischlight.slice (control)";; esac
  # the quota binds: 4 busy loops for 3 s get at most ~2 CPUs (6 CPU-seconds), not ~4 (12)
  # usage is the slice's cumulative total: compare with a reading taken just before
  u1=$(awk '/usage_usec/ {print $2}' "$CGB/rischlight.slice/cpu.stat" 2>/dev/null)
  run --light sh -c 'for j in 1 2 3 4; do timeout 3 sh -c "while :; do :; done" & done; wait'
  u2=$(awk '/usage_usec/ {print $2}' "$CGB/rischlight.slice/cpu.stat" 2>/dev/null)
  used=$(( (u2 - u1) / 1000000 ))
  [ "$RC" = 0 ] && [ "$used" -le 7 ] && [ "$used" -ge 4 ] && ok "light: 4 busy loops for 3 s use ${used} CPU-s (quota 2 CPUs)" \
    || bad "light: quota" "rc=$RC used=${used}s"
else
  for c in 'light: slice' 'light: slice limits' 'light: swap' 'light: capped.sh slice' 'capped.sh alone (control)' 'light: quota'; do skip "$c"; done
fi
# the point of --light: it runs while the lock is held, exclusively, directly or inherited
for style in direct inherited; do
  hold -x "$style"
  rm -f "$T/marker"
  run --light touch "$T/marker"
  [ "$RC" = 0 ] && [ -e "$T/marker" ] && ok "light, held ($style): runs anyway" || bad "light, held ($style)" "rc=$RC err=$ERR"
  # control: without --light the same command is refused under the same holder
  rm -f "$T/marker"; run touch "$T/marker"
  [ "$RC" = 75 ] && [ ! -e "$T/marker" ] && ok "heavy, held ($style): still refused (control)" || bad "heavy, held ($style)" "rc=$RC"
  release
done
# --light refuses builds and the negative-control script (lead, 2026-12-17), nothing run, exit 2,
# pointing to build_run.sh / heavy mode; controls: a single-file check and other commands that
# merely contain the words run (the guard is not a blanket refusal)
# a stub `lake` first on PATH: if the guard ever failed, a refused command must not start a real,
# uncapped build (2026-12-17: a mutant with the guard disabled did, in this worktree, for 20 s)
mkdir -p "$T/fakelake"; printf '#!/bin/sh\necho "stub lake $*"; exit 3\n' >"$T/fakelake/lake"; chmod +x "$T/fakelake/lake"
# likewise a stub run_negctl.sh (the guard matches the file name): a broken guard must not start the
# real one (two gate runs). Each mutant of the guard was checked: the lake-build branch disabled, the 6
# lake cases fail; the run_negctl branch disabled, its 2 cases fail (2026-12-17).
cp "$T/fakelake/lake" "$T/fakelake/run_negctl.sh"
L=lake  # through a variable: scripts/test_lean_caps.py reads literal command lines
for cmd in "$L build" "scripts/capped.sh 16384 -- $L build Risch.Foo" "$L build certirisch" \
           "bash -c 'cd x && $L build'" "sh -c '$L  build Risch'" "$T/fakelake/$L build" \
           "$T/fakelake/run_negctl.sh abc" "bash $T/fakelake/run_negctl.sh abc"; do
  rm -f "$T/marker"
  eval "set -- $cmd"
  PATH="$T/fakelake:$PATH" run --light "$@"  # refused before running; had it run: the stub, exit 3
  if [ "$RC" = 2 ] && grep -q "refuses" <<<"$ERR" && grep -qE "build_run.sh|heavy mode" <<<"$ERR"; then ok "light refuses: $cmd"
  else bad "light refuses: $cmd" "rc=$RC err=$ERR"; fi
done
for cmd in "echo $L build" "echo $L env lean Test/X.lean" "echo lakebuild" "echo blake builder"; do
  eval "set -- $cmd"
  run --light "$@"
  case $cmd in
    "echo $L build") [ "$RC" = 2 ] && ok "light refuses an echoed '$L build' too (adjacent words: conservative)" || bad "echo $L build" "rc=$RC" ;;
    "echo $L env lean"*) if [ "$RC" = 0 ]; then ok "light allows a single-file check's command line (control)"; else bad "single-file command line refused" "rc=$RC err=$ERR"; fi ;;
    *) [ "$RC" = 0 ] && ok "light allows '$cmd' (control)" || bad "light '$cmd'" "rc=$RC err=$ERR" ;;
  esac
done
# usage and failures: nothing runs
run --light
[ "$RC" = 2 ] && ok "light, no command: exit 2" || bad "light, no command" "rc=$RC"
run --light -n 0 touch "$T/marker"
[ "$RC" != 0 ] && [ ! -e "$T/marker" ] && ok "light: option injection into nice runs nothing (rc=$RC)" || bad "light: injection" "rc=$RC"
mkdir -p "$T/stub"
printf '#!/bin/sh\nexit 1\n' >"$T/stub/systemctl"; printf '#!/bin/sh\nexit 1\n' >"$T/stub/systemd-run"
chmod +x "$T/stub/systemctl" "$T/stub/systemd-run"
rm -f "$T/marker"
HOME="$FH" PATH="$T/stub:$PATH" timeout 20 "$HR" --light touch "$T/marker" >"$T/out" 2>"$T/err"; RC=$?
[ "$RC" = 2 ] && [ ! -e "$T/marker" ] && grep -q "cannot set" "$T/err" && ok "light: slice setting fails: exit 2, not run" \
  || bad "light: systemctl fails" "rc=$RC err=$(cat "$T/err")"
rm "$T/stub/systemctl"
HOME="$FH" PATH="$T/stub:$PATH" timeout 20 "$HR" --light touch "$T/marker" >"$T/out" 2>"$T/err"; RC=$?
[ "$RC" != 0 ] && [ ! -e "$T/marker" ] && ok "light: systemd-run fails: nonzero ($RC), not run" || bad "light: systemd-run fails" "rc=$RC"
# heavy jobs: rischbg.slice at CPUWeight=idle (no quota), capped.sh inside stays there
if [ "$SD" = yes ]; then
  systemctl --user set-property --runtime rischbg.slice MemorySwapMax=infinity  # as for the light slice
  run cat /proc/self/cgroup
  case $OUT in */rischbg.slice/*) ok "heavy: the job is in rischbg.slice";; *) bad "heavy: slice" "rc=$RC out=$OUT";; esac
  i=$(cat "$CGB/rischbg.slice/cpu.idle" 2>/dev/null); q=$(cat "$CGB/rischbg.slice/cpu.max" 2>/dev/null)
  [ "$i" = 1 ] && [ "$q" = "max 100000" ] && ok "heavy: the slice has CPUWeight=idle and no quota" || bad "heavy: slice limits" "cpu.idle=$i cpu.max=$q"
  w=$(cat "$CGB/rischbg.slice/memory.swap.max" 2>/dev/null)
  [ "$w" = 0 ] && ok "heavy: the slice has no swap (MemorySwapMax=0)" || bad "heavy: swap" "memory.swap.max=$w"
  # control for the light quota case: the same 4 loops in rischbg.slice (no quota) use about 4 CPUs
  u1=$(awk '/usage_usec/ {print $2}' "$CGB/rischbg.slice/cpu.stat" 2>/dev/null)
  run sh -c 'for j in 1 2 3 4; do timeout 3 sh -c "while :; do :; done" & done; wait'
  u2=$(awk '/usage_usec/ {print $2}' "$CGB/rischbg.slice/cpu.stat" 2>/dev/null)
  used=$(( (u2 - u1) / 1000000 ))
  [ "$RC" = 0 ] && [ "$used" -ge 9 ] && ok "heavy: the same 4 loops use ${used} CPU-s (no quota; control)" \
    || bad "heavy: no-quota control" "rc=$RC used=${used}s"
  run "$CAP" 512 -- cat /proc/self/cgroup
  case $OUT in */rischbg.slice/*) ok "heavy: capped.sh inside the job stays in the slice";; *) bad "heavy: capped.sh slice" "rc=$RC out=$OUT err=$ERR";; esac
else
  for c in 'heavy: slice' 'heavy: slice limits' 'heavy: swap' 'heavy: no-quota control' 'heavy: capped.sh slice'; do skip "$c"; done
fi
printf '#!/bin/sh\nexit 1\n' >"$T/stub/systemctl"; chmod +x "$T/stub/systemctl"; rm -f "$T/marker"
HOME="$FH" PATH="$T/stub:$PATH" timeout 20 "$HR" touch "$T/marker" >"$T/out" 2>"$T/err"; RC=$?
[ "$RC" = 2 ] && [ ! -e "$T/marker" ] && grep -q "cannot set" "$T/err" && ok "heavy: slice setting fails: exit 2, not run" \
  || bad "heavy: systemctl fails" "rc=$RC err=$(cat "$T/err")"
rm "$T/stub/systemctl"
HOME="$FH" PATH="$T/stub:$PATH" timeout 20 "$HR" touch "$T/marker" >"$T/out" 2>"$T/err"; RC=$?
[ "$RC" != 0 ] && [ ! -e "$T/marker" ] && ok "heavy: systemd-run fails: nonzero ($RC), not run" || bad "heavy: systemd-run fails" "rc=$RC"
# '--light' counts only as the first argument
run echo --light
[ "$RC" = 0 ] && [ "$OUT" = --light ] && ok "'--light' after the command is an argument" || bad "--light later" "rc=$RC out=$OUT"

[ "$SKIPS" -gt 0 ] && echo "test_heavy_run: $SKIPS host-only cases skipped (no systemd user manager)"
if [ "$FAILS" = 0 ]; then rm -rf "$T"; echo "test_heavy_run: all $N cases ok"; exit 0
else echo "test_heavy_run: $FAILS of $N cases failed (kept $T)"; exit 1; fi
