#!/bin/bash
# Self-test of scripts/heavy_run.sh (lead, 2026-11-28): runs only when the gate lock is free, at
# nice 19, never holding the lock; refuses (exit 75, nothing run) when the lock is held.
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

if [ "$FAILS" = 0 ]; then rm -rf "$T"; echo "test_heavy_run: all $N cases ok"; exit 0
else echo "test_heavy_run: $FAILS of $N cases failed (kept $T)"; exit 1; fi
