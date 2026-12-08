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
  for _ in $(seq 100); do [ -e "$T/ready" ] && return 0; sleep 0.1; done
  echo "test_heavy_run: could not take the fake lock"; release; exit 1
}
# kill_tree PID: this test's own holder and its descendants, by PID (CLAUDE.md rule 11)
kill_tree() { local c; for c in $(ps -o pid= --ppid "$1" 2>/dev/null); do kill_tree "$c"; done; kill "$1" 2>/dev/null; }
release() {
  kill_tree "$HOLDER"; wait "$HOLDER" 2>/dev/null; HOLDER=
  for _ in $(seq 50); do flock -n "$LOCK" true 2>/dev/null && return 0; sleep 0.1; done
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
for mode in -x -s; do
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
# prun ARGS...: heavy_pause.sh with the fake HOME, bounded at 20 s; sets RC, OUT, ERR, EL (seconds)
prun() {
  local s; s=$(date +%s.%N)
  HOME="$FH" timeout 20 "$HP" "$@" >"$T/out" 2>"$T/err"; RC=$?
  EL=$(awk -v s="$s" -v e="$(date +%s.%N)" 'BEGIN { printf "%.1f", e - s }')
  OUT=$(cat "$T/out"); ERR=$(cat "$T/err")
}
lt() { awk -v a="$1" -v b="$2" 'BEGIN { exit !(a < b) }'; }
# release_after SECS: release the current holder in the background after SECS
release_after() { ( sleep "$1"; kill_tree "$HOLDER" ) & }

prun --poll 0.1
[ "$RC" = 0 ] && [ -z "$ERR$OUT" ] && lt "$EL" 2 && ok "pause, free: returns 0 at once, silently" \
  || bad "pause, free" "rc=$RC ${EL}s err=$ERR"

for style in direct inherited; do
  hold -x "$style"; release_after 1.5
  prun --poll 0.1
  if [ "$RC" = 0 ] && ! lt "$EL" 1.3 && grep -q "pausing" "$T/err" && grep -q "free after" "$T/err"; then
    ok "pause, held ($style) then released after 1.5 s: waits, then 0 (${EL}s)"
  else bad "pause, held ($style)" "rc=$RC ${EL}s err=$ERR"; fi
  wait "$HOLDER" 2>/dev/null; HOLDER=
done

hold -s inherited
prun --poll 0.2 --max-wait 1
if [ "$RC" = 75 ] && ! lt "$EL" 1 && lt "$EL" 4 && grep -q "giving up" "$T/err" && ! flock -n "$LOCK" true; then
  ok "pause, held (-s): --max-wait 1 gives up with 75 (${EL}s); the holder keeps the lock"
else bad "pause, max-wait" "rc=$RC ${EL}s err=$ERR"; fi
release

# a gate blocked on the lock gets it at once while a pauser polls, and the pauser keeps waiting
# until the gate releases it
hold -x direct
rm -f "$T/gate_got" "$T/gate_done"
( HOME="$FH" timeout 20 "$HP" --poll 0.05 2>"$T/perr"; echo "$? $(date +%s.%N)" >"$T/pdone" ) & PP=$!
sleep 0.3
flock -x "$LOCK" sh -c 'date +%s.%N >"$0"; sleep 1.5; date +%s.%N >"$1"' "$T/gate_got" "$T/gate_done" & GP=$!
sleep 0.3; rel=$(date +%s.%N); kill_tree "$HOLDER"; wait "$HOLDER" 2>/dev/null; HOLDER=
wait "$GP"; wait "$PP"
got=$(cat "$T/gate_got" 2>/dev/null); done_=$(cat "$T/gate_done" 2>/dev/null); read -r prc pt <"$T/pdone"
if [ -n "$got" ] && lt "$(awk -v a="$got" -v b="$rel" 'BEGIN { print a - b }')" 1 \
   && [ "$prc" = 0 ] && ! lt "$pt" "$done_"; then
  ok "pause vs a waiting gate: the gate takes the lock within 1 s of its release; the pauser resumes only after the gate"
else bad "pause vs gate" "got=$got rel=$rel done=$done_ pauser=$prc@$pt"; fi

# the pauser never holds the lock itself: with a 2 s poll, after the holder releases it, 10 probes
# over the next second find it free (a pauser that slept holding it would block them all)
hold -x direct
( HOME="$FH" timeout 20 "$HP" --poll 2 2>/dev/null ) & PP=$!
# (not release(): it waits until the lock is free, which would absorb such a hold)
sleep 0.3; kill_tree "$HOLDER"; wait "$HOLDER" 2>/dev/null; HOLDER=; sleep 0.1
free=0
for _ in $(seq 10); do flock -n "$LOCK" true && free=$((free+1)); sleep 0.1; done
wait "$PP"; prc=$?
[ "$free" -ge 8 ] && [ "$prc" = 0 ] && ok "pause: never holds the lock while pausing ($free of 10 probes free)" \
  || bad "pause: holds the lock" "free probes $free of 10, pauser rc=$prc"

# end to end: a 3-batch loop; a gate takes the lock during batch 1 and holds it 1.5 s; batch 2
# starts only after the gate releases it
rm -f "$T/batches" "$T/gate_done" "$T/ready"
for b in 1 2 3; do
  HOME="$FH" "$HP" --poll 0.05 2>/dev/null || { echo "pause failed" >>"$T/batches"; break; }
  echo "$b $(date +%s.%N)" >>"$T/batches"
  if [ "$b" = 1 ]; then
    flock -x "$LOCK" sh -c 'touch "$0"; sleep 1.5; date +%s.%N >"$1"' "$T/ready" "$T/gate_done" & GP=$!
    for _ in $(seq 100); do [ -e "$T/ready" ] && break; sleep 0.05; done
  fi
done
wait "$GP"
b2=$(awk '$1 == 2 { print $2 }' "$T/batches"); gd=$(cat "$T/gate_done")
if [ "$(wc -l <"$T/batches")" = 3 ] && [ -n "$b2" ] && ! lt "$b2" "$gd"; then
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
