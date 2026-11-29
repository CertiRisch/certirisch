#!/bin/bash
# Self-test of scripts/heavy_run.sh (lead, 2026-11-28): runs only when the gate lock is free, at
# nice 19, never holding the lock; refuses (exit 75, nothing run) when the lock is held.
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

if [ "$FAILS" = 0 ]; then rm -rf "$T"; echo "test_heavy_run: all $N cases ok"; exit 0
else echo "test_heavy_run: $FAILS of $N cases failed (kept $T)"; exit 1; fi
