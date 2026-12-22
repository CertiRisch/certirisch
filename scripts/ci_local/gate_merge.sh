#!/bin/bash
# Merge a branch to main under the gate lock (ADR 0007 follow-ups, proposal A, as scoped by the
# lead on 2026-11-08: no documentation-only re-merge). Every step runs while holding
# scripts/ci_local.sh's lock, so no other gate, and no load-sensitive measurement, runs meanwhile.
#
#   scripts/ci_local/gate_merge.sh BRANCH [MESSAGE]
#
# 1. Takes $CI_LOCAL_DIR/lock (flock; waits if another run holds it) and exports
#    RISCH_GATE_LOCK_HELD=1, under which ci_local.sh and the load-sensitive scripts do not take it
#    again.
# 1b. Waits while MemAvailable is below a threshold (scripts/ci_local/mem_wait.sh: min(40 GB,
#    MemTotal/3), RISCH_MEM_WAIT_GB, RISCH_MEM_WAIT_MAX; lead, 2026-11-18), so a gate is never
#    started into a squeeze. If the wait gives up: exit 1, nothing started, nothing pushed.
# 1c. Waits while the host's CPU load is at or above a threshold (scripts/ci_local/load_wait.sh:
#    GATE_QUIET_CORES busy cores, default 4, over GATE_QUIET_WINDOW s, default 60; lead, 2026-11-26),
#    so a gate is not started into contention. After GATE_QUIET_MAX_SECS (default 3600) it starts
#    anyway. How long it waited, and the load, go into the record's "Load wait" line
#    (CI_LOCAL_LOAD_WAIT). A failed measurement: exit 2, nothing started. How long it waited for the
#    lock itself goes into the record's "Lock wait" line (CI_LOCAL_LOCK_WAIT; lead, 2026-12-20).
# 2. git fetch origin; a fresh detached worktree at origin/main ($CI_LOCAL_DIR/merge, replaced on
#    each run); git merge --no-ff origin/BRANCH (MESSAGE, default "Merge BRANCH ...").
# 3. Pre-flight tier 0 (scripts/ci_local/preflight.sh, the merge result's own). Stops if it fails:
#    the gate does not start.
# 4. The gate: scripts/ci_local.sh on the merge commit, record in the worktree's notes/ci-runs/
#    (a copy goes to $CI_LOCAL_DIR/records/). If it fails or errors: stop, nothing is pushed.
# 5. It passed: commit the record, git fetch origin again.
#    - origin/main unchanged: push the merge and the record together (one push).
#    - origin/main moved: nothing is pushed. A move with code (docs_only.sh OLD NEW does not print
#      docs-only) is reported as "main moved with code during the gate": someone merged code
#      without this wrapper. A documentation-only move is reported too: merge again (a new gate).
# 6. The lock is released on every exit path. The lock's file descriptor is closed in every child
#    (`9>&-`), so no long-lived child (podman's conmon, an ssh master) can keep it after the
#    wrapper exits. On SIGTERM/SIGINT/SIGHUP the running child's process group is terminated and
#    the gate's own container (named after the gated commit) is stopped.
#
# Exits 0 when pushed; 1 when not pushed (memory wait gave up, merge conflict, pre-flight failure,
# gate failure, main moved, push rejected); 2 on a usage or setup error (or a failed load measurement); 128+N on signal N. Documentation-only
# merges do not use this wrapper (CLAUDE.md rule 12). Self-test: scripts/test_gate_merge.sh.
#
# Environment: CI_LOCAL_DIR (default ~/scratch/ci-local), and ci_local.sh's other variables.
set -u
# One function, read whole before it runs (as in ci_local.sh): a checkout during a run cannot
# change what the run executes.
main() {
HERE="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
BASE=${CI_LOCAL_DIR:-$HOME/scratch/ci-local}
CHILD=""

die() { echo "gate_merge: $*" >&2; exit 2; }
fail() { echo "gate_merge: $*" >&2; exit 1; }
log() { echo "gate_merge: [$(date +%s.%N)] $*"; }
# run CMD...: in its own process group, without the lock's descriptor; interruptible by the traps
run() {
  setsid "$@" 9>&- &
  CHILD=$!
  wait "$CHILD"
  local rc=$?
  CHILD=""
  return $rc
}
on_signal() {
  if [ -n "$CHILD" ]; then
    kill -TERM -- "-$CHILD" 2>/dev/null || kill -TERM "$CHILD" 2>/dev/null
    wait "$CHILD" 2>/dev/null
  fi
  # the gate's container ignores the forwarded signal (its PID 1 has no handler): stop this run's
  # own container, named by ci_local.sh after the gated commit
  if [ -n "${GATED:-}" ]; then
    local c
    for c in $(podman ps -q --filter "name=^risch-ci-local-${GATED:0:12}-" 2>/dev/null); do
      podman stop -t 5 "$c" >/dev/null 2>&1 9>&-
    done
  fi
  echo "gate_merge: interrupted by SIG$1; nothing pushed" >&2
  exit "$2"
}

[ $# -ge 1 ] && [ $# -le 2 ] || die "usage: scripts/ci_local/gate_merge.sh BRANCH [MESSAGE]"
BRANCH=$1
MSG=${2:-"Merge $BRANCH (scripts/ci_local/gate_merge.sh)"}

# 1. the lock, for everything below
mkdir -p "$BASE" || die "cannot create $BASE"
exec 9>"$BASE/lock"
trap 'flock -u 9 2>/dev/null; exec 9>&-' EXIT
trap 'on_signal TERM 143' TERM
trap 'on_signal INT 130' INT
trap 'on_signal HUP 129' HUP
# the wait and the moment the lock is taken are logged separately, with wall-clock times (lead, 2026-12-16)
wait_t0=$(date +%s); wait_since=$(date -u +%FT%TZ); lock_was_held=no
if ! flock -n 9; then
  echo "gate_merge: [$(date +%s.%N)] another run holds $BASE/lock; waiting (since $wait_since)" >&2
  flock 9; lock_was_held=yes
fi
export RISCH_GATE_LOCK_HELD=1
lock_waited=$(( $(date +%s) - wait_t0 ))
log "holding $BASE/lock: taken at $(date -u +%FT%TZ) after $lock_waited s waiting"
# the record's "Lock wait" line (lead, 2026-12-20: the merge-train measurement's queue waits)
if [ "$lock_was_held" = yes ]; then
  export CI_LOCAL_LOCK_WAIT="waited $lock_waited s (another run held the lock; waiting from $wait_since, taken at $(date -u +%FT%TZ))"
else
  export CI_LOCAL_LOCK_WAIT="waited 0 s (the lock was free)"
fi

# 1b. memory: never start a gate into a squeeze
# shellcheck source=scripts/ci_local/mem_wait.sh
. "$HERE/mem_wait.sh" || die "cannot read $HERE/mem_wait.sh"
mem_wait gate_merge
case $? in
  0) ;;
  1) fail "memory wait gave up: nothing started, nothing pushed" ;;
  *) die "memory wait: bad settings" ;;
esac

# 1c. CPU load: do not start a gate into contention
# shellcheck source=scripts/ci_local/load_wait.sh
. "$HERE/load_wait.sh" || die "cannot read $HERE/load_wait.sh"
load_wait gate_merge || die "load wait: bad settings or no measurement; nothing started"
export CI_LOCAL_LOAD_WAIT="$LOAD_WAIT_SUMMARY"
log "load wait: $LOAD_WAIT_SUMMARY"

# 2. fetch, fresh worktree at origin/main, merge
log "fetching origin"
run git -C "$REPO" fetch -q origin || fail "git fetch origin failed"
git -C "$REPO" rev-parse --verify -q "origin/$BRANCH^{commit}" >/dev/null || die "no branch origin/$BRANCH"
OLD=$(git -C "$REPO" rev-parse origin/main) || die "no origin/main"
WT="$BASE/merge"
if [ -e "$WT" ]; then
  run git -C "$REPO" worktree remove --force "$WT" || die "cannot remove the previous $WT"
fi
run git -C "$REPO" worktree prune
run git -C "$REPO" worktree add -q --detach "$WT" "$OLD" || die "cannot create the worktree $WT"
cd "$WT" || die "cannot enter $WT"
log "merging origin/$BRANCH into origin/main ($OLD)"
if ! run git merge -q --no-ff -m "$MSG" "origin/$BRANCH"; then
  if git rev-parse -q --verify MERGE_HEAD >/dev/null; then
    run git merge --abort
    fail "merge conflict: origin/$BRANCH does not merge cleanly into origin/main; nothing pushed"
  fi
  fail "git merge failed (see above); nothing pushed"
fi
GATED=$(git rev-parse HEAD)

# 3. pre-flight tier 0
log "pre-flight tier 0"
run scripts/ci_local/preflight.sh || fail "pre-flight failed; the gate did not run; nothing pushed"

# 4. the gate. T1 (lead, 2026-12-17): a passed run keeps its container build as a pending seed,
# promoted to the current seed only after the push below (scripts/ci_local/seed.sh); removed otherwise
# shellcheck source=scripts/ci_local/seed.sh
. "$HERE/seed.sh" || die "cannot read $HERE/seed.sh"
PENDING="$SEED_DIR/pending-$GATED"
# the lock first, then the clean-up with fd 9 closed: podman can leave a detached process (its pause
# process; the self-test's shim does the same), which must not inherit the lock (test_gate_merge case 10)
trap 'flock -u 9 2>/dev/null; exec 9>&-; podman unshare rm -rf "$PENDING" 2>/dev/null; rm -rf "$PENDING" 2>/dev/null' EXIT
# no network in the container unless the merge needs it (the lead, 2026-12-19; scripts/ci_local/gate_network.sh)
# shellcheck source=scripts/ci_local/gate_network.sh
. "$HERE/gate_network.sh" || die "cannot read $HERE/gate_network.sh"
gate_network "$GATED^1" "$GATED"
log "gate network: ${GATE_NET[*]}"
log "gate: scripts/ci_local.sh $GATED"
run env "${GATE_NET[@]}" CI_LOCAL_RECORD_DIR="$WT/notes/ci-runs" CI_LOCAL_SEED_OUT="$PENDING" scripts/ci_local.sh "$GATED"
grc=$?
REC="notes/ci-runs/$GATED.md"
mkdir -p "$BASE/records" && cp "$REC" "$BASE/records/" 2>/dev/null
# the record's near-limit line (the lead, 2026-12-21; scripts/ci_local/near_limit.py), repeated here and at the end
NEAR=$(grep '^- Near limit' "$REC" 2>/dev/null | tail -1 || true)  # this run's (a re-run appends); safe if absent
[ -n "$NEAR" ] && log "${NEAR#- }"
[ "$grc" -eq 0 ] || fail "the gate did not pass (exit $grc); record kept: $WT/$REC" \
  "(copy in $BASE/records/); nothing pushed"

# 5. commit the record; push only if main has not moved
run git add -- "$REC" && run git commit -q -m "CI record: local CI passed on ${GATED:0:7} (merge of $BRANCH; scripts/ci_local/gate_merge.sh)" -- "$REC" \
  || fail "cannot commit the record $REC; nothing pushed"
log "fetching origin (has main moved?)"
run git fetch -q origin || fail "git fetch origin failed; nothing pushed; record kept: $WT/$REC"
NEW=$(git rev-parse origin/main)
if [ "$NEW" != "$OLD" ]; then
  run scripts/ci_local/docs_only.sh "$OLD" "$NEW" >/dev/null
  case $? in
    0) fail "main moved (documentation only) during the gate ($OLD -> $NEW); nothing pushed;" \
         "record kept: $WT/$REC; merge again" ;;
    1) fail "main moved with code during the gate ($OLD -> $NEW); nothing pushed; record kept:" \
         "$WT/$REC (someone merged code without scripts/ci_local/gate_merge.sh)" ;;
    *) fail "main moved during the gate ($OLD -> $NEW) and docs_only.sh failed; nothing pushed;" \
         "record kept: $WT/$REC" ;;
  esac
fi
log "pushing $(git rev-parse --short HEAD) (the merge ${GATED:0:7} and its record) to origin/main"
run git push -q origin HEAD:main || fail "git push rejected; nothing pushed; record kept: $WT/$REC"
log "pushed"
# standing cleanup rule 1 (lead, 2026-12-20; CLAUDE.md rule 23): name the merged branch's worktree(s) to remove
git worktree list --porcelain 2>/dev/null | awk -v b="branch refs/heads/$BRANCH" '/^worktree /{w=substr($0,10)} $0 == b {print w}' \
  | while IFS= read -r w; do
      log "remove the merged branch's worktree now (CLAUDE.md rule 23): git worktree remove $w"
    done
# T1: the pushed merge's own container build becomes the current seed
if [ -d "$PENDING/build" ]; then
  if seed_promote "$PENDING" "$GATED" "$(git rev-parse "$GATED^{tree}")" "$(cat "$PENDING/image" 2>/dev/null)" \
       "$(cat "$PENDING/inputs" 2>/dev/null)" "notes/ci-runs/$GATED.md" 9>&-; then
    log "seed: the build of ${GATED:0:7} is now the current seed ($SEED_DIR/current)"
  else
    log "seed: promoting the build of ${GATED:0:7} failed; the previous seed stays (if any)"
  fi
fi
[ -n "$NEAR" ] && log "${NEAR#- }"
exit 0
}
main "$@"; exit $?  # one line: bash parses it whole before running main
