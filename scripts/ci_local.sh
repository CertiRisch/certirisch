#!/bin/bash
# Local CI: run .github/workflows/ci.yml's steps, plus the kernel examples, on one commit, in a
# rootless Podman container, and record the result in notes/ci-runs/<commit>.md.
#
#   scripts/ci_local.sh <commit-ish>
#
# 1. Fetches exactly that commit (depth 1, like actions/checkout@v4) from this repository into a
#    fresh directory $CI_LOCAL_DIR/runs/<sha12>-<UTC time>/src. No .lake from any checkout is
#    reused: lake clones Mathlib and CompPoly at the pinned revisions and `lake exe cache get`
#    fetches Mathlib's build cache, as leanprover/lean-action does in ci.yml.
# 2. Runs scripts/ci_local/run_steps.py (from the *checked-out commit's* ci.yml steps; see that
#    file) in a container from scripts/ci_local/Containerfile, capped at $CI_LOCAL_MEM of memory
#    (no swap) and $CI_LOCAL_CPUS cores. The first failing step skips the rest, as on GitHub.
# 3. Samples the host every 30 s while the container runs: 1-min load, MemAvailable, and the
#    `lean`/`lake` processes *outside* the container (other sessions' work).
# 4. Appends a "## Run" section to notes/ci-runs/<sha>.md in the checkout this script lives in:
#    commit, date, per-step status and time, log paths, and whether other sessions were busy.
#
# One run at a time per $CI_LOCAL_DIR (flock on its `lock`); a second run waits. Under
# RISCH_GATE_LOCK_HELD (set by scripts/ci_local/gate_merge.sh, which holds the lock for the whole
# merge) it does not take the lock itself. When it takes the lock itself, it then waits while
# MemAvailable is below a threshold (scripts/ci_local/mem_wait.sh; lead, 2026-11-18); under a
# holder, the holder has waited.
#
# Exits 0 when every step passed, 1 when a step failed, 2 on a setup error.
#
# Environment:
#   CI_LOCAL_MEM   container memory cap (default 90g)
#   CI_LOCAL_CPUS  container CPU quota in cores (default 16)
#   CI_LOCAL_DIR   work directory (default ~/scratch/ci-local; never /tmp, CLAUDE.md rule 8)
#   CI_LOCAL_FRESH_DOWNLOADS  1: fetch everything as a fresh GitHub runner would (required before every
#                  release tag). Default 0 (the lead, 2026-12-18, after two gates failed on GitHub SSL
#                  timeouts): the Lake packages come from the local mirror $CI_LOCAL_DIR/deps
#                  (scripts/ci_local/deps.py: the manifest's exact revisions, verified), and the
#                  download caches (elan toolchain, Mathlib cache) in $CI_LOCAL_DIR/cache are kept
#                  across runs. (CI_LOCAL_WARM, which kept only the caches, is gone.)
#   CI_LOCAL_KEEP  1: keep the clone (with its .lake, several GB) after the run. Default 0.
#   CI_LOCAL_NETWORK  `none`: the container runs without network (`podman run --network=none`), proving the
#                  build fetches nothing (the mirror and caches provide everything). Default (unset, or
#                  `default`): podman's default network. The record's "Container" line says which.
#                  Gates and the daily run pass `none` (scripts/ci_local/gate_merge.sh, daily_full.sh;
#                  the lead, 2026-12-19); release-tag runs keep the network. `none` with
#                  CI_LOCAL_FRESH_DOWNLOADS=1 is refused (exit 2): fresh downloads need the network.
#   CI_LOCAL_NETWORK_REASON  why a run that would otherwise be offline has the network (set by
#                  gate_merge.sh); written on the record's "Container" line.
#   CI_LOCAL_SEED  T1 (lead, 2026-12-17; scripts/ci_local/seed.sh): `use` copies the current seed (the
#                  container build of the last passed, pushed gate) into the clone before the build,
#                  unless CI_LOCAL_COLD=1, the image or lean-toolchain/lakefile/lake-manifest differ
#                  from the seed's, or the seed fails its check; `off` builds cold. Default `use` (the
#                  lead, 2026-12-18, after the measurement: a gate 47 -> 24 min with identical results).
#                  The record's "Build" line says which.
#   CI_LOCAL_COLD  1: cold whatever CI_LOCAL_SEED says (daily_full.sh; before every release tag)
#   CI_LOCAL_SEED_OUT  set by scripts/ci_local/gate_merge.sh: after a passed run, the clone's
#                  .lake/build is moved there (a pending seed, promoted by gate_merge.sh after its push)
#   CI_LOCAL_SAMPLE_SECS  host sampling interval (default 30)
#   CI_LOCAL_CGROUP_PARENT  the systemd user slice the container runs in (default rischgate.slice;
#                  empty: podman's default, user.slice). Before the run it is set (runtime) to
#                  CPUWeight=10000, a hundred times the default 100 of every other user cgroup, so
#                  when the CPUs are oversubscribed the container's time slices come first; light
#                  jobs (scripts/heavy_run.sh --light) run in rischlight.slice at CPUWeight=idle
#                  (lead, 2026-12-08, signed off). If the setting fails the container runs in podman's
#                  default cgroup. Either way, the record's "CPU priority" line says which.
#   CI_LOCAL_LOAD_WAIT  set by scripts/ci_local/gate_merge.sh: its CPU-load wait before the gate
#                  (scripts/ci_local/load_wait.sh), written to the record's "Load wait" line
#   CI_LOCAL_LOCK_WAIT  set by scripts/ci_local/gate_merge.sh: how long it waited for the gate lock,
#                  written to the record's "Lock wait" line (lead, 2026-12-20)
#   CI_LOCAL_ROUTECHECK  `auto` (default) or `always`. The compiled routed check (ADR 0017 T3;
#                  lead, 2026-11-11) runs when the commit changes, against its first parent, a path
#                  under ROUTECHECK_PATHS (for a merge made by gate_merge.sh: what the merge brings
#                  to main), or when this is `always` (before every release tag). Otherwise its row
#                  says `skipped (no relevant change; ...)` with the paths checked. A record with no
#                  routecheck row, or one that disagrees with the decision, is an ERROR.
#   CI_LOCAL_MUTATE_SELFTEST  `auto` (default) or `always`. The mutation harness self-test
#                  (scripts/test_mutate_common.py; lead, 2026-11-19) runs its full scope when the
#                  commit changes, against its first parent, a path under MUTATE_SELFTEST_PATHS, or
#                  when this is `always` (before every release tag); otherwise its fast scope (all
#                  but the slow timeout cases t1-t9 and s3). The scope reaches ci.yml's step as
#                  RISCH_MUTATE_SELFTEST_SCOPE (unset on GitHub: full). The step's log must name the
#                  decided scope on its first line, and a full scope's log must show case t1 passing
#                  (a fast one must show no t1 line); otherwise the record is an ERROR.
#   CI_LOCAL_LEAN  `auto` (default) or `always`. The Lean lanes (ci.yml's Test files, both phases,
#                  and the kernel examples; lead, 2026-11-20) run when the commit changes, against
#                  its first parent, a path under LEAN_PATHS, or when this is `always` (release
#                  tags, the daily full run); otherwise their rows say `skipped (no relevant
#                  change; ...)`. Rows that disagree with the decision, or no kernel row, are an
#                  ERROR.
#   CI_LOCAL_STATEMENTS  `auto` (default) or `always`. Each statement script (the step "Trust-base
#                  self-tests") runs only when one of its inputs changed against the first parent,
#                  decided by scripts/run_selftests.py from /out/changed_files.txt (lead,
#                  2026-11-20); `always` runs every one (release tags, the daily full run). A script
#                  decided to run without a passing row, or a skipped one without the skip status,
#                  is an ERROR; the record lists the skipped scripts and why.
#   (Host phase, lead 2026-11-11: before the container, the self-tests that need git history,
#    HOST_TESTS, run in a --shared clone of the commit; a failure skips the container.)
#   CI_LOCAL_PACKAGES  a checkout whose .lake/packages the host clone links when its
#                  lake-manifest.json is byte-identical to the commit's (default /home/claude/risch;
#                  scripts/ci_local/host_packages.sh); otherwise lake fetches them; the record says
#   CI_LOCAL_RECORD_DIR  where records go (default notes/ci-runs of this checkout; the self-test
#                  scripts/test_ci_local.sh points it at a scratch directory).
set -u
# The body is one function, read whole before it runs: editing or checking out this file while
# a run is in progress (hours) cannot change what the run executes (bash reads scripts lazily).
main() {
HERE="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
MEM=${CI_LOCAL_MEM:-90g}
CPUS=${CI_LOCAL_CPUS:-16}
GSLICE=${CI_LOCAL_CGROUP_PARENT-rischgate.slice}
cpuprio="not reached (the container did not start)"
light_line="not reached (the container did not start)"
# light jobs (scripts/heavy_run.sh --light; lead, 2026-12-08): not counted in "Busy"; their CPU time
# during the container goes on the record's own "Light jobs" line. RISCH_LIGHT_SLICE_DIR: self-tests.
LIGHTDIR=${RISCH_LIGHT_SLICE_DIR:-/sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service/rischlight.slice}
light_usec() { if [ -r "$LIGHTDIR/cpu.stat" ]; then awk '$1 == "usage_usec" { print $2 }' "$LIGHTDIR/cpu.stat"; else echo 0; fi; }
# The timing window (lead, 2026-12-17, the interim concurrency rule): capped builds
# (scripts/build_run.sh, rischbuild.slice) run beside the gate, but the slice is frozen from S2's start
# (run_steps.py creates $OUT/timing_window) to the container's end, when every step has a time limit.
# A watcher (below) enters the window (a marker in TW_DIR, then `systemctl --user freeze`), re-freezes
# every 2 s (a build started in the instant before the marker), and the EXIT trap leaves it (thaw
# when no other gate's marker is live). The record's "Capped builds" line gives their CPU before and
# inside the window (host.tsv columns build_cores, in_window); CPU inside it is "freeze failed",
# which makes Busy: yes. RISCH_BUILD_SLICE, RISCH_TIMING_DIR: self-tests only.
# shellcheck source=ci_local/timing_window.sh
. "$HERE/ci_local/timing_window.sh"
build_line="not reached (the container did not start)"
TW_ID=""; TWPID=""
# On every exit path (lead, 2026-12-20, standing cleanup rule 3): leave the timing window, and remove the
# run's clones ($RUN/src, with its .lake, and $RUN/host) unless CI_LOCAL_KEEP=1, first removing the container
# by name in case it still uses the clone. The normal end removes them itself (after the seed is kept), so
# here it is a no-op then; it matters on die, a failed step before the end, and TERM/INT/HUP (which exit
# through these traps, so the EXIT trap runs). Records and logs ($RUN/out) are kept.
ci_cleanup() {
  [ -n "$TW_ID" ] && tw_leave "$TW_ID" >>"${LOG:-/dev/null}" 2>&1
  if [ -n "${RUN:-}" ] && [ "${CI_LOCAL_KEEP:-0}" != 1 ]; then
    if [ -n "${NAME:-}" ]; then podman rm -f -t 10 "$NAME" >/dev/null 2>&1; fi
    if [ -d "$RUN/src" ]; then podman unshare rm -rf "$RUN/src" 2>/dev/null || rm -rf "$RUN/src"; fi
    rm -rf "$RUN/host"
  fi
  return 0
}
trap ci_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
BASE=${CI_LOCAL_DIR:-$HOME/scratch/ci-local}
FRESH=${CI_LOCAL_FRESH_DOWNLOADS:-0}
case $FRESH in 0|1) ;; *) echo "ci_local: CI_LOCAL_FRESH_DOWNLOADS must be 0 or 1, not '$FRESH'" >&2; exit 2 ;; esac
case ${CI_LOCAL_NETWORK:-default} in
  default) netargs=(); netline="podman's default network${CI_LOCAL_NETWORK_REASON:+ ($CI_LOCAL_NETWORK_REASON)}" ;;
  none) netargs=(--network=none); netline="no network (CI_LOCAL_NETWORK=none)" ;;
  *) echo "ci_local: CI_LOCAL_NETWORK must be none, default or unset, not '${CI_LOCAL_NETWORK}'" >&2; exit 2 ;; esac
if [ "$FRESH" = 1 ] && [ "${CI_LOCAL_NETWORK:-default}" = none ]; then
  echo "ci_local: CI_LOCAL_FRESH_DOWNLOADS=1 needs the network; it cannot be combined with CI_LOCAL_NETWORK=none" >&2; exit 2
fi
case ${CI_LOCAL_SEED:-use} in use|off) ;; *) echo "ci_local: CI_LOCAL_SEED must be use or off, not '${CI_LOCAL_SEED}'" >&2; exit 2 ;; esac
IMAGE=localhost/risch-ci-local:latest

die() { echo "ci_local: $*" >&2; exit 2; }
[ $# -eq 1 ] || die "usage: scripts/ci_local.sh <commit>"
SHA=$(git -C "$REPO" rev-parse --verify --quiet "$1^{commit}") || die "not a commit: $1"
command -v podman >/dev/null || die "podman not found"

# memory cap must leave room for the owner's workloads: refuse a cap above MemTotal minus 16 GB
mem_bytes() { numfmt --from=iec "$(echo "$1" | tr 'a-z' 'A-Z' | sed 's/B$//')"; }
total=$(( $(awk '/^MemTotal:/ {print $2}' /proc/meminfo) * 1024 ))
cap=$(mem_bytes "$MEM") || die "bad CI_LOCAL_MEM=$MEM"
[ "$cap" -le $(( total - 16 * 1024 ** 3 )) ] || die "CI_LOCAL_MEM=$MEM leaves under 16 GB of MemTotal"

# one run at a time per work directory (the default one is shared by every session on this
# machine): a second run waits for the first
mkdir -p "$BASE" || die "cannot create $BASE"
if [ -n "${RISCH_GATE_LOCK_HELD:-}" ]; then
  # the caller holds the lock (scripts/ci_local/gate_merge.sh), as run_tests.py also accepts
  echo "ci_local: the caller holds $BASE/lock (RISCH_GATE_LOCK_HELD)" >&2
else
  exec 9>"$BASE/lock"
  if ! flock -n 9; then
    echo "ci_local: another run holds $BASE/lock; waiting" >&2
    flock 9
  fi
  # shellcheck source=scripts/ci_local/mem_wait.sh
  . "$HERE/ci_local/mem_wait.sh" || die "cannot read $HERE/ci_local/mem_wait.sh"
  mem_wait ci_local || die "memory wait gave up or bad settings: nothing started"
fi
TREE=$(git -C "$REPO" rev-parse "$SHA^{tree}")
# the routed check: run or skip, decided here (the container's clone is depth 1)
# Risch.lean, the lakefile and the manifest too: routecheck imports all of Risch, so a new import
# anywhere can break it (2026-12-03: CompPoly's default GetElem instance, imported by ADR 0059's
# Risch/Roots/FQ/Code.lean, broke Scripts/RouteCheck.lean's untyped bindings; the gate skipped it).
# The filter is still approximate (notes/known-debt.md).
ROUTECHECK_PATHS="Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json"
case "${CI_LOCAL_ROUTECHECK:-auto}" in
  always) rc_decision=run; rc_why="CI_LOCAL_ROUTECHECK=always (release tag)" ;;
  auto)
    if parent=$(git -C "$REPO" rev-parse --verify --quiet "$SHA^1"); then
      # shellcheck disable=SC2086  # the paths are words
      changed=$(git -C "$REPO" diff --name-only "$parent" "$SHA" -- $ROUTECHECK_PATHS) \
        || die "cannot diff $SHA against its first parent"
      if [ -n "$changed" ]; then
        rc_decision=run
        rc_why="changed since first parent ${parent:0:12}: $(echo "$changed" | wc -l) file(s) under $ROUTECHECK_PATHS, e.g. $(echo "$changed" | head -1)"
      else
        rc_decision=skip
        rc_why="paths checked against first parent ${parent:0:12}: $ROUTECHECK_PATHS"
      fi
    else
      rc_decision=run; rc_why="no parent commit to compare with"
    fi ;;
  *) die "CI_LOCAL_ROUTECHECK must be auto or always, not ${CI_LOCAL_ROUTECHECK}" ;;
esac
# the mutation harness self-test's scope: full or fast, decided here in the same way
MUTATE_SELFTEST_PATHS="scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py"
MUTATE_SELFTEST_STEP="Mutation harness self-test (scripts/mutate_common.py)"
case "${CI_LOCAL_MUTATE_SELFTEST:-auto}" in
  always) ms_scope=full; ms_why="CI_LOCAL_MUTATE_SELFTEST=always (release tag)" ;;
  auto)
    if parent=$(git -C "$REPO" rev-parse --verify --quiet "$SHA^1"); then
      # shellcheck disable=SC2086  # the paths are words
      changed=$(git -C "$REPO" diff --name-only "$parent" "$SHA" -- $MUTATE_SELFTEST_PATHS) \
        || die "cannot diff $SHA against its first parent"
      if [ -n "$changed" ]; then
        ms_scope=full
        ms_why="changed since first parent ${parent:0:12}: $(echo "$changed" | wc -l) file(s) of $MUTATE_SELFTEST_PATHS, e.g. $(echo "$changed" | head -1)"
      else
        ms_scope=fast
        ms_why="no harness change; paths checked against first parent ${parent:0:12}: $MUTATE_SELFTEST_PATHS"
      fi
    else
      ms_scope=full; ms_why="no parent commit to compare with"
    fi ;;
  *) die "CI_LOCAL_MUTATE_SELFTEST must be auto or always, not ${CI_LOCAL_MUTATE_SELFTEST}" ;;
esac
# shorter gates (lead, 2026-11-20): the Lean lanes and the statement checks, decided here in the
# same way. Every file changed against the first parent goes to the container as
# /out/changed_files.txt (scripts/run_selftests.py decides each statement script from it).
# Tool/ and Tool.lean (the front end, which Test/Adr70*.lean and others exercise), the files Tool embeds
# (lakefile.toml's input_file paths: coverage.json, docs/tutorial.md, Tool/assets/), and the scripts Test
# files run (scripts/check_repl_tty.py, scripts/check_still_working.py) are Lean-lane inputs too (lead,
# 2026-12-19): without them a Tool/-only merge (preview-version, 4037239a) ran no Test file and left
# Test/Adr70Tty.lean failing on main. scripts/test_ci_local.sh checks that every scripts/ path a Test file
# names is listed here.
LEAN_PATHS="Risch/ Test/ Scripts/ Examples/ Tool/ Risch.lean Examples.lean Tool.lean coverage.json docs/tutorial.md lean-toolchain lakefile.toml lakefile.lean lake-manifest.json scripts/run_tests.py scripts/proclimit.py scripts/check_repl_tty.py scripts/check_still_working.py .github/workflows/ci.yml"
STMT_STEP_PREFIX="Trust-base self-tests"
parent_all=$(git -C "$REPO" rev-parse --verify --quiet "$SHA^1") || parent_all=""
changed_all=""
if [ -n "$parent_all" ]; then
  changed_all=$(git -C "$REPO" diff --name-only "$parent_all" "$SHA") \
    || die "cannot diff $SHA against its first parent"
fi
case "${CI_LOCAL_LEAN:-auto}" in
  always) lean_decision=run; lean_why="CI_LOCAL_LEAN=always (release tag or daily full run)" ;;
  auto)
    if [ -n "$parent_all" ]; then
      # shellcheck disable=SC2086  # the paths are words
      changed=$(git -C "$REPO" diff --name-only "$parent_all" "$SHA" -- $LEAN_PATHS) \
        || die "cannot diff $SHA against its first parent"
      if [ -n "$changed" ]; then
        lean_decision=run
        lean_why="changed since first parent ${parent_all:0:12}: $(echo "$changed" | wc -l) Lean input(s), e.g. $(echo "$changed" | head -1)"
      else
        lean_decision=skip
        lean_why="no Lean input changed; paths checked against first parent ${parent_all:0:12}: $LEAN_PATHS"
      fi
    else
      lean_decision=run; lean_why="no parent commit to compare with"
    fi ;;
  *) die "CI_LOCAL_LEAN must be auto or always, not ${CI_LOCAL_LEAN}" ;;
esac
case "${CI_LOCAL_STATEMENTS:-auto}" in
  always) stmt_scope=always; stmt_why="CI_LOCAL_STATEMENTS=always (release tag or daily full run)" ;;
  auto)
    if [ -n "$parent_all" ]; then
      stmt_scope=auto; stmt_why="each statement script against first parent ${parent_all:0:12} ($(printf '%s' "$changed_all" | grep -c '') file(s) changed)"
    else
      stmt_scope=always; stmt_why="no parent commit to compare with"
    fi ;;
  *) die "CI_LOCAL_STATEMENTS must be auto or always, not ${CI_LOCAL_STATEMENTS}" ;;
esac
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
RUN="$BASE/runs/${SHA:0:12}-$STAMP"
OUT="$RUN/out"
mkdir -p "$OUT" "$BASE/cache/elan-toolchains" "$BASE/cache/mathlib" || die "cannot create $RUN"
LOG="$OUT/full.log"
echo "ci_local: commit $SHA; run directory $RUN" | tee "$LOG"
printf '%s\n' "$changed_all" >"$OUT/changed_files.txt"

# image (rebuilt only when the Containerfile changes: podman reuses cached layers)
podman build -q -t "$IMAGE" -f "$HERE/ci_local/Containerfile" "$HERE/ci_local" >>"$LOG" 2>&1 \
  || die "image build failed (see $LOG)"
IMAGE_ID=$(podman image inspect --format '{{.Id}}' "$IMAGE") || die "no image $IMAGE"

# fresh clone of exactly this commit; upload-pack must allow a want by SHA (the commit may be
# reachable from no branch tip)
git init -q "$RUN/src" && git -C "$RUN/src" fetch -q --depth 1 --no-tags \
  --upload-pack="git -c uploadpack.allowAnySHA1InWant=true upload-pack" \
  "$(git -C "$REPO" rev-parse --path-format=absolute --git-common-dir)" "$SHA" \
  && git -C "$RUN/src" -c advice.detachedHead=false checkout -q FETCH_HEAD \
  || die "cannot fetch $SHA into $RUN/src"
[ "$(git -C "$RUN/src" rev-parse HEAD)" = "$SHA" ] || die "clone is not at $SHA"
cp "$HERE/ci_local/run_steps.py" "$RUN/run_steps.py"   # the runner of this checkout, not the commit's
cp "$HERE/ci_local/workflow_keys.py" "$RUN/workflow_keys.py"   # its step keys (shared with check_workflows.py), beside it

# host phase (lead, 2026-11-11): the self-tests that need git history, which the depth-1 clone in
# the container lacks, run here in a --shared clone of the commit (full history, the commit's own
# scripts; this repository is not touched), each under HOST_SECS. Rows H1, H2, ... in the record;
# a failure skips the container and makes the record FAILED; a wrong number of rows is an ERROR.
# A .py self-test runs with python3, any other with bash. scripts/ci_local/test_run_steps.py checks
# that every step of the commit's ci.yml has a lane in run_steps.py (lead, 2026-11-11).
# scripts/test_lean_caps.py (the memory cap on every Lean run, rule 18) runs here, not in the
# container, because its part 5 needs `systemd-run --user`; its toy files need the commit's Lean
# packages, linked by scripts/ci_local/host_packages.sh when the manifests are identical (lead,
# 2026-11-24, ADR 0057 amendment D), whose self-test runs here too.
# scripts/test_t1_interleave.sh (ADR 0057 T1's scripts/t1_interleave.sh) runs here, not in the container:
# t1_interleave.sh is a host tool (the host's gate lock, flock, GNU /usr/bin/time, systemd-run --user), and
# the container has no /usr/bin/time (gate eb7e694e: every stub run exited 127; lead, 2026-11-25).
# scripts/test_capped.sh (scripts/capped.sh: a memory-capped run killed at its cap prints "KILLED: memory
# cap ..."; lead, 2026-12-07) runs here: it needs `systemd-run --user`.
# scripts/test_build_run.sh (capped builds and the timing window: freezing a slice; lead, 2026-12-17)
# runs here: it needs `systemctl --user` (a slice of its own, never the real rischbuild.slice).
# scripts/test_check_known_debt.py (known-debt entry IDs, pre-flight's check, and the union merge of
# that file; lead, 2026-12-17) runs here: git in a scratch repository, a few seconds.
# The producers' front-end self-tests (test_g0k_frontend.py, test_hyp_frontend.py, test_g0q_frontend.py,
# test_g0q_sub_frontend.py, test_sup_frontend.py) and test_rubi_no_result.py (the corpus runners' Rubi "0 = no
# result" rule) run here: they need sympy, which the host's python3 has and the image does not (lead,
# 2026-12-20, after the general-curves audit found them run nowhere); ~1-2 s each.
# scripts/test_sync_build.sh (ci_local/sync_build.sh: refusal on live readers/writers; fake processes marked
# TEST_SYNC_BUILD_FAKE, cwd under its temp dir) and scripts/test_new_worktree.sh (scripts/new_worktree.sh,
# CLAUDE.md rule 13; one detached worktree of the shared checkout, removed) run here: host tools (lead,
# 2026-12-20).
# scripts/test_scratch_sweep.sh and scripts/test_scratch_report.sh (standing cleanup rules 2 and 4: the sweep
# of old self-test dirs and the dry-run report; lead, 2026-12-20) run here: process checks and git worktrees
# in their own temp roots under ~/scratch.
# scripts/test_timing_run.sh (scripts/timing_run.sh: timing runs under the gate lock in a scope of their own,
# no descendant holding the lock, time limit and RuntimeMaxSec backstop, outcomes; 2026-12-23) runs here: it
# needs `systemd-run --user` and uses a lock file of its own, never the real gate lock.
HOST_TESTS="scripts/test_preflight.sh scripts/test_docs_only.sh scripts/ci_local/test_run_steps.py scripts/ci_local/test_host_packages.sh scripts/test_lean_caps.py scripts/test_t1_interleave.sh scripts/test_capped.sh scripts/test_build_run.sh scripts/test_check_known_debt.py scripts/ci_local/test_deps.sh scripts/test_g0k_frontend.py scripts/test_hyp_frontend.py scripts/test_g0q_frontend.py scripts/test_g0q_sub_frontend.py scripts/test_sup_frontend.py scripts/test_rubi_no_result.py scripts/test_sync_build.sh scripts/test_new_worktree.sh scripts/test_scratch_sweep.sh scripts/test_scratch_report.sh scripts/test_timing_run.sh"
HOST_SECS=600
NAME="risch-ci-local-${SHA:0:12}-$STAMP"
HOSTTSV="$OUT/host_selftests.tsv"
mkdir -p "$OUT/host_selftests"
printf 'n\tname\tstatus\trc\tsecs\n' >"$HOSTTSV"
host_ok=yes
git clone -q --shared --no-checkout "$REPO" "$RUN/host" \
  && git -C "$RUN/host" -c advice.detachedHead=false checkout -q --detach "$SHA" \
  || die "cannot make the host clone of $SHA in $RUN/host"
# the host clone's Lean packages: a symlink to CI_LOCAL_PACKAGES's (default the shared checkout) when
# its lake-manifest.json is byte-identical to the commit's, else lake fetches them; the record says
host_pkgs=$(bash "$HERE/ci_local/host_packages.sh" "${CI_LOCAL_PACKAGES:-/home/claude/risch}" "$RUN/host")
echo "ci_local: host clone's Lean packages: $host_pkgs" | tee -a "$LOG"
# T4 (lead, 2026-12-17): the host phase runs beside the container instead of before it. Its rows,
# order and skipping are unchanged. A failure stops the container (or keeps it from starting:
# HOSTFAIL is read before `podman run`), so a failing host self-test still ends the gate within
# minutes. host_monitor.py subtracts the host phase's CPU (its process tree, from HOSTPID) from
# other_cores, so it is not counted in "Busy" (column host_tests_cores).
HOSTFAIL="$RUN/host_failed"; CDONE="$RUN/container_done"
hp0=$(date +%s)
{
h=0
for t in $HOST_TESTS; do
  h=$((h + 1))
  hlog="$OUT/host_selftests/$(basename "$t").log"
  if [ "$host_ok" = no ]; then
    printf 'H%d\tHost self-test: %s\tskipped\t\t0.0\n' "$h" "$t" >>"$HOSTTSV"; continue
  fi
  echo "ci_local: host self-test $t" | tee -a "$LOG"
  hs=$(date +%s.%N)
  if [ -f "$RUN/host/$t" ]; then
    case "$t" in *.py) hrun=python3 ;; *) hrun=bash ;; esac
    (cd "$RUN/host" && timeout --kill-after=30 "$HOST_SECS" "$hrun" "$t") >"$hlog" 2>&1; hrc=$?
  else
    echo "error: $t missing from $SHA" >"$hlog"; hrc=1
  fi
  hsecs=$(awk -v a="$hs" -v b="$(date +%s.%N)" 'BEGIN { printf "%.1f", b - a }')
  hstat=$([ "$hrc" -eq 0 ] && echo passed || echo FAILED)
  [ "$hrc" -eq 0 ] || host_ok=no
  printf 'H%d\tHost self-test: %s\t%s\t%s\t%s\n' "$h" "$t" "$hstat" "$hrc" "$hsecs" >>"$HOSTTSV"
  echo "ci_local: host self-test $t: $hstat (exit $hrc, $hsecs s; log $hlog)" | tee -a "$LOG"
done
if [ "$host_ok" = no ]; then
  : >"$HOSTFAIL"
  # the container may still be starting: retry until it is stopped or has ended
  until [ -e "$CDONE" ]; do
    podman stop -t 10 "$NAME" >>"$LOG" 2>&1 && { echo "ci_local: container stopped: a host self-test failed" | tee -a "$LOG"; break; }
    sleep 2
  done
fi
echo $(( $(date +%s) - hp0 )) >"$RUN/host_phase_secs"
} &
HOSTPID=$!

# T1: warm or cold (scripts/ci_local/seed.sh); any problem with the seed means cold, never an error
# shellcheck source=ci_local/seed.sh
. "$HERE/ci_local/seed.sh"
case ${CI_LOCAL_SEED:-use} in
  use) seed_use "$RUN/src" "$IMAGE_ID" ;;
  off) SEED_LINE="cold (CI_LOCAL_SEED=off)" ;;
  *) die "CI_LOCAL_SEED must be use or off, not '${CI_LOCAL_SEED}'" ;;
esac
echo "ci_local: build: $SEED_LINE" | tee -a "$LOG"
# The Lake packages from the local mirror (the lead, 2026-12-18): sync brings $BASE/deps to the
# manifest's revisions (from the shared checkout's clones, or fetched once on the host), provision
# copies the verified packages into the clone, so Lake clones nothing. A package that is not available
# is left to Lake (fetched as before) and the record's "Lake dependencies" line says which.
if [ "$FRESH" = 1 ]; then
  DEPS_LINE="fetched by lake (CI_LOCAL_FRESH_DOWNLOADS=1)"
elif [ ! -f "$RUN/src/lake-manifest.json" ]; then
  DEPS_LINE="fetched by lake (no lake-manifest.json)"
else
  python3 "$HERE/ci_local/deps.py" sync "$RUN/src/lake-manifest.json" \
    "${CI_LOCAL_PACKAGES:-/home/claude/risch}/.lake/packages" "$BASE/deps" >>"$LOG" 2>&1 \
    || echo "ci_local: deps: a package could not be brought to its revision (see the log)" | tee -a "$LOG"
  DEPS_LINE=$(python3 "$HERE/ci_local/deps.py" provision "$RUN/src/lake-manifest.json" "$BASE/deps" "$RUN/src" 2>>"$LOG") \
    || DEPS_LINE="fetched by lake (provisioning failed; see the log)"
fi
echo "ci_local: Lake dependencies: $DEPS_LINE" | tee -a "$LOG"
# T3 (lead, 2026-12-18): the trust-base self-tests start longest first by the times of the last passed,
# pushed gate, kept with its seed (seed/current/selftests.tsv); run_selftests.py reads them through
# RISCH_SELFTEST_TIMES. Without them, the order ci.yml gives.
order_env=()
if [ -s "$SEED_DIR/current/selftests.tsv" ] && cp "$SEED_DIR/current/selftests.tsv" "$OUT/selftest_times.tsv"; then
  order_env=(-e RISCH_SELFTEST_TIMES=/out/selftest_times.tsv)
  order_line="longest first, by the times of seed $(readlink "$SEED_DIR/current" | cut -c1-12)'s gate"
else
  order_line="as ci.yml gives (no times from an earlier gate)"
fi
mounts=(-v "$RUN/src:/work:Z" -v "$OUT:/out:Z" -v "$RUN/run_steps.py:/run_steps.py:ro,Z"
  -v "$RUN/workflow_keys.py:/workflow_keys.py:ro,Z")
if [ "$FRESH" != 1 ]; then
  mounts+=(-v "$BASE/cache/elan-toolchains:/root/.elan/toolchains:Z"
           -v "$BASE/cache/mathlib:/root/.cache/mathlib:Z")
fi
t0=$(date +%s)
start_iso=$(date -u +%Y-%m-%dT%H:%M:%SZ)
GATE_SECS="${CI_LOCAL_TIMEOUT_SECS:-10800}"
timedout=no
if [ -e "$HOSTFAIL" ]; then
  # a host self-test failed before the container started: it is not started, as steps after a failing step are skipped
  echo "ci_local: a host self-test failed; the container is not started" | tee -a "$LOG"
  printf 'n\tname\tstatus\trc\tsecs\tlane\tstart\tend\n' >"$OUT/steps.tsv"
  : >"$OUT/host.tsv"
  rc=1
else
# host monitor (CPU and memory of the host, the container, and everything else)
python3 "$HERE/ci_local/host_monitor.py" "$NAME" --exclude-tree "$HOSTPID" --window-file "$OUT/timing_window" \
  --every "${CI_LOCAL_SAMPLE_SECS:-30}" >"$OUT/host.tsv" 2>>"$LOG" &
MON=$!
# the timing window's watcher (see TW_SLICE above): a stale freeze left by a killed gate is cleared
# first; the marker's deadline is the container's own limit plus 10 minutes
tw_cleanup >>"$LOG" 2>&1
TW_ID=$NAME
{
  until [ -e "$CDONE" ] || [ -e "$OUT/timing_window" ]; do sleep 1; done
  if [ ! -e "$CDONE" ]; then
    if tw_enter "$TW_ID" "$$" "$(( $(date +%s) + GATE_SECS + 600 ))" >>"$LOG" 2>&1; then
      echo "entered $(date +%s)" >"$RUN/timing_window_state"
    else
      echo "freeze-error $(date +%s)" >"$RUN/timing_window_state"
    fi
    until [ -e "$CDONE" ]; do tw_hold >>"$LOG" 2>&1 || echo "freeze-error $(date +%s)" >>"$RUN/timing_window_state"; sleep 2; done
  fi
} &
TWPID=$!

# from $RUN: when the memory cap kills a process, conmon (podman 5.4) writes an empty file `oom`
# into its current directory; here that is $RUN/oom, which the record reports
# The outer bound (lead, 2026-11-10): no step had a time limit, so a hung step held the gate lock
# forever. `timeout` sends TERM (podman run proxies it to the container), then KILL 120 s later;
# the container is then removed by name, in case it outlived its client.
cgp=()
if [ -z "$GSLICE" ]; then
  cpuprio="podman's default cgroup (CI_LOCAL_CGROUP_PARENT empty)"
elif systemctl --user set-property --runtime "$GSLICE" CPUWeight=10000 MemorySwapMax=0 >>"$LOG" 2>&1; then
  # MemorySwapMax=0 (lead, 2026-12-17): no swap for the gate (the container has none either:
  # --memory-swap equals --memory), so a job over its cap fails instead of crawling in swap
  cgp=(--cgroup-parent="$GSLICE"); cpuprio="$GSLICE, CPUWeight=10000, no swap"
else
  cpuprio="podman's default cgroup: setting $GSLICE's CPUWeight failed (see the log)"
fi
lu0=$(light_usec)
# the container id, kept for the out-of-memory check below: `podman run --rm` deletes its --cidfile when it removes
# the container, so a copy is taken as soon as podman writes it (at creation)
( for _ in $(seq 2400); do [ -s "$RUN/cid" ] && { cp "$RUN/cid" "$RUN/cid.keep"; exit 0; }; sleep 0.05; done ) &
CIDPID=$!
(cd "$RUN" && timeout --kill-after=120 "$GATE_SECS" podman run --rm --name "$NAME" --cidfile "$RUN/cid" "${cgp[@]}" \
  --memory "$MEM" --memory-swap "$MEM" --cpus "$CPUS" "${netargs[@]}" \
  -e CI_LOCAL_ROUTECHECK_DECISION="$rc_decision" -e CI_LOCAL_ROUTECHECK_WHY="$rc_why" \
  -e RISCH_MUTATE_SELFTEST_SCOPE="$ms_scope" -e RISCH_MUTATE_SELFTEST_WHY="$ms_why" \
  -e CI_LOCAL_LEAN_DECISION="$lean_decision" -e CI_LOCAL_LEAN_WHY="$lean_why" \
  -e RISCH_STATEMENTS_SCOPE="$stmt_scope" -e RISCH_CHANGED_FILES=/out/changed_files.txt "${order_env[@]}" \
  "${mounts[@]}" -w /work "$IMAGE" python3 /run_steps.py /out) >>"$LOG" 2>&1
rc=$?
kill "$CIDPID" 2>/dev/null; wait "$CIDPID" 2>/dev/null
lu1=$(light_usec)
light_line=$(awk -F'\t' -v a="${lu0:-0}" -v b="${lu1:-0}" 'NR > 1 && $9 != "" && $9 > m { m = $9 }
  END { if (b < a) printf "unknown (rischlight.slice was recreated during the run)"
        else printf "%.0f CPU-s during the container", (b - a) / 1e6
        printf "; at most %.1f cores in a sample (host.tsv column light_cores)", m }' "$OUT/host.tsv")
if [ "$rc" -eq 124 ] || [ $(( $(date +%s) - t0 )) -ge "$GATE_SECS" ]; then
  timedout=yes
  podman rm -f -t 10 "$NAME" >>"$LOG" 2>&1 || true
fi
# the monitor exits within ~2 s of the container (its cgroup gone); kill it if it has not. If it
# never saw the container (no header: a container shorter than its 2 s poll, as in the self-tests),
# it would wait for one that is already gone, so it is stopped at once.
[ -s "$OUT/host.tsv" ] || kill "$MON" 2>/dev/null
for _ in $(seq 20); do kill -0 "$MON" 2>/dev/null || break; sleep 1; done
kill "$MON" 2>/dev/null; wait "$MON" 2>/dev/null
fi
# conmon misses an OOM kill when systemd has already removed the container's scope by the time conmon reads its
# memory.events ("Failed to open cgroups file", 2026-12-21: test_ci_local's memory-cap case), so systemd's own
# journal line for the scope is read too (the lead, 2026-12-21), by the container id (--cidfile), retried briefly.
# Prints yes (the scope's journal has the OOM kill), no (its journal was read: the container's lines, no kill) or
# unknown (no container id kept, journalctl failed, or no line for the scope at all: a container always logs its
# "Started" line, so an empty answer means the journal could not be read; the lead, 2026-12-21).
oom_journal() {
  local cid j jrc seen=0
  cid=$(cat "$RUN/cid.keep" 2>/dev/null)
  [ -n "$cid" ] || { echo unknown; return; }
  for _ in 1 2 3; do
    j=$(journalctl --user -q --no-pager -u "libpod-$cid.scope" 2>/dev/null); jrc=$?
    case "$j" in *"killed by the OOM killer"*) echo yes; return ;; esac
    [ "$jrc" -eq 0 ] && [ -n "$j" ] && seen=1
    sleep 1
  done
  if [ "$seen" = 1 ]; then echo no; else echo unknown; fi
}
if [ -e "$RUN/oom" ]; then oom="yes: the memory cap killed a process"
else
  case "$(oom_journal)" in
    yes) oom="yes: the memory cap killed a process (systemd's journal; conmon missed it)" ;;
    no) oom=no ;;
    *) oom="unknown (no oom file from conmon, and systemd's journal for the container's scope could not be read)" ;;
  esac
fi
t1=$(date +%s)
: >"$CDONE"
wait "$HOSTPID"
[ -n "$TWPID" ] && wait "$TWPID" 2>/dev/null
[ -n "$TW_ID" ] && { tw_leave "$TW_ID" >>"$LOG" 2>&1; TW_ID=""; }
# the capped builds' line and the freeze self-check (host.tsv columns 11 build_cores, 12 in_window)
tw_err=$(grep -c '^freeze-error' "$RUN/timing_window_state" 2>/dev/null)
[ -s "$OUT/host.tsv" ] && build_line=$(awk -F'\t' -v e="${tw_err:-0}" -v st="$(cat "$RUN/timing_window_state" 2>/dev/null | head -1)" \
  -v every="${CI_LOCAL_SAMPLE_SECS:-30}" '
  NR > 1 && $2 != "" { if ($12 == 1) { iw += $11 * every; n++; if ($11 > 0.05) bad++ } else { ow += $11 * every } }
  END { printf "%.0f CPU-s outside the timing window; ", ow
        if (st == "") printf "the window was not entered (S1 did not pass)"
        else printf "%.1f CPU-s in %d samples inside it (host.tsv columns build_cores, in_window)", iw, n
        if (bad || e) printf "; FREEZE FAILED (%d samples with build CPU, %d freeze errors)", bad, e }' "$OUT/host.tsv")
case $build_line in *"FREEZE FAILED"*) freeze_failed=yes ;; *) freeze_failed=no ;; esac
host_ok=$([ -e "$HOSTFAIL" ] && echo no || echo yes)
host_phase="beside the container (T4): $(cat "$RUN/host_phase_secs" 2>/dev/null || echo '?') s from the host clone"
if [ "$host_ok" = no ] && [ -s "$OUT/host.tsv" ]; then
  container_state="stopped: a host self-test failed"
  # rows of the steps that finished before the stop
  [ -s "$OUT/steps.tsv" ] || cp "$OUT/steps.partial.tsv" "$OUT/steps.tsv" 2>/dev/null \
    || printf 'n\tname\tstatus\trc\tsecs\tlane\tstart\tend\n' >"$OUT/steps.tsv"
elif [ "$host_ok" = no ]; then container_state="not started: a host self-test failed"
else container_state=ran; fi
# exactly one row per host self-test (a run that lost one must not pass)
host_rows=$(awk -F'\t' 'NR > 1' "$HOSTTSV" | wc -l)
host_bad=$(awk -F'\t' 'NR > 1 && $3 != "passed"' "$HOSTTSV" | wc -l)

# the container exits 0 or 1 (run_steps.py); anything else is a setup failure (image, podman, OOM)
# (137: killed, e.g. by the memory cap; the step that was running then has no row)
# (the routed check's "skipped (no relevant change; ...)" is not a failure; plain "skipped" is)
notpassed=$(awk -F'\t' 'NR > 1 && $3 != "passed" && $3 !~ /^skipped \(no relevant change; /' \
  "$OUT/steps.tsv" 2>/dev/null | wc -l)
# exactly one routecheck row, agreeing with the decision: `passed` when it had to run, the skip
# status when not (lead, 2026-11-11: a record with neither row is an error)
rc_rows=$(awk -F'\t' 'NR > 1 && $2 ~ /^routecheck / { print $3 }' "$OUT/steps.tsv" 2>/dev/null)
rc_ok=no
if [ "$(printf '%s' "$rc_rows" | grep -c '')" -eq 1 ]; then
  case "$rc_decision:$rc_rows" in
    run:passed|"skip:skipped (no relevant change; "*) rc_ok=yes ;;
  esac
fi
# the mutation harness self-test ran the decided scope (lead, 2026-11-19): when its step passed, its
# log names that scope, and shows t1 passing (full) or no t1 line at all (fast). No such step (the
# self-test's stub workflows): nothing to check, and the record says so.
ms_n=$(awk -F'\t' -v s="$MUTATE_SELFTEST_STEP" 'NR > 1 && $2 == s && $3 == "passed" { print $1 }' \
  "$OUT/steps.tsv" 2>/dev/null)
ms_ok=yes; ms_seen="no step named '$MUTATE_SELFTEST_STEP' passed"
if [ -n "$ms_n" ]; then
  ms_log="$OUT/steps/$(printf '%02d' "$ms_n").log"
  ms_line=$(grep -m1 '^test_mutate_common: scope ' "$ms_log" 2>/dev/null)
  ms_t1=$(grep -cE '^(ok   |FAIL )t1[: ]' "$ms_log" 2>/dev/null)
  ms_t1ok=$(grep -cE '^ok   t1: ' "$ms_log" 2>/dev/null)
  ms_seen="step log: '${ms_line:-no scope line}', $ms_t1ok t1 line(s) passing"
  case "$ms_scope:$ms_line" in
    "full:test_mutate_common: scope full"|"full:test_mutate_common: scope full;"*) [ "$ms_t1ok" -ge 1 ] || ms_ok=no ;;
    "fast:test_mutate_common: scope fast "*|"fast:test_mutate_common: scope fast;"*) [ "$ms_t1" -eq 0 ] || ms_ok=no ;;
    *) ms_ok=no ;;
  esac
fi
# the Lean lanes agree with the decision (lead, 2026-11-20): every Test files row and the kernel
# examples row (exactly one; run_steps.py always plans it) is `passed` when they had to run, the
# skip status when not
# ADR 0060's compiled timing guard (2026-12-07) follows the same decision: exactly one m3timeguard row
lean_rows=$(awk -F'\t' 'NR > 1 && ($2 == "Test files (parallel phase)" || $2 == "Test files (timed phase)" || index($2, "Kernel examples ") == 1 || index($2, "m3timeguard ") == 1) { print $2 "\t" $3 }' "$OUT/steps.tsv" 2>/dev/null)
lean_ok=yes
[ "$(printf '%s\n' "$lean_rows" | grep -c '^Kernel examples ')" -eq 1 ] || lean_ok=no
[ "$(printf '%s\n' "$lean_rows" | grep -c '^m3timeguard ')" -eq 1 ] || lean_ok=no
while IFS=$'\t' read -r lname lstat; do
  [ -n "$lname" ] || continue
  case "$lean_decision:$lstat" in
    run:passed|"skip:skipped (no relevant change; "*) ;;
    *) lean_ok=no ;;
  esac
done <<<"$lean_rows"
lean_seen="$(printf '%s\n' "$lean_rows" | grep -c .) row(s): $(printf '%s\n' "$lean_rows" | cut -f2 | sed 's/ (no relevant change;.*//' | sort | uniq -c | tr -s ' ' | tr '\n' ';')"
# the statement checks (lead, 2026-11-20): scripts/run_selftests.py's decisions agree with its
# table: a script decided to run has a passing row, a skipped one the skip status. A passed
# statement step without its decisions file is an error.
stmt_ok=yes; stmt_seen="no decisions file"; stmt_skipped=""
DEC="$OUT/selftests_decisions.tsv"
if [ -s "$DEC" ]; then
  stmt_bad=$(awk -F'\t' 'FNR == 1 { next } NR == FNR { st[$1] = $2; next } { s = st[$1] }
    $2 == "run" && s != "passed" { print $1 ": decided to run, row " (s == "" ? "missing" : s) }
    $2 == "skip" && s !~ /^skipped \(no relevant change; / { print $1 ": decided to skip, row " (s == "" ? "missing" : s) }' \
    "$OUT/selftests.tsv" "$DEC" 2>/dev/null)
  [ -z "$stmt_bad" ] || stmt_ok=no
  stmt_skipped=$(awk -F'\t' 'NR > 1 && $2 == "skip" { printf "%s%s", (n++ ? ", " : ""), $1 }' "$DEC")
  stmt_seen="$(awk -F'\t' 'NR > 1 && $2 == "run"' "$DEC" | grep -c .) run, $(awk -F'\t' 'NR > 1 && $2 == "skip"' "$DEC" | grep -c .) skipped (no relevant change)${stmt_bad:+; disagreeing: $stmt_bad}"
elif awk -F'\t' -v p="$STMT_STEP_PREFIX" 'NR > 1 && index($2, p) == 1 && $3 == "passed" { f = 1 } END { exit !f }' "$OUT/steps.tsv" 2>/dev/null; then
  stmt_ok=no; stmt_seen="the statement step passed without $DEC"
fi
if [ "$host_rows" -ne "$(echo $HOST_TESTS | wc -w)" ]; then
  echo "ci_local: $host_rows host self-test rows, expected $(echo $HOST_TESTS | wc -w)" >&2
  result="ERROR (host self-tests: $host_rows rows, expected $(echo $HOST_TESTS | wc -w))"
  rc=2
elif [ "$host_bad" -ne 0 ]; then
  result="FAILED"
  rc=1
elif [ "$rc" -eq 0 ] && [ -s "$OUT/steps.tsv" ] && [ "$notpassed" -eq 0 ] && [ "$rc_ok" = no ]; then
  echo "ci_local: no routecheck row agreeing with the decision ($rc_decision): '$rc_rows'" >&2
  result="ERROR (no routecheck row agreeing with the decision '$rc_decision')"
  rc=2
elif [ "$rc" -eq 0 ] && [ -s "$OUT/steps.tsv" ] && [ "$notpassed" -eq 0 ] && [ "$ms_ok" = no ]; then
  echo "ci_local: the mutation harness self-test did not run the decided scope ($ms_scope): $ms_seen" >&2
  result="ERROR (the mutation harness self-test did not run the decided scope '$ms_scope')"
  rc=2
elif [ "$rc" -eq 0 ] && [ -s "$OUT/steps.tsv" ] && [ "$notpassed" -eq 0 ] && [ "$lean_ok" = no ]; then
  echo "ci_local: the Lean lanes' rows do not agree with the decision ($lean_decision): $lean_seen" >&2
  result="ERROR (the Lean lanes' rows do not agree with the decision '$lean_decision')"
  rc=2
elif [ "$rc" -eq 0 ] && [ -s "$OUT/steps.tsv" ] && [ "$notpassed" -eq 0 ] && [ "$stmt_ok" = no ]; then
  echo "ci_local: the statement checks' rows do not agree with their decisions: $stmt_seen" >&2
  result="ERROR (the statement checks' rows do not agree with their decisions)"
  rc=2
elif [ "$rc" -eq 0 ] && [ -s "$OUT/steps.tsv" ] && [ "$notpassed" -eq 0 ] && [ "${oom%%:*}" = yes ]; then
  # the lead, 2026-12-21: a process killed by the memory cap can read as a passing negative control (a compile
  # that "failed", as a perturbed copy must); every step passed, so a kill was absorbed somewhere
  echo "ci_local: every step passed, but the memory cap killed a process during the run ($oom)" >&2
  result="ERROR (the memory cap killed a process during a run whose steps all passed: a kill may have been read as a pass)"
  rc=2
elif [ "$rc" -eq 0 ] && [ -s "$OUT/steps.tsv" ] && [ "$notpassed" -eq 0 ]; then result="passed"
elif [ "$rc" -eq 1 ] && [ -s "$OUT/steps.tsv" ]; then result="FAILED"
else
  echo "ci_local: container exit $rc; see $LOG" >&2
  if [ "$timedout" = yes ]; then
    result="ERROR (container exit $rc: the gate's outer timeout, ${GATE_SECS} s)"
  else
    result="ERROR (container exit $rc$([ "$rc" -eq 137 ] && echo ': killed, e.g. by the memory cap'))"
  fi
  rc=2
  # rows of the steps that finished (run_steps.py writes steps.tsv only at its end)
  cp "$OUT/steps.partial.tsv" "$OUT/steps.tsv" 2>/dev/null \
    || printf 'n\tname\tstatus\trc\tsecs\tlane\tstart\tend\n' >"$OUT/steps.tsv"
fi
secs=$((t1 - t0))
hms=$(printf '%dh%02dm%02ds' $((secs / 3600)) $((secs % 3600 / 60)) $((secs % 60)))

# busy: at least 10% of samples with 2 or more cores in use outside the container (light jobs excluded)
# (scripts/ci_local/busy_report.awk; its self-test is scripts/ci_local/test_busy_report.sh)
busy=$(awk -F'\t' -v nproc="$(nproc)" -f "$HERE/ci_local/busy_report.awk" "$OUT/host.tsv")
# a failed freeze lets capped builds into the timing window: the run counts as busy (rule 12)
[ "${freeze_failed:-no}" = yes ] && busy="yes: capped builds used CPU inside the timing window (freeze failed); otherwise $busy"

rec="${CI_LOCAL_RECORD_DIR:-$REPO/notes/ci-runs}/$SHA.md"
{
  mkdir -p "$(dirname "$rec")"
  [ -f "$rec" ] || printf '# Local CI runs of %s\n\nWritten by `scripts/ci_local.sh`.\n' "$SHA" >"$rec"
  {
    echo
    echo "## Run $start_iso: $result"
    echo
    echo "- Commit: \`$SHA\` ($(git -C "$REPO" log -1 --format='%s' "$SHA" | cut -c1-100))"
    echo "- Image: \`${IMAGE_ID:0:12}\` (scripts/ci_local/Containerfile; base and elan pinned there)"
    echo "- Tree: \`$TREE\` (a commit with this tree has the same sources)"
    echo "- Started $start_iso, wall time $hms ($secs s, container only)"
    echo "- Build: ${SEED_LINE:-not reached}"
    echo "- Trust-base self-tests' start order: ${order_line:-not reached}"
    echo "- Container: $MEM memory (no swap), $CPUS CPUs; download caches: $([ "$FRESH" != 1 ] && echo "kept ($BASE/cache)" || echo "none (CI_LOCAL_FRESH_DOWNLOADS=1)"); $netline; out of memory: $oom"
    echo "- Busy: $busy"
    # the near-limit warning (the lead, 2026-12-21): every timed item at >= 80% of its limit; warns only
    python3 "$HERE/ci_local/near_limit.py" "$OUT" "$RUN/src" "$HOST_SECS" "$lean_decision" 2>/dev/null \
      || echo "- Near limit (>= 80% of its time limit): not computed (scripts/ci_local/near_limit.py failed)"
    echo "- CPU priority: $cpuprio"
    echo "- Light jobs (scripts/heavy_run.sh --light, rischlight.slice; not in Busy): $light_line"
    echo "- Capped builds (scripts/build_run.sh, $TW_SLICE, frozen in the timing window; not in Busy): $build_line"
    echo "- Load wait (gate_merge.sh, before the gate): ${CI_LOCAL_LOAD_WAIT:-none (not started by gate_merge.sh)}"
    echo "- Lock wait (gate_merge.sh, the gate lock): ${CI_LOCAL_LOCK_WAIT:-none (not started by gate_merge.sh)}"
    echo "- Lake dependencies: ${DEPS_LINE:-not reached}"
    echo "- Host clone's Lean packages: ${host_pkgs:-not reached}"
    echo "- Host self-tests: $host_phase; their CPU is host.tsv column host_tests_cores, not in Busy"
    echo "- routecheck: $([ "$rc_decision" = run ] && echo "runs" || echo "skipped (no relevant change)") ($rc_why)"
    echo "- mutation harness self-test: scope $ms_scope ($ms_why); $ms_seen"
    echo "- Lean lanes (Test files, kernel examples): $([ "$lean_decision" = run ] && echo "run" || echo "skipped (no relevant change)") ($lean_why); $lean_seen"
    echo "- statement checks: $stmt_scope ($stmt_why); $stmt_seen${stmt_skipped:+; skipped: $stmt_skipped}"
    echo "- Full log: \`$LOG\`; step logs \`$OUT/steps/\`; host samples \`$OUT/host.tsv\`"
    echo
    # Lane, Start, End (lead, 2026-11-11): the stage or lane of scripts/ci_local/run_steps.py, and
    # the step's start and end in seconds since the container's first step
    echo "| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |"
    echo "|---|------|--------|------|----------|------|-----------|---------|"
    awk -F'\t' 'NR > 1 { printf "| %s | %s | %s | %s | %s | host | | |\n", $1, $2, $3, $4, $5 }' "$HOSTTSV"
    [ "$container_state" = ran ] || echo "| | (container $container_state) | | | | | | |"
    awk -F'\t' 'NR > 1 { printf "| %s | %s | %s | %s | %s | %s | %s | %s |\n", $1, $2, $3, $4, $5, $6, $7, $8 }' "$OUT/steps.tsv"
    echo
    echo "Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone."
    echo "Host self-test logs: \`$OUT/host_selftests/\`."
    if [ -s "$OUT/selftests.tsv" ]; then
      # scripts/run_selftests.py's table (the step "Trust-base self-tests"): each script's
      # result, last line of output, and full log
      echo
      echo "### Trust-base self-tests (each script's output)"
      echo
      echo "| Script | Status | Exit | Time (s) | Last line of output | Log |"
      echo "|---|---|---|---|---|---|"
      # (the log paths are written inside the container as /out/...; the record names them in $OUT)
      awk -F'\t' -v out="$OUT" 'NR > 1 { gsub(/\|/, "\\|", $5); sub(/^\/out\//, out "/", $6); printf "| %s | %s | %s | %s | %s | `%s` |\n", $1, $2, $3, $4, $5, $6 }' "$OUT/selftests.tsv"
    fi
    # the per-file test headroom (ADR 0057 amendment D, D-7; lead, 2026-11-24): T1's data-driven
    # watch list (scripts/t1_watch.py) reads it; the limits are the commit's own run_tests.py
    python3 "$HERE/ci_local/headroom.py" "$OUT" "$RUN/src" "$lean_decision"
  } >>"$rec"
  echo "ci_local: record appended to $rec"
}

# T1: a passed run under gate_merge.sh keeps its container build as a pending seed
if [ -n "${CI_LOCAL_SEED_OUT:-}" ] && [ "$result" = passed ]; then
  if seed_stash "$RUN/src" "$CI_LOCAL_SEED_OUT" "$OUT/build_manifest.txt" && echo "$IMAGE_ID" >"$CI_LOCAL_SEED_OUT/image" \
     && seed_inputs "$RUN/src" >"$CI_LOCAL_SEED_OUT/inputs" \
     && { [ ! -s "$OUT/selftests.tsv" ] || cp "$OUT/selftests.tsv" "$CI_LOCAL_SEED_OUT/selftests.tsv"; }; then
    echo "ci_local: build kept as a pending seed in $CI_LOCAL_SEED_OUT"
  else echo "ci_local: could not keep the build as a seed (no seed from this run)" >&2; fi
fi
if [ "${CI_LOCAL_KEEP:-0}" != 1 ]; then
  # files in the clone belong to this user (rootless: container root maps to this uid)
  podman unshare rm -rf "$RUN/src"
  rm -rf "$RUN/host"
fi
echo "ci_local: $result in $hms; $busy"
exit "$rc"
}
main "$@"; exit $?  # one line: bash parses it whole before running main
