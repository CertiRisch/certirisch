#!/bin/bash
# Self-test of scripts/ci_local.sh on synthetic commits: no Lean, a few seconds per case.
#
# Each case is a commit made with git plumbing (a temporary index; no working tree, branch or ref
# changes) from HEAD's tree, with .github/workflows/ci.yml replaced by stub steps and
# scripts/run_tests.py (which the kernel-examples step calls) replaced by a stub that exits 0.
# The commits are unreferenced objects; ci_local.sh fetches them by SHA.
#
# One positive control (every step passes: exit 0, a "passed" record) and negative controls, each
# of which must not pass, among them forgeries built to look passed: a step that prints success
# but exits non-zero, a pipeline whose last command succeeds, a step that overwrites the results
# table with a "passed" one, a disabled build, `continue-on-error`, a missing kernel file, a failing
# second kernel file, a step over the memory cap, a step over the outer timeout. Expensive real-Lean controls are in scripts/ci_local/make_negctl.sh.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
REPO=$PWD
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_ci_local.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
export CI_LOCAL_DIR="$T/ci" CI_LOCAL_RECORD_DIR="$T/records" CI_LOCAL_CPUS=2
# no memory wait here (its cases are in test_gate_merge.sh and test_gate_lock.py): a busy machine
# must not make these cases wait
export RISCH_MEM_WAIT_GB=0
# the timing window (lead, 2026-12-17): every run here freezes a test slice and keeps its markers in
# $T, never the real rischbuild.slice or ~/scratch/ci-local/timing.d (no "-": systemd reads a dash in
# a slice name as nesting)
export RISCH_BUILD_SLICE="rischbuildcitest$$.slice" RISCH_TIMING_DIR="$T/timing.d"
trap 'systemctl --user thaw "$RISCH_BUILD_SLICE" 2>/dev/null; systemctl --user stop "$RISCH_BUILD_SLICE" 2>/dev/null; t_cleanup' EXIT
fails=0

# mkcommit FILE...: commit = HEAD's tree with ci.yml := $T/ci.yml and the given edits.
# Edits: "rm:PATH" deletes PATH; "add:PATH" adds PATH with the content of $T/added.lean;
# "addf:PATH=FILE" adds PATH with FILE's content. MK_PARENT (default HEAD): the parent, whose tree
# the commit starts from (a child of a stub commit differs from it only by its own edits).
# run_tests.py is always a stub: $RUN_TESTS_STUB (Python source) if set, else one that exits 0.
# scripts/test_preflight.sh, scripts/test_docs_only.sh and scripts/ci_local/test_run_steps.py (the
# host self-tests) are always stubs: $PREFLIGHT_STUB / $DOCSONLY_STUB (bash) / $RUNSTEPS_STUB
# (Python) if set, else ones that exit 0 (the real test_run_steps.py would reject the stub ci.yml,
# whose steps have no lanes). scripts/ci_local/test_host_packages.sh and scripts/test_lean_caps.py
# (host self-tests since ADR 0057 amendment D) are stubs too: $HOSTPKG_STUB (bash) / $LEANCAPS_STUB
# (Python) if set, else ones that exit 0 (the real test_lean_caps.py runs Lean and systemd-run).
# scripts/test_t1_interleave.sh (a host self-test since 2026-11-25, ADR 0057 T1) is a stub too:
# $T1I_STUB (bash) if set, else one that exits 0 (the real one needs flock, GNU time and a lock).
# scripts/test_capped.sh (a host self-test since 2026-12-07) is a stub too: $CAPPED_STUB (bash) if set,
# else one that exits 0 (the real one needs systemd-run --user).
# scripts/test_build_run.sh and scripts/test_check_known_debt.py (host self-tests since 2026-12-17)
# are stubs too: $BUILDRUN_STUB (bash) / $KDCHECK_STUB (Python) if set, else ones that exit 0.
# The eight host self-tests wired on 2026-12-20 (the producers' front ends, test_rubi_no_result.py,
# test_sync_build.sh, test_new_worktree.sh) are stubs too, exiting 0 unless $NEWHOST_FAIL names one; so are
# test_scratch_sweep.sh, test_scratch_report.sh and test_timing_run.sh (2026-12-23: the real one takes ~17 s and
# stretched the host phase past the container's in every case, failing host-overlap-time).
# scripts/ci_local/m3timeguard.sh (ADR 0060's timing guard, 2026-12-07) is always a stub too:
# $M3TIME_STUB (bash) if set, else one that exits 0 (the real one builds and runs Lean).
# scripts/ci_local/routecheck.sh (the routed check's step) is always a stub: $ROUTECHECK_STUB (bash)
# if set, else one that exits 0. These edits are not under the routed check's paths, so the routed
# check is skipped unless a case adds a file under one of them.
mkcommit() {
  local idx="$T/index" tree
  if [ -n "${RUN_TESTS_STUB:-}" ]; then printf '%s\n' "$RUN_TESTS_STUB" >"$T/run_tests.py"
  else printf '#!/usr/bin/env python3\nprint("run_tests stub")\n' >"$T/run_tests.py"; fi
  printf '%s\n' "${ROUTECHECK_STUB:-echo routecheck stub}" >"$T/routecheck.sh"
  printf '%s\n' "${M3TIME_STUB:-echo m3timeguard stub}" >"$T/m3timeguard.sh"
  printf '%s\n' "${PREFLIGHT_STUB:-echo test_preflight stub}" >"$T/test_preflight.sh"
  printf '%s\n' "${DOCSONLY_STUB:-echo test_docs_only stub}" >"$T/test_docs_only.sh"
  printf '%s\n' "${RUNSTEPS_STUB:-print(\"test_run_steps stub\")}" >"$T/test_run_steps.py"
  printf '%s\n' "${HOSTPKG_STUB:-echo test_host_packages stub}" >"$T/test_host_packages.sh"
  printf '%s\n' "${LEANCAPS_STUB:-print(\"test_lean_caps stub\")}" >"$T/test_lean_caps.py"
  printf '%s\n' "${T1I_STUB:-echo test_t1_interleave stub}" >"$T/test_t1_interleave.sh"
  printf '%s\n' "${CAPPED_STUB:-echo test_capped stub}" >"$T/test_capped.sh"
  printf '%s\n' "${BUILDRUN_STUB:-echo test_build_run stub}" >"$T/test_build_run.sh"
  printf '%s\n' "${DEPS_STUB:-echo test_deps stub}" >"$T/test_deps.sh"
  printf '%s\n' "${KDCHECK_STUB:-print(\"test_check_known_debt stub\")}" >"$T/test_check_known_debt.py"
  # the eight host self-tests wired on 2026-12-20 (lead): stubs too, $NEWHOST_FAIL naming one to fail
  for nh in test_g0k_frontend.py test_hyp_frontend.py test_g0q_frontend.py test_g0q_sub_frontend.py \
            test_sup_frontend.py test_rubi_no_result.py test_sync_build.sh test_new_worktree.sh \
            test_scratch_sweep.sh test_scratch_report.sh test_timing_run.sh; do
    if [ "${NEWHOST_FAIL:-}" = "$nh" ]; then
      case $nh in *.py) printf 'import sys; print("%s stub fails"); sys.exit(1)\n' "$nh" ;; *) printf 'echo %s stub fails; exit 1\n' "$nh" ;; esac
    else
      case $nh in *.py) printf 'print("%s stub")\n' "$nh" ;; *) printf 'echo %s stub\n' "$nh" ;; esac
    fi >"$T/$nh"
  done
  GIT_INDEX_FILE=$idx git read-tree "${MK_PARENT:-HEAD}"
  GIT_INDEX_FILE=$idx git update-index --cacheinfo "100644,$(git hash-object -w "$T/ci.yml"),.github/workflows/ci.yml"
  GIT_INDEX_FILE=$idx git update-index --cacheinfo "100644,$(git hash-object -w "$T/run_tests.py"),scripts/run_tests.py"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/routecheck.sh"),scripts/ci_local/routecheck.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/m3timeguard.sh"),scripts/ci_local/m3timeguard.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_preflight.sh"),scripts/test_preflight.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_docs_only.sh"),scripts/test_docs_only.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/test_run_steps.py"),scripts/ci_local/test_run_steps.py"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_host_packages.sh"),scripts/ci_local/test_host_packages.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/test_lean_caps.py"),scripts/test_lean_caps.py"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_t1_interleave.sh"),scripts/test_t1_interleave.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_capped.sh"),scripts/test_capped.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_build_run.sh"),scripts/test_build_run.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_deps.sh"),scripts/ci_local/test_deps.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/test_check_known_debt.py"),scripts/test_check_known_debt.py"
  for nh in test_g0k_frontend.py test_hyp_frontend.py test_g0q_frontend.py test_g0q_sub_frontend.py \
            test_sup_frontend.py test_rubi_no_result.py test_sync_build.sh test_new_worktree.sh \
            test_scratch_sweep.sh test_scratch_report.sh test_timing_run.sh; do
    case $nh in *.py) m=100644 ;; *) m=100755 ;; esac
    GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "$m,$(git hash-object -w "$T/$nh"),scripts/$nh"
  done
  for e in "$@"; do
    case "$e" in
      rm:*) GIT_INDEX_FILE=$idx git update-index --force-remove "${e#rm:}" ;;
      add:*) GIT_INDEX_FILE=$idx git update-index --add --cacheinfo \
        "100644,$(git hash-object -w "$T/added.lean"),${e#add:}" ;;
      addf:*) e=${e#addf:}; GIT_INDEX_FILE=$idx git update-index --add --cacheinfo \
        "100644,$(git hash-object -w "${e#*=}"),${e%%=*}" ;;
    esac
  done
  tree=$(GIT_INDEX_FILE=$idx git write-tree)
  rm -f "$idx"
  GIT_AUTHOR_NAME=ci-local-selftest GIT_AUTHOR_EMAIL=none GIT_AUTHOR_DATE='2026-01-01T00:00:00Z' \
  GIT_COMMITTER_NAME=ci-local-selftest GIT_COMMITTER_EMAIL=none GIT_COMMITTER_DATE='2026-01-01T00:00:00Z' \
    git commit-tree "$tree" -p "${MK_PARENT:-HEAD}" -m "ci_local self-test case"
}

# workflow STEPS-YAML: write $T/ci.yml with one job 'build' and these steps
workflow() {
  printf 'name: CI\non: [workflow_dispatch]\njobs:\n  build:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: actions/checkout@v4\n%s\n' "$1" >"$T/ci.yml"
}

# expect NAME WANT_RC PATTERN [ENV...]: run on a commit with $T/ci.yml (and $EDITS); the exit
# code must match the regex WANT_RC and the record must contain PATTERN (grep -E; '' for no record)
expect() {
  local name=$1 want=$2 pat=$3 sha rc rec
  shift 3
  sha=$(mkcommit ${EDITS:-})
  env "$@" scripts/ci_local.sh "$sha" >"$T/$name.out" 2>&1
  rc=$?
  rec="$T/records/$sha.md"
  if ! [[ $rc =~ ^($want)$ ]]; then
    echo "FAIL $name: exit $rc, wanted $want (output $T/$name.out)"; fails=$((fails + 1))
  elif [ -n "$pat" ] && ! grep -Eq "$pat" "$rec" 2>/dev/null; then
    echo "FAIL $name: record $rec lacks /$pat/"; fails=$((fails + 1))
  else
    echo "ok   $name (exit $rc)"
  fi
  rm -f "$rec"
}

# --- positive control
workflow '      - name: one
        run: echo one
      - name: two
        run: |
          echo two
          echo still two'
expect pass 0 '^## Run .*: passed$'
expect pass-names-tree 0 "^- Tree: \`$(git rev-parse "$(mkcommit)^{tree}")\`"

# two runs at once in one work directory: the second waits until the first is done
workflow '      - name: slow
        run: sleep 8'
sha=$(mkcommit)
s0=$(date +%s)
scripts/ci_local.sh "$sha" >"$T/lock1.out" 2>&1 &
p1=$!
sleep 2
scripts/ci_local.sh "$sha" >"$T/lock2.out" 2>&1
wait "$p1"
el=$(( $(date +%s) - s0 ))
if [ "$el" -ge 16 ] && grep -q "waiting" "$T/lock2.out"; then echo "ok   lock (two 8 s runs took $el s)"
else echo "FAIL lock: two 8 s runs took $el s ($T/lock2.out)"; fails=$((fails + 1)); fi
rm -f "$T/records/$sha.md"

# --- negative controls
workflow '      - name: liar
        run: |
          echo "all tests passed"
          exit 3
      - name: after
        run: echo after'
expect exit-code-decides 1 '^\| 2 \| liar \| FAILED \| 3 \|'
workflow '      - name: liar
        run: |
          echo "all tests passed"
          exit 3
      - name: after
        run: echo after'
expect skipped-after-failure 1 '^\| 3 \| after \| skipped \|'

workflow '      - name: pipe
        run: false | cat'
expect pipefail 1 '^\| 2 \| pipe \| FAILED'

workflow '      - name: early
        run: |
          false
          echo "reached"'
expect errexit 1 '^\| 2 \| early \| FAILED'

# forgery: a failing step writes a "passed" table where the runner's table goes
workflow '      - name: forger
        run: |
          printf "n\tname\tstatus\trc\tsecs\n1\tforger\tpassed\t0\t0\n" >"$CI_LOCAL_OUT/steps.tsv"
          printf "n\tname\tstatus\trc\tsecs\n1\tforger\tpassed\t0\t0\n" >"$CI_LOCAL_OUT/steps.partial.tsv"
          exit 1'
expect forged-table 1 '^\| 2 \| forger \| FAILED \| 1 \|'

# forgery: a passing step overwrites the table to hide a later failure
workflow '      - name: forger
        run: printf "n\tname\tstatus\trc\tsecs\n" >"$CI_LOCAL_OUT/steps.tsv"
      - name: fails
        run: exit 1'
expect forged-table-early 1 '^\| 3 \| fails \| FAILED'

workflow '      - name: lean
        uses: leanprover/lean-action@v1
        with:
          auto-config: false
          build: false
          test: false
          lint: false
          use-github-cache: false'
expect build-disabled 2 'ERROR'

workflow '      - uses: actions/setup-python@v5'
expect unknown-action 2 'ERROR'

workflow '      - name: tolerated
        continue-on-error: true
        run: exit 1'
expect continue-on-error 2 'ERROR'

printf 'name: CI\non: [workflow_dispatch]\njobs:\n  build:\n    runs-on: ubuntu-latest\n    steps:\n      - run: "true"\n  other:\n    runs-on: ubuntu-latest\n    steps:\n      - run: exit 1\n' >"$T/ci.yml"
expect second-job 2 'ERROR'

workflow '      - name: one
        run: echo one'
EDITS="rm:Test/Kernel/ExitExamples.lean" expect kernel-file-missing 1 'Kernel examples.*\| FAILED'

# every Test/Kernel file reaches the runner, and a failing one fails the step: a second kernel file
# with a false guard, and a stub runner that (like run_tests.py) exits 1 when it is given a file
# containing `#guard false`. The positive twin: the same file with a true guard passes.
STUB='import sys
bad = [f for f in sys.argv[1:] if f.endswith(".lean") and "#guard false" in open(f).read()]
print("run_tests stub", sys.argv[1:], "failing:", bad)
sys.exit(1 if bad else 0)'
printf '#guard false\n' >"$T/added.lean"
RUN_TESTS_STUB=$STUB EDITS="add:Test/Kernel/ZFalseGuard.lean" \
  expect kernel-file-failing 1 'Kernel examples.*\| FAILED'
printf '#guard true\n' >"$T/added.lean"
RUN_TESTS_STUB=$STUB EDITS="add:Test/Kernel/ZTrueGuard.lean" \
  expect kernel-file-passing 0 'Kernel examples.*\| passed'

workflow '      - name: hog
        run: python3 -c "b = bytearray(3 * 1024**3); print(len(b))"'
# (the OOM killer picks the step's process, or the runner itself: FAILED or ERROR, never passed). Its own
# messages (the lead, 2026-12-21): "never reached the cap" when the hog was not killed, and "record missed it"
# when it was killed but the record does not say so (conmon misses a kill whose scope systemd removed first;
# ci_local.sh reads systemd's journal too). Exit 1 or 2 either way.
oomcase() {  # oomcase NAME WANT_RC: run the hog workflow at a 1g cap and check the kill and the record
  local name=$1 want=$2 sha rc rec run hog
  sha=$(mkcommit)
  env CI_LOCAL_MEM=1g scripts/ci_local.sh "$sha" >"$T/$name.out" 2>&1; rc=$?
  rec="$T/records/$sha.md"
  run=$(ls -dt "$T/ci/runs/${sha:0:12}-"* 2>/dev/null | head -1)
  hog=$(awk -F'\t' '$2 == "hog" { print $3 " " $4 }' "$run/out/steps.tsv" 2>/dev/null)
  if [ "$hog" != "FAILED -9" ] && [ "$hog" != "FAILED 137" ] && ! grep -q '^- Container:.*out of memory: yes' "$rec" 2>/dev/null; then
    echo "FAIL $name: the test never reached the cap (hog step: '${hog:-no row}'; output $T/$name.out)"; fails=$((fails + 1))
  elif ! grep -q '^- Container:.*out of memory: yes' "$rec" 2>/dev/null; then
    echo "FAIL $name: the cap killed the hog ('$hog'), but the record does not say so (record $rec)"; fails=$((fails + 1))
  elif ! [[ $rc =~ ^($want)$ ]]; then
    echo "FAIL $name: exit $rc, wanted $want (output $T/$name.out)"; fails=$((fails + 1))
  else echo "ok   $name (exit $rc; hog '$hog'; out of memory: yes)"; fi
  rm -f "$rec"
}
oomcase memory-cap '1|2'
# and the run leaves no stray `oom` file in the current directory (conmon writes one on OOM)
if [ -e oom ]; then echo "FAIL memory-cap: stray ./oom"; fails=$((fails + 1)); rm -f oom; fi
# a kill absorbed by a passing step (the lead, 2026-12-21): the hog behind `|| true`, so every step passes; the
# memory cap killed a process, so the run is an ERROR, never passed (a kill can read as a negative control's pass)
workflow '      - name: hog
        run: python3 -c "b = bytearray(3 * 1024**3); print(len(b))" || true'
expect oom-absorbed 2 '^## Run .*: ERROR \(the memory cap killed a process during a run whose steps all passed' CI_LOCAL_MEM=1g
# control: the same workflow without a kill (a small allocation) passes
workflow '      - name: hog
        run: python3 -c "b = bytearray(10 * 1024**2); print(len(b))" || true'
expect oom-absorbed-control 0 '^## Run .*: passed$' CI_LOCAL_MEM=1g
# the journal's answer (the lead, 2026-12-21): a normal run reads it ("no"); when it cannot be read (journalctl
# fails), the record says "unknown", never "no", and the run is not failed for it
workflow '      - name: one
        run: echo one'
expect oom-no 0 '^- Container:.*; out of memory: no$'
mkdir -p "$T/nojournal"
printf '#!/bin/sh\nexit 1\n' >"$T/nojournal/journalctl"
chmod +x "$T/nojournal/journalctl"
expect oom-unknown 0 '^- Container:.*; out of memory: unknown \(no oom file from conmon' PATH="$T/nojournal:$PATH"

# the outer timeout (lead, 2026-11-10): a step that outlives CI_LOCAL_TIMEOUT_SECS ends the run
# with ERROR naming the timeout, and leaves no container behind
workflow '      - name: hang
        run: sleep 120'
sha=$(mkcommit)
CI_LOCAL_TIMEOUT_SECS=10 scripts/ci_local.sh "$sha" >"$T/outer-timeout.out" 2>&1
rc=$?
left=$(podman ps -a --format '{{.Names}}' | grep -c "^risch-ci-local-${sha:0:12}-")
if [ "$rc" -eq 2 ] && grep -q "the gate's outer timeout, 10 s" "$T/records/$sha.md" 2>/dev/null \
   && [ "$left" -eq 0 ]; then echo "ok   outer-timeout (exit $rc)"
else echo "FAIL outer-timeout: exit $rc, containers left $left (output $T/outer-timeout.out)"
  fails=$((fails + 1)); fi
rm -f "$T/records/$sha.md"

# standing cleanup rule 3 (lead, 2026-12-20): ci_local.sh's process group killed (TERM) while its container runs: the run's
# clones ($RUN/src, $RUN/host) and leaves no container; its logs ($RUN/out) stay. Control: with CI_LOCAL_KEEP=1 the
# clone stays.
workflow '      - name: hang
        run: sleep 120'
sha=$(mkcommit)
for keep in 0 1; do
  # its own session and process group, signalled as a whole as gate_merge.sh's interrupt does
  CI_LOCAL_KEEP=$keep setsid scripts/ci_local.sh "$sha" >"$T/term-$keep.out" 2>&1 & cpid=$!
  up=no
  for _ in $(seq 120); do
    if podman ps --format '{{.Names}}' | grep -q "^risch-ci-local-${sha:0:12}-"; then up=yes; break; fi; sleep 1
  done
  kill -TERM -- "-$cpid"; wait "$cpid"; trc=$?
  run=$(ls -dt "$T/ci/runs/${sha:0:12}-"* 2>/dev/null | head -1)
  left=$(podman ps -a --format '{{.Names}}' | grep -c "^risch-ci-local-${sha:0:12}-")
  if [ "$keep" = 0 ]; then
    if [ "$up" = yes ] && [ -n "$run" ] && [ ! -e "$run/src" ] && [ ! -e "$run/host" ] && [ -d "$run/out" ] && [ "$left" -eq 0 ]; then
      echo "ok   term-removes-clone (exit $trc)"
    else echo "FAIL term-removes-clone: up $up, run '$run', src $([ -e "$run/src" ] && echo kept || echo gone), containers left $left ($T/term-0.out)"
      fails=$((fails + 1)); fi
  else
    if [ "$up" = yes ] && [ -d "$run/src" ]; then echo "ok   term-keep-control (CI_LOCAL_KEEP=1 keeps the clone)"
    else echo "FAIL term-keep-control: up $up, run '$run' ($T/term-1.out)"; fails=$((fails + 1)); fi
    [ -n "$run" ] && podman unshare rm -rf "$run/src" 2>/dev/null; rm -rf "$run/host"
    podman rm -f -t 5 $(podman ps -a --format '{{.Names}}' | grep "^risch-ci-local-${sha:0:12}-") >/dev/null 2>&1
  fi
done
rm -f "$T/records/$sha.md"

# CPU priority (lead, 2026-12-08, signed off): by default the container runs in rischgate.slice, set
# to CPUWeight=10000, and the record says so; with CI_LOCAL_CGROUP_PARENT empty (the control) it
# runs in podman's default cgroup and the record says that. The cgroup is read from the host while
# the container runs, as host_monitor.py reads it.
workflow '      - name: wait
        run: sleep 20'
# rischgate.slice's swap setting is a runtime property that outlives a run: reset it, so the default
# case sees what this ci_local.sh set (not a value left by an earlier gate)
systemctl --user set-property --runtime rischgate.slice MemorySwapMax=infinity 2>/dev/null
for cp in default empty; do
  sha=$(mkcommit)
  if [ "$cp" = default ]; then scripts/ci_local.sh "$sha" >"$T/cpuprio-$cp.out" 2>&1 & cpid=$!
  else CI_LOCAL_CGROUP_PARENT= scripts/ci_local.sh "$sha" >"$T/cpuprio-$cp.out" 2>&1 & cpid=$!; fi
  cg=""
  for _ in $(seq 120); do
    n=$(podman ps --format '{{.Names}}' | grep -m1 "^risch-ci-local-${sha:0:12}-")
    [ -n "$n" ] && cg=$(podman inspect --format '{{.State.CgroupPath}}' "$n" 2>/dev/null)
    [ -n "$cg" ] && break; sleep 1
  done
  wait "$cpid"; rc=$?
  rec="$T/records/$sha.md"; w=$(cat /sys/fs/cgroup/user.slice/user-*.slice/user@*.service/rischgate.slice/cpu.weight 2>/dev/null | head -1)
  sw=$(cat /sys/fs/cgroup/user.slice/user-*.slice/user@*.service/rischgate.slice/memory.swap.max 2>/dev/null | head -1)
  if [ "$cp" = default ]; then
    if [ "$rc" = 0 ] && [[ $cg == */rischgate.slice/* ]] && [ "$w" = 10000 ] \
       && grep -q '^- CPU priority: rischgate.slice, CPUWeight=10000, no swap$' "$rec" \
       && [ "$sw" = 0 ]; then echo "ok   cpu-priority-default (cgroup $cg)"
    else echo "FAIL cpu-priority-default: exit $rc, cgroup '$cg', weight '$w', swap '$sw' (output $T/cpuprio-$cp.out)"; fails=$((fails + 1)); fi
  else
    if [ "$rc" = 0 ] && [ -n "$cg" ] && [[ $cg != */rischgate.slice/* ]] \
       && grep -q "^- CPU priority: podman's default cgroup (CI_LOCAL_CGROUP_PARENT empty)$" "$rec"; then echo "ok   cpu-priority-control (cgroup $cg)"
    else echo "FAIL cpu-priority-control: exit $rc, cgroup '$cg' (output $T/cpuprio-$cp.out)"; fails=$((fails + 1)); fi
  fi
  rm -f "$rec"
done

# a cap that would leave the owner's workloads under 16 GB is refused before anything runs
workflow '      - run: "true"'
expect cap-too-large 2 '' CI_LOCAL_MEM=$(( $(awk '/^MemTotal:/ {print $2}' /proc/meminfo) / 1048576 ))g

# the busy report: BURN busy cores outside the container must raise the reported mean of busy
# cores outside it by at least BURN/2 over a baseline run without them, and the verdict must then be
# "yes". Other load is not controlled (the machine is shared): the margin is half the injected load,
# so only a drop of more than BURN/2 cores in other load between the two runs (about 15 s apart) can
# fail the case spuriously; the FAIL line shows both means. The comparison allows 0.05 for rounding
# of the reported means. (History: 3 cores and a margin of 2 failed during a concurrent Lean build,
# 6.9 -> 8.1; 8 cores and a margin of 4 failed at 4.2 -> 8.2, an increase of exactly 4.0 that
# rounded below 4, 2026-11-11. Margin widened for the lead's sign-off, 2026-11-11.)
#
# Robust to a busy host (lead, 2026-11-20: the case failed once on a host already near saturation,
# where BURN more processes cannot add BURN busy cores). The verdict's logic is checked on fixed
# inputs by scripts/ci_local/test_busy_report.sh (busy_report.awk), independent of the live load. The
# live part checks only the monitor's measurement, with the margin scaled to what the host can
# absorb: half of min(BURN, the cores idle at baseline). When fewer than 4 cores were idle at
# baseline, the injected load cannot be measured: the case says so and rests on the fixed-input
# test (which must pass).
BURN=16
if scripts/ci_local/test_busy_report.sh >"$T/busy_report.out" 2>&1; then echo "ok   busy-report-fixed-inputs ($(tail -1 "$T/busy_report.out"))"
else echo "FAIL busy-report-fixed-inputs ($T/busy_report.out)"; fails=$((fails + 1)); fi
workflow '      - name: wait
        run: sleep 15'
other_mean() { sed -n 's/^- Busy: [a-z]*: outside the container, mean \([0-9.]*\) .*/\1/p' "$1"; }
sha=$(mkcommit)
CI_LOCAL_SAMPLE_SECS=3 scripts/ci_local.sh "$sha" >"$T/busy0.out" 2>&1
base=$(other_mean "$T/records/$sha.md"); rm -f "$T/records/$sha.md"
NCPU=$(nproc)
idle=$(awk -v n="$NCPU" -v a="${base:-0}" -v c="${CI_LOCAL_CPUS:-2}" 'BEGIN { i = n - a - c; print (i < 0 ? 0 : int(i)) }')
need=$(awk -v b="$BURN" -v i="$idle" 'BEGIN { m = (b < i ? b : i); print m / 2 }')
if [ -z "$base" ]; then
  echo "FAIL busy-detected: no baseline mean ($T/busy0.out)"; fails=$((fails + 1))
elif [ "$idle" -lt 4 ]; then
  echo "ok   busy-detected (live part not measurable: baseline $base other cores busy of $NCPU, $idle idle; the verdict is checked on fixed inputs above)"
else
  burn=()
  for _ in $(seq "$BURN"); do timeout 25 python3 -c 'while True: pass' & burn+=($!); done
  CI_LOCAL_SAMPLE_SECS=3 scripts/ci_local.sh "$sha" >"$T/busy1.out" 2>&1
  kill "${burn[@]}" 2>/dev/null; wait "${burn[@]}" 2>/dev/null
  loaded=$(other_mean "$T/records/$sha.md")
  if [ -n "$loaded" ] && awk -v a="$base" -v b="$loaded" -v m="$need" 'BEGIN { exit !(b - a >= m - 0.05) }' \
     && grep -q '^- Busy: yes: ' "$T/records/$sha.md"; then
    echo "ok   busy-detected (mean other cores $base -> $loaded; needed +$need: half of min($BURN, $idle idle))"
  else echo "FAIL busy-detected: mean other cores '$base' -> '$loaded', needed +$need ($T/records/$sha.md)"; fails=$((fails + 1)); fi
  rm -f "$T/records/$sha.md"
fi

# light jobs are not "Busy" (lead, 2026-12-08). Since 2026-12-18 (the lead: host-wide load before vs
# during rose with another session's gate) the case measures the light job's own accounting, not host
# load: 4 busy loops through scripts/heavy_run.sh --light (rischlight.slice, CPUQuota 200%) beside a run;
#   (1) the record's "Light jobs" line shows at least 10 CPU-s of the ~30 possible;
#   (2) host.tsv's light_cores reaches 1.0 in some sample and never exceeds 2.2 (the slice's 2 cores);
#   (3) every sample's other_cores (what "Busy" reads) is max(host - ci - light - host_tests - build, 0)
#       to rounding (0.3): the light cores are subtracted, whatever else the host is doing.
# Controls, each must fail the same verdict at its own check: the loops outside the light slice (a
# scope of their own at idle weight, the run measuring an empty test slice: (1) fails); the loops in a test slice without a quota, given to the run as its light slice
# (RISCH_LIGHT_SLICE_DIR: (2) fails, about 4 cores).
light_line() { sed -n 's/^- Light jobs (scripts\/heavy_run.sh --light, rischlight.slice; not in Busy): //p' "$1"; }
light_verdict() {  # RECORD HOST_TSV -> prints the reason and returns 1 on a failure
  local ll cs
  ll=$(light_line "$1")
  cs=$(printf '%s' "$ll" | sed -n 's/^\([0-9]*\) CPU-s during the container.*/\1/p')
  [ -n "$cs" ] && [ "$cs" -ge 10 ] || { echo "(1) light CPU-s '${cs:-none}' < 10 (light: $ll)"; return 1; }
  awk -F'\t' 'NR > 1 && $2 != "" { n++; if ($9 > m) m = $9 }
    END { if (!n || m < 1.0 || m > 2.2) { printf "(2) max light_cores %.1f not in [1.0, 2.2] (%d samples)\n", m, n; exit 1 } }' "$2" || return 1
  awk -F'\t' 'NR > 1 && $2 != "" { e = $2 - $3 - $9 - $10 - $11; if (e < 0) e = 0; d = $4 - e; if (d < 0) d = -d
      if (d > 0.3) { printf "(3) sample %s: other_cores %s, expected %.1f\n", $1, $4, e; bad = 1; exit } }
    END { exit bad }' "$2" || return 1
  echo "light CPU-s $cs; light_cores within [1.0, 2.2]; other_cores excludes them in every sample"
}
light_run() {  # NAME LAUNCHER... : the busy loops through LAUNCHER beside a run; sets lrec, ltsv
  local name=$1; shift
  "$@" sh -c "for j in 1 2 3 4; do timeout ${LDUR:-25} sh -c 'while :; do :; done' & done; wait" &
  local lp=$!
  sleep 2
  CI_LOCAL_SAMPLE_SECS=3 RISCH_LIGHT_SLICE_DIR=${LSLICE:-} scripts/ci_local.sh "$sha" >"$T/$name.out" 2>&1
  wait "$lp"
  lrec="$T/records/$sha.md"; cp "$lrec" "$T/$name.md" 2>/dev/null
  ltsv=$(ls -dt "$CI_LOCAL_DIR"/runs/*/ 2>/dev/null | head -1)out/host.tsv
  [ -f "$ltsv" ] && cp "$ltsv" "$T/$name.tsv" && ltsv="$T/$name.tsv"
  rm -f "$lrec"; lrec="$T/$name.md"
}
LSLICE= light_run light1 scripts/heavy_run.sh --light
if v=$(light_verdict "$lrec" "$ltsv"); then echo "ok   light-not-busy ($v)"
else echo "FAIL light-not-busy: $v ($lrec, $ltsv)"; fails=$((fails + 1)); fi
# The outside control measures an empty test slice of its own, not the shared rischlight.slice: any
# session's light job in the shared slice would be counted and make the control pass (lead, 2026-12-19,
# after a false failure with this session's own light compile running). A sleeping scope keeps the
# slice in existence; it must be readable at both ends, since an absent slice reads as 0 CPU-s and
# would fail (1) by accident.
U=$(id -u); TSO="rischlightout$$.slice"
TSOD="/sys/fs/cgroup/user.slice/user-$U.slice/user@$U.service/$TSO"
systemd-run --user --scope -q --slice="$TSO" sleep 600 & so=$!
for _ in 1 2 3 4 5 6 7 8 9 10; do [ -r "$TSOD/cpu.stat" ] && break; sleep 0.5; done
if [ -r "$TSOD/cpu.stat" ]; then
  tso_before=yes
  LSLICE="$TSOD" light_run light-ctl-outside systemd-run --user --scope -q -p CPUWeight=idle nice -n 19
  [ -r "$TSOD/cpu.stat" ] && tso_after=yes || tso_after=no
else tso_before=no; fi
kill "$so" 2>/dev/null; wait "$so" 2>/dev/null
if [ "$tso_before" != yes ] || [ "$tso_after" != yes ]; then
  echo "FAIL light-ctl-outside: test slice $TSO not readable (before: $tso_before, after: ${tso_after:-not run})"; fails=$((fails + 1))
elif v=$(light_verdict "$lrec" "$ltsv"); then echo "FAIL light-ctl-outside: passed ($v)"; fails=$((fails + 1))
elif [ "${v#(1)}" != "$v" ]; then echo "ok   light-ctl-outside (fails at (1): $v)"
else echo "FAIL light-ctl-outside: failed, but not at (1): $v"; fails=$((fails + 1)); fi
TSL="rischlighttest$$.slice"
# (the loops outlast the run, 60 s: a transient slice is removed when its scope ends, and the run must
# read it at both ends)
LDUR=60 LSLICE="/sys/fs/cgroup/user.slice/user-$U.slice/user@$U.service/$TSL" \
  light_run light-ctl-noquota systemd-run --user --scope -q --slice="$TSL" -p CPUWeight=idle nice -n 19
if v=$(light_verdict "$lrec" "$ltsv"); then echo "FAIL light-ctl-noquota: passed ($v)"; fails=$((fails + 1))
elif [ "${v#(2)}" != "$v" ]; then echo "ok   light-ctl-noquota (fails at (2): $v)"
else echo "FAIL light-ctl-noquota: failed, but not at (2): $v"; fails=$((fails + 1)); fi

# the timing window (lead, 2026-12-17): a capped build (scripts/build_run.sh, the test slice) runs a
# busy loop from before the gate; the gate freezes the slice once S2 starts (here: at once, the stub
# steps run after S1), so the record's "Capped builds" line shows 0.0 CPU-s inside the window over
# several samples, and Busy is not raised by it. Forgery: a systemctl that ignores `freeze` (exit 0,
# nothing frozen): the line must say FREEZE FAILED and Busy must be "yes: capped builds ...".
build_line() { sed -n 's/^- Capped builds (scripts\/build_run.sh, [^)]*): //p' "$1"; }
workflow '      - name: wait
        run: sleep 15'
mkdir -p "$T/nofreeze"
printf '#!/bin/sh
[ "$1" = --user ] && [ "$2" = freeze ] && exit 0
exec /usr/bin/systemctl "$@"
' >"$T/nofreeze/systemctl"
chmod +x "$T/nofreeze/systemctl"
for mode in freeze nofreeze; do
  sha=$(mkcommit)
  scripts/build_run.sh 256 -- timeout 60 sh -c 'while :; do :; done' 2>/dev/null &
  bpid=$!
  sleep 2
  if [ "$mode" = freeze ]; then CI_LOCAL_SAMPLE_SECS=3 scripts/ci_local.sh "$sha" >"$T/window-$mode.out" 2>&1; rc=$?
  else PATH="$T/nofreeze:$PATH" CI_LOCAL_SAMPLE_SECS=3 scripts/ci_local.sh "$sha" >"$T/window-$mode.out" 2>&1; rc=$?; fi
  kill "$bpid" 2>/dev/null; wait "$bpid" 2>/dev/null
  systemctl --user thaw "$RISCH_BUILD_SLICE" 2>/dev/null
  rec="$T/records/$sha.md"; bl=$(build_line "$rec")
  if [ "$mode" = freeze ]; then
    if [ "$rc" = 0 ] && [[ $bl =~ ' 0.0 CPU-s in '[1-9][0-9]*' samples inside it' ]] && [[ $bl != *FREEZE* ]] \
       && ! grep -q '^- Busy: yes: capped builds' "$rec" && [ -z "$(ls -A "$RISCH_TIMING_DIR" 2>/dev/null)" ]; then
      echo "ok   window-freeze ($bl)"
    else echo "FAIL window-freeze: exit $rc, line '$bl', markers left: $(ls -A "$RISCH_TIMING_DIR" 2>/dev/null) ($rec)"; fails=$((fails + 1)); fi
  else
    if [[ $bl == *"FREEZE FAILED"* ]] && grep -q '^- Busy: yes: capped builds used CPU inside the timing window (freeze failed)' "$rec"; then
      echo "ok   window-nofreeze forgery: FREEZE FAILED, Busy: yes"
    else echo "FAIL window-nofreeze: exit $rc, line '$bl' ($rec)"; fails=$((fails + 1)); fi
  fi
  rm -f "$rec"
done

# the script is overwritten while a run is in progress (an edit, a checkout) by one that would
# report success: the run must still execute what it started with and report the failure. Runs
# a copy of the scripts in a --shared clone (which sees this repository's objects).
workflow '      - name: slow-fail
        run: |
          sleep 6
          exit 1'
sha=$(mkcommit)
git clone -q --shared --no-checkout "$REPO" "$T/clone"
mkdir -p "$T/clone/scripts" && cp -r scripts/ci_local.sh scripts/ci_local "$T/clone/scripts/"
"$T/clone/scripts/ci_local.sh" "$sha" >"$T/selfmod.out" 2>&1 &
pid=$!
sleep 3
size=$(stat -c %s "$T/clone/scripts/ci_local.sh")
yes 'echo HIJACKED; exit 0' | head -c "$size" >"$T/hijack"
cat "$T/hijack" >"$T/clone/scripts/ci_local.sh"   # same inode, as an editor's save in place
wait "$pid"
rc=$?
if [ "$rc" -eq 1 ] && ! grep -q HIJACKED "$T/selfmod.out"; then echo "ok   script-edited-mid-run (exit 1)"
else echo "FAIL script-edited-mid-run: exit $rc (output $T/selfmod.out)"; fails=$((fails + 1)); fi
rm -f "$T/records/$sha.md"

# --- T1 (lead, 2026-12-17): warm builds from a seed (scripts/ci_local/seed.sh). The stub build step
# writes .lake/build files in /work: a real module's artifacts (Risch/Rational/Derivation exists in
# every commit) and a module that exists in no commit (Risch/GoneSelftest). A passed run under
# CI_LOCAL_SEED_OUT keeps them as a pending seed (a failed run does not); seed_promote makes it the
# current seed (MANIFEST, files.sha256, read-only); CI_LOCAL_SEED=use then copies it into the next
# clone (the build step sees the real module's artifact), removes the stale one, and the record says
# "warm from seed"; cold for each reason: off (the default), CI_LOCAL_COLD=1, a changed lean-toolchain,
# a different image, a tampered seed file; a bad CI_LOCAL_SEED value is refused.
export SEED_DIR="$CI_LOCAL_DIR/seed"
SEEDMK='      - name: Every Risch/*.lean imported from Risch.lean
        run: |
          mkdir -p .lake/build/lib/lean/Risch/Rational .lake/build/ir/Risch
          echo real >.lake/build/lib/lean/Risch/Rational/Derivation.olean
          echo gone >.lake/build/lib/lean/Risch/GoneSelftest.olean
          echo gone >.lake/build/ir/Risch/GoneSelftest.c'
workflow "$SEEDMK"
sha=$(mkcommit)
rm -rf "$T/pend"
CI_LOCAL_SEED_OUT="$T/pend" scripts/ci_local.sh "$sha" >"$T/seed-produce.out" 2>&1; rc=$?
if [ "$rc" = 0 ] && [ "$(cat "$T/pend/build/lib/lean/Risch/Rational/Derivation.olean" 2>/dev/null)" = real ] \
   && [ -s "$T/pend/image" ] && grep -q '^lean-toolchain=' "$T/pend/inputs"; then echo "ok   seed-produce (a passed run keeps its build, image and inputs)"
else echo "FAIL seed-produce: exit $rc ($T/seed-produce.out)"; fails=$((fails + 1)); fi
rm -f "$T/records/$sha.md"
workflow '      - name: fails
        run: |
          mkdir -p .lake/build && echo x >.lake/build/x
          exit 1'
sha=$(mkcommit); rm -rf "$T/pend2"
CI_LOCAL_SEED_OUT="$T/pend2" scripts/ci_local.sh "$sha" >"$T/seed-failed.out" 2>&1; rc=$?
[ "$rc" = 1 ] && [ ! -e "$T/pend2/build" ] && echo "ok   seed-not-from-failed-run" || { echo "FAIL seed-not-from-failed-run: exit $rc, $(ls "$T/pend2" 2>&1)"; fails=$((fails + 1)); }
rm -f "$T/records/$sha.md"
( . scripts/ci_local/seed.sh && seed_promote "$T/pend" "$sha" tree0 "$(cat "$T/pend/image")" "$(cat "$T/pend/inputs")" notes/ci-runs/x.md ); prc=$?
cur=$(readlink "$SEED_DIR/current")
if [ "$prc" = 0 ] && [ "$cur" = "$sha" ] && [ -s "$SEED_DIR/$sha/MANIFEST" ] && ! [ -w "$SEED_DIR/$sha/build/lib/lean/Risch/Rational/Derivation.olean" ] \
   && ( . scripts/ci_local/seed.sh && seed_verify "$SEED_DIR/$sha" ); then echo "ok   seed-promote (current, MANIFEST, read-only, verifies)"
else echo "FAIL seed-promote: rc $prc, current '$cur'"; fails=$((fails + 1)); fi
USESTEP='      - name: sees the seed
        run: |
          test "$(cat .lake/build/lib/lean/Risch/Rational/Derivation.olean)" = real
          test ! -e .lake/build/lib/lean/Risch/GoneSelftest.olean
          test ! -e .lake/build/ir/Risch/GoneSelftest.c'
workflow "$USESTEP"
# warm by default since 2026-12-18 (no CI_LOCAL_SEED set); `use` explicitly; `off` builds cold
expect seed-warm-default 0 '^- Build: warm from seed [0-9a-f]{12} \(notes/ci-runs/x\.md; 3 files verified; 2 stale artifact\(s\) removed\)$'
expect seed-warm 0 '^- Build: warm from seed [0-9a-f]{12} \(notes/ci-runs/x\.md; 3 files verified; 2 stale artifact\(s\) removed\)$' CI_LOCAL_SEED=use
expect seed-off 1 '^- Build: cold \(CI_LOCAL_SEED=off\)$' CI_LOCAL_SEED=off
expect seed-cold-flag 1 '^- Build: cold \(CI_LOCAL_COLD=1\)$' CI_LOCAL_SEED=use CI_LOCAL_COLD=1
printf 'leanprover/lean4:v0.0.0-selftest\n' >"$T/tc"
EDITS="addf:lean-toolchain=$T/tc" expect seed-cold-inputs 1 '^- Build: cold \(lean-toolchain, a lakefile or lake-manifest.json differs' CI_LOCAL_SEED=use
chmod u+w "$SEED_DIR/$cur/MANIFEST"; cp "$SEED_DIR/$cur/MANIFEST" "$T/manifest.bak"
sed -i 's/^image .*/image sha256:0000selftest/' "$SEED_DIR/$cur/MANIFEST"
expect seed-cold-image 1 '^- Build: cold \(the image differs' CI_LOCAL_SEED=use
cp "$T/manifest.bak" "$SEED_DIR/$cur/MANIFEST"
f="$SEED_DIR/$cur/build/lib/lean/Risch/Rational/Derivation.olean"; chmod u+w "$f"; echo tampered >"$f"
expect seed-cold-tampered 1 '^- Build: cold \(the seed failed its check' CI_LOCAL_SEED=use
expect seed-bad-value 2 '' CI_LOCAL_SEED=sometimes
# T3 (lead, 2026-12-18): the seed's selftests.tsv (its gate's times) reaches the container as
# /out/selftest_times.tsv through RISCH_SELFTEST_TIMES, and the record says so; without it, the order given
cp "$T/manifest.bak" "$SEED_DIR/$cur/MANIFEST"
printf 'script\tstatus\trc\tsecs\tlast\tlog\nx.py\tpassed\t0\t5\tx\ty\n' >"$SEED_DIR/$cur/selftests.tsv"
workflow '      - name: sees the times
        run: test "$RISCH_SELFTEST_TIMES" = /out/selftest_times.tsv && grep -q "^x.py" /out/selftest_times.tsv'
expect order-from-seed 0 "^- Trust-base self-tests' start order: longest first, by the times of seed [0-9a-f]{12}'s gate$" CI_LOCAL_SEED=off
rm -f "$SEED_DIR/$cur/selftests.tsv"
expect order-none 1 "^- Trust-base self-tests' start order: as ci.yml gives \(no times from an earlier gate\)$"
# --- T1's build manifest (2026-12-18; record ba8e164a): a seed holds only the build stage's files. The
# reproduction: a seed that holds routecheck's chunk file (listed in its manifest, as every seed before the
# fix effectively held later steps' files) and a routecheck that rebuilds the chunk in place during S2: the
# build-directory check fails. The fix: a gate-like run whose routecheck creates the chunk keeps it out of its
# pending seed, and the next warm run with the same routecheck passes. A seed without a manifest: cold.
RCMK='      - name: Every Risch/*.lean imported from Risch.lean
        run: mkdir -p .lake/build/lib/lean/Risch/Rational && echo main >.lake/build/lib/lean/Risch/Rational/Derivation.olean'
# (real module paths: the seed's stale-artifact removal deletes artifacts whose .lean source is not in the clone)
CHUNK='mkdir -p .lake/build/lib/lean/Scripts/RouteCheck && date +%s%N >.lake/build/lib/lean/Scripts/RouteCheck/Chunk01.olean && : >"$CI_LOCAL_OUT/rc_chunk_built"'
chmod -R u+w "$SEED_DIR"; rm -rf "$SEED_DIR" "$T/pend"
workflow "$RCMK"
# (the routecheck stub goes into the commit: mkcommit writes it, so it is set there)
sha=$(ROUTECHECK_STUB="$CHUNK" mkcommit); rm -rf "$T/pend"
ROUTECHECK_STUB="$CHUNK" CI_LOCAL_SEED=off CI_LOCAL_ROUTECHECK=always CI_LOCAL_SEED_OUT="$T/pend" scripts/ci_local.sh "$sha" >"$T/seed-rc-produce.out" 2>&1; rc=$?
rcdir=$(ls -dt "$CI_LOCAL_DIR"/runs/*/ | head -1)  # the stub leaves a marker there: the chunk was built (not vacuous)
if [ "$rc" = 0 ] && [ -e "$rcdir/out/rc_chunk_built" ] && [ -f "$T/pend/build/lib/lean/Risch/Rational/Derivation.olean" ] && [ ! -e "$T/pend/build/lib/lean/Scripts/RouteCheck/Chunk01.olean" ] \
   && grep -qx 'lib/lean/Risch/Rational/Derivation.olean' "$T/pend/build_manifest.txt"; then echo "ok   seed-manifest-excludes-routecheck (the chunk routecheck built is not in the seed)"
else echo "FAIL seed-manifest-excludes-routecheck: exit $rc, pending: $(cd "$T/pend/build" 2>/dev/null && find . -type f | tr '\n' ' ')"; fails=$((fails + 1)); fi
rm -f "$T/records/$sha.md"
( . scripts/ci_local/seed.sh && seed_promote "$T/pend" "$sha" tree0 "$(cat "$T/pend/image")" "$(cat "$T/pend/inputs")" notes/ci-runs/rc.md )
ROUTECHECK_STUB="$CHUNK" expect seed-manifest-warm-routecheck 0 '^- Build: warm from seed' CI_LOCAL_ROUTECHECK=always
# the reproduction: put the chunk into the seed (and its manifest), as a pre-fix seed held it
cur=$(readlink "$SEED_DIR/current"); chmod -R u+w "$SEED_DIR/$cur"
mkdir -p "$SEED_DIR/$cur/build/lib/lean/Scripts/RouteCheck" && echo stale >"$SEED_DIR/$cur/build/lib/lean/Scripts/RouteCheck/Chunk01.olean"
echo lib/lean/Scripts/RouteCheck/Chunk01.olean >>"$SEED_DIR/$cur/build_manifest.txt"
( . scripts/ci_local/seed.sh && seed_files "$SEED_DIR/$cur" >"$SEED_DIR/$cur/files.sha256" )
ROUTECHECK_STUB="$CHUNK" expect seed-stale-chunk-reproduction 1 'routecheck .*\| FAILED \|' CI_LOCAL_ROUTECHECK=always
rm -f "$SEED_DIR/$cur/build_manifest.txt"
expect seed-no-build-manifest 0 '^- Build: cold \(the seed has no build manifest' CI_LOCAL_SEED=use
chmod -R u+w "$SEED_DIR"; rm -rf "$SEED_DIR" "$T/pend" "$T/pend2"; unset SEED_DIR

# --- the routed check (ADR 0017 T3; lead, 2026-11-11): run, skip, and a missing or contrary row
workflow '      - name: one
        run: echo one'
# skip: nothing under the routed check's paths changed; the record says so, naming the paths
expect routecheck-skip 0 '^\| [0-9]+ \| routecheck .*\| skipped \(no relevant change; paths checked against first parent [0-9a-f]+: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json\)'
expect routecheck-skip-line 0 '^- routecheck: skipped \(no relevant change\)'
# run: a file under Risch/Route/ changed; the step runs the (stub) script and passes
printf -- '-- stub\n' >"$T/added.lean"
ROUTECHECK_STUB='echo routecheck stub ran' EDITS="add:Risch/Route/ZSelfTest.lean" \
  expect routecheck-run 0 '^\| [0-9]+ \| routecheck .*\| passed \|'
EDITS="add:Scripts/RouteCheck/ZSelfTest.lean" \
  expect routecheck-run-data 0 '^- routecheck: runs \(changed since first parent'
# run: Risch.lean, the lakefile or the manifest changed (new imports appear there; 2026-12-03)
EDITS="add:Risch.lean" \
  expect routecheck-run-risch 0 '^- routecheck: runs \(changed since first parent.*e\.g\. Risch\.lean'
EDITS="add:lake-manifest.json" \
  expect routecheck-run-manifest 0 '^- routecheck: runs \(changed since first parent.*e\.g\. lake-manifest\.json'
EDITS="add:lakefile.toml" \
  expect routecheck-run-lakefile 0 '^- routecheck: runs \(changed since first parent.*e\.g\. lakefile\.toml'
# skip (control): a file next to them (not a listed path) changed
EDITS="add:Risch/ZSelfTest.lean" \
  expect routecheck-skip-nearby 0 '^- routecheck: skipped \(no relevant change\)'
# run, failing: the script's failure fails the run
ROUTECHECK_STUB='echo routecheck stub fails; exit 1' EDITS="add:Risch/Sqrt/ZSelfTest.lean" \
  expect routecheck-run-fails 1 '^\| [0-9]+ \| routecheck .*\| FAILED \| 1 \|'
# run, script missing from the commit: fails
EDITS="add:Risch/Build/ZSelfTest.lean rm:scripts/ci_local/routecheck.sh" \
  expect routecheck-script-missing 1 '^\| [0-9]+ \| routecheck .*\| FAILED'
# always (before a release tag): runs with no relevant change; and a failing script then fails
expect routecheck-always 0 '^- routecheck: runs \(CI_LOCAL_ROUTECHECK=always' CI_LOCAL_ROUTECHECK=always
ROUTECHECK_STUB='exit 1' expect routecheck-always-fails 1 'routecheck .*\| FAILED' CI_LOCAL_ROUTECHECK=always
expect routecheck-bad-mode 2 '' CI_LOCAL_ROUTECHECK=sometimes
# forgeries of the runner (copies of the scripts in a --shared clone, as script-edited-mid-run):
# a runner that drops the routecheck row, and one that skips it although it had to run. Each
# record must be an ERROR, not passed.
git clone -q --shared --no-checkout "$REPO" "$T/rcclone"
mkdir -p "$T/rcclone/scripts" && cp -r scripts/ci_local.sh scripts/ci_local "$T/rcclone/scripts/"
rc_forgery() {  # NAME SED-SCRIPT [EDITS]
  local name=$1 sha rc
  cp scripts/ci_local/run_steps.py "$T/rcclone/scripts/ci_local/run_steps.py"
  sed -i "$2" "$T/rcclone/scripts/ci_local/run_steps.py"
  if cmp -s scripts/ci_local/run_steps.py "$T/rcclone/scripts/ci_local/run_steps.py"; then
    echo "FAIL $name: the forgery did not change run_steps.py"; fails=$((fails + 1)); return
  fi
  sha=$(EDITS=${3:-} mkcommit ${3:-})
  "$T/rcclone/scripts/ci_local.sh" "$sha" >"$T/$name.out" 2>&1
  rc=$?
  if [ "$rc" -eq 2 ] && grep -q "^## Run .*: ERROR (no routecheck row agreeing with the decision" "$T/records/$sha.md" 2>/dev/null
  then echo "ok   $name (exit $rc)"
  else echo "FAIL $name: exit $rc, wanted 2 and an ERROR record (output $T/$name.out)"; fails=$((fails + 1)); fi
  rm -f "$T/records/$sha.md"
}
rc_forgery routecheck-row-missing 's/^    if decision == "run":$/    if False:/; s/^    elif decision == "skip":$/    elif False:/; s/^        raise SystemExit(f"run_steps: CI_LOCAL_ROUTECHECK_DECISION/        pass  # (/'
rc_forgery routecheck-row-contrary 's/^    if decision == "run":$/    if False:/; s/^    elif decision == "skip":$/    elif True:/' "add:Risch/Route/ZSelfTest.lean"

# --- the mutation harness self-test's scope (lead, 2026-11-19): full when the commit changes
# scripts/mutate_common.py, scripts/test_mutate_common.py or scripts/proclimit.py (or with
# CI_LOCAL_MUTATE_SELFTEST=always), fast otherwise; the step's log must agree. The step is a stub
# that behaves like the real one: the scope from RISCH_MUTATE_SELFTEST_SCOPE (default full, as
# ci.yml's step), a t1 line only when full. (The real script's own check that full runs every slow
# case and fast none is in scripts/test_mutate_common.py.)
msstep() {  # BODY: the step's script (bash), as a ci.yml block scalar
  workflow "      - name: Mutation harness self-test (scripts/mutate_common.py)
        run: |
$(printf '%s\n' "$1" | sed 's/^/          /')"
}
MS_HONEST='s="${RISCH_MUTATE_SELFTEST_SCOPE:-full}"
if [ "$s" = full ]; then echo "test_mutate_common: scope full; ${RISCH_MUTATE_SELFTEST_WHY:-}"; echo "ok   t1: stub"
else echo "test_mutate_common: scope fast (skips s3 t1); ${RISCH_MUTATE_SELFTEST_WHY:-}"; fi
echo "0 failures"'
msstep "$MS_HONEST"
printf -- '# stub\n' >"$T/added.lean"
MS_PATHS='scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py'
expect mutate-scope-fast 0 "^- mutation harness self-test: scope fast \(no harness change; paths checked against first parent [0-9a-f]+: $MS_PATHS\); step log: 'test_mutate_common: scope fast .*', 0 t1 line\(s\) passing$"
EDITS="add:notes/ZSelfTest.md" \
  expect mutate-scope-docs-fast 0 '^- mutation harness self-test: scope fast \(no harness change'
EDITS="add:scripts/mutate_common.py" \
  expect mutate-scope-harness-full 0 "^- mutation harness self-test: scope full \(changed since first parent [0-9a-f]+: 1 file\(s\) of $MS_PATHS, e.g. scripts/mutate_common.py\); step log: 'test_mutate_common: scope full; .*', 1 t1 line\(s\) passing$"
EDITS="add:scripts/test_mutate_common.py" \
  expect mutate-scope-selftest-full 0 '^- mutation harness self-test: scope full \(changed since first parent .* e\.g\. scripts/test_mutate_common\.py\)'
EDITS="add:scripts/proclimit.py" \
  expect mutate-scope-proclimit-full 0 '^- mutation harness self-test: scope full \(changed since first parent .* e\.g\. scripts/proclimit\.py\)'
expect mutate-scope-always 0 '^- mutation harness self-test: scope full \(CI_LOCAL_MUTATE_SELFTEST=always \(release tag\)\); .* 1 t1 line\(s\) passing$' CI_LOCAL_MUTATE_SELFTEST=always
expect mutate-scope-bad-mode 2 '' CI_LOCAL_MUTATE_SELFTEST=sometimes
# negative controls: a step whose log disagrees with the decision is an ERROR, not passed
MS_ERR='^## Run .*: ERROR \(the mutation harness self-test did not run the decided scope'
msstep 'echo "test_mutate_common: scope fast (skips s3 t1)"; echo "0 failures"'
EDITS="add:scripts/mutate_common.py" expect mutate-scope-ignored-forgery 2 "$MS_ERR 'full'\)"
msstep 'echo "test_mutate_common: scope full"; echo "0 failures"'
EDITS="add:scripts/mutate_common.py" expect mutate-scope-full-without-t1 2 "$MS_ERR 'full'\)"
msstep 'echo "test_mutate_common: scope fast (skips s3 t1)"; echo "ok   t1: stub"; echo "0 failures"'
expect mutate-scope-fast-with-t1 2 "$MS_ERR 'fast'\)"
msstep 'echo "0 failures"'
expect mutate-scope-no-line 2 "$MS_ERR 'fast'\)"
msstep 'echo "test_mutate_common: scope fastest"; echo "0 failures"'
expect mutate-scope-other-word 2 "$MS_ERR 'fast'\)"
# control: the step failing is FAILED (not an ERROR about the scope)
msstep 'echo "test_mutate_common: scope fast (skips s3 t1)"; echo "1 failures"; exit 1'
expect mutate-scope-step-fails 1 '^## Run .*: FAILED$'

# --- the Lean lanes (lead, 2026-11-20): the Test files phases and the kernel examples run only when
# a Lean input changed against the first parent (or CI_LOCAL_LEAN=always). Every case commit
# replaces scripts/run_tests.py (a Lean-lane input) with a stub, so the cases are children of a stub
# commit LB (MK_PARENT): they differ from it only by their own edits.
workflow '      - name: one
        run: echo one'
LB=$(mkcommit)
printf -- '# stub\n' >"$T/added.lean"
LEAN_ROW='^\| [0-9]+ \| Kernel examples [^|]*\| '
MK_PARENT=$LB EDITS="add:notes/ZSelfTest.md" \
  expect lean-skip 0 "${LEAN_ROW}skipped \(no relevant change; no Lean input changed; paths checked against first parent [0-9a-f]+: Risch/ Test/"
MK_PARENT=$LB EDITS="add:notes/ZSelfTest.md" \
  expect lean-skip-line 0 '^- Lean lanes \(Test files, kernel examples\): skipped \(no relevant change\) \(no Lean input changed'
printf -- '-- stub\n' >"$T/added.lean"
MK_PARENT=$LB EDITS="add:Risch/ZSelfTest.lean" expect lean-run-risch 0 "${LEAN_ROW}passed \|"
MK_PARENT=$LB EDITS="add:Test/ZSelfTest.lean" \
  expect lean-run-test-line 0 '^- Lean lanes \(Test files, kernel examples\): run \(changed since first parent [0-9a-f]+: 1 Lean input\(s\), e\.g\. Test/ZSelfTest\.lean\)'
MK_PARENT=$LB EDITS="add:lean-toolchain" expect lean-run-toolchain 0 "${LEAN_ROW}passed \|"
# the front end (lead, 2026-12-19): preview-version's merge (4037239a) changed, among Lean files, only
# Tool/BuildInfo.lean and Tool/Coverage.lean, and ran no Test file, leaving Test/Adr70Tty.lean failing.
# Its file set now runs the lanes; so do a script a Test file runs and a file Tool embeds. A web-only
# change still skips them.
MK_PARENT=$LB EDITS="add:Tool/BuildInfo.lean add:Tool/Coverage.lean add:CHANGELOG.md add:web/build_web.sh add:web/site/page.js add:web/publish_web.sh add:notes/decisions/0070-friendly-layer.md" \
  expect lean-run-tool-preview-version 0 '^- Lean lanes \(Test files, kernel examples\): run \(changed since first parent [0-9a-f]+: 2 Lean input\(s\), e\.g\. Tool/BuildInfo\.lean\)'
MK_PARENT=$LB EDITS="add:scripts/check_repl_tty.py" expect lean-run-test-script 0 "${LEAN_ROW}passed \|"
MK_PARENT=$LB EDITS="add:coverage.json" expect lean-run-tool-embedded 0 "${LEAN_ROW}passed \|"
MK_PARENT=$LB EDITS="add:web/site/page.js add:CHANGELOG.md" \
  expect lean-skip-web-only 0 "${LEAN_ROW}skipped \(no relevant change; no Lean input changed"
# every scripts/ path a Test file names is a Lean-lane input: listed_scripts TESTDIR CI_LOCAL prints the
# unlisted ones and fails if there are any. Controls: a Test file naming an unlisted script, and a copy
# of ci_local.sh with scripts/check_repl_tty.py dropped from LEAN_PATHS, are both flagged.
listed_scripts() {
  local paths s missing=""
  paths=$(sed -n 's/^LEAN_PATHS="\(.*\)"$/\1/p' "$2")
  [ -n "$paths" ] || { echo "no LEAN_PATHS line in $2"; return 1; }
  for s in $(grep -rohE --include='*.lean' '"scripts/[A-Za-z0-9_./-]+"' "$1" | tr -d '"' | sort -u); do
    case " $paths " in *" $s "*) ;; *) missing="$missing $s" ;; esac
  done
  [ -z "$missing" ] || { echo "unlisted:$missing"; return 1; }
}
mkdir -p "$T/faketest"
printf '#eval IO.Process.output { cmd := "python3", args := #["scripts/check_repl_tty.py", "scripts/zz_unlisted.py"] }\n' \
  >"$T/faketest/ZUnlisted.lean"
sed 's#^\(LEAN_PATHS=.*\) scripts/check_repl_tty\.py#\1#' scripts/ci_local.sh >"$T/ci_local_dropped.sh"
if out_real=$(listed_scripts Test scripts/ci_local.sh) \
   && n_real=$(grep -rohE --include='*.lean' '"scripts/[A-Za-z0-9_./-]+"' Test | sort -u | wc -l) && [ "$n_real" -ge 2 ] \
   && out_fake=$(listed_scripts "$T/faketest" scripts/ci_local.sh; echo "rc=$?") && [ "$out_fake" = "unlisted: scripts/zz_unlisted.py
rc=1" ] \
   && out_drop=$(listed_scripts Test "$T/ci_local_dropped.sh"; echo "rc=$?") && [ "$out_drop" = "unlisted: scripts/check_repl_tty.py
rc=1" ]
then echo "ok   lean-paths-list-test-scripts ($n_real scripts named by Test files, all listed; both controls flagged)"
else echo "FAIL lean-paths-list-test-scripts (real: ${out_real:-}; fake: ${out_fake:-}; dropped: ${out_drop:-})"; fails=$((fails + 1)); fi
printf -- '# stub\n' >"$T/added.lean"
MK_PARENT=$LB EDITS="add:notes/ZSelfTest.md" expect lean-always 0 "${LEAN_ROW}passed \|" CI_LOCAL_LEAN=always
expect lean-bad-mode 2 '' CI_LOCAL_LEAN=sometimes
# with the kernel failing (a stub run_tests.py exiting 1): skipped, the run passes; run, it fails
LBF=$(RUN_TESTS_STUB='import sys; sys.exit(1)' mkcommit)
MK_PARENT=$LBF RUN_TESTS_STUB='import sys; sys.exit(1)' EDITS="add:notes/ZSelfTest.md" \
  expect lean-skip-failing-kernel 0 "${LEAN_ROW}skipped \(no relevant change;"
printf -- '-- stub\n' >"$T/added.lean"
MK_PARENT=$LBF RUN_TESTS_STUB='import sys; sys.exit(1)' EDITS="add:Risch/ZSelfTest.lean" \
  expect lean-run-failing-kernel 1 "${LEAN_ROW}FAILED \| 1 \|"
# forgeries of the runner (copies in the --shared clone): one that runs the kernel examples although
# skipped, one that skips them although a Lean input changed, one that drops their row: each an
# ERROR, not passed
lean_forgery() {  # NAME SED-SCRIPT EDIT
  local name=$1 sha rc
  cp scripts/ci_local/run_steps.py "$T/rcclone/scripts/ci_local/run_steps.py"
  sed -i "$2" "$T/rcclone/scripts/ci_local/run_steps.py"
  if cmp -s scripts/ci_local/run_steps.py "$T/rcclone/scripts/ci_local/run_steps.py"; then
    echo "FAIL $name: the forgery did not change run_steps.py"; fails=$((fails + 1)); return
  fi
  sha=$(MK_PARENT=$LB mkcommit "$3")
  "$T/rcclone/scripts/ci_local.sh" "$sha" >"$T/$name.out" 2>&1
  rc=$?
  if [ "$rc" -eq 2 ] && grep -q "^## Run .*: ERROR (the Lean lanes' rows do not agree with the decision" "$T/records/$sha.md" 2>/dev/null
  then echo "ok   $name (exit $rc)"
  else echo "FAIL $name: exit $rc, wanted 2 and an ERROR record (output $T/$name.out)"; fails=$((fails + 1)); fi
  rm -f "$T/records/$sha.md"
  cp scripts/ci_local/run_steps.py "$T/rcclone/scripts/ci_local/run_steps.py"
}
LEAN_LINE='    steps.append((KERNEL_NAME, kernel if lean == "run" else lean_skip))'
printf -- '# stub\n' >"$T/added.lean"
lean_forgery lean-forged-run "s/^$LEAN_LINE\$/    steps.append((KERNEL_NAME, kernel))/" "add:notes/ZSelfTest.md"
printf -- '-- stub\n' >"$T/added.lean"
lean_forgery lean-forged-skip "s/^$LEAN_LINE\$/    steps.append((KERNEL_NAME, lean_skip))/" "add:Risch/ZSelfTest.lean"
lean_forgery lean-forged-no-row "s/^$LEAN_LINE\$/    pass/" "add:Risch/ZSelfTest.lean"
# ADR 0060's timing guard (2026-12-07) follows the Lean decision: its row is skipped with the lanes, runs
# (and a failing guard fails the run) when they run; a runner that runs it although skipped, skips it
# although a Lean input changed, or drops its row is an ERROR
M3_ROW='^\| [0-9]+ \| m3timeguard [^|]*\| '
printf -- '# stub\n' >"$T/added.lean"
MK_PARENT=$LB EDITS="add:notes/ZSelfTest.md" expect m3time-skip 0 "${M3_ROW}skipped \(no relevant change;"
printf -- '-- stub\n' >"$T/added.lean"
MK_PARENT=$LB M3TIME_STUB='echo m3timeguard stub ran' EDITS="add:Risch/ZSelfTest.lean" \
  expect m3time-run 0 "${M3_ROW}passed \|"
MK_PARENT=$LB M3TIME_STUB='echo m3timeguard stub fails; exit 1' EDITS="add:Risch/ZSelfTest.lean" \
  expect m3time-run-fails 1 "${M3_ROW}FAILED \| 1 \|"
M3_LINE='    steps.append((M3TIME_NAME, m3time if lean == "run" else lean_skip))'
printf -- '# stub\n' >"$T/added.lean"
lean_forgery m3time-forged-run "s/^$M3_LINE\$/    steps.append((M3TIME_NAME, m3time))/" "add:notes/ZSelfTest.md"
printf -- '-- stub\n' >"$T/added.lean"
lean_forgery m3time-forged-skip "s/^$M3_LINE\$/    steps.append((M3TIME_NAME, lean_skip))/" "add:Risch/ZSelfTest.lean"
lean_forgery m3time-forged-no-row "s/^$M3_LINE\$/    pass/" "add:Risch/ZSelfTest.lean"

# --- the statement checks (lead, 2026-11-20): scripts/run_selftests.py runs a statement script
# (test_*_statements.py) only when one of its inputs changed against the first parent (the
# commit's own run_selftests.py decides, from /out/changed_files.txt). Two stub statement scripts,
# each naming its own Test/*.lean; SB adds them, the cases are its children.
printf '# a statement check of Test/ZZ1.lean (self-test stub)\nprint("zz1 ok")\n' >"$T/zz1.py"
printf '# a statement check of Test/ZZ2.lean (self-test stub)\nprint("zz2 ok")\n' >"$T/zz2.py"
printf -- '-- ZZ1, first version\n' >"$T/zz1.lean"
printf -- '-- ZZ1, second version\n' >"$T/zz1b.lean"
printf -- '-- ZZ2\n' >"$T/zz2.lean"
workflow '      - name: Trust-base self-tests (stub)
        run: python3 scripts/run_selftests.py --jobs 2 scripts/test_zz1_statements.py scripts/test_zz2_statements.py'
SADD="addf:scripts/test_zz1_statements.py=$T/zz1.py addf:scripts/test_zz2_statements.py=$T/zz2.py addf:Test/ZZ1.lean=$T/zz1.lean addf:Test/ZZ2.lean=$T/zz2.lean"
EDITS="$SADD" expect stmt-new 0 '^- statement checks: auto \(each statement script against first parent [0-9a-f]+ \([0-9]+ file\(s\) changed\)\); 2 run, 0 skipped \(no relevant change\)$'
SB=$(mkcommit $SADD)
MK_PARENT=$SB EDITS="addf:Test/ZZ1.lean=$T/zz1b.lean" \
  expect stmt-one-changed 0 '^- statement checks: auto .*; 1 run, 1 skipped \(no relevant change\); skipped: test_zz2_statements.py$'
MK_PARENT=$SB EDITS="addf:Test/ZZ1.lean=$T/zz1b.lean" \
  expect stmt-one-changed-rows 0 '^\| test_zz2_statements.py \| skipped \(no relevant change; none of its [0-9]+ inputs changed; Lean files Test/ZZ2.lean\) \|'
printf -- '# stub\n' >"$T/added.lean"
MK_PARENT=$SB EDITS="add:notes/ZSelfTest.md" \
  expect stmt-docs 0 '; 0 run, 2 skipped \(no relevant change\); skipped: test_zz1_statements.py, test_zz2_statements.py$'
MK_PARENT=$SB EDITS="add:notes/ZSelfTest.md" \
  expect stmt-always 0 '^- statement checks: always \(CI_LOCAL_STATEMENTS=always .*; 2 run, 0 skipped' CI_LOCAL_STATEMENTS=always
expect stmt-bad-mode 2 '' CI_LOCAL_STATEMENTS=sometimes
{ cat scripts/run_selftests.py; echo "# changed"; } >"$T/rs_changed.py"
MK_PARENT=$SB EDITS="addf:scripts/run_selftests.py=$T/rs_changed.py" \
  expect stmt-runner-changed 0 '; 2 run, 0 skipped \(no relevant change\)$'
printf 'import sys\nprint("zz1 fails")  # Test/ZZ1.lean\nsys.exit(1)\n' >"$T/zz1f.py"
MK_PARENT=$SB EDITS="addf:scripts/test_zz1_statements.py=$T/zz1f.py" \
  expect stmt-changed-fails 1 '^\| test_zz1_statements.py \| FAILED \| 1 \|'
# forgeries of the commit's own runner: decides to run a script but does not run it and exits 0;
# writes no decisions file. Each an ERROR, not passed.
sed 's/^    pending = start_order(\[s for s in a.scripts if dec\[s\]\[0\]\], .*$/    pending = []/; s/^    sys.exit(1 if bad else 0)$/    sys.exit(0)/' \
  scripts/run_selftests.py >"$T/rs_norun.py"
sed 's/selftests_decisions\.tsv/selftests_decisions.off/' scripts/run_selftests.py >"$T/rs_nodec.py"
STMT_ERR="^## Run .*: ERROR \(the statement checks' rows do not agree with their decisions\)"
# each forgery must contain its own edit (2026-12-18: T3 changed the pending line, the sed silently
# stopped matching it, and the not-run forgery ran every script)
if cmp -s scripts/run_selftests.py "$T/rs_norun.py" || cmp -s scripts/run_selftests.py "$T/rs_nodec.py" \
   || ! grep -qx '    pending = \[\]' "$T/rs_norun.py"; then
  echo "FAIL stmt forgeries: a sed changed nothing (or not the pending line)"; fails=$((fails + 1))
else
  MK_PARENT=$SB EDITS="addf:scripts/run_selftests.py=$T/rs_norun.py" expect stmt-forged-not-run 2 "$STMT_ERR"
  MK_PARENT=$SB EDITS="addf:scripts/run_selftests.py=$T/rs_nodec.py" expect stmt-forged-no-decisions 2 "$STMT_ERR"
fi

# --- the host phase (lead, 2026-11-11): self-tests that need git history; since T4 (lead, 2026-12-17)
# beside the container, not before it
workflow '      - name: one
        run: echo one'
expect host-rows 0 '^\| H2 \| Host self-test: scripts/test_docs_only.sh \| passed \| 0 \|'
expect host-rows-h3 0 '^\| H3 \| Host self-test: scripts/ci_local/test_run_steps.py \| passed \| 0 \| [0-9.]+ \| host \|'
expect host-rows-h4 0 '^\| H4 \| Host self-test: scripts/ci_local/test_host_packages.sh \| passed \| 0 \|'
expect host-rows-h5 0 '^\| H5 \| Host self-test: scripts/test_lean_caps.py \| passed \| 0 \|'
LEANCAPS_STUB='import sys; print("lean caps stub fails"); sys.exit(1)' \
  expect host-h5-fails 1 '^\| H5 \| Host self-test: scripts/test_lean_caps.py \| FAILED \| 1 \|'
expect host-rows-h6 0 '^\| H6 \| Host self-test: scripts/test_t1_interleave.sh \| passed \| 0 \|'
T1I_STUB='echo t1 interleave stub fails; exit 1' \
  expect host-h6-fails 1 '^\| H6 \| Host self-test: scripts/test_t1_interleave.sh \| FAILED \| 1 \|'
expect host-rows-h7 0 '^\| H7 \| Host self-test: scripts/test_capped.sh \| passed \| 0 \|'
CAPPED_STUB='echo capped stub fails; exit 1' \
  expect host-h7-fails 1 '^\| H7 \| Host self-test: scripts/test_capped.sh \| FAILED \| 1 \|'
expect host-rows-h8 0 '^\| H8 \| Host self-test: scripts/test_build_run.sh \| passed \| 0 \|'
BUILDRUN_STUB='echo build_run stub fails; exit 1' \
  expect host-h8-fails 1 '^\| H8 \| Host self-test: scripts/test_build_run.sh \| FAILED \| 1 \|'
expect host-rows-h10 0 '^\| H10 \| Host self-test: scripts/ci_local/test_deps.sh \| passed \| 0 \|'
DEPS_STUB='echo deps stub fails; exit 1' \
  expect host-h10-fails 1 '^\| H10 \| Host self-test: scripts/ci_local/test_deps.sh \| FAILED \| 1 \|'
# the Lake dependencies (the lead, 2026-12-18): from the local mirror by default (the stub commits carry the real
# lake-manifest.json, and the shared checkout's clones fill the mirror); fresh downloads with
# CI_LOCAL_FRESH_DOWNLOADS=1 (caches off too); a bad value refused
expect deps-mirror-default 0 "^- Lake dependencies: from the local mirror \([0-9]+ packages at the manifest's revisions\)$"
expect deps-caches-kept 0 '^- Container: .*download caches: kept '
expect deps-fresh 0 '^- Lake dependencies: fetched by lake \(CI_LOCAL_FRESH_DOWNLOADS=1\)$' CI_LOCAL_FRESH_DOWNLOADS=1
expect deps-fresh-no-caches 0 '^- Container: .*download caches: none \(CI_LOCAL_FRESH_DOWNLOADS=1\)' CI_LOCAL_FRESH_DOWNLOADS=1
expect deps-bad-value 2 '' CI_LOCAL_FRESH_DOWNLOADS=sometimes
expect net-default 0 "^- Container: .*; podman's default network; out of memory"
expect net-none 0 '^- Container: .*; no network \(CI_LOCAL_NETWORK=none\); out of memory' CI_LOCAL_NETWORK=none
expect net-bad-value 2 '' CI_LOCAL_NETWORK=sometimes
# gates and the daily run go without network (the lead, 2026-12-19): fresh downloads cannot be combined with
# it; a run given the network for a reason says why; `default` is accepted as a value (gate_merge.sh passes it)
expect net-fresh-none-refused 2 '' CI_LOCAL_NETWORK=none CI_LOCAL_FRESH_DOWNLOADS=1
expect net-default-value 0 "^- Container: .*; podman's default network; out of memory" CI_LOCAL_NETWORK=default
expect net-reason 0 "^- Container: .*; podman's default network \(lake-manifest.json changed: test\); out of memory" \
  CI_LOCAL_NETWORK=default "CI_LOCAL_NETWORK_REASON=lake-manifest.json changed: test"
expect host-rows-h9 0 '^\| H9 \| Host self-test: scripts/test_check_known_debt.py \| passed \| 0 \|'
# the eight host self-tests wired on 2026-12-20 (lead): rows H11-H18, and a failing one fails the run
expect host-rows-h11 0 '^\| H11 \| Host self-test: scripts/test_g0k_frontend.py \| passed \| 0 \|'
expect host-rows-h18 0 '^\| H18 \| Host self-test: scripts/test_new_worktree.sh \| passed \| 0 \|'
expect host-rows-h20 0 '^\| H20 \| Host self-test: scripts/test_scratch_report.sh \| passed \| 0 \|'
expect host-rows-h21 0 '^\| H21 \| Host self-test: scripts/test_timing_run.sh \| passed \| 0 \|'
NEWHOST_FAIL=test_timing_run.sh \
  expect host-h21-fails 1 '^\| H21 \| Host self-test: scripts/test_timing_run.sh \| FAILED \| 1 \|'
NEWHOST_FAIL=test_scratch_sweep.sh \
  expect host-h19-fails 1 '^\| H19 \| Host self-test: scripts/test_scratch_sweep.sh \| FAILED \| 1 \|'
NEWHOST_FAIL=test_sync_build.sh \
  expect host-h17-fails 1 '^\| H17 \| Host self-test: scripts/test_sync_build.sh \| FAILED \| 1 \|'
NEWHOST_FAIL=test_rubi_no_result.py \
  expect host-h16-fails 1 '^\| H16 \| Host self-test: scripts/test_rubi_no_result.py \| FAILED \| 1 \|'
KDCHECK_STUB='import sys; print("known-debt check stub fails"); sys.exit(1)' \
  expect host-h9-fails 1 '^\| H9 \| Host self-test: scripts/test_check_known_debt.py \| FAILED \| 1 \|'
# the record names how the host clone got its Lean packages (lead, 2026-11-24): the stub repository
# has no .lake/packages at CI_LOCAL_PACKAGES's default unless the shared checkout's manifest matches,
# so either line is a pass here; the decision itself is scripts/ci_local/test_host_packages.sh's
expect host-packages-line 0 "^- Host clone's Lean packages: (symlinked from|fetched by lake)"
# H3 (a Python self-test, run with python3) failing: FAILED
RUNSTEPS_STUB='import sys; print("run_steps stub fails"); sys.exit(1)' \
  expect host-h3-fails 1 '^\| H3 \| Host self-test: scripts/ci_local/test_run_steps.py \| FAILED \| 1 \|'
# the record's lane, start and end columns (lead, 2026-11-11): a step with no lane runs in S3;
# named steps get their lanes (Axiom audit: L4; the harness self-test: S3)
expect lanes-columns 0 '^\| [0-9]+ \| one \| passed \| 0 \| [0-9.]+ \| S3 \| [0-9.]+ \| [0-9.]+ \|$'
workflow '      - name: Axiom audit
        run: echo audit
      - name: Harness self-test (process-group cleanup)
        run: echo harness'
expect lanes-l4 0 '^\| [0-9]+ \| Axiom audit \| passed \| 0 \| [0-9.]+ \| L4 \|'
expect lanes-s3 0 '^\| [0-9]+ \| Harness self-test \(process-group cleanup\) \| passed \| 0 \| [0-9.]+ \| S3 \|'
workflow '      - name: one
        run: echo one'
# a failing host self-test: FAILED, the next one skipped, the container stopped or never started
# (which one depends on whether `podman run` had started when the stub failed)
PREFLIGHT_STUB='echo preflight stub fails; exit 1' \
  expect host-fails 1 '^\| H1 \| Host self-test: scripts/test_preflight.sh \| FAILED \| 1 \|'
PREFLIGHT_STUB='exit 1' expect host-fails-skips 1 '^\| H2 \| Host self-test: scripts/test_docs_only.sh \| skipped \|'
PREFLIGHT_STUB='exit 1' expect host-fails-no-container 1 'container (not started|stopped): a host self-test failed'
# T4: the record says the host phase ran beside the container
expect host-beside-line 0 '^- Host self-tests: beside the container \(T4\): [0-9]+ s from the host clone; their CPU is host.tsv column host_tests_cores, not in Busy$'
# T4: the host phase overlaps the container: a 10 s host self-test beside a 10 s step adds well under
# the 10 s it would add one after the other. Measured against a reference run in the same test (the
# same 10 s step with an instant host stub), so load and start-up overhead cancel (lead, 2026-12-22:
# the fixed 19 s limit failed at 21-22 s; the run's own fixed costs, e.g. oom_journal's 3 s, count against it).
workflow '      - name: slow10
        run: sleep 10'
# (fresh downloads: the mirror's sync and copy, a few seconds before the container starts, would count
# against the overlap; this case measures only the overlap)
s0=$(date +%s)
PREFLIGHT_STUB='true' expect host-overlap-ref 0 '^## Run .*: passed$' CI_LOCAL_FRESH_DOWNLOADS=1
ref=$(( $(date +%s) - s0 ))
s0=$(date +%s)
PREFLIGHT_STUB='sleep 10' expect host-overlap 0 '^## Run .*: passed$' CI_LOCAL_FRESH_DOWNLOADS=1
el=$(( $(date +%s) - s0 ))
# overlapped: el - ref is about 0; one after the other: about 10. The limit is half the stub's time.
overlap_ok() { [ $(( $1 - $2 )) -lt 5 ]; }
if overlap_ok "$el" "$ref"; then echo "ok   host-overlap-time ($el s vs reference $ref s: +$(( el - ref )) s < 5 s)"
else echo "FAIL host-overlap-time: $el s vs reference $ref s (+$(( el - ref )) s, wanted < 5 s; not overlapped?)"; fails=$((fails + 1)); fi
# control: the same reference run followed by the 10 s host stub's sleep, as a serial host phase would
# take, under the same load; the comparison must reject it
s0=$(date +%s)
PREFLIGHT_STUB='true' expect host-overlap-serial-ctl 0 '^## Run .*: passed$' CI_LOCAL_FRESH_DOWNLOADS=1
sleep 10
ser=$(( $(date +%s) - s0 ))
if overlap_ok "$ser" "$ref"; then echo "FAIL host-overlap-serial-ctl: a serial $ser s vs reference $ref s passed the overlap check"; fails=$((fails + 1))
else echo "ok   host-overlap-serial-ctl ($ser s vs reference $ref s: +$(( ser - ref )) s rejected)"; fi
# T4: a host self-test failing while the container runs stops it: FAILED within seconds, not after
# the 120 s step
workflow '      - name: slow120
        run: sleep 120'
s0=$(date +%s)
PREFLIGHT_STUB='sleep 8; exit 1' expect host-fails-stops 1 'container stopped: a host self-test failed'
el=$(( $(date +%s) - s0 ))
if [ "$el" -lt 60 ]; then echo "ok   host-fails-stops-time ($el s < 60 s)"
else echo "FAIL host-fails-stops-time: $el s, wanted < 60 s (container not stopped?)"; fails=$((fails + 1)); fi
workflow '      - name: one
        run: echo one'
# the commit lacks one: FAILED
EDITS="rm:scripts/test_docs_only.sh" expect host-missing 1 '^\| H2 \| Host self-test: scripts/test_docs_only.sh \| FAILED \|'
# forgery: a run that loses a host row must be an ERROR, not passed
cp scripts/ci_local.sh "$T/rcclone/scripts/ci_local.sh"
sed -i '/^for t in \$HOST_TESTS; do$/,/^done$/ s/^done$/done; sed -i "$ d" "$HOSTTSV"/' "$T/rcclone/scripts/ci_local.sh"
if cmp -s scripts/ci_local.sh "$T/rcclone/scripts/ci_local.sh"; then
  echo "FAIL host-row-lost: the forgery did not change ci_local.sh"; fails=$((fails + 1))
else
  sha=$(mkcommit)
  "$T/rcclone/scripts/ci_local.sh" "$sha" >"$T/host-row-lost.out" 2>&1; rc=$?
  nh=$(sed -n 's/^HOST_TESTS="\(.*\)"$/\1/p' scripts/ci_local.sh | wc -w)
  if [ "$rc" -eq 2 ] && grep -q "^## Run .*: ERROR (host self-tests: $((nh - 1)) rows, expected $nh)" "$T/records/$sha.md" 2>/dev/null
  then echo "ok   host-row-lost (exit $rc)"
  else echo "FAIL host-row-lost: exit $rc (output $T/host-row-lost.out)"; fails=$((fails + 1)); fi
  rm -f "$T/records/$sha.md"
fi
cp scripts/ci_local.sh "$T/rcclone/scripts/ci_local.sh"

# the statement-controls step's table (scripts/run_selftests.py): each script's result in the record
workflow '      - name: controls
        run: python3 scripts/run_selftests.py --jobs 2 scripts/zs_a.py scripts/zs_b.py'
printf 'print("zs ok")\n' >"$T/added.lean"
EDITS="add:scripts/zs_a.py add:scripts/zs_b.py" expect selftests-table 0 '^\| zs_b.py \| passed \| 0 \| [0-9.]+ \| zs ok \|'
printf 'import sys\nprint("zs fails")\nsys.exit(1)\n' >"$T/added.lean"
EDITS="add:scripts/zs_a.py add:scripts/zs_b.py" expect selftests-table-fails 1 '^\| zs_a.py \| FAILED \| 1 \| [0-9.]+ \| zs fails \|'

# not a commit
if scripts/ci_local.sh no-such-commit-xyz >"$T/bad-arg.out" 2>&1; then
  echo "FAIL bad-arg: accepted"; fails=$((fails + 1))
else echo "ok   bad-arg (exit $?)"; fi

# the real-Lean controls' verdict logic (scripts/ci_local/run_negctl.sh; lead, 2026-11-11): a control
# that fails at another step, passes or errors is an error
if scripts/ci_local/run_negctl.sh --selftest >"$T/run_negctl.out" 2>&1; then echo "ok   run-negctl-verdicts"
else echo "FAIL run-negctl-verdicts ($T/run_negctl.out)"; fails=$((fails + 1)); fi

# the daily full run (scripts/ci_local/daily_full.sh; lead, 2026-11-20): its own hermetic self-test
if (unset CI_LOCAL_DIR CI_LOCAL_RECORD_DIR CI_LOCAL_CPUS; scripts/ci_local/test_daily_full.sh) >"$T/daily_full.out" 2>&1
then echo "ok   daily-full-run ($(tail -1 "$T/daily_full.out"))"
else echo "FAIL daily-full-run ($T/daily_full.out)"; fails=$((fails + 1)); fi

# run_tests.py's DEFAULT_RSS_MB is sized against this script's container defaults (lead, 2026-12-07: 8 jobs
# within 90 GB; moved here from test_run_tests.py, whose mention of ci_local.sh put it in
# test_docs_only.sh's CI-script closure). container_defaults FILE: FILE's MEM/CPUS defaults are 90g/16, and
# --jobs auto at DEFAULT_RSS_MB in such a container (fake cgroup) runs exactly 8 jobs. A copy with a 64g default
# must fail (negative control).
container_defaults() {
  python3 - "$1" <<'PY'
import re, sys, tempfile
from pathlib import Path
sys.path.insert(0, "scripts")
import run_tests
sh = Path(sys.argv[1]).read_text()
mem = re.search(r"^MEM=\$\{CI_LOCAL_MEM:-([0-9]+)g\}", sh, re.M)
cpus = re.search(r"^CPUS=\$\{CI_LOCAL_CPUS:-([0-9]+)\}", sh, re.M)
if not (mem and cpus and (mem[1], cpus[1]) == ("90", "16")):
    sys.exit(f"container defaults {mem and mem[1]}g / {cpus and cpus[1]} CPUs, not 90g / 16: re-size DEFAULT_RSS_MB")
d = Path(tempfile.mkdtemp(dir=Path.home() / "scratch"))
(d / "cpu.max").write_text(f"{int(cpus[1]) * 100000} 100000\n")
(d / "memory.max").write_text(f"{int(mem[1]) * 2**30}\n")
(d / "meminfo").write_text(f"MemTotal: {128 * 2**20} kB\n")
jobs = run_tests.auto_jobs(run_tests.DEFAULT_RSS_MB, cgroup=str(d), meminfo=str(d / "meminfo"), cpus=32)[0]
for f in d.iterdir():
    f.unlink()
d.rmdir()
if jobs != 8:
    sys.exit(f"--jobs auto at DEFAULT_RSS_MB {run_tests.DEFAULT_RSS_MB} in a {mem[1]}g / {cpus[1]}-CPU container: {jobs} jobs, not 8")
PY
}
sed 's/^MEM=${CI_LOCAL_MEM:-90g}/MEM=${CI_LOCAL_MEM:-64g}/' scripts/ci_local.sh >"$T/ci_local_64g.sh"
if container_defaults scripts/ci_local.sh >"$T/defaults.out" 2>&1 \
   && ! container_defaults "$T/ci_local_64g.sh" >"$T/defaults64.out" 2>&1 \
   && grep -q "64g / 16 CPUs, not 90g" "$T/defaults64.out"
then echo "ok   memcap-container-defaults (90g/16 gives 8 jobs at DEFAULT_RSS_MB; a 64g copy is refused)"
else echo "FAIL memcap-container-defaults ($T/defaults.out, $T/defaults64.out)"; fails=$((fails + 1)); fi

# a step that reaches the network fails without it and passes with it (the control: the lookup itself works on
# this host; it needs the host's internet, as gates with the network do)
workflow '      - name: fetch
        run: getent hosts github.com'
expect net-none-blocks-fetch 1 '' CI_LOCAL_NETWORK=none
expect net-default-fetches 0 '^## Run .*: passed$'

if [ "$fails" -eq 0 ]; then
  echo "test_ci_local: all cases ok"
  rm -rf "$T"
else
  T_KEEP=1; echo "test_ci_local: $fails case(s) failed; work files in $T"
  exit 1
fi
