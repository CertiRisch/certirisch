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
export CI_LOCAL_DIR="$T/ci" CI_LOCAL_RECORD_DIR="$T/records" CI_LOCAL_CPUS=2
# no memory wait here (its cases are in test_gate_merge.sh and test_gate_lock.py): a busy machine
# must not make these cases wait
export RISCH_MEM_WAIT_GB=0
fails=0

# mkcommit FILE...: commit = HEAD's tree with ci.yml := $T/ci.yml and the given edits.
# Edits: "rm:PATH" deletes PATH; "add:PATH" adds PATH with the content of $T/added.lean.
# run_tests.py is always a stub: $RUN_TESTS_STUB (Python source) if set, else one that exits 0.
# scripts/test_preflight.sh, scripts/test_docs_only.sh and scripts/ci_local/test_run_steps.py (the
# host self-tests) are always stubs: $PREFLIGHT_STUB / $DOCSONLY_STUB (bash) / $RUNSTEPS_STUB
# (Python) if set, else ones that exit 0 (the real test_run_steps.py would reject the stub ci.yml,
# whose steps have no lanes).
# scripts/ci_local/routecheck.sh (the routed check's step) is always a stub: $ROUTECHECK_STUB (bash)
# if set, else one that exits 0. These edits are not under the routed check's paths, so the routed
# check is skipped unless a case adds a file under one of them.
mkcommit() {
  local idx="$T/index" tree
  if [ -n "${RUN_TESTS_STUB:-}" ]; then printf '%s\n' "$RUN_TESTS_STUB" >"$T/run_tests.py"
  else printf '#!/usr/bin/env python3\nprint("run_tests stub")\n' >"$T/run_tests.py"; fi
  printf '%s\n' "${ROUTECHECK_STUB:-echo routecheck stub}" >"$T/routecheck.sh"
  printf '%s\n' "${PREFLIGHT_STUB:-echo test_preflight stub}" >"$T/test_preflight.sh"
  printf '%s\n' "${DOCSONLY_STUB:-echo test_docs_only stub}" >"$T/test_docs_only.sh"
  printf '%s\n' "${RUNSTEPS_STUB:-print(\"test_run_steps stub\")}" >"$T/test_run_steps.py"
  GIT_INDEX_FILE=$idx git read-tree HEAD
  GIT_INDEX_FILE=$idx git update-index --cacheinfo "100644,$(git hash-object -w "$T/ci.yml"),.github/workflows/ci.yml"
  GIT_INDEX_FILE=$idx git update-index --cacheinfo "100644,$(git hash-object -w "$T/run_tests.py"),scripts/run_tests.py"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/routecheck.sh"),scripts/ci_local/routecheck.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_preflight.sh"),scripts/test_preflight.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100755,$(git hash-object -w "$T/test_docs_only.sh"),scripts/test_docs_only.sh"
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$(git hash-object -w "$T/test_run_steps.py"),scripts/ci_local/test_run_steps.py"
  for e in "$@"; do
    case "$e" in
      rm:*) GIT_INDEX_FILE=$idx git update-index --force-remove "${e#rm:}" ;;
      add:*) GIT_INDEX_FILE=$idx git update-index --add --cacheinfo \
        "100644,$(git hash-object -w "$T/added.lean"),${e#add:}" ;;
    esac
  done
  tree=$(GIT_INDEX_FILE=$idx git write-tree)
  rm -f "$idx"
  GIT_AUTHOR_NAME=ci-local-selftest GIT_AUTHOR_EMAIL=none GIT_AUTHOR_DATE='2026-01-01T00:00:00Z' \
  GIT_COMMITTER_NAME=ci-local-selftest GIT_COMMITTER_EMAIL=none GIT_COMMITTER_DATE='2026-01-01T00:00:00Z' \
    git commit-tree "$tree" -p HEAD -m "ci_local self-test case"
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
# (the OOM killer picks the step's process, or the runner itself: FAILED or ERROR, never passed)
expect memory-cap '1|2' 'out of memory: yes' CI_LOCAL_MEM=1g
# and the run leaves no stray `oom` file in the current directory (conmon writes one on OOM)
if [ -e oom ]; then echo "FAIL memory-cap: stray ./oom"; fails=$((fails + 1)); rm -f oom; fi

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
BURN=16
workflow '      - name: wait
        run: sleep 15'
other_mean() { sed -n 's/^- Busy: [a-z]*: outside the container, mean \([0-9.]*\) .*/\1/p' "$1"; }
sha=$(mkcommit)
CI_LOCAL_SAMPLE_SECS=3 scripts/ci_local.sh "$sha" >"$T/busy0.out" 2>&1
base=$(other_mean "$T/records/$sha.md"); rm -f "$T/records/$sha.md"
burn=()
for _ in $(seq "$BURN"); do timeout 25 python3 -c 'while True: pass' & burn+=($!); done
CI_LOCAL_SAMPLE_SECS=3 scripts/ci_local.sh "$sha" >"$T/busy1.out" 2>&1
kill "${burn[@]}" 2>/dev/null; wait "${burn[@]}" 2>/dev/null
loaded=$(other_mean "$T/records/$sha.md")
if [ -n "$base" ] && [ -n "$loaded" ] && awk -v a="$base" -v b="$loaded" -v m="$BURN" 'BEGIN { exit !(b - a >= m / 2 - 0.05) }' \
   && grep -q '^- Busy: yes: ' "$T/records/$sha.md"; then
  echo "ok   busy-detected (mean other cores $base -> $loaded)"
else echo "FAIL busy-detected: mean other cores '$base' -> '$loaded' ($T/records/$sha.md)"; fails=$((fails + 1)); fi
rm -f "$T/records/$sha.md"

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

# --- the routed check (ADR 0017 T3; lead, 2026-11-11): run, skip, and a missing or contrary row
workflow '      - name: one
        run: echo one'
# skip: nothing under the routed check's paths changed; the record says so, naming the paths
expect routecheck-skip 0 '^\| [0-9]+ \| routecheck .*\| skipped \(no relevant change; paths checked against first parent [0-9a-f]+: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/\)'
expect routecheck-skip-line 0 '^- routecheck: skipped \(no relevant change\)'
# run: a file under Risch/Route/ changed; the step runs the (stub) script and passes
printf -- '-- stub\n' >"$T/added.lean"
ROUTECHECK_STUB='echo routecheck stub ran' EDITS="add:Risch/Route/ZSelfTest.lean" \
  expect routecheck-run 0 '^\| [0-9]+ \| routecheck .*\| passed \|'
EDITS="add:Scripts/RouteCheck/ZSelfTest.lean" \
  expect routecheck-run-data 0 '^- routecheck: runs \(changed since first parent'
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

# --- the host phase (lead, 2026-11-11): self-tests that need git history, before the container
workflow '      - name: one
        run: echo one'
expect host-rows 0 '^\| H2 \| Host self-test: scripts/test_docs_only.sh \| passed \| 0 \|'
expect host-rows-h3 0 '^\| H3 \| Host self-test: scripts/ci_local/test_run_steps.py \| passed \| 0 \| [0-9.]+ \| host \|'
# H3 (a Python self-test, run with python3) failing: FAILED, the container never started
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
# a failing host self-test: FAILED, the next one skipped, the container never started
PREFLIGHT_STUB='echo preflight stub fails; exit 1' \
  expect host-fails 1 '^\| H1 \| Host self-test: scripts/test_preflight.sh \| FAILED \| 1 \|'
PREFLIGHT_STUB='exit 1' expect host-fails-skips 1 '^\| H2 \| Host self-test: scripts/test_docs_only.sh \| skipped \|'
PREFLIGHT_STUB='exit 1' expect host-fails-no-container 1 'container not started: a host self-test failed'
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
  if [ "$rc" -eq 2 ] && grep -q '^## Run .*: ERROR (host self-tests: 2 rows, expected 3)' "$T/records/$sha.md" 2>/dev/null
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

if [ "$fails" -eq 0 ]; then
  echo "test_ci_local: all cases ok"
  rm -rf "$T"
else
  echo "test_ci_local: $fails case(s) failed; work files in $T"
  exit 1
fi
