#!/bin/bash
# Full local suite: build, sorry scan, checker self-tests, axiom and lemma-map
# audits, every Test/*.lean, mutation tests. Run from anywhere:
#   scripts/fullsuite.sh            (JOBS=N for the parallel test phase, default 10)
#
# Every step runs to the end even if an earlier one failed; each step's last
# lines are shown and its full output kept in $FULLSUITE_LOGDIR (default
# ~/scratch/fullsuite). A step fails when its command exits non-zero. The suite
# exits 1 if any step failed, naming them, and 0 otherwise.
#
# FULLSUITE_STEPS=selftest-pass|selftest-fail runs stub steps instead of the
# real ones (used by scripts/test_fullsuite.sh); FULLSUITE_INJECT=<command>
# appends <command> as an extra step to the real suite (end-to-end control).
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
# Wait for a running gate: take scripts/ci_local.sh's lock, as proclimit.gate_lock does (skipped
# inside CI and under a holder; the scripts below see RISCH_GATE_LOCK_HELD and do not wait again).
if [ -z "${CI_LOCAL_OUT:-}${GITHUB_ACTIONS:-}${RISCH_GATE_LOCK_HELD:-}" ]; then
  lockdir=${CI_LOCAL_DIR:-$HOME/scratch/ci-local}
  mkdir -p "$lockdir"
  exec 8>>"$lockdir/lock"
  if ! flock -n 8; then
    echo "fullsuite: a local CI run or another measurement holds $lockdir/lock; waiting" >&2
    flock 8
  fi
  # then wait while memory is short (lead, 2026-11-18; scripts/ci_local/mem_wait.sh)
  # shellcheck source=scripts/ci_local/mem_wait.sh
  . scripts/ci_local/mem_wait.sh || exit 2
  mem_wait fullsuite || { echo "fullsuite: memory wait gave up or bad settings: nothing started" >&2; exit 1; }
  export RISCH_GATE_LOCK_HELD=1
fi
LOGDIR=${FULLSUITE_LOGDIR:-$HOME/scratch/fullsuite}
mkdir -p "$LOGDIR"
failed=()

# step NAME N CMD...: run CMD, show its last N lines, record a failure on a non-zero exit
step() {
  local name=$1 n=$2 rc
  shift 2
  local log="$LOGDIR/${name// /_}.log"
  echo "## $name"
  "$@" >"$log" 2>&1
  rc=$?
  tail -n "$n" "$log"
  if [ "$rc" -ne 0 ]; then
    echo "STEP FAILED: $name (exit $rc; full output in $log)"
    failed+=("$name")
  fi
}

no_sorry() {
  if grep -rn --include='*.lean' -E '\b(sorry|admit)\b' Risch Test; then return 1; fi
  echo none
}

case "${FULLSUITE_STEPS:-real}" in
  selftest-pass)
    step "stub one" 1 echo "stub one passed"
    step "stub two" 1 echo "stub two passed"
    ;;
  selftest-fail)
    step "stub one" 1 echo "stub one passed"
    # prints a success line but exits non-zero: only the exit code may decide
    step "stub failing" 1 sh -c 'echo "looks passed"; exit 3'
    step "stub after" 1 echo "stub after ran"
    ;;
  real)
    # the build in a systemd user scope under Lean's memory cap (CLAUDE.md rule 18; a full build
    # peaked at 7.3 GB; proclimit.LAKE_BUILD_SCOPE: scripts/capped.sh, loud on an OOM kill)
    step build 1 scripts/capped.sh 16384 -- lake build
    step sorry 20 no_sorry
    step "imports selftest" 1 python3 scripts/test_check_imports.py
    step imports 1 python3 scripts/check_imports.py
    step "lint baseline selftest" 1 python3 scripts/test_check_lint_baseline.py
    step "axioms selftest" 1 ./scripts/test_check_axioms.sh
    step axioms 1 ./scripts/check_axioms.sh
    # no @[implemented_by]/@[extern] on a Risch declaration, read from the environment (ADR 0052 rule R2;
    # lead, 2026-11-21)
    step "implemented_by selftest" 1 python3 scripts/test_no_implemented_by_lean.py
    step "implemented_by" 1 python3 scripts/check_no_implemented_by_lean.py
    step "lemma map selftest" 1 python3 scripts/test_check_lemma_map.py
    step "lemma map" 1 python3 scripts/check_lemma_map.py
    step "fullsuite selftest" 1 ./scripts/test_fullsuite.sh
    step "lean identifier syntax selftest" 1 python3 scripts/test_lean_ident.py
    step "failure-site check selftest" 1 python3 scripts/test_check_failure_sites.py
    step "signed-generalization hypothesis check selftest" 1 python3 scripts/test_check_k_hyps.py
    step "report extraction selftest" 1 python3 scripts/test_extract_subagent_report.py
    step "mutation harness selftest" 1 python3 scripts/test_mutate_common.py
    step "adr6 statements negative control" 1 python3 scripts/test_adr6_statements.py
    step "adr7 statements negative control" 1 python3 scripts/test_adr7_statements.py
    step "g0k statements negative control" 1 python3 scripts/test_g0k_statements.py
    step "adr8 statements negative control" 1 python3 scripts/test_adr8_statements.py
    step "adr14 statements negative control" 1 python3 scripts/test_adr14_statements.py
    step "adr17 statements negative control" 1 python3 scripts/test_adr17_statements.py
    step "adr20 statements negative control" 1 python3 scripts/test_adr20_statements.py
    step "adr20m2 statements negative control" 1 python3 scripts/test_adr20m2_statements.py
    step "adr23 statements negative control" 1 python3 scripts/test_adr23_statements.py
    step "adr22 statements negative control" 1 python3 scripts/test_adr22_statements.py
    step "adr21 statements negative control" 1 python3 scripts/test_adr21_statements.py
    step "adr25 statements negative control" 1 python3 scripts/test_adr25_statements.py
    step "adr27 statements negative control" 1 python3 scripts/test_adr27_statements.py
    step "adr24 statements negative control" 1 python3 scripts/test_adr24_statements.py
    step "adr28 statements negative control" 1 python3 scripts/test_adr28_statements.py
    step "adr28R statements negative control" 1 python3 scripts/test_adr28R_statements.py
    step "adr29 statements negative control" 1 python3 scripts/test_adr29_statements.py
    step "adr32 statements negative control" 1 python3 scripts/test_adr32_statements.py
    step "adr30 statements negative control" 1 python3 scripts/test_adr30_statements.py
    step "adr31 statements negative control" 1 python3 scripts/test_adr31_statements.py
    step "g0f corpus runner selftest" 1 python3 scripts/test_run_g0fcorpus.py
    step "adr31R statements negative control" 1 python3 scripts/test_adr31R_statements.py
    step "adr33 statements negative control" 1 python3 scripts/test_adr33_statements.py
    step "adr26 statements negative control" 1 python3 scripts/test_adr26_statements.py
    step "adr35 statements negative control" 1 python3 scripts/test_adr35_statements.py
    step "adr37 statements negative control" 1 python3 scripts/test_adr37_statements.py
    step "const frontend compiled-runs merge selftest" 1 python3 scripts/test_const_frontend.py
    # the ten self-tests the general-curves audit found run nowhere (lead, 2026-12-20)
    step "g0k frontend selftest" 1 python3 scripts/test_g0k_frontend.py
    step "hyp frontend selftest" 1 python3 scripts/test_hyp_frontend.py
    step "g0q frontend selftest" 1 python3 scripts/test_g0q_frontend.py
    step "g0q substitution frontend selftest" 1 python3 scripts/test_g0q_sub_frontend.py
    step "sup frontend selftest" 1 python3 scripts/test_sup_frontend.py
    step "rubi no-result selftest" 1 python3 scripts/test_rubi_no_result.py
    step "budget headroom selftest" 1 python3 scripts/test_check_budget_headroom.py
    step "memory headroom selftest" 1 python3 scripts/test_check_memory_headroom.py
    step "sync_build selftest" 1 bash scripts/test_sync_build.sh
    step "seed_copy selftest" 1 bash scripts/test_seed_copy.sh
    step "check_workflows selftest" 1 python3 scripts/ci_local/test_check_workflows.py
    step "new_worktree selftest" 1 bash scripts/test_new_worktree.sh
    step "scratch sweep selftest" 1 bash scripts/test_scratch_sweep.sh
    step "scratch report selftest" 1 bash scripts/test_scratch_report.sh
    step "adr36 statements negative control" 1 python3 scripts/test_adr36_statements.py
    step "adr38 statements negative control" 1 python3 scripts/test_adr38_statements.py
    step "adr39 statements negative control" 1 python3 scripts/test_adr39_statements.py
    step "adr40 statements negative control" 1 python3 scripts/test_adr40_statements.py
    step "adr41 statements negative control" 1 python3 scripts/test_adr41_statements.py
    step "adr42 statements negative control" 1 python3 scripts/test_adr42_statements.py
    step "adr11A statements negative control" 1 python3 scripts/test_adr11A_statements.py
    step "adr43 statements negative control" 1 python3 scripts/test_adr43_statements.py
    step "adr45 statements negative control" 1 python3 scripts/test_adr45_statements.py
    step "adr44 statements negative control" 1 python3 scripts/test_adr44_statements.py
    step "adr28F statements negative control" 1 python3 scripts/test_adr28F_statements.py
    step "adr19F statements negative control" 1 python3 scripts/test_adr19F_statements.py
    step "adr46 statements negative control" 1 python3 scripts/test_adr46_statements.py
    step "adr48 statements negative control" 1 python3 scripts/test_adr48_statements.py
    step "adr49 statements negative control" 1 python3 scripts/test_adr49_statements.py
    step "adr47 statements negative control" 1 python3 scripts/test_adr47_statements.py
    step "adr50 statements negative control" 1 python3 scripts/test_adr50_statements.py
    step "adr52 statements negative control" 1 python3 scripts/test_adr52_statements.py
    step "adr53 statements negative control" 1 python3 scripts/test_adr53_statements.py
    step "adr54 statements negative control" 1 python3 scripts/test_adr54_statements.py
    step "adr55 statements negative control" 1 python3 scripts/test_adr55_statements.py
    step "adr56 statements negative control" 1 python3 scripts/test_adr56_statements.py
    step "adr57 statements negative control" 1 python3 scripts/test_adr57_statements.py
    step "adr57 K0-3 statements negative control" 1 python3 scripts/test_adr57k03_statements.py
    step "adr58 part A S1 statements negative control" 1 python3 scripts/test_adr58as1_statements.py
    step "adr58 part A S2 statements negative control" 1 python3 scripts/test_adr58as2_statements.py
    step "adr58 part A S3 statements negative control" 1 python3 scripts/test_adr58as3_statements.py
    step "adr58 part B B1 statements negative control" 1 python3 scripts/test_adr58bb1_statements.py
    step "adr58 part B B2 statements negative control" 1 python3 scripts/test_adr58bb2_statements.py
    step "adr58 part B B3 statements negative control" 1 python3 scripts/test_adr58bb3_statements.py
    step "adr58 part B B4 statements negative control" 1 python3 scripts/test_adr58bb4_statements.py
    step "adr58 part B B5 statements negative control" 1 python3 scripts/test_adr58bb5_statements.py
    step "pregate T8 binder scan selftest" 1 scripts/test_pregate_t8.sh
    step "s2b statements negative control" 1 python3 scripts/test_s2b_statements.py
    step "adr59 statements negative control" 1 python3 scripts/test_adr59_statements.py
    step "adr60 statements negative control" 1 python3 scripts/test_adr60_statements.py
    step "adr66 statements negative control" 1 python3 scripts/test_adr66_statements.py
    step "adr67 statements negative control" 1 python3 scripts/test_adr67_statements.py
    step "adr68 statements negative control" 1 python3 scripts/test_adr68_statements.py
    step "adr68b statements negative control" 1 python3 scripts/test_adr68b_statements.py
    step "adr68c statements negative control" 1 python3 scripts/test_adr68c_statements.py
    step "adr69 statements negative control" 1 python3 scripts/test_adr69_statements.py
    step "adr69b statements negative control" 1 python3 scripts/test_adr69b_statements.py
    step "adr69c statements negative control" 1 python3 scripts/test_adr69c_statements.py
    step "adr71 statements negative control" 1 python3 scripts/test_adr71_statements.py
    step "adr72 statements negative control" 1 python3 scripts/test_adr72_statements.py
    step "adr73 statements negative control" 1 python3 scripts/test_adr73_statements.py
    step "adr65 statements negative control" 1 python3 scripts/test_adr65_statements.py
    step "adr65c4 statements negative control" 1 python3 scripts/test_adr65c4_statements.py
    step "adr65c5b statements negative control" 1 python3 scripts/test_adr65c5b_statements.py
    step "adr65c6a statements negative control" 1 python3 scripts/test_adr65c6a_statements.py
    step "adr65c6c statements negative control" 1 python3 scripts/test_adr65c6c_statements.py
    step "adr65c6c4 statements negative control" 1 python3 scripts/test_adr65c6c4_statements.py
    step "adr65c6c4b statements negative control" 1 python3 scripts/test_adr65c6c4b_statements.py
    step "adr65c6c5 statements negative control" 1 python3 scripts/test_adr65c6c5_statements.py
    step "adr75 statements negative control" 1 python3 scripts/test_adr75_statements.py
    step "adr74 statements negative control" 1 python3 scripts/test_adr74_statements.py
    step "adr76 statements negative control" 1 python3 scripts/test_adr76_statements.py
    step "adr78 statements negative control" 1 python3 scripts/test_adr78_statements.py
    step "adr65c7a statements negative control" 1 python3 scripts/test_adr65c7a_statements.py
    step "adr65c6c7 statements negative control" 1 python3 scripts/test_adr65c6c7_statements.py
    step "adr65c7b statements negative control" 1 python3 scripts/test_adr65c7b_statements.py
    step "adr65gk statements negative control" 1 python3 scripts/test_adr65gk_statements.py
    step "adr65gkb statements negative control" 1 python3 scripts/test_adr65gkb_statements.py
    step "adr65gkc statements negative control" 1 python3 scripts/test_adr65gkc_statements.py
    step "adr65gkd statements negative control" 1 python3 scripts/test_adr65gkd_statements.py
    step "adr65gke statements negative control" 1 python3 scripts/test_adr65gke_statements.py
    step "gk imports selftest" 1 python3 scripts/test_check_gk_imports.py
    step "gk imports" 1 python3 scripts/check_gk_imports.py
    step "schanuel statement negative control" 1 python3 scripts/test_schanuel_statement.py
    step "release statements negative control" 1 python3 scripts/test_release_statements.py
    step "adr57 K0-3 binder/reuse scans negative controls" 1 python3 scripts/test_adr57k03_scans_binders.py
    step "adr57 K0-3 hidden-map scan negative controls" 1 python3 scripts/test_adr57k03_scans_hidden.py
    step "t1 interleave selftest" 1 scripts/test_t1_interleave.sh
    step "k0 compatibility negative control" 1 python3 scripts/test_k0_compat.py
    step "k0 interface check negative controls" 1 python3 scripts/test_k0_iface.py
    step "k0 wrappers negative controls" 1 python3 scripts/test_k0_wrappers.py
    step "k0 G5 wrappers negative controls" 1 python3 scripts/test_k0g5_wrappers.py
    step "t1 watch list and headroom table selftest" 1 python3 scripts/test_t1_watch.py
    step "run_selftests per-script limits selftest" 1 python3 scripts/test_run_selftests.py
    step "gate record near-limit line selftest" 1 python3 scripts/ci_local/test_near_limit.py
    step "statement_perturb (T5: perturbed proofs replaced by sorry) selftest" 1 python3 scripts/test_statement_perturb.py
    step "kill-guard hook selftest" 1 python3 scripts/test_no_pattern_kill.py
    step "user-level hook install selftest" 1 python3 scripts/test_install_user_hook.py
    step "lemma map merge selftest" 1 ./scripts/test_lemma_map_merge.sh
    step "heavy_run selftest" 1 ./scripts/test_heavy_run.sh
    # the untrusted residue-witness producers' self-tests, with their negative controls
    # (ADR 0020 tor_producer.py, ADR 0023 jac_producer.py; lead, 2026-11-13)
    step "tor producer selftest" 1 python3 -I scripts/tor_producer.py --selftest
    # ADR 0020 milestone 2 (route S): the halved producer (lead, 2026-11-21)
    step "tor producer --half selftest" 1 python3 -I scripts/tor_producer.py --half --selftest
    step "jac producer selftest" 1 python3 -I scripts/jac_producer.py --selftest
    # ADR 0045 stage P: the general-curve route's producer (19 negative controls; lead, 2026-11-21)
    step "gc route producer selftest" 1 python3 -I scripts/gc/prodP.py --selftest
    # GI5b's root-term producer (prod5b.py): fails, not skips, if gp is missing or not exactly
    # 2.17.2, or the venv python is missing; the wrapper's own self-test first (lead, 2026-11-21)
    step "prod5b wrapper selftest" 1 ./scripts/test_prod5b_selftest.sh
    step "gi5b producer selftest" 1 ./scripts/gc/prod5b_selftest.sh
    step proclimit 1 python3 scripts/test_proclimit.py
    # the corpus runners' lean compiles under a memory cap (lead, 2026-11-21)
    step "lean caps selftest" 1 python3 scripts/test_lean_caps.py
    step "test runner selftest" 1 python3 scripts/test_run_tests.py
    step "gate lock selftest" 1 python3 scripts/test_gate_lock.py
    # correctness files in parallel (per-job memory cap), then the timing-sensitive
    # files sequentially; prints FAIL/ERR lines and "tests fail=0|1"
    step tests 40 python3 scripts/run_tests.py --jobs "${JOBS:-10}"
    # timing-sensitive, after the parallel phase so the machine is quiet
    step "array timing selftest" 1 python3 scripts/test_array_timing.py
    step "array timing" 3 python3 scripts/array_timing.py
    step mutation_iic 1 python3 scripts/mutation_iic.py
    step mutation_checkers 1 python3 scripts/mutation_checkers.py
    if [ -n "${FULLSUITE_INJECT:-}" ]; then step injected 5 sh -c "$FULLSUITE_INJECT"; fi
    ;;
  *)
    echo "unknown FULLSUITE_STEPS=${FULLSUITE_STEPS}" >&2
    exit 2
    ;;
esac

echo "## result"
if [ ${#failed[@]} -gt 0 ]; then
  echo "SUITE FAILED: ${#failed[@]} step(s): ${failed[*]}"
  exit 1
fi
echo "suite passed"
