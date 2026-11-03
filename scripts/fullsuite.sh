#!/bin/bash
# Full local suite: build, sorry scan, checker self-tests, axiom and lemma-map
# audits, every Test/*.lean, mutation tests. Run from anywhere:
#   scripts/fullsuite.sh            (JOBS=N for the parallel test phase, default 10)
set -e
cd "$(dirname "$(readlink -f "$0")")/.."
echo "## build"; lake build 2>&1 | tail -1
echo "## sorry"; if grep -rn --include='*.lean' -E '\b(sorry|admit)\b' Risch Test; then exit 1; fi; echo none
echo "## imports"; python3 scripts/test_check_imports.py 2>&1 | tail -1; python3 scripts/check_imports.py 2>&1 | tail -1
echo "## axioms selftest"; ./scripts/test_check_axioms.sh 2>&1 | tail -1
echo "## axioms"; ./scripts/check_axioms.sh 2>&1 | tail -1
echo "## lemma map"; python3 scripts/test_check_lemma_map.py 2>&1 | tail -1; python3 scripts/check_lemma_map.py 2>&1 | tail -1
echo "## proclimit"; python3 scripts/test_proclimit.py 2>&1 | tail -1
echo "## tests"
# correctness files in parallel (per-job memory cap), then the timing-sensitive
# files sequentially; prints FAIL/ERR lines and "tests fail=0|1"
python3 scripts/run_tests.py --jobs "${JOBS:-10}" 2>&1 || true
# timing-sensitive, after the parallel phase so the machine is quiet
echo "## array timing"; python3 scripts/array_timing.py 2>&1 | tail -3
echo "## mutation_iic"; python3 scripts/mutation_iic.py 2>&1 | tail -1
echo "## mutation_checkers"; python3 scripts/mutation_checkers.py 2>&1 | tail -1
