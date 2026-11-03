#!/bin/bash
# Full local suite: build, sorry scan, checker self-tests, axiom and lemma-map
# audits, every Test/*.lean, mutation tests. Run from anywhere:
#   scripts/fullsuite.sh
set -e
cd "$(dirname "$(readlink -f "$0")")/.."
echo "## build"; lake build 2>&1 | tail -1
echo "## sorry"; if grep -rn --include='*.lean' -E '\b(sorry|admit)\b' Risch Test; then exit 1; fi; echo none
echo "## imports"; python3 scripts/test_check_imports.py 2>&1 | tail -1; python3 scripts/check_imports.py 2>&1 | tail -1
echo "## axioms selftest"; ./scripts/test_check_axioms.sh 2>&1 | tail -1
echo "## axioms"; ./scripts/check_axioms.sh 2>&1 | tail -1
echo "## lemma map"; python3 scripts/test_check_lemma_map.py 2>&1 | tail -1; python3 scripts/check_lemma_map.py 2>&1 | tail -1
echo "## array timing"; python3 scripts/array_timing.py 2>&1 | tail -3
echo "## proclimit"; python3 scripts/test_proclimit.py 2>&1 | tail -1
echo "## tests"
fail=0
for f in Test/*.lean; do
  if [ "$f" = Test/CorpusCertificates.lean ] || [ "$f" = Test/ManyLogsCertificates.lean ]; then
    out=$(timeout 300 lake env lean "$f" 2>&1) || { echo "FAIL $f"; fail=1; }
  else
    out=$(lake env lean "$f" 2>&1) || { echo "FAIL $f"; fail=1; }
  fi
  echo "$out" | grep -q "error" && { echo "ERR $f"; fail=1; }
done
echo "tests fail=$fail"
echo "## mutation_iic"; python3 scripts/mutation_iic.py 2>&1 | tail -1
echo "## mutation_checkers"; python3 scripts/mutation_checkers.py 2>&1 | tail -1
