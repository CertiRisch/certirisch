#!/bin/bash
# fullsuite.sh's step for prod5b.py --selftest (GI5b's root-term producer; lead, 2026-11-21).
# It fails, never skips, when:
#   - PARI/GP's gp is not on PATH;
#   - gp's version (gp --version-short) is not exactly 2.17.2: the producer parses gp's printed
#     output, and 2.17.2 is the version it was developed and tested with;
#   - the venv python (~/venvs/risch/bin/python: sympy) is missing.
# Then it runs the self-test as prod5b.py's usage line says: <venv python> -I prod5b.py --selftest.
# PROD5B_PYTHON replaces the venv python (scripts/test_prod5b_selftest.sh's stubs only).
# The image has no gp: this step runs in fullsuite.sh on the host, not in ci.yml
# (notes/ci-local.md, "PARI/GP").
set -u
cd "$(dirname "$(readlink -f "$0")")/../.." || exit 2
want=2.17.2
py=${PROD5B_PYTHON:-$HOME/venvs/risch/bin/python}
if ! command -v gp >/dev/null 2>&1; then
  echo "prod5b selftest FAILED: PARI/GP's gp is not on PATH (needs exactly $want)"
  exit 1
fi
have=$(gp --version-short 2>/dev/null)
if [ "$have" != "$want" ]; then
  echo "prod5b selftest FAILED: gp ($(command -v gp)) reports version '$have'; needs exactly $want"
  exit 1
fi
if [ ! -x "$py" ]; then
  echo "prod5b selftest FAILED: no python at $py (the venv with sympy)"
  exit 1
fi
echo "gp $have ($(command -v gp)); python $py"
"$py" -I scripts/gc/prod5b.py --selftest
rc=$?
[ "$rc" -eq 0 ] || echo "prod5b selftest FAILED: prod5b.py --selftest exited $rc"
exit "$rc"
