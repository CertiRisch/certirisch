#!/bin/bash
# Local CI's compiled routed check (ADR 0017 T3; signed off by the lead, 2026-11-11). Run by
# scripts/ci_local/run_steps.py, inside the container, from the root of the commit's clone, when
# scripts/ci_local.sh decides it must run (the merge touches the routed code or the routecheck data,
# or CI_LOCAL_ROUTECHECK=always before a release tag). The step's 30 min limit is applied by
# run_steps.py.
#
# 1. Build `routecheck` (the native objects of the dependencies, Risch and the data modules; about
#    1 min on 16 CPUs from a cold clone).
# 2. Negative control first (CLAUDE.md rule 9): 16 checks against deliberately wrong expectations;
#    routecheck exits 0 only if every one FAILS. A runner that passes everything fails the step here.
# 3. The full check: every check (373 when signed off), 16 at a time; routecheck exits 0 only if all
#    of them run and match, and their number is the one the data was generated with.
set -euo pipefail
JOBS=16
lake build routecheck
echo "== routecheck: negative control (--wrong --limit 16: every check must FAIL)"
.lake/build/bin/routecheck --wrong --limit 16 --jobs "$JOBS"
echo "== routecheck: full check"
.lake/build/bin/routecheck --jobs "$JOBS"
