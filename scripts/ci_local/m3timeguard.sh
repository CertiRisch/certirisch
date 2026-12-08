#!/bin/bash
# Local CI's compiled timing guard for ADR 0060 (milestone 3, K1 curves; PROPOSED for the lead's sign-off,
# 2026-12-07). Run by scripts/ci_local/run_steps.py, inside the container, from the root of the commit's
# clone, in the timing-sensitive stage (S3: alone, after every lane passed), whenever the Lean lanes run
# (CI_LOCAL_LEAN_DECISION=run). The step's limit (M3TIME_SECS) is applied by run_steps.py.
#
# 1. Build `m3timeguard` (native objects for Risch.AlgC.M3.RunK1's import closure).
# 2. Controls first (CLAUDE.md rule 9), on one cheap entry: the honest check must PASS; a wrong
#    expectation and a 0 ms limit must each FAIL. A runner that passes everything, or ignores the
#    time, fails the step here.
# 3. The guard: integrateM3 on the seven entries above 150 s, 7 at a time; each must give its recorded
#    answer within its limit, and all seven must run.
set -euo pipefail
lake build m3timeguard
echo "== m3timeguard: controls (honest PASS; wrong expectation and 0 ms limit FAIL)"
.lake/build/bin/m3timeguard --control
echo "== m3timeguard: the seven timed entries"
.lake/build/bin/m3timeguard --jobs 7
