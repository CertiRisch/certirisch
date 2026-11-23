# Local CI runs of e3c15f406be2c0aff2e8dd4c5edc4ebbc44e6c05

Written by `scripts/ci_local.sh`.

## Run 2026-11-23T08:30:39Z: passed

- Commit: `e3c15f406be2c0aff2e8dd4c5edc4ebbc44e6c05` (Merge adr54-amendCD: ADR 0054 amendments C and D (signed off, lead 2026-11-23) with their review not)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `2a8941e167528a23c114e51d58bade0ee5da7f16` (a commit with this tree has the same sources)
- Started 2026-11-23T08:30:39Z, wall time 0h48m24s (2904 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: no: outside the container, mean 0.1 / max 0.3 busy cores of 32 (>= 2 cores in 0 of 96 samples), up to 5 active lean/lake processes, up to 11 GB used; min MemAvailable 96 GB. Container peak memory 32.8 GB
- routecheck: runs (CI_LOCAL_ROUTECHECK=always (release tag))
- mutation harness self-test: scope full (CI_LOCAL_MUTATE_SELFTEST=always (release tag)); step log: 'test_mutate_common: scope full; CI_LOCAL_MUTATE_SELFTEST=always (release tag)', 3 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (CI_LOCAL_LEAN=always (release tag or daily full run)); 3 row(s):  3 passed;
- statement checks: always (CI_LOCAL_STATEMENTS=always (release tag or daily full run)); 53 run, 0 skipped (no relevant change)
- Full log: `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 29.8 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.1 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 517.3 | S1-build | 1.8 | 519.1 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.3 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 7.6 | L4 | 519.2 | 526.8 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 47.6 | L4 | 527.0 | 574.6 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1448.1 | L2 | 519.2 | 1967.3 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.4 | S1 | 0.3 | 0.8 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.8 | 1.8 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 964.7 | L4 | 574.6 | 1539.4 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.1 | S3 | 2679.0 | 2712.2 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 2712.2 | 2716.7 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.8 | S3 | 2716.7 | 2720.6 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.8 | 1.8 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 55.5 | S3 | 2720.6 | 2776.1 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.6 | S3 | 2776.1 | 2834.7 |
| 18 | Test files (parallel phase) | passed | 0 | 1262.4 | L1 | 519.2 | 1781.6 |
| 19 | Test files (timed phase) | passed | 0 | 67.0 | S3 | 2834.7 | 2901.7 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 14.3 | L4 | 1539.4 | 1553.7 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 123.4 | L4 | 1553.7 | 1677.1 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 1166.2 | L3 | 519.2 | 1685.4 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | passed | 0 | 897.2 | L5 | 1781.6 | 2678.8 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 291.7 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 58.6 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 56.9 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 44.6 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 30.6 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 30.0 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 45.7 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | passed | 0 | 89.2 | Adr20M2Statements negative control passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 46.8 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 58.6 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 126.2 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 117.5 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 131.1 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 118.5 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 169.5 | Adr28Statements negative control passed (2 positive, 35 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 170.3 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 91.1 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | passed | 0 | 107.6 | Adr28RStatements negative control passed (3 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | passed | 0 | 77.9 | Adr31Statements negative control passed (2 positive, 18 negative controls; C4neg refused) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | passed | 0 | 73.6 | Adr31RStatements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | passed | 0 | 133.4 | Adr32Statements negative control passed (2 positive, 31 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | passed | 0 | 245.7 | Adr33Statements negative control passed (2 positive, 58 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | passed | 0 | 61.9 | Adr26Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | passed | 0 | 64.6 | Adr35Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | passed | 0 | 68.0 | Adr37Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | passed | 0 | 31.4 | Adr36Statements negative control passed (2 positive, 8 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 412.6 | Adr38Statements negative control passed (2 positive, 56 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | passed | 0 | 589.2 | Adr39Statements negative control passed (2 positive, 126 negative controls; 128 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | passed | 0 | 89.7 | Adr40Statements negative control passed (2 positive, 15 negative controls; RouteNorm03 link check passed, 2 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | passed | 0 | 107.7 | Adr41Statements negative control passed (2 positive, 19 negative controls; corpus link check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | passed | 0 | 130.2 | Adr42Statements negative control passed (2 positive, 23 negative controls; path-test statement check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | passed | 0 | 114.3 | Adr11AStatements negative control passed (2 positive, 19 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 92.0 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 65.8 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 74.8 | Adr44Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | passed | 0 | 73.4 | Adr28FStatements negative control passed (2 positive, 15 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | passed | 0 | 52.5 | Adr19FStatements negative control passed (2 positive, 10 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | passed | 0 | 219.5 | Adr46Statements negative control passed (3 positive, 25 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | passed | 0 | 237.7 | Adr48Statements negative control passed (3 positive, 23 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | passed | 0 | 103.8 | Adr49Statements negative control passed (2 positive, 18 negative controls; path-test statement check passed (8 statements), 4 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | passed | 0 | 85.2 | Adr47Statements negative control passed (2 positive, 33 negative controls; 35 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | passed | 0 | 85.7 | Adr50Statements negative control passed (2 positive, 22 negative controls; path-test statement check passed (43 statements and definitions), 4 negative controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | passed | 0 | 78.6 | Adr52Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | passed | 0 | 104.0 | Adr54Statements negative control passed (2 positive, 27 negative controls; 29 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr54_statements.py.log` |
| test_adr56_statements.py | passed | 0 | 61.5 | Adr56Statements negative control passed (2 positive, 15 negative controls; 17 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr56_statements.py.log` |
| check_no_implemented_by.py | passed | 0 | 4.6 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 26.4 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 3.8 | checked 45851 declarations in 957 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | passed | 0 | 138.2 | Adr53Statements negative control passed (2 positive, 51 negative controls; 53 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.2 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.7 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/e3c15f406be2-20261123T083002Z/out/selftests/test_lemma_map_merge.sh.log` |
