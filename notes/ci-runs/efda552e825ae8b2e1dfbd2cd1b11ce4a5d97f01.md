# Local CI runs of efda552e825ae8b2e1dfbd2cd1b11ce4a5d97f01

Written by `scripts/ci_local.sh`.

## Run 2026-11-19T19:20:55Z: passed

- Commit: `efda552e825ae8b2e1dfbd2cd1b11ce4a5d97f01` (Merge g5c-m3: ADR 0038 amendment E milestone 3 (G5c C1 + C3): E-S1 riemann_core, E-S2 exists_reduced)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `9e69278e663028fc34493797776872fff256398a` (a commit with this tree has the same sources)
- Started 2026-11-19T19:20:55Z, wall time 0h45m35s (2735 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 4.8 / max 16.6 busy cores of 32 (>= 2 cores in 91 of 91 samples), up to 16 active lean/lake processes, up to 15 GB used; min MemAvailable 95 GB. Container peak memory 31.9 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 800a58bbdd42: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- Full log: `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.7 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.0 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 523.4 | S1-build | 1.6 | 525.1 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 6.9 | L4 | 525.2 | 532.1 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 49.3 | L4 | 532.2 | 581.5 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1340.9 | L2 | 525.2 | 1866.2 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 347.4 | L4 | 581.5 | 928.9 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.3 | S3 | 1866.2 | 1899.5 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.5 | S3 | 1899.5 | 1904.0 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.1 | S3 | 1904.0 | 1908.1 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 56.8 | S3 | 1908.1 | 1964.9 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.5 | S3 | 1964.9 | 2023.4 |
| 18 | Test files (parallel phase) | passed | 0 | 986.9 | L1 | 525.2 | 1512.1 |
| 19 | Test files (timed phase) | passed | 0 | 710.9 | S3 | 2023.4 | 2734.3 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 13.1 | L4 | 928.9 | 942.0 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 108.0 | L4 | 942.0 | 1050.0 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 621.2 | L3 | 525.2 | 1146.5 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 800a58bbdd42: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1512.1 | 1512.1 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 358.5 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 70.7 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 70.2 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 55.4 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 40.2 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 38.1 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 61.4 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 61.8 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 75.2 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 152.0 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 140.7 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 146.1 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 131.6 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 183.7 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 182.1 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 107.5 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | passed | 0 | 123.4 | Adr28RStatements negative control passed (3 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | passed | 0 | 92.9 | Adr31Statements negative control passed (2 positive, 18 negative controls; C4neg refused) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | passed | 0 | 86.2 | Adr31RStatements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | passed | 0 | 103.1 | Adr32Statements negative control passed (2 positive, 22 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | passed | 0 | 250.6 | Adr33Statements negative control passed (2 positive, 58 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | passed | 0 | 66.4 | Adr26Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | passed | 0 | 69.2 | Adr35Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | passed | 0 | 71.1 | Adr37Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | passed | 0 | 38.9 | Adr36Statements negative control passed (2 positive, 8 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 198.2 | Adr38Statements negative control passed (2 positive, 40 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | passed | 0 | 676.6 | Adr39Statements negative control passed (2 positive, 126 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | passed | 0 | 78.7 | Adr40Statements negative control passed (2 positive, 15 negative controls; RouteNorm03 link check passed, 2 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | passed | 0 | 84.9 | Adr41Statements negative control passed (2 positive, 19 negative controls; corpus link check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_adr41_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.5 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.7 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/efda552e825a-20261119T192045Z/out/selftests/test_lemma_map_merge.sh.log` |
