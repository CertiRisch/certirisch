# Local CI runs of aa890594fcd1681ed88c45f1adffc3b8ffac3ef6

Written by `scripts/ci_local.sh`.

## Run 2026-11-19T13:52:38Z: passed

- Commit: `aa890594fcd1681ed88c45f1adffc3b8ffac3ef6` (Merge mutate-timeouts: mutate_common.py rule 11, timeouts (own session, killed at the limit; caught )
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `da716a58a7dfc87bb089226c43186e23ec974877` (a commit with this tree has the same sources)
- Started 2026-11-19T13:52:38Z, wall time 0h42m30s (2550 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 2.3 / max 3.5 busy cores of 32 (>= 2 cores in 62 of 84 samples), up to 10 active lean/lake processes, up to 12 GB used; min MemAvailable 96 GB. Container peak memory 32.2 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 9d5702a79224: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- Full log: `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.7 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.0 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 510.3 | S1-build | 1.6 | 512.0 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 6.9 | L4 | 512.1 | 518.9 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 47.5 | L4 | 519.1 | 566.6 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1213.4 | L2 | 512.1 | 1725.5 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 312.3 | L4 | 566.6 | 879.0 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.2 | S3 | 1725.5 | 1758.7 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.5 | S3 | 1758.7 | 1763.2 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.9 | S3 | 1763.2 | 1767.1 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 56.3 | S3 | 1767.1 | 1823.4 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.3 | S3 | 1823.4 | 1881.6 |
| 18 | Test files (parallel phase) | passed | 0 | 932.7 | L1 | 512.0 | 1444.7 |
| 19 | Test files (timed phase) | passed | 0 | 666.3 | S3 | 1881.6 | 2548.0 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 12.7 | L4 | 879.0 | 891.6 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 103.7 | L4 | 891.6 | 995.4 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 613.7 | L3 | 512.1 | 1125.8 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 9d5702a79224: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1444.7 | 1444.7 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 347.6 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 69.7 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 68.5 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 55.9 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 39.8 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 37.2 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 59.0 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 60.6 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 73.9 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 148.9 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 137.3 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 145.2 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 128.9 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 177.7 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 175.9 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 104.5 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | passed | 0 | 117.6 | Adr28RStatements negative control passed (3 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | passed | 0 | 88.5 | Adr31Statements negative control passed (2 positive, 18 negative controls; C4neg refused) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | passed | 0 | 80.4 | Adr31RStatements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | passed | 0 | 98.0 | Adr32Statements negative control passed (2 positive, 22 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | passed | 0 | 234.7 | Adr33Statements negative control passed (2 positive, 58 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | passed | 0 | 63.3 | Adr26Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | passed | 0 | 66.8 | Adr35Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | passed | 0 | 64.8 | Adr37Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | passed | 0 | 36.4 | Adr36Statements negative control passed (2 positive, 8 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 143.5 | Adr38Statements negative control passed (2 positive, 31 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | passed | 0 | 573.0 | Adr39Statements negative control passed (2 positive, 113 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | passed | 0 | 75.0 | Adr40Statements negative control passed (2 positive, 15 negative controls; RouteNorm03 link check passed, 2 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | passed | 0 | 75.2 | Adr41Statements negative control passed (2 positive, 19 negative controls; corpus link check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_adr41_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.6 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.7 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/aa890594fcd1-20261119T135229Z/out/selftests/test_lemma_map_merge.sh.log` |
