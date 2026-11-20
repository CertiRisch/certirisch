# Local CI runs of fd9fd89ba1e1ac852bd1bb070bdcaf821b9e36d8

Written by `scripts/ci_local.sh`.

## Run 2026-11-20T16:56:09Z: passed

- Commit: `fd9fd89ba1e1ac852bd1bb070bdcaf821b9e36d8` (Merge gi5b-build: ADR 0043 (GI5b, number-field residues on general curves) built, all statements GI5)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `328d540be756192f943a62dee50a990b5409f51f` (a commit with this tree has the same sources)
- Started 2026-11-20T16:56:09Z, wall time 0h41m31s (2491 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 3.4 / max 13.4 busy cores of 32 (>= 2 cores in 37 of 82 samples), up to 11 active lean/lake processes, up to 21 GB used; min MemAvailable 92 GB. Container peak memory 33.1 GB
- routecheck: skipped (no relevant change) (paths checked against first parent be9c7c7730a9: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent be9c7c7730a9: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent be9c7c7730a9: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Full log: `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.9 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.0 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 567.3 | S1-build | 1.6 | 568.9 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.3 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 8.2 | L4 | 569.0 | 577.3 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 56.5 | L4 | 577.4 | 633.9 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1114.0 | L2 | 569.0 | 1683.0 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 156.6 | L4 | 633.9 | 790.5 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.1 | S3 | 1683.0 | 1716.1 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.5 | S3 | 1716.1 | 1720.6 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.9 | S3 | 1720.6 | 1724.5 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 56.2 | S3 | 1724.5 | 1780.8 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.6 | S3 | 1780.8 | 1839.3 |
| 18 | Test files (parallel phase) | passed | 0 | 1071.7 | L1 | 569.0 | 1640.7 |
| 19 | Test files (timed phase) | passed | 0 | 649.8 | S3 | 1839.3 | 2489.1 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 13.6 | L4 | 790.5 | 804.2 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 122.0 | L4 | 804.2 | 926.1 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 709.0 | L3 | 569.0 | 1278.0 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent be9c7c7730a9: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1640.7 | 1640.7 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 403.0 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 87.3 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 84.1 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 67.8 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 47.5 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 48.1 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 71.3 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 68.3 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 79.9 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 153.9 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 148.3 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 158.4 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 134.7 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 175.4 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 172.8 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 102.2 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | passed | 0 | 111.1 | Adr28RStatements negative control passed (3 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | passed | 0 | 84.1 | Adr31Statements negative control passed (2 positive, 18 negative controls; C4neg refused) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | passed | 0 | 80.6 | Adr31RStatements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | passed | 0 | 96.5 | Adr32Statements negative control passed (2 positive, 22 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | passed | 0 | 240.8 | Adr33Statements negative control passed (2 positive, 58 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | passed | 0 | 64.0 | Adr26Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | passed | 0 | 67.4 | Adr35Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | passed | 0 | 71.5 | Adr37Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | passed | 0 | 37.7 | Adr36Statements negative control passed (2 positive, 8 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 349.0 | Adr38Statements negative control passed (2 positive, 56 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | passed | 0 | 424.3 | Adr39Statements negative control passed (2 positive, 126 negative controls; 128 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | passed | 0 | 78.7 | Adr40Statements negative control passed (2 positive, 15 negative controls; RouteNorm03 link check passed, 2 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | passed | 0 | 89.8 | Adr41Statements negative control passed (2 positive, 19 negative controls; corpus link check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | passed | 0 | 109.8 | Adr42Statements negative control passed (2 positive, 23 negative controls; path-test statement check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | passed | 0 | 97.3 | Adr11AStatements negative control passed (2 positive, 19 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 77.2 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_adr43_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.2 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.7 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/fd9fd89ba1e1-20261120T165559Z/out/selftests/test_lemma_map_merge.sh.log` |
