# Local CI runs of fa7efc247afdfdbb85214f772e7bcdfc1db46e30

Written by `scripts/ci_local.sh`.

## Run 2026-11-18T14:05:00Z: passed

- Commit: `fa7efc247afdfdbb85214f772e7bcdfc1db46e30` (Merge adr39-m0: ADR 0039 M0 (D1-D4 in Risch/Const/: ConstSpan, fracSpan with S2/S3 proved, QT k, ToR)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `45f53c716df30169a1ff6239269228773f0131f6` (a commit with this tree has the same sources)
- Started 2026-11-18T14:05:00Z, wall time 0h36m03s (2163 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 1.8 / max 3.4 busy cores of 32 (>= 2 cores in 30 of 72 samples), up to 8 active lean/lake processes, up to 11 GB used; min MemAvailable 98 GB. Container peak memory 32.2 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 3f1cabdcda74: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- Full log: `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.7 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.0 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 505.8 | S1-build | 1.6 | 507.5 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 7.0 | L4 | 507.6 | 514.7 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 45.0 | L4 | 514.8 | 559.7 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 715.5 | L2 | 507.6 | 1223.1 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 115.6 | L4 | 559.7 | 675.3 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.2 | S3 | 1359.7 | 1392.9 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 1392.9 | 1397.5 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.1 | S3 | 1397.5 | 1401.6 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 57.1 | S3 | 1401.6 | 1458.7 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 42.7 | S3 | 1458.7 | 1501.4 |
| 18 | Test files (parallel phase) | passed | 0 | 852.1 | L1 | 507.6 | 1359.7 |
| 19 | Test files (timed phase) | passed | 0 | 660.9 | S3 | 1501.5 | 2162.3 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 14.4 | L4 | 675.3 | 689.7 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 111.9 | L4 | 689.7 | 801.6 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 572.7 | L3 | 507.6 | 1080.3 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 3f1cabdcda74: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1359.7 | 1359.7 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 347.9 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 70.5 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 69.8 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 55.4 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 38.9 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 37.2 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 58.6 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 62.8 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 77.2 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 153.7 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 140.2 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 141.6 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 118.5 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 162.3 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 165.6 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 97.6 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | passed | 0 | 111.8 | Adr28RStatements negative control passed (3 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | passed | 0 | 84.3 | Adr31Statements negative control passed (2 positive, 18 negative controls; C4neg refused) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | passed | 0 | 80.4 | Adr31RStatements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | passed | 0 | 96.2 | Adr32Statements negative control passed (2 positive, 22 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | passed | 0 | 202.4 | Adr33Statements negative control passed (2 positive, 58 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | passed | 0 | 61.0 | Adr26Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | passed | 0 | 62.2 | Adr35Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | passed | 0 | 62.3 | Adr37Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | passed | 0 | 35.8 | Adr36Statements negative control passed (2 positive, 8 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 60.6 | Adr38Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | passed | 0 | 53.1 | Adr39Statements negative control passed (2 positive, 13 negative controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_adr39_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.1 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.7 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/fa7efc247afd-20261118T140451Z/out/selftests/test_lemma_map_merge.sh.log` |
