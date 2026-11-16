# Local CI runs of 52c6dcc1443be57a0a1e32fde68399eeeeb9cfff

Written by `scripts/ci_local.sh`.

## Run 2026-11-16T13:56:27Z: passed

- Commit: `52c6dcc1443be57a0a1e32fde68399eeeeb9cfff` (Merge adr28-r2: ADR 0028 amendment R2, routeExpr4's trigger as an allowlist (rootOverLog only), RR15)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `71544c1a0b6331de341330ef95d5bb8b7b5d60ec` (a commit with this tree has the same sources)
- Started 2026-11-16T13:56:27Z, wall time 0h54m13s (3253 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 5.9 / max 19.8 busy cores of 32 (>= 2 cores in 108 of 108 samples), up to 28 active lean/lake processes, up to 99 GB used; min MemAvailable 13 GB. Container peak memory 21.6 GB
- routecheck: runs (changed since first parent d3d210e0a663: 1 file(s) under Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/, e.g. Risch/Route/Run4.lean)
- Full log: `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.6 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 0.9 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 470.5 | S1-build | 1.6 | 472.2 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 | S1 | 0.0 | 0.2 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.2 | 0.3 |
| 6 | Axiom audit | passed | 0 | 8.9 | L4 | 472.3 | 481.2 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 61.8 | L4 | 481.6 | 543.4 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 646.2 | L2 | 472.3 | 1118.5 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 76.5 | L4 | 543.4 | 619.9 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 41.2 | S3 | 2426.1 | 2467.3 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 2467.3 | 2471.8 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.1 | S3 | 2471.8 | 2475.9 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 57.0 | S3 | 2475.9 | 2532.9 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 42.8 | S3 | 2532.9 | 2575.7 |
| 18 | Test files (parallel phase) | passed | 0 | 940.2 | L1 | 472.3 | 1412.5 |
| 19 | Test files (timed phase) | passed | 0 | 674.3 | S3 | 2575.7 | 3250.0 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 18.7 | L4 | 619.9 | 638.6 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 151.8 | L4 | 638.6 | 790.4 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 338.1 | L3 | 472.3 | 810.4 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | passed | 0 | 1013.4 | L5 | 1412.5 | 2425.9 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 458.5 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 88.9 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 89.6 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 72.0 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 52.3 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 52.1 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 84.0 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 90.5 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 109.8 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 198.3 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 171.0 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 182.9 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 166.8 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 222.0 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 212.4 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 133.2 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_adr30_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.8 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.8 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.3 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/52c6dcc1443b-20261116T135618Z/out/selftests/test_lemma_map_merge.sh.log` |
