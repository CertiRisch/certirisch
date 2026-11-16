# Local CI runs of 4dc4c7e9eb778d5bbcc6e8e60a0cf24398fbe7cd

Written by `scripts/ci_local.sh`.

## Run 2026-11-15T20:12:30Z: passed

- Commit: `4dc4c7e9eb778d5bbcc6e8e60a0cf24398fbe7cd` (Merge adr27-k6: ADR 0027 K6 built — T19 stepK_complete, T20 exists_eligible, T21 rischK_total (com)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `b2d7457bed43611f26bc2bc126ea8f5dde49ddab` (a commit with this tree has the same sources)
- Started 2026-11-15T20:12:30Z, wall time 0h32m28s (1948 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 2.1 / max 8.8 busy cores of 32 (>= 2 cores in 25 of 64 samples), up to 7 active lean/lake processes, up to 82 GB used; min MemAvailable 33 GB. Container peak memory 21.2 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 60cfb95a26ce: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- Full log: `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.5 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 0.9 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 436.0 | S1-build | 1.6 | 437.6 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 | S1 | 0.0 | 0.2 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.2 | 0.3 |
| 6 | Axiom audit | passed | 0 | 5.9 | L4 | 437.7 | 443.5 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 36.3 | L4 | 443.8 | 480.1 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 440.1 | L2 | 437.7 | 877.8 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 19.2 | L4 | 480.1 | 499.3 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.0 | S3 | 1151.0 | 1184.0 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 1184.0 | 1188.6 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.7 | S3 | 1188.6 | 1192.2 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 51.9 | S3 | 1192.2 | 1244.1 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 42.3 | S3 | 1244.1 | 1286.4 |
| 18 | Test files (parallel phase) | passed | 0 | 713.3 | L1 | 437.7 | 1151.0 |
| 19 | Test files (timed phase) | passed | 0 | 658.6 | S3 | 1286.4 | 1944.9 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 13.1 | L4 | 499.3 | 512.4 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 125.6 | L4 | 512.4 | 637.9 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 258.0 | L3 | 437.7 | 695.6 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 60cfb95a26ce: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1151.0 | 1151.0 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 329.2 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 62.6 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 61.7 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 48.7 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 35.5 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 34.5 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 58.3 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 65.5 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 79.1 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 148.7 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 129.1 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 131.4 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 99.3 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 137.0 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 133.3 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 56.4 | Adr30Statements negative control passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_adr30_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 1.5 | test_no_pattern_kill: 77 of 77 cases ok | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.6 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/4dc4c7e9eb77-20261115T201221Z/out/selftests/test_install_user_hook.py.log` |
