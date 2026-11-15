# Local CI runs of ed87eaca425abffb1a5b2b31ba05d50c836ef00e

Written by `scripts/ci_local.sh`.

## Run 2026-11-15T17:59:28Z: passed

- Commit: `ed87eaca425abffb1a5b2b31ba05d50c836ef00e` (Merge gc-producers: the general-curve producers (scripts/gc: maxcert.py, emit.py, places.py, rr.py, )
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `8494588bf8ec51165b7d8f1b6a81845f54265d78` (a commit with this tree has the same sources)
- Started 2026-11-15T17:59:28Z, wall time 0h33m39s (2019 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 3.7 / max 14.5 busy cores of 32 (>= 2 cores in 54 of 67 samples), up to 19 active lean/lake processes, up to 80 GB used; min MemAvailable 32 GB. Container peak memory 21.0 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 3ff55f7e8908: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- Full log: `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.5 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 0.9 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 453.3 | S1-build | 1.6 | 454.9 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 | S1 | 0.0 | 0.2 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.2 | 0.3 |
| 6 | Axiom audit | passed | 0 | 7.0 | L4 | 455.0 | 461.9 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 47.8 | L4 | 462.3 | 510.1 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 497.9 | L2 | 455.0 | 952.9 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.6 | 1.6 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 26.0 | L4 | 510.1 | 536.1 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.3 | S3 | 1216.5 | 1249.8 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 1249.8 | 1254.4 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.0 | S3 | 1254.4 | 1258.4 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.6 | 1.6 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 55.5 | S3 | 1258.4 | 1313.8 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 42.8 | S3 | 1313.8 | 1356.6 |
| 18 | Test files (parallel phase) | passed | 0 | 761.5 | L1 | 455.0 | 1216.5 |
| 19 | Test files (timed phase) | passed | 0 | 660.8 | S3 | 1356.6 | 2017.4 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 15.3 | L4 | 536.1 | 551.4 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 141.6 | L4 | 551.4 | 693.0 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 284.5 | L3 | 455.0 | 739.5 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 3ff55f7e8908: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1216.5 | 1216.5 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 373.5 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 78.0 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 77.6 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 62.7 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 42.9 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 45.7 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 74.2 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 75.7 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 91.3 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 161.6 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 142.3 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 140.4 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 90.3 | Adr27Statements negative control passed (2 positive, 18 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 149.9 | Adr28Statements negative control passed (2 positive, 32 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 142.8 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 52.0 | Adr30Statements negative control passed (2 positive, 13 negative controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_adr30_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 1.8 | test_no_pattern_kill: 77 of 77 cases ok | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.7 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/ed87eaca425a-20261115T175919Z/out/selftests/test_install_user_hook.py.log` |
