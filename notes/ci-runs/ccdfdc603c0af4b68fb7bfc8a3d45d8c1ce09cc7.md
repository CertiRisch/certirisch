# Local CI runs of ccdfdc603c0af4b68fb7bfc8a3d45d8c1ce09cc7

Written by `scripts/ci_local.sh`.

## Run 2026-11-11T21:21:07Z: passed

- Commit: `ccdfdc603c0af4b68fb7bfc8a3d45d8c1ce09cc7` (Merge selftest-gate (scripts/ci_local/gate_merge.sh))
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `d24824ed96a4726831b62651b74b5b664faaa925` (a commit with this tree has the same sources)
- Started 2026-11-11T21:21:07Z, wall time 0h24m29s (1469 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 1.1 / max 2.6 busy cores of 32 (>= 2 cores in 5 of 48 samples), up to 6 active lean/lake processes, up to 10 GB used; min MemAvailable 108 GB. Container peak memory 21.9 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 6abdba0125f4: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- Full log: `/home/claude/scratch/ci-local/runs/ccdfdc603c0a-20261111T212105Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/ccdfdc603c0a-20261111T212105Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/ccdfdc603c0a-20261111T212105Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) |
|---|------|--------|------|----------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 0.8 |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 0.6 |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 306.8 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 |
| 6 | Axiom audit | passed | 0 | 2.6 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 18.3 |
| 8 | Statement-check controls (each signed-off statements file's negative control, 4 at a time) | passed | 0 | 153.4 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 7.1 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 32.6 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 1.3 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.4 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 47.2 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 22.2 |
| 18 | Test files | passed | 0 | 697.6 |
| 19 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 5.8 |
| 20 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 47.9 |
| 21 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 119.3 |
| 22 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 6abdba0125f4: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 |

Host self-test logs: `/home/claude/scratch/ci-local/runs/ccdfdc603c0a-20261111T212105Z/out/host_selftests/`.

### Statement-check controls (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 153.4 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 32.9 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 31.9 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 25.7 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 17.6 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 16.5 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/out/selftests/test_adr8_statements.py.log` |
