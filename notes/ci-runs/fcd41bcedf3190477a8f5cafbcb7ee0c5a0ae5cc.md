# Local CI runs of fcd41bcedf3190477a8f5cafbcb7ee0c5a0ae5cc

Written by `scripts/ci_local.sh`.

## Run 2026-12-08T04:15:56Z: passed

- Commit: `fcd41bcedf3190477a8f5cafbcb7ee0c5a0ae5cc` (Merge adr60-timing-guard (scripts/ci_local/gate_merge.sh))
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `4d3ac6aaf9b36dc5c59eee99f0435e9f01de53f0` (a commit with this tree has the same sources)
- Started 2026-12-08T04:15:56Z, wall time 1h16m01s (4561 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: no: outside the container, mean 0.1 / max 0.4 busy cores of 32 (>= 2 cores in 0 of 151 samples), up to 5 active lean/lake processes, up to 9 GB used; min MemAvailable 100 GB. Container peak memory 34.7 GB
- Load wait (gate_merge.sh, before the gate): waited 60 s (busy cores at start 0.1, at the start of the gate 0.1; threshold 4 over 60 s)
- Host clone's Lean packages: symlinked from /home/claude/risch/.lake/packages (lake-manifest.json byte-identical)
- routecheck: runs (changed since first parent fa3c11ecce07: 1 file(s) under Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json, e.g. lakefile.toml)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent fa3c11ecce07: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent fa3c11ecce07: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent fa3c11ecce07: 2 Lean input(s), e.g. Scripts/M3TimeGuard.lean); 4 row(s):  4 passed;
- statement checks: auto (each statement script against first parent fa3c11ecce07 (10 file(s) changed)); 76 run, 0 skipped (no relevant change)
- Full log: `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 66.4 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.3 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| H4 | Host self-test: scripts/ci_local/test_host_packages.sh | passed | 0 | 0.1 | host | | |
| H5 | Host self-test: scripts/test_lean_caps.py | passed | 0 | 7.3 | host | | |
| H6 | Host self-test: scripts/test_t1_interleave.sh | passed | 0 | 2.0 | host | | |
| H7 | Host self-test: scripts/test_capped.sh | passed | 0 | 0.9 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 1197.4 | S1-build | 2.5 | 1199.9 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.4 | S1 | 0.0 | 0.4 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.4 | 0.5 |
| 6 | Axiom audit | passed | 0 | 6.7 | L4 | 1200.1 | 1206.8 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 44.0 | L4 | 1206.9 | 1250.9 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 2574.3 | L2 | 1200.1 | 3774.4 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.9 | S1 | 0.5 | 1.3 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.1 | S1 | 1.3 | 2.4 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 143.6 | L4 | 1250.9 | 1394.5 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.2 | S3 | 4078.1 | 4111.3 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 15.6 | S3 | 4111.3 | 4127.0 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.1 | S3 | 4127.0 | 4131.0 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 2.4 | 2.5 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 57.9 | S3 | 4131.0 | 4188.9 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.6 | S3 | 4188.9 | 4247.6 |
| 18 | Test files (parallel phase) | passed | 0 | 1579.1 | L1 | 1200.1 | 2779.2 |
| 19 | Test files (timed phase) | passed | 0 | 67.4 | S3 | 4247.6 | 4315.0 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 10.8 | L4 | 1394.5 | 1405.3 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 86.5 | L4 | 1405.3 | 1491.7 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 951.6 | L3 | 1200.1 | 2151.7 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | passed | 0 | 1298.6 | L5 | 2779.2 | 4077.9 |
| 24 | m3timeguard (ADR 0060's compiled timing guard; local only) | passed | 0 | 244.4 | S3 | 4315.0 | 4559.3 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | passed | 0 | 247.4 | Adr7Statements negative control passed (3 positive, 52 negative controls, each failing at its intended lines; location check self-test) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | passed | 0 | 49.6 | Adr6Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | passed | 0 | 49.0 | Adr17Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | passed | 0 | 38.4 | G0KSignedOff negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | passed | 0 | 26.6 | Adr14Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | passed | 0 | 24.9 | Adr8Statements negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | passed | 0 | 38.5 | Adr20Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | passed | 0 | 74.7 | Adr20M2Statements negative control passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | passed | 0 | 38.7 | Adr21Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | passed | 0 | 48.4 | Adr22Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | passed | 0 | 107.6 | Adr23Statements negative control passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | passed | 0 | 97.9 | Adr24Statements negative control passed (2 positive, 20 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | passed | 0 | 111.5 | Adr25Statements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | passed | 0 | 99.4 | Adr27Statements negative control passed (2 positive, 23 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | passed | 0 | 135.4 | Adr28Statements negative control passed (2 positive, 35 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | passed | 0 | 135.9 | Adr29Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | passed | 0 | 76.2 | Adr30Statements negative control passed (2 positive, 21 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | passed | 0 | 81.8 | Adr28RStatements negative control passed (3 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | passed | 0 | 56.6 | Adr31Statements negative control passed (2 positive, 18 negative controls; C4neg refused) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | passed | 0 | 59.0 | Adr31RStatements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | passed | 0 | 110.5 | Adr32Statements negative control passed (2 positive, 31 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | passed | 0 | 200.7 | Adr33Statements negative control passed (2 positive, 58 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | passed | 0 | 51.8 | Adr26Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | passed | 0 | 54.7 | Adr35Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | passed | 0 | 52.9 | Adr37Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.0 | all passed | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | passed | 0 | 24.3 | Adr36Statements negative control passed (2 positive, 8 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 344.6 | Adr38Statements negative control passed (2 positive, 57 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | passed | 0 | 460.0 | Adr39Statements negative control passed (2 positive, 126 negative controls; 128 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | passed | 0 | 72.2 | Adr40Statements negative control passed (2 positive, 15 negative controls; RouteNorm03 link check passed, 2 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | passed | 0 | 89.6 | Adr41Statements negative control passed (2 positive, 19 negative controls; corpus link check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | passed | 0 | 108.8 | Adr42Statements negative control passed (2 positive, 23 negative controls; path-test statement check passed, 3 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | passed | 0 | 89.9 | Adr11AStatements negative control passed (2 positive, 19 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 73.9 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 52.1 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 60.0 | Adr44Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | passed | 0 | 55.6 | Adr28FStatements negative control passed (2 positive, 15 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | passed | 0 | 37.5 | Adr19FStatements negative control passed (2 positive, 10 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | passed | 0 | 182.2 | Adr46Statements negative control passed (3 positive, 25 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | passed | 0 | 213.3 | Adr48Statements negative control passed (3 positive, 23 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | passed | 0 | 81.5 | Adr49Statements negative control passed (2 positive, 18 negative controls; path-test statement check passed (8 statements), 4 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | passed | 0 | 101.6 | Adr47Statements negative control passed (2 positive, 33 negative controls; 35 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | passed | 0 | 92.2 | Adr50Statements negative control passed (2 positive, 22 negative controls; path-test statement check passed (43 statements and definitions), 4 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | passed | 0 | 85.8 | Adr52Statements negative control passed (2 positive, 24 negative controls; 26 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | passed | 0 | 439.9 | Adr54Statements negative control passed (2 positive, 78 negative controls; 80 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr54_statements.py.log` |
| test_adr55_statements.py | passed | 0 | 458.4 | Adr55Statements negative control passed (2 positive controls; 68 perturbed copies rejected by Lean; 10 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete on | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr55_statements.py.log` |
| test_adr56_statements.py | passed | 0 | 61.8 | Adr56Statements negative control passed (2 positive, 15 negative controls; 17 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | passed | 0 | 42.0 | Adr57Statements negative control passed (2 positive, 9 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr57_statements.py.log` |
| test_adr57k03_statements.py | passed | 0 | 107.3 | Adr57K03Statements negative control passed (2 positive, 18 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr57k03_statements.py.log` |
| test_adr57k03_scans.py | passed | 0 | 580.6 | Adr57K03 scans negative control passed (5 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr57k03_scans.py.log` |
| test_adr58as1_statements.py | passed | 0 | 77.8 | Adr58AS1Statements negative control passed (2 positive, 15 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58as1_statements.py.log` |
| test_adr58as2_statements.py | passed | 0 | 65.6 | Adr58AS2Statements negative control passed (2 positive, 10 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58as2_statements.py.log` |
| test_adr58as3_statements.py | passed | 0 | 75.7 | Adr58AS3Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58as3_statements.py.log` |
| test_adr58bb1_statements.py | passed | 0 | 59.0 | Adr58BB1Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58bb1_statements.py.log` |
| test_adr58bb2_statements.py | passed | 0 | 57.0 | Adr58BB2Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58bb2_statements.py.log` |
| test_adr58bb3_statements.py | passed | 0 | 60.6 | Adr58BB3Statements negative control passed (2 positive, 18 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58bb3_statements.py.log` |
| test_adr58bb4_statements.py | passed | 0 | 50.4 | Adr58BB4Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58bb4_statements.py.log` |
| test_adr58bb5_statements.py | passed | 0 | 94.5 | Adr58BB5Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr58bb5_statements.py.log` |
| test_pregate_t8.sh | passed | 0 | 523.3 | test_pregate_t8: all cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_pregate_t8.sh.log` |
| test_s2b_statements.py | passed | 0 | 994.6 | S2bStatements negative control passed (2 positive, 146 negative controls; 148 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_s2b_statements.py.log` |
| test_adr59_statements.py | passed | 0 | 85.2 | Adr59Statements negative control passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr59_statements.py.log` |
| test_adr60_statements.py | passed | 0 | 338.4 | Adr60Statements negative control passed (2 positive, 12 negative controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr60_statements.py.log` |
| test_k0_compat.py | passed | 0 | 27.2 | all controls behave | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 65.5 | all controls behave (22 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 602.5 | all controls behave | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_k0_wrappers.py.log` |
| test_k0g5_wrappers.py | passed | 0 | 232.0 | all controls behave | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_k0g5_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.1 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_t1_watch.py.log` |
| test_run_selftests.py | passed | 0 | 4.3 | test_run_selftests: all cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_run_selftests.py.log` |
| check_no_implemented_by.py | passed | 0 | 9.5 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 35.9 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 6.8 | checked 67630 declarations in 1702 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | passed | 0 | 232.3 | Adr53Statements negative control passed (2 positive, 51 negative controls; 53 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 3.6 | test_no_pattern_kill: 100 of 100 cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.9 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.3 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_lemma_map_merge.sh.log` |
| test_heavy_run.sh | passed | 0 | 0.6 | test_heavy_run: all 13 cases ok | `/home/claude/scratch/ci-local/runs/fcd41bcedf31-20261208T041432Z/out/selftests/test_heavy_run.sh.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| `Test/S2bFreeLedger4.lean` | ok | 219.1 | 300 | 0.730 |
| `Test/S2bM2.lean` | ok | 215.8 | 300 | 0.719 |
| `Test/S2bFreeLedger1.lean` | ok | 204.5 | 300 | 0.682 |
| `Test/S2bFreeLedger3.lean` | ok | 203.1 | 300 | 0.677 |
| `Test/S2bFreeLedger5.lean` | ok | 197.2 | 300 | 0.657 |
| `Test/Adr60S5Tests.lean` | ok | 192.7 | 300 | 0.642 |
| `Test/S2bC3b1.lean` | ok | 158.1 | 300 | 0.527 |
| `Test/S2bE1.lean` | ok | 152.4 | 300 | 0.508 |
