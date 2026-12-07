# Local CI runs of cc3a90c251cb1acfc3c99db56226dadc76e2e6dd

Written by `scripts/ci_local.sh`.

## Run 2026-12-03T23:24:51Z: passed

- Commit: `cc3a90c251cb1acfc3c99db56226dadc76e2e6dd` (Merge adr60-s3: ADR 0060 S3 first half (M3-S4 rInf_spec, M3-S5 res_root3, M3-S6 resZero3_iff, M3-S6b)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `d3449d2d17b7e8ef9a2c19c6ecde4236e55fa2bd` (a commit with this tree has the same sources)
- Started 2026-12-03T23:24:51Z, wall time 1h00m59s (3659 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: no: outside the container, mean 0.1 / max 0.3 busy cores of 32 (>= 2 cores in 0 of 121 samples), up to 5 active lean/lake processes, up to 10 GB used; min MemAvailable 98 GB. Container peak memory 35.2 GB
- Load wait (gate_merge.sh, before the gate): waited 60 s (busy cores at start 0.1, at the start of the gate 0.1; threshold 4 over 60 s)
- Host clone's Lean packages: symlinked from /home/claude/risch/.lake/packages (lake-manifest.json byte-identical)
- routecheck: runs (changed since first parent 051375dc94f4: 1 file(s) under Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json, e.g. Risch.lean)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent 051375dc94f4: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent 051375dc94f4: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent 051375dc94f4: 27 Lean input(s), e.g. Risch.lean); 3 row(s):  3 passed;
- statement checks: auto (each statement script against first parent 051375dc94f4 (28 file(s) changed)); 31 run, 44 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr20m2_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr38_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr28F_statements.py, test_adr19F_statements.py, test_adr46_statements.py, test_adr48_statements.py, test_adr49_statements.py, test_adr47_statements.py, test_adr50_statements.py, test_adr52_statements.py, test_adr57k03_statements.py, test_adr58as1_statements.py, test_adr58as2_statements.py, test_adr53_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 58.5 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.2 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| H4 | Host self-test: scripts/ci_local/test_host_packages.sh | passed | 0 | 0.1 | host | | |
| H5 | Host self-test: scripts/test_lean_caps.py | passed | 0 | 7.1 | host | | |
| H6 | Host self-test: scripts/test_t1_interleave.sh | passed | 0 | 2.0 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 1033.2 | S1-build | 2.2 | 1035.4 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.4 | S1 | 0.0 | 0.4 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.4 | 0.4 |
| 6 | Axiom audit | passed | 0 | 7.3 | L4 | 1035.7 | 1042.9 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 50.4 | L4 | 1043.1 | 1093.4 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1218.1 | L2 | 1035.7 | 2253.7 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.8 | S1 | 0.4 | 1.2 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 1.2 | 2.2 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 223.4 | L4 | 1093.4 | 1316.9 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.2 | S3 | 3429.5 | 3462.7 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 7.5 | S3 | 3462.7 | 3470.2 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.1 | S3 | 3470.2 | 3474.2 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 2.2 | 2.2 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 58.2 | S3 | 3474.2 | 3532.5 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.6 | S3 | 3532.5 | 3591.1 |
| 18 | Test files (parallel phase) | passed | 0 | 1500.8 | L1 | 1035.6 | 2536.5 |
| 19 | Test files (timed phase) | passed | 0 | 67.4 | S3 | 3591.1 | 3658.6 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 16.4 | L4 | 1316.9 | 1333.2 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 137.4 | L4 | 1333.2 | 1470.6 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 1207.9 | L3 | 1035.7 | 2243.5 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | passed | 0 | 892.8 | L5 | 2536.5 | 3429.3 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 244 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 240 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 339 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 249 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 238 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 273 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | skipped (no relevant change; none of its 329 inputs changed; Lean files Test/Adr20M2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 277 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 308 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 336 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 428 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 308 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 336 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 358 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 339 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 383 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 338 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 347 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 599 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 243 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.0 | all passed | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 261 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | skipped (no relevant change; none of its 772 inputs changed; Lean files Test/Adr38Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 343 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 389 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 391 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 440 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 84.7 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 56.9 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 63.1 | Adr44Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 291 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 246 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | skipped (no relevant change; none of its 505 inputs changed; Lean files Test/Adr46.lean, Test/Adr46Path.lean, Test/Adr46Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | skipped (no relevant change; none of its 505 inputs changed; Lean files Test/Adr46Path.lean, Test/Adr48.lean, Test/Adr48Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr49.lean, Test/Adr49Statements.lean, Test/Kernel/Adr49Atan.lean, Test/Kernel/Adr49K1.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | skipped (no relevant change; none of its 220 inputs changed; Lean files Test/Adr47Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr50.lean, Test/Adr50Statements.lean, Test/Kernel/Adr50LogAtan.lean, Test/Kernel/Adr50Roots.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | skipped (no relevant change; none of its 261 inputs changed; Lean files Test/Adr52Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | passed | 0 | 494.0 | Adr54Statements negative control passed (2 positive, 78 negative controls; 80 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr54_statements.py.log` |
| test_adr55_statements.py | passed | 0 | 498.1 | Adr55Statements negative control passed (2 positive controls; 65 perturbed copies rejected by Lean; 10 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete on | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr55_statements.py.log` |
| test_adr56_statements.py | passed | 0 | 68.9 | Adr56Statements negative control passed (2 positive, 15 negative controls; 17 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | passed | 0 | 52.5 | Adr57Statements negative control passed (2 positive, 9 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr57_statements.py.log` |
| test_adr57k03_statements.py | skipped (no relevant change; none of its 640 inputs changed; Lean files Test/Adr57K03Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr57k03_statements.py.log` |
| test_adr57k03_scans.py | passed | 0 | 674.1 | Adr57K03 scans negative control passed (5 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr57k03_scans.py.log` |
| test_adr58as1_statements.py | skipped (no relevant change; none of its 395 inputs changed; Lean files Test/Adr58AS1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58as1_statements.py.log` |
| test_adr58as2_statements.py | skipped (no relevant change; none of its 607 inputs changed; Lean files Test/Adr58AS2H15Counter.lean, Test/Adr58AS2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58as2_statements.py.log` |
| test_adr58as3_statements.py | passed | 0 | 88.7 | Adr58AS3Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58as3_statements.py.log` |
| test_adr58bb1_statements.py | passed | 0 | 77.3 | Adr58BB1Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58bb1_statements.py.log` |
| test_adr58bb2_statements.py | passed | 0 | 99.2 | Adr58BB2Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58bb2_statements.py.log` |
| test_adr58bb3_statements.py | passed | 0 | 124.1 | Adr58BB3Statements negative control passed (2 positive, 18 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58bb3_statements.py.log` |
| test_adr58bb4_statements.py | passed | 0 | 90.6 | Adr58BB4Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58bb4_statements.py.log` |
| test_adr58bb5_statements.py | passed | 0 | 103.7 | Adr58BB5Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr58bb5_statements.py.log` |
| test_pregate_t8.sh | passed | 0 | 450.1 | test_pregate_t8: all cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_pregate_t8.sh.log` |
| test_s2b_statements.py | passed | 0 | 540.8 | S2bStatements negative control passed (2 positive, 102 negative controls; 104 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_s2b_statements.py.log` |
| test_adr59_statements.py | passed | 0 | 105.9 | Adr59Statements negative control passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr59_statements.py.log` |
| test_k0_compat.py | passed | 0 | 28.6 | all controls behave | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 60.1 | all controls behave (22 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 410.0 | all controls behave | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_k0_wrappers.py.log` |
| test_k0g5_wrappers.py | passed | 0 | 175.4 | all controls behave | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_k0g5_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.1 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_t1_watch.py.log` |
| test_run_selftests.py | passed | 0 | 4.2 | test_run_selftests: all cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_run_selftests.py.log` |
| check_no_implemented_by.py | passed | 0 | 5.8 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 27.1 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 5.5 | checked 62182 declarations in 1515 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | skipped (no relevant change; none of its 423 inputs changed; Lean files Test/Adr53Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 3.1 | test_no_pattern_kill: 100 of 100 cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.8 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.3 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_lemma_map_merge.sh.log` |
| test_heavy_run.sh | passed | 0 | 0.6 | test_heavy_run: all 13 cases ok | `/home/claude/scratch/ci-local/runs/cc3a90c251cb-20261203T232335Z/out/selftests/test_heavy_run.sh.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| `Test/Route2SqSlow01.lean` | ok | 251.6 | 420 | 0.599 |
| `Test/Route2SqSlow04.lean` | ok | 248.4 | 420 | 0.591 |
| `Test/Adr44.lean` | ok | 233.8 | 400 | 0.585 |
| `Test/Route2SqSlow02.lean` | ok | 244.6 | 420 | 0.582 |
| `Test/Route2SqSlow03.lean` | ok | 243.1 | 420 | 0.579 |
| `Test/RouteRunSlow.lean` | ok | 238.1 | 420 | 0.567 |
| `Test/M2IChecks.lean` | ok | 230.4 | 420 | 0.549 |
| `Test/Adr45Checks.lean` | ok | 376.4 | 720 | 0.523 |
| `Test/LogPartFast.lean` | ok | 206.5 | 400 | 0.516 |
| `Test/Kernel/Adr50Roots.lean` | ok | 154.5 | 300 | 0.515 |
| `Test/Adr60S2Tests.lean` | ok | 154.3 | 300 | 0.514 |
| `Test/Adr39M5b.lean` | ok | 153.8 | 300 | 0.513 |
