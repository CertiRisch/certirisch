# Local CI runs of 1508d3b63b97db2ea03aaeeced2945abc6bd37cf

Written by `scripts/ci_local.sh`.

## Run 2026-12-19T09:06:39Z: passed

- Commit: `1508d3b63b97db2ea03aaeeced2945abc6bd37cf` (Merge adr65-c6c3: ADR 0065 C6c-3 (S1–S9: the order search over ZMod p, ordC, with the CharZero→P)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `c8364f03684ef6ac50bf2ee814c251399edeb47f` (a commit with this tree has the same sources)
- Started 2026-12-19T09:06:39Z, wall time 0h48m11s (2891 s, container only)
- Build: warm from seed ee617092ca6b (notes/ci-runs/ee617092ca6b598d0b34f3375f8f8efa421c10be.md; 26068 files verified; 0 stale artifact(s) removed)
- Trust-base self-tests' start order: longest first, by the times of seed ee617092ca6b's gate
- Container: 90g memory (no swap), 16 CPUs; download caches: kept (/home/claude/scratch/ci-local/cache); podman's default network; out of memory: no
- Busy: no: outside the container, mean 0.1 / max 1.7 busy cores of 32 (>= 2 cores in 0 of 96 samples), up to 5 active lean/lake processes, up to 13 GB used; min MemAvailable 87 GB. Container peak memory 38.8 GB
- CPU priority: rischgate.slice, CPUWeight=10000, no swap
- Light jobs (scripts/heavy_run.sh --light, rischlight.slice; not in Busy): 676 CPU-s during the container; at most 2.0 cores in a sample (host.tsv column light_cores)
- Capped builds (scripts/build_run.sh, rischbuild.slice, frozen in the timing window; not in Busy): 2027 CPU-s outside the timing window; 0.0 CPU-s in 61 samples inside it (host.tsv columns build_cores, in_window)
- Load wait (gate_merge.sh, before the gate): waited 60 s (busy cores at start 1.1, at the start of the gate 1.1; threshold 4 over 60 s)
- Lake dependencies: from the local mirror (10 packages at the manifest's revisions)
- Host clone's Lean packages: symlinked from /home/claude/risch/.lake/packages (lake-manifest.json byte-identical)
- Host self-tests: beside the container (T4): 354 s from the host clone; their CPU is host.tsv column host_tests_cores, not in Busy
- routecheck: runs (changed since first parent 3cf023c846ca: 1 file(s) under Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json, e.g. Risch.lean)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent 3cf023c846ca: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent 3cf023c846ca: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent 3cf023c846ca: 42 Lean input(s), e.g. Risch.lean); 4 row(s):  4 passed;
- statement checks: auto (each statement script against first parent 3cf023c846ca (45 file(s) changed)); 46 run, 41 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr20m2_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr28F_statements.py, test_adr19F_statements.py, test_adr49_statements.py, test_adr47_statements.py, test_adr50_statements.py, test_adr52_statements.py, test_adr58as1_statements.py, test_adr71_statements.py, test_adr72_statements.py, test_adr53_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 286.0 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.6 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 26.2 | host | | |
| H4 | Host self-test: scripts/ci_local/test_host_packages.sh | passed | 0 | 0.1 | host | | |
| H5 | Host self-test: scripts/test_lean_caps.py | passed | 0 | 7.3 | host | | |
| H6 | Host self-test: scripts/test_t1_interleave.sh | passed | 0 | 2.0 | host | | |
| H7 | Host self-test: scripts/test_capped.sh | passed | 0 | 1.1 | host | | |
| H8 | Host self-test: scripts/test_build_run.sh | passed | 0 | 29.4 | host | | |
| H9 | Host self-test: scripts/test_check_known_debt.py | passed | 0 | 0.3 | host | | |
| H10 | Host self-test: scripts/ci_local/test_deps.sh | passed | 0 | 0.4 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 1017.3 | S1-build | 7.0 | 1024.3 |
| 3 | Reject sorry and admit | passed | 0 | 1.0 | S1 | 0.0 | 1.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 1.0 | S1 | 1.0 | 2.0 |
| 5 | Axiom audit self-test | passed | 0 | 1.0 | S1 | 2.0 | 3.0 |
| 6 | Axiom audit | passed | 0 | 7.0 | L4 | 1024.9 | 1031.9 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 42.0 | L4 | 1032.1 | 1074.1 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1499.3 | L2 | 1024.9 | 2524.1 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 1.0 | S1 | 3.0 | 4.0 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 2.0 | S1 | 4.0 | 6.0 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 126.0 | L4 | 1074.1 | 1200.1 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 13.0 | S3 | 2524.1 | 2537.1 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 18.0 | S3 | 2537.1 | 2555.2 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.0 | S3 | 2555.2 | 2559.2 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 1.0 | S1 | 6.0 | 7.0 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 57.0 | S3 | 2559.2 | 2616.2 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.0 | S3 | 2616.2 | 2674.2 |
| 18 | Test files (parallel phase) | passed | 0 | 901.1 | L1 | 1024.9 | 1926.0 |
| 19 | Test files (timed phase) | passed | 0 | 34.0 | S3 | 2674.2 | 2708.2 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 9.0 | L4 | 1200.1 | 1209.1 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 94.0 | L4 | 1209.1 | 1303.1 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, two at a time, with run_tests.py's limits) | passed | 0 | 662.1 | L3 | 1024.9 | 1687.0 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | passed | 0 | 46.0 | L5 | 1926.0 | 1972.0 |
| 24 | m3timeguard (ADR 0060's compiled timing guard; local only) | passed | 0 | 180.0 | S3 | 2708.2 | 2888.3 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 247 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 243 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 343 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 252 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 353 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 242 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 277 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | skipped (no relevant change; none of its 333 inputs changed; Lean files Test/Adr20M2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 281 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 354 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 312 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 354 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 344 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 432 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 312 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 344 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 362 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 343 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 353 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 353 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 391 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 346 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 607 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 247 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.0 | all passed | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 264 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 278.6 | Adr38Statements negative control passed (2 positive, 57 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 393 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 394 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 443 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 57.9 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 40.6 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 44.8 | Adr44Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 294 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 249 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | passed | 0 | 140.2 | Adr46Statements negative control passed (3 positive, 25 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | passed | 0 | 171.5 | Adr48Statements negative control passed (3 positive, 23 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | skipped (no relevant change; none of its 353 inputs changed; Lean files Test/Adr49.lean, Test/Adr49Statements.lean, Test/Kernel/Adr49Atan.lean, Test/Kernel/Adr49K1.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | skipped (no relevant change; none of its 224 inputs changed; Lean files Test/Adr47Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | skipped (no relevant change; none of its 354 inputs changed; Lean files Test/Adr50.lean, Test/Adr50Statements.lean, Test/Kernel/Adr50LogAtan.lean, Test/Kernel/Adr50Roots.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | skipped (no relevant change; none of its 266 inputs changed; Lean files Test/Adr52Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | passed | 0 | 283.0 | Adr54Statements negative control passed (2 positive, 78 negative controls; 80 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr54_statements.py.log` |
| test_adr55_statements.py | passed | 0 | 663.5 | Adr55Statements negative control passed (2 positive controls; 142 perturbed copies rejected by Lean; 18 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete o | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr55_statements.py.log` |
| test_adr56_statements.py | passed | 0 | 54.4 | Adr56Statements negative control passed (2 positive, 15 negative controls; 17 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | passed | 0 | 32.7 | Adr57Statements negative control passed (2 positive, 9 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr57_statements.py.log` |
| test_adr57k03_statements.py | passed | 0 | 66.8 | Adr57K03Statements negative control passed (2 positive, 18 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr57k03_statements.py.log` |
| test_adr57k03_scans.py | passed | 0 | 358.2 | Adr57K03 scans negative control passed (5 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr57k03_scans.py.log` |
| test_adr58as1_statements.py | skipped (no relevant change; none of its 404 inputs changed; Lean files Test/Adr58AS1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58as1_statements.py.log` |
| test_adr58as2_statements.py | passed | 0 | 38.4 | Adr58AS2Statements negative control passed (2 positive, 10 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58as2_statements.py.log` |
| test_adr58as3_statements.py | passed | 0 | 43.4 | Adr58AS3Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58as3_statements.py.log` |
| test_adr58bb1_statements.py | passed | 0 | 37.2 | Adr58BB1Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58bb1_statements.py.log` |
| test_adr58bb2_statements.py | passed | 0 | 48.2 | Adr58BB2Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58bb2_statements.py.log` |
| test_adr58bb3_statements.py | passed | 0 | 66.0 | Adr58BB3Statements negative control passed (2 positive, 18 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58bb3_statements.py.log` |
| test_adr58bb4_statements.py | passed | 0 | 55.3 | Adr58BB4Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58bb4_statements.py.log` |
| test_adr58bb5_statements.py | passed | 0 | 62.8 | Adr58BB5Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr58bb5_statements.py.log` |
| test_pregate_t8.sh | passed | 0 | 486.2 | test_pregate_t8: all cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_pregate_t8.sh.log` |
| test_s2b_statements.py | passed | 0 | 610.5 | S2bStatements negative control passed (2 positive, 243 negative controls; 243 perturbations per section, 0 whole file; 159 section positive controls; 404 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_s2b_statements.py.log` |
| test_adr59_statements.py | passed | 0 | 69.4 | Adr59Statements negative control passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr59_statements.py.log` |
| test_adr60_statements.py | passed | 0 | 241.0 | Adr60Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr60_statements.py.log` |
| test_adr66_statements.py | passed | 0 | 153.3 | Adr66Statements negative control passed (2 positive, 29 negative controls; path-test statement check passed (55 statements and definitions), 4 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr66_statements.py.log` |
| test_adr67_statements.py | passed | 0 | 187.9 | Adr67Statements negative control passed (2 positive, 46 negative controls; path-test statement check passed (30 statements and #guards), 6 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr67_statements.py.log` |
| test_adr68_statements.py | passed | 0 | 273.1 | Adr68Statements negative control passed (2 positive, 49 negative controls; path-test statement check passed (41 statements and #guards), 6 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr68_statements.py.log` |
| test_adr69_statements.py | passed | 0 | 204.3 | Adr69Statements negative control passed (2 positive, 53 negative controls; path-test statement check passed (61 statements and #guards), 3 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr69_statements.py.log` |
| test_adr69b_statements.py | passed | 0 | 101.3 | Adr69StatementsB negative control passed (2 positive, 27 negative controls; path-test statement check passed (51 statements and #guards), 3 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr69b_statements.py.log` |
| test_adr69c_statements.py | passed | 0 | 199.5 | Adr69StatementsC negative control passed (2 positive, 41 negative controls; path-test statement check passed (96 statements and #guards), 3 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr69c_statements.py.log` |
| test_adr71_statements.py | skipped (no relevant change; none of its 11 inputs changed; Lean files Test/Adr71Statements.lean, Test/Adr71Sturm.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr71_statements.py.log` |
| test_adr72_statements.py | skipped (no relevant change; none of its 49 inputs changed; Lean files Test/Adr72Printed.lean, Test/Adr72Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr72_statements.py.log` |
| test_schanuel_statement.py | passed | 0 | 13.3 | SchanuelStatement negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_schanuel_statement.py.log` |
| test_release_statements.py | passed | 0 | 38.1 | ReleaseStatements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_release_statements.py.log` |
| test_k0_compat.py | passed | 0 | 15.8 | all controls behave | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 29.2 | all controls behave (22 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 255.3 | all controls behave | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_k0_wrappers.py.log` |
| test_k0g5_wrappers.py | passed | 0 | 80.0 | all controls behave | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_k0g5_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.0 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_t1_watch.py.log` |
| test_run_selftests.py | passed | 0 | 7.4 | test_run_selftests: all cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_run_selftests.py.log` |
| test_statement_perturb.py | passed | 0 | 2.6 | test_statement_perturb: all cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_statement_perturb.py.log` |
| check_no_implemented_by.py | passed | 0 | 5.2 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 14.6 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 2.6 | checked 91717 declarations in 2471 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | skipped (no relevant change; none of its 427 inputs changed; Lean files Test/Adr53Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.7 | test_no_pattern_kill: 153 of 153 cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.4 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 7.4 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_lemma_map_merge.sh.log` |
| test_heavy_run.sh | passed | 0 | 12.8 | test_heavy_run: all 61 cases ok | `/home/claude/scratch/ci-local/runs/1508d3b63b97-20261219T090633Z/out/selftests/test_heavy_run.sh.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| (none) | | | | |
