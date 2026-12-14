# Local CI runs of ed14cc2dca1ca4a9a32afdcb72f3c94e697fb3d2

Written by `scripts/ci_local.sh`.

## Run 2026-12-14T14:21:23Z: passed

- Commit: `ed14cc2dca1ca4a9a32afdcb72f3c94e697fb3d2` (Merge adr65-c2b: ADR 0065 C2 follow-ups (lead, 2026-12-14): §12.7.4 A-S1/A-S2 texts v2; C2 ℚ-only)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `ce00e15312a9ce2275e1715105f89a2116f5e93b` (a commit with this tree has the same sources)
- Started 2026-12-14T14:21:23Z, wall time 0h45m11s (2711 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: no: outside the container, mean 0.2 / max 0.7 busy cores of 32 (>= 2 cores in 0 of 90 samples), up to 5 active lean/lake processes, up to 13 GB used; min MemAvailable 100 GB. Container peak memory 36.1 GB
- CPU priority: rischgate.slice, CPUWeight=10000
- Light jobs (scripts/heavy_run.sh --light, rischlight.slice; not in Busy): 1344 CPU-s during the container; at most 2.0 cores in a sample (host.tsv column light_cores)
- Load wait (gate_merge.sh, before the gate): waited 60 s (busy cores at start 0.1, at the start of the gate 0.1; threshold 4 over 60 s)
- Host clone's Lean packages: symlinked from /home/claude/risch/.lake/packages (lake-manifest.json byte-identical)
- routecheck: skipped (no relevant change) (paths checked against first parent 0258ed96aa2d: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent 0258ed96aa2d: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent 0258ed96aa2d: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent 0258ed96aa2d: 1 Lean input(s), e.g. Test/Adr65Statements.lean); 4 row(s):  4 passed;
- statement checks: auto (each statement script against first parent 0258ed96aa2d (4 file(s) changed)); 17 run, 63 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr20m2_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr38_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr43_statements.py, test_adr45_statements.py, test_adr44_statements.py, test_adr28F_statements.py, test_adr19F_statements.py, test_adr46_statements.py, test_adr48_statements.py, test_adr49_statements.py, test_adr47_statements.py, test_adr50_statements.py, test_adr52_statements.py, test_adr54_statements.py, test_adr55_statements.py, test_adr56_statements.py, test_adr57_statements.py, test_adr57k03_statements.py, test_adr58as1_statements.py, test_adr58as2_statements.py, test_adr58as3_statements.py, test_adr58bb1_statements.py, test_adr58bb2_statements.py, test_adr58bb3_statements.py, test_adr58bb4_statements.py, test_adr58bb5_statements.py, test_s2b_statements.py, test_adr59_statements.py, test_adr60_statements.py, test_adr66_statements.py, test_adr67_statements.py, test_release_statements.py, test_adr53_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 179.5 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.4 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| H4 | Host self-test: scripts/ci_local/test_host_packages.sh | passed | 0 | 0.1 | host | | |
| H5 | Host self-test: scripts/test_lean_caps.py | passed | 0 | 6.5 | host | | |
| H6 | Host self-test: scripts/test_t1_interleave.sh | passed | 0 | 2.0 | host | | |
| H7 | Host self-test: scripts/test_capped.sh | passed | 0 | 1.0 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 1312.9 | S1-build | 2.9 | 1315.8 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.8 | S1 | 0.0 | 0.9 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.9 | 0.9 |
| 6 | Axiom audit | passed | 0 | 6.5 | L4 | 1316.0 | 1322.5 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 62.5 | L4 | 1322.7 | 1385.2 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 634.3 | L2 | 1316.0 | 1950.2 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.9 | S1 | 0.9 | 1.7 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.1 | S1 | 1.7 | 2.9 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 242.3 | L4 | 1385.2 | 1627.5 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 12.8 | S3 | 2226.7 | 2239.5 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 17.8 | S3 | 2239.5 | 2257.4 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.5 | S3 | 2257.4 | 2260.9 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 2.9 | 2.9 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 56.3 | S3 | 2260.9 | 2317.2 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.2 | S3 | 2317.2 | 2375.5 |
| 18 | Test files (parallel phase) | passed | 0 | 864.3 | L1 | 1316.0 | 2180.3 |
| 19 | Test files (timed phase) | passed | 0 | 34.4 | S3 | 2375.5 | 2409.8 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 12.5 | L4 | 1627.5 | 1640.0 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 93.4 | L4 | 1640.0 | 1733.5 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 910.7 | L3 | 1316.0 | 2226.7 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 0258ed96aa2d: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json) |  | 0.0 | L5 | 2180.3 | 2180.3 |
| 24 | m3timeguard (ADR 0060's compiled timing guard; local only) | passed | 0 | 300.3 | S3 | 2409.8 | 2710.1 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 245 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 241 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 340 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 250 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 239 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 274 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | skipped (no relevant change; none of its 330 inputs changed; Lean files Test/Adr20M2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 278 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 309 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 339 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 429 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 309 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 339 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 359 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 340 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 386 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 341 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 602 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 244 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 262 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | skipped (no relevant change; none of its 776 inputs changed; Lean files Test/Adr38Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 346 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 390 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 392 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 441 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | skipped (no relevant change; none of its 2147 inputs changed; Lean files Test/Adr43Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | skipped (no relevant change; none of its 2147 inputs changed; Lean files Test/Adr45Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | skipped (no relevant change; none of its 2147 inputs changed; Lean files Test/Adr44Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 292 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 247 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | skipped (no relevant change; none of its 506 inputs changed; Lean files Test/Adr46.lean, Test/Adr46Path.lean, Test/Adr46Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | skipped (no relevant change; none of its 506 inputs changed; Lean files Test/Adr46Path.lean, Test/Adr48.lean, Test/Adr48Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | skipped (no relevant change; none of its 351 inputs changed; Lean files Test/Adr49.lean, Test/Adr49Statements.lean, Test/Kernel/Adr49Atan.lean, Test/Kernel/Adr49K1.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | skipped (no relevant change; none of its 221 inputs changed; Lean files Test/Adr47Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | skipped (no relevant change; none of its 352 inputs changed; Lean files Test/Adr50.lean, Test/Adr50Statements.lean, Test/Kernel/Adr50LogAtan.lean, Test/Kernel/Adr50Roots.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | skipped (no relevant change; none of its 263 inputs changed; Lean files Test/Adr52Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | skipped (no relevant change; none of its 1011 inputs changed; Lean files Test/Adr54Cex.lean, Test/Adr54Dex.lean, Test/Adr54Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr54_statements.py.log` |
| test_adr55_statements.py | skipped (no relevant change; none of its 971 inputs changed; Lean files Test/Adr55Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr55_statements.py.log` |
| test_adr56_statements.py | skipped (no relevant change; none of its 800 inputs changed; Lean files Test/Adr56Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | skipped (no relevant change; none of its 802 inputs changed; Lean files Test/Adr57Statements.lean, Test/K0AmendB.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr57_statements.py.log` |
| test_adr57k03_statements.py | skipped (no relevant change; none of its 644 inputs changed; Lean files Test/Adr57K03Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr57k03_statements.py.log` |
| test_adr57k03_scans.py | passed | 0 | 504.8 | Adr57K03 scans negative control passed (5 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr57k03_scans.py.log` |
| test_adr58as1_statements.py | skipped (no relevant change; none of its 399 inputs changed; Lean files Test/Adr58AS1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58as1_statements.py.log` |
| test_adr58as2_statements.py | skipped (no relevant change; none of its 610 inputs changed; Lean files Test/Adr58AS2H15Counter.lean, Test/Adr58AS2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58as2_statements.py.log` |
| test_adr58as3_statements.py | skipped (no relevant change; none of its 1083 inputs changed; Lean files Test/Adr58AS3B3Counter.lean, Test/Adr58AS3Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58as3_statements.py.log` |
| test_adr58bb1_statements.py | skipped (no relevant change; none of its 1003 inputs changed; Lean files Test/Adr58BB1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58bb1_statements.py.log` |
| test_adr58bb2_statements.py | skipped (no relevant change; none of its 1018 inputs changed; Lean files Test/Adr58BB2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58bb2_statements.py.log` |
| test_adr58bb3_statements.py | skipped (no relevant change; none of its 1122 inputs changed; Lean files Test/Adr58BB3S21Counter.lean, Test/Adr58BB3Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58bb3_statements.py.log` |
| test_adr58bb4_statements.py | skipped (no relevant change; none of its 1103 inputs changed; Lean files Test/Adr58BB4S17Counter.lean, Test/Adr58BB4Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58bb4_statements.py.log` |
| test_adr58bb5_statements.py | skipped (no relevant change; none of its 1201 inputs changed; Lean files Test/Adr58BB5Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr58bb5_statements.py.log` |
| test_pregate_t8.sh | passed | 0 | 631.3 | test_pregate_t8: all cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_pregate_t8.sh.log` |
| test_s2b_statements.py | skipped (no relevant change; none of its 1119 inputs changed; Lean files Test/S2bStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_s2b_statements.py.log` |
| test_adr59_statements.py | skipped (no relevant change; none of its 892 inputs changed; Lean files Test/Adr59Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr59_statements.py.log` |
| test_adr60_statements.py | skipped (no relevant change; none of its 2147 inputs changed; Lean files Test/Adr60Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr60_statements.py.log` |
| test_adr66_statements.py | skipped (no relevant change; none of its 508 inputs changed; Lean files Test/Adr66.lean, Test/Adr66Statements.lean, Test/Kernel/Adr66Quad.lean, Test/Kernel/Adr66Trig.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr66_statements.py.log` |
| test_adr67_statements.py | skipped (no relevant change; none of its 1678 inputs changed; Lean files Test/Adr67.lean, Test/Adr67B.lean, Test/Adr67G.lean, Test/Adr67Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr67_statements.py.log` |
| test_schanuel_statement.py | passed | 0 | 21.8 | SchanuelStatement negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_schanuel_statement.py.log` |
| test_release_statements.py | skipped (no relevant change; none of its 1980 inputs changed; Lean files Test/ReleaseStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_release_statements.py.log` |
| test_k0_compat.py | passed | 0 | 24.3 | all controls behave | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 62.1 | all controls behave (22 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 411.1 | all controls behave | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_k0_wrappers.py.log` |
| test_k0g5_wrappers.py | passed | 0 | 157.0 | all controls behave | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_k0g5_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.1 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_t1_watch.py.log` |
| test_run_selftests.py | passed | 0 | 4.2 | test_run_selftests: all cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_run_selftests.py.log` |
| check_no_implemented_by.py | passed | 0 | 6.6 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 26.4 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 4.8 | checked 81825 declarations in 2140 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | skipped (no relevant change; none of its 424 inputs changed; Lean files Test/Adr53Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 4.7 | test_no_pattern_kill: 148 of 148 cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.8 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 10.7 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_lemma_map_merge.sh.log` |
| test_heavy_run.sh | passed | 0 | 12.8 | test_heavy_run: all 49 cases ok | `/home/claude/scratch/ci-local/runs/ed14cc2dca1c-20261214T141805Z/out/selftests/test_heavy_run.sh.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| (none) | | | | |
