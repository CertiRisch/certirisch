# Local CI runs of 0049705dda0a3f5ec4cf8a1ffd1d800ccfdcbe28

Written by `scripts/ci_local.sh`.

## Run 2026-12-24T15:03:23Z: passed

- Commit: `0049705dda0a3f5ec4cf8a1ffd1d800ccfdcbe28` (ADR 0078 §16: looseSame_sound (the looser comparison: same domain, same value there) and sameY_eq ()
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `3f7eefaf3e1b6515998d794be3283a12f6a84532` (a commit with this tree has the same sources)
- Started 2026-12-24T15:03:23Z, wall time 0h31m43s (1903 s, container only)
- Build: warm from seed 9cc33015100a (notes/ci-runs/9cc33015100a2772e991c0b051a66de3ff5b55ed.md; 30539 files verified; 0 stale artifact(s) removed)
- Trust-base self-tests' start order: longest first, by the times of seed 9cc33015100a's gate
- Container: 90g memory (no swap), 16 CPUs; download caches: kept (/home/claude/scratch/ci-local/cache); no network (CI_LOCAL_NETWORK=none); out of memory: no
- Busy: no: outside the container, mean 0.5 / max 2.0 busy cores of 32 (>= 2 cores in 1 of 63 samples), up to 5 active lean/lake processes, up to 11 GB used; min MemAvailable 92 GB. Container peak memory 34.1 GB
- Near limit (>= 80% of its time limit): none (of 901 timed items)
<!-- near-limit: 0; timed: 901; not-checked: 0 -->
- CPU priority: rischgate.slice, CPUWeight=10000, no swap
- Light jobs (scripts/heavy_run.sh --light, rischlight.slice; not in Busy): 8 CPU-s during the container; at most 0.3 cores in a sample (host.tsv column light_cores)
- Capped builds (scripts/build_run.sh, rischbuild.slice, frozen in the timing window; not in Busy): 86 CPU-s outside the timing window; 0.0 CPU-s in 59 samples inside it (host.tsv columns build_cores, in_window)
- Load wait (gate_merge.sh, before the gate): waited 60 s (busy cores at start 0.7, at the start of the gate 0.7; threshold 4 over 60 s)
- Lock wait (gate_merge.sh, the gate lock): waited 0 s (the lock was free)
- Lake dependencies: from the local mirror (10 packages at the manifest's revisions)
- Host clone's Lean packages: symlinked from /home/claude/risch/.lake/packages (lake-manifest.json byte-identical)
- Host self-tests: beside the container (T4): 388 s from the host clone; their CPU is host.tsv column host_tests_cores, not in Busy
- routecheck: runs (changed since first parent 76349c0e8591: 1 file(s) under Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/ Risch.lean lakefile.toml lakefile.lean lake-manifest.json, e.g. Risch.lean)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent 76349c0e8591: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent 76349c0e8591: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent 76349c0e8591: 4 Lean input(s), e.g. Risch.lean); 4 row(s):  4 passed;
- statement checks: auto (each statement script against first parent 76349c0e8591 (7 file(s) changed)); 44 run, 72 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr20m2_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr38_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr28F_statements.py, test_adr19F_statements.py, test_adr46_statements.py, test_adr48_statements.py, test_adr49_statements.py, test_adr47_statements.py, test_adr50_statements.py, test_adr52_statements.py, test_adr54_statements.py, test_adr55_statements.py, test_adr56_statements.py, test_adr57_statements.py, test_adr57k03_statements.py, test_adr58as1_statements.py, test_adr58as2_statements.py, test_adr58as3_statements.py, test_adr58bb1_statements.py, test_adr58bb2_statements.py, test_adr58bb3_statements.py, test_adr58bb4_statements.py, test_adr58bb5_statements.py, test_s2b_statements.py, test_adr59_statements.py, test_adr66_statements.py, test_adr67_statements.py, test_adr68_statements.py, test_adr68b_statements.py, test_adr68c_statements.py, test_adr69_statements.py, test_adr69b_statements.py, test_adr69c_statements.py, test_adr71_statements.py, test_adr72_statements.py, test_adr73_statements.py, test_adr75_statements.py, test_adr74_statements.py, test_adr76_statements.py, test_adr65c7a_statements.py, test_release_statements.py, test_adr53_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 209.3 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 2.2 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 26.1 | host | | |
| H4 | Host self-test: scripts/ci_local/test_host_packages.sh | passed | 0 | 0.1 | host | | |
| H5 | Host self-test: scripts/test_lean_caps.py | passed | 0 | 17.1 | host | | |
| H6 | Host self-test: scripts/test_t1_interleave.sh | passed | 0 | 2.0 | host | | |
| H7 | Host self-test: scripts/test_capped.sh | passed | 0 | 12.6 | host | | |
| H8 | Host self-test: scripts/test_build_run.sh | passed | 0 | 82.3 | host | | |
| H9 | Host self-test: scripts/test_check_known_debt.py | passed | 0 | 0.3 | host | | |
| H10 | Host self-test: scripts/ci_local/test_deps.sh | passed | 0 | 0.5 | host | | |
| H11 | Host self-test: scripts/test_g0k_frontend.py | passed | 0 | 2.4 | host | | |
| H12 | Host self-test: scripts/test_hyp_frontend.py | passed | 0 | 0.6 | host | | |
| H13 | Host self-test: scripts/test_g0q_frontend.py | passed | 0 | 1.0 | host | | |
| H14 | Host self-test: scripts/test_g0q_sub_frontend.py | passed | 0 | 1.1 | host | | |
| H15 | Host self-test: scripts/test_sup_frontend.py | passed | 0 | 0.7 | host | | |
| H16 | Host self-test: scripts/test_rubi_no_result.py | passed | 0 | 0.7 | host | | |
| H17 | Host self-test: scripts/test_sync_build.sh | passed | 0 | 5.8 | host | | |
| H18 | Host self-test: scripts/test_new_worktree.sh | passed | 0 | 1.4 | host | | |
| H19 | Host self-test: scripts/test_scratch_sweep.sh | passed | 0 | 2.4 | host | | |
| H20 | Host self-test: scripts/test_scratch_report.sh | passed | 0 | 0.6 | host | | |
| H21 | Host self-test: scripts/test_timing_run.sh | passed | 0 | 18.1 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 85.0 | S1-build | 10.0 | 95.1 |
| 3 | Reject sorry and admit | passed | 0 | 1.0 | S1 | 0.0 | 1.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 4.0 | S1 | 1.0 | 5.0 |
| 5 | Axiom audit self-test | passed | 0 | 1.0 | S1 | 5.0 | 6.0 |
| 6 | Axiom audit | passed | 0 | 7.0 | L4 | 95.5 | 102.5 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 48.0 | L4 | 102.8 | 150.9 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1452.2 | L2 | 95.5 | 1547.7 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 1.0 | S1 | 6.0 | 7.0 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 2.0 | S1 | 7.0 | 9.0 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 123.0 | L4 | 150.9 | 273.9 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 13.0 | S3 | 1547.7 | 1560.8 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 18.0 | S3 | 1560.8 | 1578.8 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.0 | S3 | 1578.8 | 1582.8 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 1.0 | S1 | 9.0 | 10.0 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 57.0 | S3 | 1582.8 | 1639.8 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.0 | S3 | 1639.8 | 1697.8 |
| 18 | Test files (parallel phase) | passed | 0 | 1335.2 | L1 | 95.5 | 1430.7 |
| 19 | Test files (timed phase) | passed | 0 | 35.0 | S3 | 1697.8 | 1732.8 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 9.0 | L4 | 273.9 | 282.9 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 79.0 | L4 | 282.9 | 361.9 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, two at a time, with run_tests.py's limits) | passed | 0 | 557.1 | L3 | 95.5 | 652.6 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | passed | 0 | 31.0 | L5 | 1430.7 | 1461.7 |
| 24 | m3timeguard (ADR 0060's compiled timing guard; local only) | passed | 0 | 164.1 | S3 | 1732.8 | 1896.9 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 250 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 246 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 346 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 255 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 356 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 245 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 280 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | skipped (no relevant change; none of its 336 inputs changed; Lean files Test/Adr20M2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 284 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 357 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 315 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 357 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 347 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 435 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 315 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 347 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 365 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 346 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 356 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 356 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 394 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 353 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 610 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 250 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.0 | all passed | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 267 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | skipped (no relevant change; none of its 784 inputs changed; Lean files Test/Adr38Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 354 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 396 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 397 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 354 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 446 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 66.8 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 46.1 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 50.7 | Adr44Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 297 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 252 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | skipped (no relevant change; none of its 1745 inputs changed; Lean files Test/Adr46.lean, Test/Adr46Path.lean, Test/Adr46Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | skipped (no relevant change; none of its 1745 inputs changed; Lean files Test/Adr46Path.lean, Test/Adr48.lean, Test/Adr48Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | skipped (no relevant change; none of its 356 inputs changed; Lean files Test/Adr49.lean, Test/Adr49Statements.lean, Test/Kernel/Adr49Atan.lean, Test/Kernel/Adr49K1.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | skipped (no relevant change; none of its 227 inputs changed; Lean files Test/Adr47Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | skipped (no relevant change; none of its 357 inputs changed; Lean files Test/Adr50.lean, Test/Adr50Statements.lean, Test/Kernel/Adr50LogAtan.lean, Test/Kernel/Adr50Roots.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | skipped (no relevant change; none of its 269 inputs changed; Lean files Test/Adr52Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | skipped (no relevant change; none of its 1019 inputs changed; Lean files Test/Adr54Cex.lean, Test/Adr54Dex.lean, Test/Adr54Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr54_statements.py.log` |
| test_adr55_statements.py | skipped (no relevant change; none of its 978 inputs changed; Lean files Test/Adr55Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr55_statements.py.log` |
| test_adr56_statements.py | skipped (no relevant change; none of its 807 inputs changed; Lean files Test/Adr56Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | skipped (no relevant change; none of its 809 inputs changed; Lean files Test/Adr57Statements.lean, Test/K0AmendB.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr57_statements.py.log` |
| test_adr57k03_statements.py | skipped (no relevant change; none of its 651 inputs changed; Lean files Test/Adr57K03Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr57k03_statements.py.log` |
| test_adr57k03_scans_binders.py | passed | 0 | 388.9 | Adr57K03 binder and reuse scans negative control passed (3 positive, 10 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr57k03_scans_binders.py.log` |
| test_adr57k03_scans_hidden.py | passed | 0 | 340.1 | Adr57K03 hidden-map scan negative control passed (2 positive, 7 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr57k03_scans_hidden.py.log` |
| test_adr58as1_statements.py | skipped (no relevant change; none of its 407 inputs changed; Lean files Test/Adr58AS1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58as1_statements.py.log` |
| test_adr58as2_statements.py | skipped (no relevant change; none of its 618 inputs changed; Lean files Test/Adr58AS2H15Counter.lean, Test/Adr58AS2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58as2_statements.py.log` |
| test_adr58as3_statements.py | skipped (no relevant change; none of its 1104 inputs changed; Lean files Test/Adr58AS3B3Counter.lean, Test/Adr58AS3Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58as3_statements.py.log` |
| test_adr58bb1_statements.py | skipped (no relevant change; none of its 1010 inputs changed; Lean files Test/Adr58BB1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58bb1_statements.py.log` |
| test_adr58bb2_statements.py | skipped (no relevant change; none of its 1025 inputs changed; Lean files Test/Adr58BB2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58bb2_statements.py.log` |
| test_adr58bb3_statements.py | skipped (no relevant change; none of its 1142 inputs changed; Lean files Test/Adr58BB3S21Counter.lean, Test/Adr58BB3Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58bb3_statements.py.log` |
| test_adr58bb4_statements.py | skipped (no relevant change; none of its 1123 inputs changed; Lean files Test/Adr58BB4S17Counter.lean, Test/Adr58BB4Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58bb4_statements.py.log` |
| test_adr58bb5_statements.py | skipped (no relevant change; none of its 1224 inputs changed; Lean files Test/Adr58BB5Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr58bb5_statements.py.log` |
| test_pregate_t8.sh | passed | 0 | 732.0 | test_pregate_t8: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_pregate_t8.sh.log` |
| test_s2b_statements.py | skipped (no relevant change; none of its 1127 inputs changed; Lean files Test/S2bStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_s2b_statements.py.log` |
| test_adr59_statements.py | skipped (no relevant change; none of its 899 inputs changed; Lean files Test/Adr59Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr59_statements.py.log` |
| test_adr60_statements.py | passed | 0 | 237.2 | Adr60Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr60_statements.py.log` |
| test_adr66_statements.py | skipped (no relevant change; none of its 1744 inputs changed; Lean files Test/Adr66.lean, Test/Adr66Statements.lean, Test/Kernel/Adr66Quad.lean, Test/Kernel/Adr66Trig.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr66_statements.py.log` |
| test_adr67_statements.py | skipped (no relevant change; none of its 1708 inputs changed; Lean files Test/Adr67.lean, Test/Adr67B.lean, Test/Adr67Bp.lean, Test/Adr67G.lean, Test/Adr67Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr67_statements.py.log` |
| test_adr68_statements.py | skipped (no relevant change; none of its 2588 inputs changed; Lean files Test/Adr68.lean, Test/Adr68EP.lean, Test/Adr68MC.lean, Test/Adr68P3.lean, Test/Adr68P3MC.lean, Test/Adr68Routes.lean, Test/Adr68Statements.lean, Test/Adr68bStatements.lean, Test/Adr68cStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr68_statements.py.log` |
| test_adr68b_statements.py | skipped (no relevant change; none of its 2445 inputs changed; Lean files Test/Adr68EP.lean, Test/Adr68MC.lean, Test/Adr68P3.lean, Test/Adr68P3MC.lean, Test/Adr68bStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr68b_statements.py.log` |
| test_adr68c_statements.py | skipped (no relevant change; none of its 2270 inputs changed; Lean files Test/Adr68.lean, Test/Adr68cStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr68c_statements.py.log` |
| test_adr69_statements.py | skipped (no relevant change; none of its 1764 inputs changed; Lean files Test/Adr69.lean, Test/Adr69A6d1b.lean, Test/Adr69Improper.lean, Test/Adr69R2.lean, Test/Adr69R2Q.lean, Test/Adr69Statements.lean, Test/Adr69StatementsB.lean, Test/Adr69StatementsC.lean, Test/Kernel/Adr66Trig.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr69_statements.py.log` |
| test_adr69b_statements.py | skipped (no relevant change; none of its 1752 inputs changed; Lean files Test/Adr69G0K.lean, Test/Adr69Sq.lean, Test/Adr69StatementsB.lean, Test/Adr69Tau.lean, Test/Kernel/Adr69G0K.lean, Test/Kernel/Adr69Sq.lean, Test/Kernel/Adr69SqK1.lean, Test/Kernel/Adr69SqLog.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr69b_statements.py.log` |
| test_adr69c_statements.py | skipped (no relevant change; none of its 1768 inputs changed; Lean files Test/Adr69A6d2.lean, Test/Adr69A6e1.lean, Test/Adr69A6e2.lean, Test/Adr69R2H.lean, Test/Adr69R2K.lean, Test/Adr69StatementsC.lean, Test/Adr69U4.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean, Test/Kernel/Adr69A6d2.lean, Test/Kernel/Adr69A6d2Hyp.lean, Test/Kernel/Adr69A6e2T.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr69c_statements.py.log` |
| test_adr71_statements.py | skipped (no relevant change; none of its 13 inputs changed; Lean files Test/Adr71Statements.lean, Test/Adr71Sturm.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr71_statements.py.log` |
| test_adr72_statements.py | skipped (no relevant change; none of its 51 inputs changed; Lean files Test/Adr72Printed.lean, Test/Adr72Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr72_statements.py.log` |
| test_adr73_statements.py | skipped (no relevant change; none of its 2038 inputs changed; Lean files Test/Adr73Statements.lean, Test/LocReal.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr73_statements.py.log` |
| test_adr65_statements.py | passed | 0 | 218.4 | Adr65Statements negative control passed (2 positive, 40 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65_statements.py.log` |
| test_adr65c4_statements.py | passed | 0 | 150.5 | Adr65C4Statements negative control passed (2 positive, 34 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c4_statements.py.log` |
| test_adr65c5b_statements.py | passed | 0 | 431.5 | Adr65C5bStatements negative control passed (2 positive, 61 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c5b_statements.py.log` |
| test_adr65c6a_statements.py | passed | 0 | 188.3 | Adr65C6aStatements negative control passed (2 positive, 27 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c6a_statements.py.log` |
| test_adr65c6c_statements.py | passed | 0 | 142.3 | Adr65C6cStatements negative control passed (2 positive, 29 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c6c_statements.py.log` |
| test_adr65c6c4_statements.py | passed | 0 | 137.1 | Adr65C6c4Statements negative control passed (2 positive, 28 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c6c4_statements.py.log` |
| test_adr65c6c4b_statements.py | passed | 0 | 243.2 | Adr65C6c4bStatements negative control passed (2 positive, 59 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c6c4b_statements.py.log` |
| test_adr65c6c5_statements.py | passed | 0 | 104.7 | Adr65C6c5Statements negative control passed (2 positive, 22 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c6c5_statements.py.log` |
| test_adr75_statements.py | skipped (no relevant change; none of its 2668 inputs changed; Lean files Test/Adr75Statements.lean, Test/Adr75T0.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr75_statements.py.log` |
| test_adr74_statements.py | skipped (no relevant change; none of its 1014 inputs changed; Lean files Test/Adr74Display.lean, Test/Adr74Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr74_statements.py.log` |
| test_adr76_statements.py | skipped (no relevant change; none of its 2054 inputs changed; Lean files Test/Adr76Arcsin.lean, Test/Adr76Arctan.lean, Test/Adr76Conic.lean, Test/Adr76Display.lean, Test/Adr76Lower.lean, Test/Adr76Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr76_statements.py.log` |
| test_adr78_statements.py | passed | 0 | 30.8 | Adr78Statements negative control passed (2 positive, 34 negative controls; path-test statement check passed (2 #guards), 2 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr78_statements.py.log` |
| test_adr65c7a_statements.py | skipped (no relevant change; none of its 2422 inputs changed; Lean files Test/Adr65C7aStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c7a_statements.py.log` |
| test_adr65c6c7_statements.py | passed | 0 | 44.9 | Adr65C6c7Statements negative control passed (2 positive, 14 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c6c7_statements.py.log` |
| test_adr65c7b_statements.py | passed | 0 | 326.6 | Adr65C7bStatements negative control passed (2 positive, 76 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65c7b_statements.py.log` |
| test_adr65gk_statements.py | passed | 0 | 125.5 | Adr65GKStatements negative control (statements) passed (2 positive, 26 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65gk_statements.py.log` |
| test_adr65gkb_statements.py | passed | 0 | 116.6 | Adr65GKStatements negative control (bodies: the spec types and meanings) passed (2 positive, 24 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65gkb_statements.py.log` |
| test_adr65gkc_statements.py | passed | 0 | 107.1 | Adr65GKStatements negative control (bodies: refusals, CompleteOn2K, conversions, D-K1a structures and classes) passed (2 positive, 22 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65gkc_statements.py.log` |
| test_adr65gkd_statements.py | passed | 0 | 120.3 | Adr65GKStatements negative control (bodies: D-K1a check, presOf, producers, instances) passed (2 positive, 25 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65gkd_statements.py.log` |
| test_adr65gke_statements.py | passed | 0 | 89.0 | Adr65GKStatements negative control (the D-K2 package: S-K1, S-K2, the NF P headline, the runs' binders and bodies, the stage bodies) passed (2 positive, 16 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr65gke_statements.py.log` |
| test_check_gk_imports.py | passed | 0 | 0.1 | test_check_gk_imports: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_check_gk_imports.py.log` |
| test_schanuel_statement.py | passed | 0 | 18.8 | SchanuelStatement negative control passed (2 positive, 6 negative controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_schanuel_statement.py.log` |
| test_release_statements.py | skipped (no relevant change; none of its 2007 inputs changed; Lean files Test/ReleaseStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_release_statements.py.log` |
| test_k0_compat.py | passed | 0 | 25.7 | all controls behave | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 38.6 | all controls behave (22 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 415.1 | all controls behave | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_k0_wrappers.py.log` |
| test_k0g5_wrappers.py | passed | 0 | 114.4 | all controls behave | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_k0g5_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.1 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_t1_watch.py.log` |
| test_run_selftests.py | passed | 0 | 7.5 | test_run_selftests: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_run_selftests.py.log` |
| test_statement_perturb.py | passed | 0 | 2.8 | test_statement_perturb: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_statement_perturb.py.log` |
| test_near_limit.py | passed | 0 | 1.2 | test_near_limit: all passed (6 cases, the NO_LIMIT staleness check with 2 controls, 6 mutant controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_near_limit.py.log` |
| test_check_workflows.py | passed | 0 | 0.3 | test_check_workflows: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_check_workflows.py.log` |
| check_no_implemented_by.py | passed | 0 | 0.1 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 17.0 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 2.9 | checked 103540 declarations in 2760 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | skipped (no relevant change; none of its 430 inputs changed; Lean files Test/Adr53Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.9 | test_no_pattern_kill: 158 of 158 cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.4 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 8.7 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_lemma_map_merge.sh.log` |
| test_heavy_run.sh | passed | 0 | 12.5 | test_heavy_run: all 61 cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_heavy_run.sh.log` |
| test_check_budget_headroom.py | passed | 0 | 0.0 | test_check_budget_headroom: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_check_budget_headroom.py.log` |
| test_check_memory_headroom.py | passed | 0 | 0.0 | test_check_memory_headroom: all cases ok | `/home/claude/scratch/ci-local/runs/0049705dda0a-20261224T150315Z/out/selftests/test_check_memory_headroom.py.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| `Test/Adr76Tool.lean` | ok | 197.5 | 300 | 0.658 |
| `Test/Adr70ReadAsInput3.lean` | ok | 150.8 | 300 | 0.503 |
